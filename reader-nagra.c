#include "globals.h"
#ifdef READER_NAGRA
#include "cscrypt/bn.h"
#include "cscrypt/idea.h"
#include "cscrypt/des.h"
#include "oscam-time.h"
#include "reader-common.h"
#include "reader-nagra-common.h"
#include "oscam-work.h"
#include "oscam-chk.h"
#include "oscam-config.h"

#define TIGER_EMM_FRAG_MIN       52
#define TIGER_EMM_RSA_INPUT_LEN  343
#define TIGER_EMM_ASSEMBLED_MIN  (32 + TIGER_EMM_RSA_INPUT_LEN)
#define TIGER_EMM_ASSEMBLED_MAX  1024
#define TIGER_EMM_FINAL_LEN      355
#define TIGER_EMM_HDR_LEN        12
#define TIGER_EMM_TRIM_HDR_LEN   5
#define TIGER_EMM_TRIM_MAX       150
#define TIGER_EMM_TIMEOUT_MS     30000

/*
 * Tiger EMM reassembly ownership & lock hierarchy:
 * - tiger_cfg_lock (oscam-config-reader.c): serializes reads/writes of reader->tiger_*
 *   configuration arrays/lengths and bumps reader->tiger_cfg_gen on changes.
 * - tiger_state_lock: protects reader->tiger_state pointer, tiger_state->refcount, and
 *   tiger_state->provid updates (provid_gen tracks live provider changes).
 * - st->save_lock: serializes per-reader *_stb_emm.log writes and last_emm cache updates;
 *   destroyed only when st->refcount reaches 0. Lock order is save_lock -> tiger_state_lock;
 *   tiger_cfg_lock and tiger_bn_lock are never nested with other Tiger locks.
 * - tiger_bn_lock (!WITH_LIBCRYPTO): serializes concurrent Tiger RSA calls against
 *   bundled cscrypt/mem.c CRYPTO_malloc()'s unsynchronized static allow_customize write
 *   (scoped to this path; unrelated bignum callers remain outside this lock).
 */
static uint64_t tiger_next_session_id = 0;
static pthread_mutex_t tiger_state_lock = PTHREAD_MUTEX_INITIALIZER;
#ifndef WITH_LIBCRYPTO
static pthread_mutex_t tiger_bn_lock = PTHREAD_MUTEX_INITIALIZER;
#endif

struct tiger_state
{
	uint32_t round_keys[24];
	uint32_t t0[256];
	uint32_t t1[256];
	uint32_t t2[256];
	uint32_t t3[256];
	uint8_t rsa_mod[96];
	uint8_t provid[2];
	char reader_label[64];
	uint64_t session_id;
	uint32_t cfg_gen;
	uint32_t provid_gen;
	uint32_t refcount;
	int8_t cfg_dirty_logged;
	pthread_mutex_t save_lock;
	uint8_t last_emm[MAX_EMM_SIZE];
	int32_t last_emm_len;
};
struct nagra_data
{
	IDEA_KEY_SCHEDULE ksSession;
	int8_t  is_pure_nagra;
	int8_t  is_tiger;
	int8_t  is_n3_na;
	int8_t  has_dt08;
	int8_t  swapCW;
	uint8_t ExpiryDate[2];
	uint8_t ActivationDate[2];
	uint8_t plainDT08RSA[64];
	uint8_t IdeaCamKey[16];
	uint8_t sessi[16];
	uint8_t signature[8];
	uint8_t ird_info;
	uint8_t cam_state[3];
};

// Card Status checks
#define HAS_CW()      ((csystem_data->cam_state[2]&6)==6)
#define RENEW_SESSIONKEY() ((csystem_data->cam_state[0]&128)==128 || (csystem_data->cam_state[0]&64)==64 || (csystem_data->cam_state[0]&32)==32 || (csystem_data->cam_state[2]&8)==8)
#define SENDDATETIME() (csystem_data->cam_state[0]&8)
// IRD Info
#define CW_NEEDS_3DES()	((csystem_data->ird_info&0x18)==0x18)
// Datatypes
#define DT01    0x01
#define IRDINFO 0x00
#define TIERS   0x05
#define DT06    0x06
#define CAMDATA 0x08

static time_t tier_date(uint32_t date, char *buf, int32_t l)
{
	time_t ut = 870393600L + date * (24 * 3600);
	if(buf)
	{
		struct tm t;
		t.tm_isdst = -1;
		cs_gmtime_r(&ut, &t);
		l = 27;
		snprintf(buf, l, "%04d/%02d/%02d", t.tm_year + 1900, t.tm_mon + 1, t.tm_mday);
	}
	return ut;
}

static char *nagra_datetime(struct s_reader *rdr, uint8_t *ndays, int32_t offset, char *result, time_t *t)
{
	struct nagra_data *csystem_data = rdr->csystem_data;
	struct tm tms;
	memset(&tms, 0, sizeof(tms));
	int32_t days = (ndays[0] << 8 | ndays[1]) + offset;
	int32_t sec = 0;

	if(!csystem_data->is_tiger)
	{
		sec = (ndays[2] << 8 | ndays[3]);
	}

	if(days > 0x41B4 && sizeof(time_t) < 8) // to overcome 32-bit systems limitations
	{
		days = 0x41A2; // 01-01-2038
	}

	tms.tm_year = 92;
	tms.tm_mday = days + 1;
	tms.tm_sec = sec;
	time_t ut = mktime(&tms);

	if(t)
	{
		*t = ut;
	}

	if(csystem_data->is_tiger)
	{
		snprintf(result, 27, "%02d/%02d/%04d", tms.tm_mday, tms.tm_mon + 1, tms.tm_year + 1900);
	}
	else
	{
		snprintf(result, 33, "%04d/%02d/%02d %02d:%02d", tms.tm_year + 1900, tms.tm_mon + 1, tms.tm_mday, tms.tm_hour, tms.tm_min);
	}
	return result;
}

static int32_t do_cmd(struct s_reader *reader, uint8_t cmd, int32_t ilen, uint8_t res, int32_t rlen, const uint8_t *data, uint8_t *cta_res, uint16_t *p_cta_lr)
{
	/*
	here we build the command related to the protocol T1 for ROM142 or T14 for ROM181
	the only different that i know is the command length byte msg[4], this msg[4]+=1 by a ROM181 smartcard (_nighti_)
	one example for the cmd$C0
	T14 protocol:       01 A0 CA 00 00 03 C0 00 06 91
	T1  protocol: 21 00 08 A0 CA 00 00 02 C0 00 06 87
	*/
	int32_t msglen = ilen + 6;
	uint8_t msg[msglen];
	static const char nagra_head[] = {0xA0, 0xCA, 0x00, 0x00};
	struct nagra_data *csystem_data = reader->csystem_data;

	memset(msg, 0, msglen);
	memcpy(msg, nagra_head, 4);
	msg[4] = ilen;
	msg[5] = cmd;
	int32_t dlen = ilen - 2;
	msg[6] = dlen;

	if(data && dlen > 0)
	{
		memcpy(msg + 7, data, dlen);
	}

	msg[dlen + 7] = rlen;
	if(dlen < 0)
	{
		rdr_log_dbg(reader, D_READER, "invalid data length encountered");
		return ERROR;
	}

	if(csystem_data->is_pure_nagra == 1)
	{
		msg[4] += 1;
	}

	if(!reader_cmd2icc(reader, msg, msglen, cta_res, p_cta_lr))
	{
		cs_sleepms(5);

		if(cta_res[0] != res)
		{
			rdr_log_dbg(reader, D_READER, "result not expected (%02x != %02x)", cta_res[0], res);
			return ERROR;
		}

		if((*p_cta_lr - 2) != rlen)
		{
			rdr_log_dbg(reader, D_READER, "result length expected (%d != %d)", (*p_cta_lr - 2), rlen);
			return ERROR;
		}
		return *p_cta_lr;
	}
	return ERROR;
}

static void ReverseMem(uint8_t *vIn, int32_t len)
{
	uint8_t temp;
	int32_t i;

	for(i = 0; i < (len / 2); i++)
	{
		temp = vIn[i];
		vIn[i] = vIn[len - i - 1];
		vIn[len - i - 1] = temp;
	}
}

static void Signature(uint8_t *sig, const uint8_t *vkey, const uint8_t *msg, int32_t len)
{
	IDEA_KEY_SCHEDULE ks;
	uint8_t v[8];
	uint8_t b200[16];
	uint8_t b0f0[8];
	memcpy(b200, vkey, sizeof(b200));
	int32_t i;
	int32_t j;

	for(i = 0; i < len; i += 8)
	{
		idea_set_encrypt_key(b200, &ks);
		memset(v, 0, sizeof(v));
		idea_cbc_encrypt(msg + i, b0f0, 8, &ks, v, IDEA_DECRYPT);

		for(j = 7; j >= 0; j--)
		{
			b0f0[j] ^= msg[i + j];
		}
		memcpy(b200 + 0, b0f0, 8);
		memcpy(b200 + 8, b0f0, 8);
	}
	memcpy(sig, b0f0, 8);
	return;
}

static void nagra2_post_process(struct s_reader *reader);
static void bytes_to_u32_array_be(const uint8_t *src, uint32_t *dst, int32_t count);

static struct tiger_state *tiger_state_acquire(struct s_reader *reader)
{
	struct tiger_state *st;
	if(!reader)
		{ return NULL; }
	pthread_mutex_lock(&tiger_state_lock);
	st = reader->tiger_state;
	if(st)
		{ st->refcount++; }
	pthread_mutex_unlock(&tiger_state_lock);
	return st;
}

static void tiger_state_put(struct tiger_state *st)
{
	int32_t destroy = 0;
	if(!st)
		{ return; }
	pthread_mutex_lock(&tiger_state_lock);
	if(st->refcount > 0)
		{ st->refcount--; }
	destroy = (st->refcount == 0);
	pthread_mutex_unlock(&tiger_state_lock);
	if(destroy)
	{
		pthread_mutex_destroy(&st->save_lock);
		free(st);
	}
}

static void tiger_state_replace(struct s_reader *reader, struct tiger_state *new_st)
{
	struct tiger_state *old_st;
	if(!reader)
	{
		tiger_state_put(new_st);
		return;
	}
	pthread_mutex_lock(&tiger_state_lock);
	old_st = reader->tiger_state;
	reader->tiger_state = new_st;
	pthread_mutex_unlock(&tiger_state_lock);
	tiger_state_put(old_st);
}

static int32_t tiger_state_is_current(struct s_reader *reader, const struct tiger_state *st)
{
	int32_t current;
	if(!reader || !st)
		{ return 0; }
	pthread_mutex_lock(&tiger_state_lock);
	current = (reader->tiger_state == st);
	pthread_mutex_unlock(&tiger_state_lock);
	return current;
}

static int32_t tiger_state_still_valid(struct s_reader *reader, const struct tiger_state *st,
                                       uint32_t expected_provid_gen)
{
	if(!tiger_state_is_current(reader, st))
		{ return 0; }
	if(!__atomic_load_n(&reader->tiger_emm_reassembly, __ATOMIC_ACQUIRE))
		{ return 0; }
	if(__atomic_load_n(&reader->tiger_cfg_gen, __ATOMIC_ACQUIRE) != st->cfg_gen)
		{ return 0; }
	if(__atomic_load_n(&st->provid_gen, __ATOMIC_ACQUIRE) != expected_provid_gen)
		{ return 0; }
	return 1;
}

static int32_t tiger_state_get_provid_if_valid(struct s_reader *reader, const struct tiger_state *st,
                                               uint32_t expected_provid_gen, uint8_t provid_out[2])
{
	int32_t valid = 0;
	if(!reader || !st)
		{ return 0; }
	pthread_mutex_lock(&tiger_state_lock);
	if(reader->tiger_state == st &&
	   __atomic_load_n(&reader->tiger_emm_reassembly, __ATOMIC_ACQUIRE) &&
	   __atomic_load_n(&reader->tiger_cfg_gen, __ATOMIC_ACQUIRE) == st->cfg_gen &&
	   __atomic_load_n(&st->provid_gen, __ATOMIC_ACQUIRE) == expected_provid_gen)
	{
		memcpy(provid_out, st->provid, 2);
		valid = 1;
	}
	pthread_mutex_unlock(&tiger_state_lock);
	return valid;
}

static void tiger_state_sync_provid(struct s_reader *reader)
{
	if(!reader)
		{ return; }
	pthread_mutex_lock(&tiger_state_lock);
	if(reader->tiger_state &&
	   memcmp(reader->tiger_state->provid, reader->prid[0] + 2, 2) != 0)
	{
		memcpy(reader->tiger_state->provid, reader->prid[0] + 2, 2);
		__atomic_add_fetch(&reader->tiger_state->provid_gen, 1, __ATOMIC_RELEASE);
	}
	pthread_mutex_unlock(&tiger_state_lock);
}

static void nagra2_card_done(struct s_reader *reader)
{
	tiger_state_replace(reader, NULL);
}

/* Must be called with tiger_cfg_lock held */
static inline int32_t tiger_params_configured_locked(struct s_reader *reader)
{
	return (reader->rsa_mod_tiger_length == 96 &&
	    array_has_nonzero_byte(reader->rsa_mod_tiger, 96) &&
	    reader->tiger_round_keys_length == 96 &&
	    reader->tiger_t0_length == 1024 &&
	    reader->tiger_t1_length == 1024 &&
	    reader->tiger_t2_length == 1024 &&
	    reader->tiger_t3_length == 1024);
}

static struct tiger_state *tiger_state_create_from_reader(struct s_reader *reader)
{
	struct tiger_state *st = NULL;
	uint8_t rsa_mod[96];
	uint8_t rk[96];
	uint8_t t0[1024], t1[1024], t2[1024], t3[1024];
	int8_t enabled;
	int32_t configured = 0;
	int32_t has_any_param = 0;
	uint32_t cfg_gen = 0;

	pthread_mutex_lock(&tiger_cfg_lock);
	enabled = __atomic_load_n(&reader->tiger_emm_reassembly, __ATOMIC_RELAXED);
	if(enabled)
	{
		configured = tiger_params_configured_locked(reader);
		if(configured)
		{
			memcpy(rsa_mod, reader->rsa_mod_tiger, 96);
			memcpy(rk, reader->tiger_round_keys, 96);
			memcpy(t0, reader->tiger_t0, 1024);
			memcpy(t1, reader->tiger_t1, 1024);
			memcpy(t2, reader->tiger_t2, 1024);
			memcpy(t3, reader->tiger_t3, 1024);
			cfg_gen = __atomic_load_n(&reader->tiger_cfg_gen, __ATOMIC_RELAXED);
		}
	}
	else
	{
		has_any_param = (reader->rsa_mod_tiger_length > 0 ||
		                 reader->tiger_round_keys_length > 0 ||
		                 reader->tiger_t0_length > 0 ||
		                 reader->tiger_t1_length > 0 ||
		                 reader->tiger_t2_length > 0 ||
		                 reader->tiger_t3_length > 0);
	}
	pthread_mutex_unlock(&tiger_cfg_lock);

	if(!enabled)
	{
		if(has_any_param)
		{
			rdr_log(reader, "Tiger EMM parameters configured, but tiger_emm_reassembly is disabled (set tiger_emm_reassembly = 1 to enable)");
		}
		return NULL;
	}

	if(!configured)
	{
		rdr_log(reader, "Tiger EMM reassembly disabled: missing or invalid parameters (need RSA=96 non-zero, RoundKeys=96, T0/T1/T2/T3=1024)");
		return NULL;
	}

	if(!cs_malloc(&st, sizeof(*st)))
		{ return NULL; }

	if(pthread_mutex_init(&st->save_lock, NULL) != 0)
	{
		free(st);
		return NULL;
	}

	memcpy(st->rsa_mod, rsa_mod, 96);
	memcpy(st->provid, reader->prid[0] + 2, 2);
	bytes_to_u32_array_be(rk, st->round_keys, 24);
	bytes_to_u32_array_be(t0, st->t0, 256);
	bytes_to_u32_array_be(t1, st->t1, 256);
	bytes_to_u32_array_be(t2, st->t2, 256);
	bytes_to_u32_array_be(t3, st->t3, 256);
	snprintf(st->reader_label, sizeof(st->reader_label), "%s", reader->label);
	st->cfg_gen = cfg_gen;
	st->session_id = __atomic_add_fetch(&tiger_next_session_id, 1, __ATOMIC_RELAXED);
	st->refcount = 1;
	rdr_log(reader, "Tiger EMM reassembly enabled (all parameters configured)");
	return st;
}

static inline uint32_t mask32(uint32_t val)
{
	return val & 0xFFFFFFFF;
}

static inline uint32_t tiger_sbox(uint32_t val, const uint32_t *t0,
                                   const uint32_t *t1, const uint32_t *t2,
                                   const uint32_t *t3)
{
	return t1[(val >> 0) & 0xFF] ^
	    t0[(val >> 24) & 0xFF] ^
	    t2[(val >> 16) & 0xFF] ^
	    t3[(val >> 8) & 0xFF];
}

static inline uint32_t tiger_permute(uint32_t val, const uint32_t *t1,
                                      const uint32_t *t2)
{
	return (t1[(val >> 24) & 0xFF] & 0xFF000000) ^
	    (t2[(val >> 0) & 0xFF] & 0x000000FF) ^
	    (t1[(val >> 16) & 0xFF] & 0x00FF0000) ^
	    (t2[(val >> 8) & 0xFF] & 0x0000FF00);
}

static inline void u32_to_bytes_le(uint8_t *output, uint32_t value)
{
	int32_t i;
	for(i = 0; i < 4; i++)
	{
		output[i] = (value >> (i * 8)) & 0xFF;
	}
}

static inline void u32_to_bytes_be(uint8_t *output, uint32_t value)
{
	int32_t i;
	for(i = 0; i < 4; i++)
	{
		output[i] = (value >> ((3 - i) * 8)) & 0xFF;
	}
}

static inline void tiger_output_bytes(uint8_t *output, uint32_t uVar6, uint32_t uVar5)
{
	u32_to_bytes_be(output, uVar6);
	u32_to_bytes_be(output + 4, uVar5);
}

static void tiger_descramble_block_ex(const uint8_t *input, uint8_t *output,
                                         const uint32_t *round_keys,
                                         const uint32_t *t0, const uint32_t *t1,
                                         const uint32_t *t2, const uint32_t *t3)
{
	uint32_t uVar1, uVar5, uVar6;
	int32_t i, k1, k2;

	uVar1 = b2i(4, input);
	uVar5 = b2i(4, input + 4);

	uVar6 = mask32(uVar1 ^ uVar5 ^ round_keys[22]);

	uVar6 = mask32(tiger_sbox(uVar6, t0, t1, t2, t3) ^ round_keys[23]);

	uVar6 = mask32(round_keys[22] ^ tiger_permute(uVar6, t1, t2));

	uVar1 = mask32(uVar1 ^ uVar6);
	uVar5 = mask32(uVar5 ^ uVar6);

	for(i = 10; i >= 0; i--)
	{
		k1 = i * 2;
		k2 = i * 2 + 1;

		uVar6 = uVar1 >> 16;
		uVar6 = mask32(uVar6 | ((uVar1 ^ uVar6) << 16));

		uVar1 = mask32(uVar5 ^ round_keys[k1] ^ uVar6);

		uVar1 = mask32(tiger_sbox(uVar1, t0, t1, t2, t3) ^ round_keys[k2]);

		uVar1 = mask32(round_keys[k1] ^ tiger_permute(uVar1, t1, t2));

		uVar6 = mask32(uVar6 ^ uVar1);
		uVar5 = mask32(uVar5 ^ uVar1);
		uVar1 = uVar6;
	}

	tiger_output_bytes(output, uVar6, uVar5);
}

static void tiger_descramble_cbc_ex(const uint8_t *input, uint8_t *output, int32_t length,
                                       const uint32_t *round_keys,
                                       const uint32_t *t0, const uint32_t *t1,
                                       const uint32_t *t2, const uint32_t *t3)
{
	uint8_t prev_cipher[8] = {0, 0, 0, 0, 0, 0, 0, 0};
	uint8_t cipher_block[8];
	uint8_t decrypted_block[8];
	int32_t i, j;

	for(i = 0; i < length; i += 8)
	{
		memcpy(cipher_block, input + i, 8);
		tiger_descramble_block_ex(cipher_block, decrypted_block, round_keys, t0, t1, t2, t3);

		for(j = 0; j < 8; j++)
		{
			output[i + j] = decrypted_block[j] ^ prev_cipher[j];
		}

		memcpy(prev_cipher, cipher_block, 8);
	}
}

static void sha1_nagra_cipher(uint32_t *H, const uint8_t *block, uint8_t *keystream)
{
	uint32_t w[80];
	uint32_t a, b, c, d, e, f, k, temp;
	int32_t i;

	for(i = 0; i < 16; i++)
	{
		w[i] = b2i(4, block + i * 4);
	}

	for(i = 16; i < 80; i++)
	{
		temp = w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16];
		w[i] = ((temp << 1) | (temp >> 31)) & 0xFFFFFFFF;
	}

	a = H[0]; b = H[1]; c = H[2]; d = H[3]; e = H[4];

	for(i = 0; i < 80; i++)
	{
		if(i <= 19)
		{
			f = (b & c) | ((~b) & d);
			k = 0x5A827999;
		}
		else if(i <= 39)
		{
			f = b ^ c ^ d;
			k = 0x6ED9EBA1;
		}
		else if(i <= 59)
		{
			f = (b & c) | (b & d) | (c & d);
			k = 0x8F1BBCDC;
		}
		else
		{
			f = b ^ c ^ d;
			k = 0xCA62C1D6;
		}

		temp = (((a << 5) | (a >> 27)) + f + e + k + w[i]) & 0xFFFFFFFF;
		w[i] = temp;
		e = d; d = c; c = ((b << 30) | (b >> 2)) & 0xFFFFFFFF; b = a; a = temp;
	}

	uint32_t hash_values[5] = {a, b, c, d, e};
	for(i = 0; i < 5; i++)
	{
		H[i] = (H[i] + hash_values[i]) & 0xFFFFFFFF;
	}

	for(i = 0; i < 16; i++)
	{
		u32_to_bytes_le(keystream + i * 4, w[64 + i]);
	}
}

static void decrypt_nagra_sha1(uint8_t *buffer, int32_t len)
{
	uint32_t H[5] = {0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0};
	uint8_t keystream[64];
	uint8_t keystream_prev[64];
	uint8_t block[64];
	uint8_t h_bytes[20];
	int32_t offset = 0;
	int32_t has_prev = 0;
	int32_t i;

	while(offset < len)
	{
		int32_t block_size = (len - offset) < 64 ? (len - offset) : 64;
		memset(block, 0, 64);
		memcpy(block, buffer + offset, block_size);

		if(has_prev)
		{
			for(i = 0; i < block_size; i++)
			{
				block[i] ^= keystream_prev[i];
			}
			memcpy(buffer + offset, block, block_size);
		}

		sha1_nagra_cipher(H, block, keystream);

		for(i = 0; i < 5; i++)
		{
			u32_to_bytes_le(h_bytes + i * 4, H[i]);
		}

		for(i = 0; i < 20; i++)
		{
			keystream[i] ^= h_bytes[i];
		}

		for(i = 20; i < 64; i++)
		{
			keystream[i] ^= h_bytes[16 + ((i - 20) % 4)];
		}

		memcpy(keystream_prev, keystream, 64);
		has_prev = 1;
		offset += 64;
	}
}

static int32_t decrypt_payload_rsa_tiger(struct s_reader *reader, const struct tiger_state *st,
                                         const uint8_t *payload_enc, uint8_t *payload_out)
{
	if(!st || !array_has_nonzero_byte((uint8_t *)st->rsa_mod, 96))
	{
		rdr_log_dbg(reader, D_READER, "ERROR: Tiger RSA modulus not configured or empty");
		return ERROR;
	}

	uint8_t vFixed[] = {0, 1, 2, 3};
	uint8_t plaintext_rsa[96];

#ifndef WITH_LIBCRYPTO
	pthread_mutex_lock(&tiger_bn_lock);
#endif
	BN_CTX *ctx = BN_CTX_new();
	if(!ctx)
	{
#ifndef WITH_LIBCRYPTO
		pthread_mutex_unlock(&tiger_bn_lock);
#endif
		return ERROR;
	}
#ifdef WITH_LIBCRYPTO
	BN_CTX_start(ctx);
#endif
	BIGNUM *bnN = BN_CTX_get(ctx);
	BIGNUM *bnE = BN_CTX_get(ctx);
	BIGNUM *bnCT = BN_CTX_get(ctx);
	BIGNUM *bnPT = BN_CTX_get(ctx);

	int32_t ok = 0;
	if(bnN && bnE && bnCT && bnPT &&
	   BN_bin2bn(st->rsa_mod, 96, bnN) &&
	   BN_bin2bn(vFixed + 3, 1, bnE) &&
	   BN_bin2bn(payload_enc, 96, bnCT) &&
	   BN_mod_exp(bnPT, bnCT, bnE, bnN, ctx))
	{
		int32_t pt_len = BN_num_bytes(bnPT);
		if(pt_len >= 0 && pt_len <= 96)
		{
			memset(plaintext_rsa, 0, 96);
			BN_bn2bin(bnPT, plaintext_rsa + (96 - pt_len));
			ok = 1;
		}
	}

	BN_CTX_end(ctx);
	BN_CTX_free(ctx);
#ifndef WITH_LIBCRYPTO
	pthread_mutex_unlock(&tiger_bn_lock);
#endif

	if(!ok)
	{
		rdr_log_dbg(reader, D_READER, "ERROR: Tiger RSA modular exponentiation failed");
		return ERROR;
	}

	memcpy(payload_out, plaintext_rsa + 20, 76);
	memcpy(payload_out + 76, payload_enc + 96, 247);

	rdr_log_dbg(reader, D_READER, "RSA Tiger decrypt: 96 bytes -> 76 plain + 247 encrypted");

	return OK;
}

static void save_tiger_emm(struct s_reader *reader, struct tiger_state *st,
                           uint32_t expected_provid_gen, const uint8_t *emm_data, int32_t emm_len)
{
	FILE *fp_log;
	char token_log[256];
	char tmp_log[272];
	char filename[80];
	char *tmp2 = NULL;

	if(!reader || !st || !emm_data || emm_len <= 0 || emm_len > MAX_EMM_SIZE)
		{ return; }

	// tiger_save_emm: 0=never save, 1=save only when changed (default), 2=save always
	int8_t save_mode = __atomic_load_n(&reader->tiger_save_emm, __ATOMIC_ACQUIRE);
	if(save_mode == 0)
	{
		rdr_log_dbg(reader, D_READER, "Tiger EMM saving disabled");
		return;
	}
	if(save_mode != 1 && save_mode != 2)
	{
		rdr_log_dbg(reader, D_READER, "Invalid Tiger EMM save mode (%d), skipping write", save_mode);
		return;
	}

	pthread_mutex_lock(&st->save_lock);

	if(!tiger_state_still_valid(reader, st, expected_provid_gen))
	{
		rdr_log_dbg(reader, D_READER, "Tiger session no longer active; skipping EMM save");
		pthread_mutex_unlock(&st->save_lock);
		return;
	}

	save_mode = __atomic_load_n(&reader->tiger_save_emm, __ATOMIC_ACQUIRE);
	if(save_mode != 1 && save_mode != 2)
	{
		rdr_log_dbg(reader, D_READER, "Tiger EMM saving disabled or invalid mode (%d)", save_mode);
		pthread_mutex_unlock(&st->save_lock);
		return;
	}

	if(save_mode == 1 &&
	   st->last_emm_len == emm_len &&
	   memcmp(st->last_emm, emm_data, emm_len) == 0)
	{
		rdr_log_dbg(reader, D_READER, "Tiger EMM unchanged, skipping write");
		pthread_mutex_unlock(&st->save_lock);
		return;
	}

	if(!cs_malloc(&tmp2, (size_t)emm_len * 2 + 1))
	{
		pthread_mutex_unlock(&st->save_lock);
		return;
	}

	snprintf(filename, sizeof(filename), "%s_stb_emm.log", st->reader_label);
	if(!cfg.emmlogdir || cfg.emmlogdir[0] == '\0')
	{
		get_config_filename(token_log, sizeof(token_log), filename);
	}
	else
	{
		size_t dir_len = cs_strlen(cfg.emmlogdir);
		const char *slash = (cfg.emmlogdir[dir_len - 1] == '/') ? "" : "/";
		snprintf(token_log, sizeof(token_log), "%s%s%s", cfg.emmlogdir, slash, filename);
	}

	/* mkstemp() creates the file with owner-only (0600) permissions intentionally. */
	snprintf(tmp_log, sizeof(tmp_log), "%s.tmp.XXXXXX", token_log);
	int tmp_fd = mkstemp(tmp_log);
	if(tmp_fd < 0)
	{
		rdr_log(reader, "ERROR: Cannot create temp file '%s' (errno=%d: %s)", tmp_log, errno, strerror(errno));
		NULLFREE(tmp2);
		pthread_mutex_unlock(&st->save_lock);
		return;
	}

	fp_log = fdopen(tmp_fd, "w");
	if(!fp_log)
	{
		rdr_log(reader, "ERROR: Cannot open temp file '%s' (errno=%d: %s)", tmp_log, errno, strerror(errno));
		close(tmp_fd);
		unlink(tmp_log);
		NULLFREE(tmp2);
		pthread_mutex_unlock(&st->save_lock);
		return;
	}

	int write_ok = (fprintf(fp_log, "%s\n", cs_hexdump(0, emm_data, emm_len, tmp2, emm_len * 2 + 1)) >= 0);
	NULLFREE(tmp2);

	int close_ok = (fclose(fp_log) == 0);
	if(!write_ok || !close_ok)
	{
		rdr_log(reader, "ERROR: Failed writing Tiger EMM to '%s' (errno=%d: %s)", tmp_log, errno, strerror(errno));
		unlink(tmp_log);
		pthread_mutex_unlock(&st->save_lock);
		return;
	}

	if(rename(tmp_log, token_log) != 0)
	{
		rdr_log(reader, "ERROR: Failed replacing Tiger EMM file '%s' (errno=%d: %s)", token_log, errno, strerror(errno));
		unlink(tmp_log);
		pthread_mutex_unlock(&st->save_lock);
		return;
	}

	memcpy(st->last_emm, emm_data, emm_len);
	st->last_emm_len = emm_len;

	pthread_mutex_unlock(&st->save_lock);

	rdr_log_dbg(reader, D_READER, "Tiger EMM (%d bytes) saved to: %s", emm_len, token_log);
}

static int32_t CamStateRequest(struct s_reader *reader)
{
	def_resp;
	struct nagra_data *csystem_data = reader->csystem_data;
	char tmp_dbg[10];

	if(do_cmd(reader, 0xC0, 0x02, 0xB0, 0x06, NULL, cta_res, &cta_lr))
	{
		csystem_data->ird_info = cta_res[2];
		rdr_log_dbg(reader, D_READER, "Irdinfo: %02X", csystem_data->ird_info);
		memcpy(csystem_data->cam_state, cta_res + 3, 3);
		rdr_log_dbg(reader, D_READER, "Camstate: %s", cs_hexdump(1, csystem_data->cam_state, 3, tmp_dbg, sizeof(tmp_dbg)));
	}
	else
	{
		rdr_log_dbg(reader, D_READER, "CamStateRequest failed");
		return ERROR;
	}
	return OK;
}

static void DateTimeCMD(struct s_reader *reader)
{
	def_resp;
	if(!do_cmd(reader, 0xC8, 0x02, 0xB8, 0x06, NULL, cta_res, &cta_lr))
	{
		rdr_log_dbg(reader, D_READER, "DateTimeCMD failed!");
	}

}

static int32_t NegotiateSessionKey_Tiger(struct s_reader *reader)
{
	def_resp;
	uint8_t exponent = 0x11;
	uint8_t parte_fija[120];
	uint8_t parte_variable[88];
	uint8_t d1_rsa_modulo[88];
	uint8_t d2_data[88];
	uint8_t sign1[8];
	uint8_t sk[16];
	uint8_t tmp[104];
	uint8_t idea_key[16];
	uint8_t rnd[88];
	char tmp2[17];
	struct nagra_data *csystem_data = reader->csystem_data;

	if(!do_cmd(reader, 0xd1, 0x02, 0x51, 0xd2, NULL, cta_res, &cta_lr))
	{
		rdr_log_dbg(reader, D_READER, "CMD$D1 failed");
		return ERROR;
	}

	BN_CTX *ctx = BN_CTX_new();
#ifdef WITH_LIBCRYPTO
	BN_CTX_start(ctx);
#endif
	BIGNUM *bnN = BN_CTX_get(ctx);
	BIGNUM *bnE = BN_CTX_get(ctx);
	BIGNUM *bnCT = BN_CTX_get(ctx);
	BIGNUM *bnPT = BN_CTX_get(ctx);
	BN_bin2bn(reader->rsa_mod, 120, bnN);
	BN_bin2bn(&exponent, 1, bnE);
	BN_bin2bn(&cta_res[90], 120, bnCT);
	BN_mod_exp(bnPT, bnCT, bnE, bnN, ctx);
	memset(parte_fija, 0, 120);
	BN_bn2bin(bnPT, parte_fija + (120 - BN_num_bytes(bnPT)));
	BN_CTX_end(ctx);
	BN_CTX_free(ctx);

	rdr_log_dbg(reader, D_READER, "---------- SIG CHECK ---------------------");
	memset(tmp, 0, 104);
	memcpy(tmp + 4, parte_fija + 11, 100);
	memset(idea_key, 0x37, 16);
	Signature(sign1, idea_key, tmp, 104);
	rdr_log_dbg(reader, D_READER, "sign1: %s", cs_hexdump(0, sign1, 8, tmp2, sizeof(tmp2)));
	rdr_log_dbg(reader, D_READER, "sign2: %s", cs_hexdump(0, parte_fija + 111, 8, tmp2, sizeof(tmp2)));

	if((!memcmp(parte_fija + 111, sign1, 8)) == 0)
	{
		rdr_log_dbg(reader, D_READER, "signature check nok");
		rdr_log_dbg(reader, D_READER, "------------------------------------------");
		return ERROR;
	}
	rdr_log_dbg(reader, D_READER, "signature check ok");
	rdr_log_dbg(reader, D_READER, "------------------------------------------");

	memcpy(reader->hexserial + 2, parte_fija + 15, 4);
	memcpy(reader->sa[0], parte_fija + 15, 3);

	memcpy(reader->irdId, parte_fija + 19, 4);
	memcpy(d1_rsa_modulo, parte_fija + 23, 88);

	ReverseMem(cta_res + 2, 88);
	BN_CTX *ctx1 = BN_CTX_new();
#ifdef WITH_LIBCRYPTO
	BN_CTX_start(ctx1);
#endif
	BIGNUM *bnN1 = BN_CTX_get(ctx1);
	BIGNUM *bnE1 = BN_CTX_get(ctx1);
	BIGNUM *bnCT1 = BN_CTX_get(ctx1);
	BIGNUM *bnPT1 = BN_CTX_get(ctx1);
	BN_bin2bn(d1_rsa_modulo, 88, bnN1);
	BN_bin2bn(&exponent, 1, bnE1);
	BN_bin2bn(cta_res + 2, 88, bnCT1);
	BN_mod_exp(bnPT1, bnCT1, bnE1, bnN1, ctx1);
	memset(parte_variable, 0, 88);
	BN_bn2bin(bnPT1, parte_variable + (88 - BN_num_bytes(bnPT1)));
	BN_CTX_end(ctx1);
	BN_CTX_free(ctx1);

	csystem_data->ActivationDate[0] = parte_variable[65];
	csystem_data->ActivationDate[1] = parte_variable[66];
	csystem_data->ExpiryDate[0] = parte_variable[69];
	csystem_data->ExpiryDate[1] = parte_variable[70];

	reader->prid[0][0] = 0x00;
	reader->prid[0][1] = 0x00;
	reader->prid[0][2] = parte_variable[73];
	reader->prid[0][3] = parte_variable[74];
	reader->caid = (SYSTEM_NAGRA | parte_variable[76]);
	memcpy(sk, &parte_variable[79], 8);
	memset(sk + 8, 0xBB, 8);
	rdr_log_sensitive(reader, "type: NAGRA, caid: %04X, IRD ID: {%s}", reader->caid, cs_hexdump(1, reader->irdId, 4, tmp2, sizeof(tmp2)));
	rdr_log(reader, "ProviderID: %s", cs_hexdump(1, reader->prid[0], 4, tmp2, sizeof(tmp2)));

	memcpy(rnd, sk, 8);
	memset(&rnd[8], 0xBB, 79);
	rnd[87] = 0x6B;
	ReverseMem(rnd, 88);


	BN_CTX *ctx3 = BN_CTX_new();
#ifdef WITH_LIBCRYPTO
	BN_CTX_start(ctx3);
#endif
	BIGNUM *bnN3 = BN_CTX_get(ctx3);
	BIGNUM *bnE3 = BN_CTX_get(ctx3);
	BIGNUM *bnCT3 = BN_CTX_get(ctx3);
	BIGNUM *bnPT3 = BN_CTX_get(ctx3);
	BN_bin2bn(d1_rsa_modulo, 88, bnN3);
	BN_bin2bn(&exponent, 1, bnE3);
	BN_bin2bn(rnd, 88, bnCT3);
	BN_mod_exp(bnPT3, bnCT3, bnE3, bnN3, ctx3);
	memset(d2_data, 0, 88);
	BN_bn2bin(bnPT3, d2_data + (88 - BN_num_bytes(bnPT3)));
	BN_CTX_end(ctx3);
	BN_CTX_free(ctx3);
	ReverseMem(d2_data, 88);

	if(!do_cmd(reader, 0xd2, 0x5a, 0x52, 0x03, d2_data, cta_res, &cta_lr))
	{
		rdr_log_dbg(reader, D_READER, "CMD$D2 failed");
		return ERROR;
	}

	if(cta_res[2] == 0x00)
	{
		memcpy(csystem_data->sessi, sk, 16);
		IDEA_KEY_SCHEDULE ks;
		idea_set_encrypt_key(csystem_data->sessi, &ks);
		idea_set_decrypt_key(&ks, &csystem_data->ksSession);
		rdr_log_dbg(reader, D_READER, "Tiger session key negotiated");
		return OK;
	}

	rdr_log(reader, "Negotiate sessionkey was not successful! Please check rsakey");
	return ERROR;
}

static int32_t NegotiateSessionKey(struct s_reader *reader)
{
	def_resp;
	uint8_t negot[64];
	uint8_t cmd2b[] = {
		0x21, 0x40, 0x4D, 0xA0, 0xCA, 0x00, 0x00, 0x47, 0x27, 0x45,
		0x1C, 0x54, 0xd1, 0x26, 0xe7, 0xe2, 0x40, 0x20,
		0xd1, 0x66, 0xf4, 0x18, 0x97, 0x9d, 0x5f, 0x16,
		0x8f, 0x7f, 0x7a, 0x55, 0x15, 0x82, 0x31, 0x14,
		0x06, 0x57, 0x1a, 0x3f, 0xf0, 0x75, 0x62, 0x41,
		0xc2, 0x84, 0xda, 0x4c, 0x2e, 0x84, 0xe9, 0x29,
		0x13, 0x81, 0xee, 0xd6, 0xa9, 0xf5, 0xe9, 0xdb,
		0xaf, 0x22, 0x51, 0x3d, 0x44, 0xb3, 0x20, 0x83,
		0xde, 0xcb, 0x5f, 0x35, 0x2b, 0xb0, 0xce, 0x70,
		0x01, 0x02, 0x03, 0x04, //IRD nr
		0x00 };//keynr

	uint8_t cmd2a[] = {
		0x00,
		0xA5, 0xFB, 0x02, 0x76,	//NUID
		0x00, 0x08,		//OTP-CSC
		0x00, 0x00,		//OTA-CSC
		0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		0x00,
		0x22, 0x11 }; //Provider ID

	uint8_t tmp[64];
	uint8_t idea1[16];
	uint8_t idea2[16];
	uint8_t sign1[8];
	uint8_t sign2[8];
	struct nagra_data *csystem_data = reader->csystem_data;

	if(csystem_data->is_tiger)
	{
		if(!NegotiateSessionKey_Tiger(reader))
		{
			rdr_log_dbg(reader, D_READER, "NegotiateSessionKey_Tiger failed");
			return ERROR;
		}
		return OK;
	}

	if(!csystem_data->has_dt08)  // if we have no valid dt08 calc then we use rsa from config and hexserial for calc of sessionkey
	{
		rdr_log_dbg(reader, D_READER, "No valid DT08 calc using rsa from config and serial from card");
		memcpy(csystem_data->plainDT08RSA, reader->rsa_mod, 64);
		memcpy(csystem_data->signature, reader->boxkey, 8);
	}

	if((csystem_data->is_n3_na) && (!do_cmd(reader, 0x29, 0x02, 0xA9, 0x04, NULL, cta_res, &cta_lr)))
	{
		rdr_log_dbg(reader, D_READER, "Nagra3: CMD$29 failed");
		return ERROR;
	}

	memcpy(tmp, reader->irdId, 4);
	tmp[4] = 0; //keynr 0

	if(!csystem_data->is_n3_na)
	{
		if (reader->cak63nuid_length == 4) //nuid is set
		{
			// inject provid
			cmd2a[26] = reader->prid[0][2];
			cmd2a[27] = reader->prid[0][3];

			memcpy(&cmd2a[1], reader->cak63nuid, 4); // inject NUID

			if (!do_cmd(reader, 0x2a,0x1E,0xAA,0x42, cmd2a, cta_res, &cta_lr))
			{
				rdr_log_dbg(reader, D_READER, "CMD$2A failed");
				return ERROR;
			}
		}
		else
		{
			if(!do_cmd(reader, 0x2a, 0x02, 0xaa, 0x42, NULL, cta_res, &cta_lr))
			{
				rdr_log_dbg(reader, D_READER, "CMD$2A failed");
				return ERROR;
			}

		}
	}
	else if(!do_cmd(reader, 0x26, 0x07, 0xa6, 0x42, tmp, cta_res, &cta_lr))
	{
		rdr_log_dbg(reader, D_READER, "CMD$26 failed");
		return ERROR;
	}

	// RSA decrypt of cmd$2a data, result is stored in "negot"
	ReverseMem(cta_res + 2, 64);
	uint8_t vFixed[] = {0, 1, 2, 3};
	BN_CTX *ctx = BN_CTX_new();
#ifdef WITH_LIBCRYPTO
	BN_CTX_start(ctx);
#endif
	BIGNUM *bnN = BN_CTX_get(ctx);
	BIGNUM *bnE = BN_CTX_get(ctx);
	BIGNUM *bnCT = BN_CTX_get(ctx);
	BIGNUM *bnPT = BN_CTX_get(ctx);
	BN_bin2bn(csystem_data->plainDT08RSA, 64, bnN);
	BN_bin2bn(vFixed + 3, 1, bnE);
	BN_bin2bn(cta_res + 2, 64, bnCT);
	BN_mod_exp(bnPT, bnCT, bnE, bnN, ctx);
	memset(negot, 0, 64);
	BN_bn2bin(bnPT, negot + (64 - BN_num_bytes(bnPT)));

	memcpy(tmp, negot, 64);
	ReverseMem(tmp, 64);

	// build sessionkey
	// first halve is IDEA Hashed in chuncs of 8 bytes using the Signature1 from dt08 calc, CamID-Inv.CamID(16 bytes key) the results are the First 8 bytes of the Session key
	memcpy(idea1, csystem_data->signature, 8);
	memcpy(idea1 + 8, reader->hexserial + 2, 4);
	idea1[12] = ~reader->hexserial[2];
	idea1[13] = ~reader->hexserial[3];
	idea1[14] = ~reader->hexserial[4];
	idea1[15] = ~reader->hexserial[5];

	Signature(sign1, idea1, tmp, 32);
	memcpy(idea2, sign1, 8);
	memcpy(idea2 + 8, sign1, 8);
	Signature(sign2, idea2, tmp, 32);
	memcpy(csystem_data->sessi, sign1, 8);
	memcpy(csystem_data->sessi + 8, sign2, 8);

	// prepare cmd$2b data
	BN_bin2bn(negot, 64, bnCT);
	BN_mod_exp(bnPT, bnCT, bnE, bnN, ctx);
	memset(cmd2b + 10, 0, 64);
	BN_bn2bin(bnPT, cmd2b + 10 + (64 - BN_num_bytes(bnPT)));
	BN_CTX_end(ctx);
	BN_CTX_free(ctx);
	ReverseMem(cmd2b + 10, 64);

	IDEA_KEY_SCHEDULE ks;
	idea_set_encrypt_key(csystem_data->sessi, &ks);
	idea_set_decrypt_key(&ks, &csystem_data->ksSession);

	memcpy(cmd2b + 74, reader->irdId, 4);
	cmd2b[78] = 0; //keynr

	if(!csystem_data->is_n3_na)
	{
		if(!do_cmd(reader, 0x2b, 0x42, 0xab, 0x02, cmd2b + 10, cta_res, &cta_lr))
		{
			rdr_log_dbg(reader, D_READER, "CMD$2B failed");
			return ERROR;
		}
	}
	else if(!do_cmd(reader, 0x27, 0x47, 0xa7, 0x02, cmd2b + 10, cta_res, &cta_lr))
	{
		rdr_log_dbg(reader, D_READER, "CMD$27 failed");
		return ERROR;
	}

	rdr_log_dbg(reader, D_READER, "session key negotiated");

	DateTimeCMD(reader);

	if(!CamStateRequest(reader))
	{
		rdr_log_dbg(reader, D_READER, "CamStateRequest failed");
		return ERROR;
	}

	if RENEW_SESSIONKEY()
	{
		rdr_log(reader, "Negotiate sessionkey was not successful! Please check rsa key and boxkey");
		return ERROR;
	}

	return OK;
}

static void decryptDT08(struct s_reader *reader, uint8_t *cta_res)
{
	uint8_t vFixed[] = {0, 1, 2, 3};
	uint8_t v[72];
	uint8_t buf[72];
	uint8_t sign2[8];
	uint8_t static_dt08[73];
	uint8_t camid[4];
	char tmp_dbg[13];
	int32_t i, n;
	BN_CTX *ctx;
	BIGNUM *bn_mod, *bn_exp, *bn_data, *bn_res;
	struct nagra_data *csystem_data = reader->csystem_data;

	memcpy(static_dt08, &cta_res[12], 73);
	// decrypt RSA Part of dt08
	bn_mod = BN_new();
	bn_exp = BN_new();
	bn_data = BN_new();
	bn_res = BN_new();
	ctx = BN_CTX_new();

	if(ctx == NULL)
	{
		rdr_log_dbg(reader, D_READER, "RSA Error in dt08 decrypt");
	}
	ReverseMem(static_dt08 + 1, 64);
	BN_bin2bn(reader->rsa_mod, 64, bn_mod); // rsa modulus
	BN_bin2bn(vFixed + 3, 1, bn_exp); // exponent
	BN_bin2bn(static_dt08 + 1, 64, bn_data);
	BN_mod_exp(bn_res, bn_data, bn_exp, bn_mod, ctx);
	memset(static_dt08 + 1, 0, 64);
	n = BN_bn2bin(bn_res, static_dt08 + 1);
	BN_CTX_free(ctx);
	ReverseMem(static_dt08 + 1, n);

	// RSA data can never be bigger than the modulo
	static_dt08[64] |= static_dt08[0] & 0x80;

	// IdeaCamKey
	memcpy(&csystem_data->IdeaCamKey[0], reader->boxkey, 8);
	memcpy(&csystem_data->IdeaCamKey[8], reader->irdId, 4);

	for(i = 0; i < 4; i++)
	{
		csystem_data->IdeaCamKey[12 + i] = ~reader->irdId[i];
	}

	// now IDEA decrypt
	IDEA_KEY_SCHEDULE ks;
	idea_set_encrypt_key(csystem_data->IdeaCamKey, &ks);
	idea_set_decrypt_key(&ks, &csystem_data->ksSession);
	memcpy(&buf[0], static_dt08 + 1, 64);
	memcpy(&buf[64], static_dt08 + 65, 8);
	memset(v, 0, sizeof(v));
	memset(static_dt08, 0, sizeof(static_dt08));
	idea_cbc_encrypt(buf, static_dt08, 72, &csystem_data->ksSession, v, IDEA_DECRYPT);

	if(csystem_data->swapCW == 1)
	{
		memset(camid, 0xff, 4);
	}
	else
	{
		memcpy(camid, reader->hexserial + 2, 4);
	}
	rdr_log_dbg(reader, D_READER, "using camid %s for dt08 calc", cs_hexdump(1, camid, 4, tmp_dbg, sizeof(tmp_dbg)));

	// Calculate csystem_data->signature
	memcpy(csystem_data->signature, static_dt08, 8);
	memset(static_dt08 + 0, 0, 4);
	memcpy(static_dt08 + 4, camid, 4);
	Signature(sign2, csystem_data->IdeaCamKey, static_dt08, 72);

	if(memcmp(csystem_data->signature, sign2, 8) == 0)
	{
		csystem_data->has_dt08 = 1;
		memcpy(csystem_data->plainDT08RSA, static_dt08 + 8, 64);
		rdr_log_dbg(reader, D_READER, "DT08 signature check ok");
	}
	else
	{
		csystem_data->has_dt08 = 0;
		rdr_log_dbg(reader, D_READER, "DT08 signature check nok");
	}

	BN_free(bn_mod);
	BN_free(bn_exp);
	BN_free(bn_data);
	BN_free(bn_res);
}

static void addProvider(struct s_reader *reader, uint8_t *cta_res)
{
	int32_t i;
	int32_t toadd = 1;
	for(i = 0; i < reader->nprov; i++)
	{
		if((cta_res[7] == reader->prid[i][2]) && (cta_res[8] == reader->prid[i][3]))
		{
			toadd = 0;
		}
	}

	if(toadd)
	{
		reader->prid[reader->nprov][0] = 0;
		reader->prid[reader->nprov][1] = 0;
		reader->prid[reader->nprov][2] = cta_res[7];
		reader->prid[reader->nprov][3] = cta_res[8];
		memcpy(reader->sa[reader->nprov], reader->sa[0], 4);
		reader->nprov += 1;
	}
}

static int32_t ParseDataType(struct s_reader *reader, uint8_t dt, uint8_t *cta_res, uint16_t cta_lr)
{
	struct nagra_data *csystem_data = reader->csystem_data;
	char ds[20], de[16];
	uint16_t chid;

	switch(dt)
	{
		case IRDINFO:
		{
			reader->prid[0][0] = 0;
			reader->prid[0][1] = 0;
			reader->prid[0][2] = cta_res[7];
			reader->prid[0][3] = cta_res[8];
			tiger_state_sync_provid(reader);

			// provider 3411, 0401 needs cw swap
			if(((cta_res[7] == 0x34) && (cta_res[8] == 0x11)) || ((cta_res[7] == 0x04) && (cta_res[8] == 0x01)))
			{
				rdr_log_dbg(reader, D_READER, "detect provider with swap cw!");
				csystem_data->swapCW = 1;
			}

			reader->prid[1][0] = 0x00;
			reader->prid[1][1] = 0x00;
			reader->prid[1][2] = 0x00;
			reader->prid[1][3] = 0x00;
			memcpy(reader->sa[1], reader->sa[0], 4);
			reader->nprov += 1;

			reader->caid = (SYSTEM_NAGRA | cta_res[11]);
			memcpy(reader->irdId, cta_res + 14, 4);

			// do not output on init but only afterwards in card_info
			if(reader->csystem_active)
			{
				rdr_log_sensitive(reader, "IRD ID: {%s}", cs_hexdump(1, reader->irdId, 4, ds, sizeof(ds)));
				nagra_datetime(reader, cta_res + 24, 0, ds, &reader->card_valid_to);
				rdr_log(reader, "active to: %s", ds);
			}
			return OK;
		}

		case TIERS:
			if((cta_lr > 33) && (chid = b2i(2, cta_res + 11)))
			{
				int32_t id = (cta_res[7] * 256) | cta_res[8];
				int32_t expire_date1 = b2i(2, cta_res + 13);
				int32_t expire_date2 = b2i(2, cta_res + 24);
				int32_t sooner_expire_date = expire_date1 <= expire_date2 ? expire_date1 : expire_date2;
				// todo: add entitlements to list
				cs_add_entitlement(reader, reader->caid, id, chid, 0, tier_date(b2i(2, cta_res + 20) - 0x7f7, ds, 15), tier_date(sooner_expire_date - 0x7f7, de, 15), 4, 1);
				rdr_log(reader, "|%04X|%04X    |%s  |%s  |", id, chid, ds, de);
				addProvider(reader, cta_res);
			}
			return OK;

		case 0x08:
		case 0x88:
			if(cta_res[11] == 0x49)
			{
				decryptDT08(reader, cta_res);
			}
			return OK;

		default:
			return OK;
	}
	return ERROR;
}

static int32_t GetDataType(struct s_reader *reader, uint8_t dt, int32_t len)
{
	def_resp;
	int32_t result = OK;

	while(result == OK)
	{
		if(!do_cmd(reader, 0x22, 0x03, 0xA2, len, &dt, cta_res, &cta_lr))
		{
			rdr_log_dbg(reader, D_READER, "failed to get datatype %02X", dt);
			result = ERROR;
			break;
		}

		if((cta_res[2] == 0) && ((dt&0x80) == 0x80))
		{
			result = OK;
			break;
		}

		if(!ParseDataType(reader, dt & 0x0F, cta_res, cta_lr))
		{
			result = ERROR;
			break;
		}

		if(((dt&0x0F) != TIERS) && (cta_res[11] == 0x49) && ((dt&0x80) == 0x80))
		{
			result = OK;
			break;
		}
		dt |= 0x80; // get next item
	}
	return result;
}

static int32_t nagra2_card_init(struct s_reader *reader, ATR *newatr)
{
	get_atr;
	def_resp;
	memset(reader->rom, 0, 15);
	static const uint8_t ins80[] = { 0x80, 0xCA, 0x00, 0x00, 0x11 }; // switch to nagra layer
	static const uint8_t handshake[] = { 0xEE, 0x51, 0xDC, 0xB8, 0x4A, 0x1C, 0x15, 0x05, 0xB5, 0xA6, 0x9B, 0x91, 0xBA, 0x33, 0x19, 0xC4, 0x10 }; // nagra handshake

	int8_t is_pure_nagra = 0;
	int8_t is_tiger = 0;
	int8_t is_n3_na = 0;
	memset(reader->irdId, 0xff, 4);
	memset(reader->hexserial, 0, 8);

	cs_clear_entitlement(reader); // reset the entitlements
	tiger_state_replace(reader, NULL);

	if(memcmp(atr + 11, "DNASP240", 8) == 0 || memcmp(atr + 11, "DNASP241", 8) == 0)
	{
		rdr_log(reader, "detect nagra 3 NA card");
		memcpy(reader->rom, atr + 11, 15);
		is_n3_na = 1;
	}
	else if((memcmp(atr + 11, "DNASP", 5) == 0) && (memcmp(atr + 11, "DNASP4", 6) != 0))
	{
		rdr_log(reader, "detect native nagra card");
		memcpy(reader->rom, atr + 11, 15);
	}
	else if(memcmp(atr + 11, "TIGER", 5) == 0 || (memcmp(atr + 11, "NCMED", 5) == 0))
	{
		rdr_log(reader, "detect nagra tiger card");
		memcpy(reader->rom, atr + 11, 15);
		is_tiger = 1;
	}
	else if((!memcmp(atr + 4, "IRDETO", 6)) && ((atr[14] == 0x03) && (atr[15] == 0x84) && (atr[16] == 0x55)))
	{
		rdr_log(reader, "detect irdeto tunneled nagra card");
		if(!array_has_nonzero_byte(reader->rsa_mod, 64))
		{
			rdr_log(reader, "no rsa key configured -> using irdeto mode");
			return ERROR;
		}

#ifdef READER_IRDETO
		if(reader->force_irdeto)
		{
			rdr_log(reader, "rsa key configured but irdeto mode forced -> using irdeto mode");
			return ERROR;
		}
#endif

		rdr_log(reader, "rsa key configured -> using nagra mode");
		is_pure_nagra = 1;

		if(!cs_malloc(&reader->csystem_data, sizeof(struct nagra_data)))
		{
			return ERROR;
		}

		struct nagra_data *csystem_data = reader->csystem_data;
		csystem_data->is_pure_nagra = is_pure_nagra;

		if(!do_cmd(reader, 0x10, 0x02, 0x90, 0x11, 0, cta_res, &cta_lr))
		{
			rdr_log_dbg(reader, D_READER, "get rom version failed");
			return ERROR;
		}
		memcpy(reader->rom, cta_res + 2, 15);
	}
	else if(
#ifdef READER_NAGRA_MERLIN
		!reader->cak7_mode &&
#endif
		reader->detect_seca_nagra_tunneled_card && memcmp(atr + 7, "pp", 2) == 0 && ((atr[9]&0x0F) >= 10))
	{
		rdr_log(reader, "detect seca/nagra tunneled card");

		if(!cs_malloc(&reader->csystem_data, sizeof(struct nagra_data)))
		{
			rdr_log(reader,"mem alloc error"); return ERROR;
		}

		if(!card_write(reader, ins80, handshake, cta_res, &cta_lr)) // try to init nagra layer
		{
			if(cta_res[0] == 0x61 && cta_res[1] == 0x10)
			{
				const struct s_cardreader *crdr_ops = reader->crdr;
				if (!crdr_ops || !crdr_ops->activate)
				{
					return ERROR;
				}

				bool restore_fast_reset = false;
				reader->seca_nagra_card = 1;
				if ((reader->typ == R_SMART || reader->typ == R_INTERNAL || is_smargo_reader(reader)) && !reader->ins7e11_fast_reset)
				{
					restore_fast_reset = true;
					reader->ins7e11_fast_reset = 1;
				}

				reader->card_atr_length = 23;
				int32_t act_err = crdr_ops->activate(reader, newatr); // read nagra atr
				if (!act_err)
				{
					get_atr2;
					memcpy(reader->rom, atr2 + 8, 15); // get historical bytes containing romrev from nagra atr
					rdr_log(reader,"Nagra layer found");
					rdr_log(reader,"Rom revision: %.15s", reader->rom);
					reader->card_atr_length = 14;
					reader->seca_nagra_card = 2;
					act_err = crdr_ops->activate(reader, newatr); // read seca atr to switch back
				}

				if (restore_fast_reset)
				{
					reader->ins7e11_fast_reset = 0;
				}
				if (act_err)
				{
					reader->seca_nagra_card = 0;
					return ERROR;
				}
			}
			else
			{
				rdr_log(reader," Nagra atr not ok");
				return ERROR;
			}
		}
		return ERROR; // quitting csystem still not having needed commands to run on nagra layer
	}
	else
	{
		return ERROR;
	}

	// Private data may be already allocated, see above (the irdeto check).
	if(!reader->csystem_data)
	{
		if(!cs_malloc(&reader->csystem_data, sizeof(struct nagra_data)))
		{
			return ERROR;
		}
	}

	struct nagra_data *csystem_data = reader->csystem_data;
	csystem_data->is_pure_nagra = is_pure_nagra;
	csystem_data->is_tiger = is_tiger;
	csystem_data->is_n3_na = is_n3_na;

	reader->nprov = 1;

	if(!csystem_data->is_tiger)
	{
		CamStateRequest(reader);
		if(!do_cmd(reader, 0x12, 0x02, 0x92, 0x06, 0, cta_res, &cta_lr))
		{
			rdr_log_dbg(reader, D_READER, "get serial failed");
			return ERROR;
		}
		memcpy(reader->hexserial + 2, cta_res + 2, 4);
		memcpy(reader->sa[0], cta_res + 2, 3);

		if(!GetDataType(reader, DT01, 0x0E))
		{
			return ERROR;
		}
		rdr_log_dbg(reader, D_READER, "DT01 DONE");
		CamStateRequest(reader);
		if(!GetDataType(reader, IRDINFO, 0x39))
		{
			return ERROR;
		}
		rdr_log_dbg(reader, D_READER, "IRDINFO DONE");
		CamStateRequest(reader);
		if(!GetDataType(reader, CAMDATA, 0x55))
		{
			return ERROR;
		}
		rdr_log_dbg(reader, D_READER, "CAMDATA Done");
		if(!GetDataType(reader, 0x04, 0x44))
		{
			return ERROR;
		}
		rdr_log_dbg(reader, D_READER, "DT04 DONE");
		CamStateRequest(reader);
		if(!GetDataType(reader, DT06, 0x16))
		{
			return ERROR;
		}
		rdr_log_dbg(reader, D_READER, "DT06 DONE");
		CamStateRequest(reader);
	}

	if(!NegotiateSessionKey(reader))
	{
		rdr_log_dbg(reader, D_READER, "NegotiateSessionKey failed");
		return ERROR;
	}

	if(csystem_data->is_tiger)
	{
		tiger_state_replace(reader, tiger_state_create_from_reader(reader));
	}

	rdr_log(reader, "ready for requests");
	return OK;
}

typedef struct
{
	char date1[11];
	char date2[11];
	uint8_t type;
	uint16_t value;
	uint16_t price;
} ncmed_rec;

static time_t tiger_date2time(const char *date)
{
	struct tm timeinfo;
	int32_t y, m, d;

	sscanf(date, "%02d/%02d/%04d", &d, &m, &y);
	memset(&timeinfo, 0, sizeof(struct tm));
	timeinfo.tm_year = y - 1900;
	timeinfo.tm_mon = m - 1;
	timeinfo.tm_mday = d;

	return mktime(&timeinfo);
}

static int32_t reccmp(const void *r1, const void *r2)
{
	int32_t v1, v2, y, m, d;
	sscanf(((ncmed_rec *)r1)->date1, "%02d/%02d/%04d", &d, &m, &y);
	v1 = y * 372 + 1 + m * 31 + d;
	sscanf(((ncmed_rec *)r2)->date1, "%02d/%02d/%04d", &d, &m, &y);
	v2 = y * 372 + 1 + m * 31 + d;
	return (v1 == v2) ? 0 : (v1 < v2) ? -1 : 1;
}

static int32_t reccmp2(const void *r1, const void *r2)
{
	char rec1[13], rec2[13];
	snprintf(rec1, sizeof(rec1), "%04X", ((ncmed_rec *)r1)->value);
	memcpy(rec1 + 4, ((ncmed_rec *)r1)->date2 + 6, 4);
	memcpy(rec1 + 8, ((ncmed_rec *)r1)->date2 + 3, 2);
	memcpy(rec1 + 10, ((ncmed_rec *)r1)->date2, 2);
	snprintf(rec2, sizeof(rec2), "%04X", ((ncmed_rec *)r2)->value);
	memcpy(rec2 + 4, ((ncmed_rec *)r2)->date2 + 6, 4);
	memcpy(rec2 + 8, ((ncmed_rec *)r2)->date2 + 3, 2);
	memcpy(rec2 + 10, ((ncmed_rec *)r2)->date2, 2);
	rec1[12] = rec2[12] = 0;
	return strcmp(rec2, rec1);
}

static int32_t nagra2_card_info(struct s_reader *reader)
{
	int32_t i;
	char currdate[27], tmp[64];
	struct nagra_data *csystem_data = reader->csystem_data;
	rdr_log(reader, "ROM:    %c %c %c %c %c %c %c %c", reader->rom[0], reader->rom[1], reader->rom[2], reader->rom[3], reader->rom[4], reader->rom[5], reader->rom[6], reader->rom[7]);
	rdr_log(reader, "REV:    %c %c %c %c %c %c", reader->rom[9], reader->rom[10], reader->rom[11], reader->rom[12], reader->rom[13], reader->rom[14]);
	rdr_log_sensitive(reader, "SER:    {%s}", cs_hexdump(1, reader->hexserial + 2, 4, tmp, sizeof(tmp)));
	rdr_log(reader, "CAID:   %04X", reader->caid);
	rdr_log(reader, "Prv.ID: %s(sysid)", cs_hexdump(1, reader->prid[0], 4, tmp, sizeof(tmp)));

	for(i = 1; i < reader->nprov; i++)
	{
		rdr_log(reader, "Prv.ID: %s", cs_hexdump(1, reader->prid[i], 4, tmp, sizeof(tmp)));
	}
	cs_clear_entitlement(reader); // reset the entitlements

	if(csystem_data->is_tiger)
	{
		rdr_log(reader, "Activation Date : %s", nagra_datetime(reader, csystem_data->ActivationDate, 0, currdate, 0));
		rdr_log(reader, "Expiry Date : %s", nagra_datetime(reader, csystem_data->ExpiryDate, 0, currdate, &reader->card_valid_to));
	}

	if(reader->nagra_read && csystem_data->is_tiger && (memcmp(reader->rom, "NCMED", 5) == 0 || memcmp(reader->rom, "TIGER", 5) == 0))
	{
		ncmed_rec records[255];
		int32_t num_records = 0;
		uint8_t tier_cmd1[] = { 0x00, 0x00 };
		uint8_t tier_cmd2[] = { 0x01, 0x00 };
		def_resp;
		int32_t j;
		do_cmd(reader, 0xD0, 0x04, 0x50, 0x0A, tier_cmd1, cta_res, &cta_lr);

		if(cta_lr == 0x0C)
		{
			int32_t prepaid = 0;
			int32_t credit = 0;
			int32_t balance = 0;

			uint16_t credit_in = cta_res[8] << 8 | cta_res[9];
			uint16_t credit_out = cta_res[5] << 8 | cta_res[6];
			balance = (credit_in - credit_out) / 100;

			for(i = 0; i < 13; ++i)
			{
				tier_cmd2[1] = i;
				do_cmd(reader, 0xD0, 0x04, 0x50, 0xAA, tier_cmd2, cta_res, &cta_lr);
				if(cta_lr == 0xAC)
				{
					//rdr_log_dump(reader, cta_res, cta_lr, "NCMED Card Record %d", i+1);
					for(j = 2; j < cta_res[1] - 14; ++j)
					{
						if(cta_res[j] == 0x80 && cta_res[j + 6] != 0x00)
						{
							int32_t val_offs = 0;
							nagra_datetime(reader, &cta_res[j + 6], 0, records[num_records].date2, 0);

							switch(cta_res[j + 1])
							{
								case 0x00:
								case 0x01:
								case 0x20:
								case 0x21:
								case 0x29:
									nagra_datetime(reader, &cta_res[j + 8], 0, records[num_records].date1, 0);
									val_offs = 1;
									break;

								case 0x80:
									nagra_datetime(reader, &cta_res[j + 6], 0, records[num_records].date1, 0);
									val_offs = 1;
									break;

								default:
									rdr_log(reader, "Unknown record : %s", cs_hexdump(1, &cta_res[j], 17, tmp, sizeof(tmp)));
							}

							if(val_offs > 0)
							{
								records[num_records].type = cta_res[j + 1];
								records[num_records].value = cta_res[j + 4] << 8 | cta_res[j + 5];
								records[num_records++].price = cta_res[j + 11] << 8 | cta_res[j + 12];
							}
							j += 16;
						}
					}
				}
			}

			if(reader->nagra_read == 1)
			{
				qsort(records, num_records, sizeof(ncmed_rec), reccmp);
			}
			else
			{
				qsort(records, num_records, sizeof(ncmed_rec), reccmp2);
			}

			int32_t  euro = 0;
			char tiername[83];
			time_t rawtime;
			struct tm timeinfo;
			time(&rawtime);
			localtime_r(&rawtime, &timeinfo);
			snprintf(currdate, sizeof(currdate), "%02d/%02d/%04d", timeinfo.tm_mday, timeinfo.tm_mon + 1, timeinfo.tm_year + 1900);

			for(i = 0; i < num_records; ++i)
			{
				switch(records[i].type)
				{
					case 0x00:
					case 0x01:
						if(reccmp(records[i].date2, currdate) >= 0)
						{
							if(reader->nagra_read == 2)
							{
								rdr_log(reader, "Tier : %04X, expiry date: %s %s",
									records[i].value, records[i].date2, get_tiername(records[i].value, reader->caid, tiername));
							}
							else if(reader->nagra_read == 1)
							{
								euro = (records[i].price / 100);
								rdr_log(reader, "Activation     : ( %04X ) from %s to %s  (%3d euro) %s",
									records[i].value, records[i].date1, records[i].date2, euro, get_tiername(records[i].value, reader->caid, tiername));
							}
							cs_add_entitlement(
								reader,
								reader->caid,
								b2ll(4, reader->prid[0]),
								records[i].value,
								0,
								tiger_date2time(records[i].date1),
								tiger_date2time(records[i].date2)+ 0x1517F,
								4,
								1);
						} break;

					case 0x20:
					case 0x21:
						if(reccmp(records[i].date2, currdate) >= 0)
						{
							if(reader->nagra_read == 2)
							{
								rdr_log(reader, "Tier : %04X, expiry date: %s %s", records[i].value, records[i].date2, get_tiername(records[i].value, reader->caid, tiername));
							}
							cs_add_entitlement(
								reader,
								reader->caid,
								b2ll(4, reader->prid[0]),
								records[i].value,
								0,
								tiger_date2time(records[i].date1),
								tiger_date2time(records[i].date2)+ 0x1517F,
								4,
								1);
						} break;
				}

				if(reader->nagra_read == 2)
				{
					while(i < num_records - 1 && records[i].value == records[i + 1].value)
					{
						++i;
					}
				}
			}

			for(i = 0; i < num_records; ++i)
			{
				switch(records[i].type)
				{
					case 0x80:
						if(reader->nagra_read == 1)
						{
							euro = (records[i].price / 100) - prepaid;
							credit += euro;
							prepaid += euro;
							if(euro)
							{
								rdr_log(reader, "Recharge       :               %s                (%3d euro)", records[i].date2, euro);
							}
						} break;

					case 0x20:
					case 0x21:
						if(reader->nagra_read == 1)
						{
							euro = records[i].price / 100;
							credit -= euro;
							rdr_log(reader, "Subscription   : ( %04X ) from %s to %s  (%3d euro) %s",
								records[i].value, records[i].date1, records[i].date2, euro, get_tiername(records[i].value, reader->caid, tiername));
						} break;

					case 0x29:
						euro = records[i].price / 100;
						if(reader->nagra_read == 1) { credit -= euro; }
						rdr_log(reader, "Event purchase : ( %04X ) from %s to %s  (%3d euro)", records[i].value, records[i].date1, records[i].date2, euro);
						break;
				}
			}

			if(reader->nagra_read == 1)
			{
				rdr_log(reader, "Credit         :                                          %3d euro", credit);
			}
			else
			{
				rdr_log(reader, "Credit : %3d euro", balance);
			}
		}
	}
	else
	{
		def_resp;
		char tmp_dbg[13];
		CamStateRequest(reader);

		if(!do_cmd(reader, 0x12, 0x02, 0x92, 0x06, 0, cta_res, &cta_lr))
		{
			rdr_log_dbg(reader, D_READER, "get serial failed");
			return ERROR;
		}

		memcpy(reader->hexserial + 2, cta_res + 2, 4);
		rdr_log_dbg_sensitive(reader, D_READER, "SER:  {%s}", cs_hexdump(1, reader->hexserial + 2, 4, tmp_dbg, sizeof(tmp_dbg)));
		memcpy(reader->sa[0], cta_res + 2, 3);
		reader->nprov = 1;

		if(!GetDataType(reader, IRDINFO, 0x39))
		{
			return ERROR;
		}

		rdr_log_dbg(reader, D_READER, "IRDINFO DONE");
		CamStateRequest(reader);

		if((!memcmp(reader->rom + 5, "181", 3)) == 0) // dt05 is not supported by rom181
		{
			rdr_log(reader, "-----------------------------------------");
			rdr_log(reader, "|id  |tier    |valid from  |valid to    |");
			rdr_log(reader, "+----+--------+------------+------------+");

			if(!GetDataType(reader, TIERS, 0x57))
			{
				return ERROR;
			}

			rdr_log(reader, "-----------------------------------------");
			CamStateRequest(reader);
		}
	}
	return OK;
}

void nagra2_post_process(struct s_reader *reader)
{
	struct nagra_data *csystem_data = reader->csystem_data;
	if(!csystem_data->is_tiger)
	{
		CamStateRequest(reader);
		if RENEW_SESSIONKEY()
		{
			NegotiateSessionKey(reader);
		}

		if SENDDATETIME()
		{
			DateTimeCMD(reader);
		}
	}
}

static int32_t nagra2_do_ecm(struct s_reader *reader, const ECM_REQUEST *er, struct s_ecm_answer *ea)
{
	def_resp;
	struct nagra_data *csystem_data = reader->csystem_data;
	if(!csystem_data->is_tiger)
	{
		int32_t retry = 0;
		if(csystem_data->is_n3_na)
		{
			uint8_t ecm_pkt[256 + 16];
			memset(ecm_pkt, 0, sizeof(ecm_pkt));
			memcpy(ecm_pkt, er->ecm + 3 + 2, er->ecm[4]);

			while(!do_cmd(reader, er->ecm[3] + 1, er->ecm[4] + 5 + 2, 0x88, 0x04, ecm_pkt, cta_res, &cta_lr))
			{
				if(retry == 0)
				{
					rdr_log_dbg(reader, D_READER, "nagra2_do_ecm (N3_NA) failed, retry");
				}
				else
				{
					rdr_log_dbg(reader, D_READER, "nagra2_do_ecm (N3_NA) failed, retry failed!");
					return ERROR;
				}
				retry++;
				cs_sleepms(10);
			}
		}
		else
		{
			if(reader->ecmcommand < 5) // cache ecm commands until ecmcommand cache is full
			{
				reader->ecmcommandcache[reader->ecmcommand] = er->ecm[3];
				reader->ecmcommand++;

				if(reader->ecmcommand == 5) // cache is full, comparing!
				{
					int32_t t = 0;
					int32_t matchfound = 0;
					reader->ecmcommand++; // No more caching of ecm commands, next ecms will be compared!

					while(t < 5)
					{
						if(reader->ecmcommandcache[t] == er->ecm[3])
						{
							matchfound++;
						}
						t++;
					}

					if(matchfound != 5)
					{
						reader->ecmcommand = 0; // reset ecm filter, start a new auto filter attempt
						rdr_log_dbg(reader, D_READER, "Auto ecm command filter caid %04X failed!", reader->caid);
					}
					else
					{
						reader->ecmcommandcache[0] = er->ecm[3]; // Passed the filter, store the normal ecm command for this reader!
						rdr_log_dbg(reader, D_READER, "Auto ecm command filter caid %04X set to command %02X", reader->caid, er->ecm[3]);
					}
				}
			}
			else if(reader->ecmcommandcache[0] != er->ecm[3])
			{
				rdr_log_dbg(reader, D_READER, "Warning: received an abnominal ecm command %02X for caid: %04X, ignoring!", er->ecm[3], reader->caid);
				memset(ea, 0, sizeof(struct s_ecm_answer)); // give it back 00000000 to not disturb the loadbalancer for valid ecm requests on this channel.
				return OK;
			}

			while(!do_cmd(reader, er->ecm[3], er->ecm[4] + 2, 0x87, 0x02, er->ecm + 3 + 2, cta_res, &cta_lr))
			{
				if(retry == 0)
				{
					rdr_log_dbg(reader, D_READER, "nagra2_do_ecm failed, retry");
				}
				else
				{
					rdr_log_dbg(reader, D_READER, "nagra2_do_ecm failed, retry failed!");
					return ERROR;
				}
				retry++;
				cs_sleepms(10);
			}
		}
		cs_sleepms(10);

		retry = 0;
		while(!CamStateRequest(reader) && retry < 3)
		{
			rdr_log_dbg(reader, D_READER, "CamStateRequest failed, try: %d", retry);
			retry++;
			cs_sleepms(10);
		}

		if(HAS_CW() && (do_cmd(reader, 0x1C, 0x02, 0x9C, 0x36, NULL, cta_res, &cta_lr)))
		{
			uint8_t v[8];
			memset(v, 0, sizeof(v));
			uint8_t _cwe0[8];
			uint8_t _cwe1[8];
			char tmp_dbg[25];

			if(csystem_data->swapCW == 1)
			{
				rdr_log_dbg(reader, D_READER, "swap cws");
				idea_cbc_encrypt(&cta_res[30], &_cwe1[0], 8, &csystem_data->ksSession, v, IDEA_DECRYPT);
				memset(v, 0, sizeof(v));
				idea_cbc_encrypt(&cta_res[4], &_cwe0[0], 8, &csystem_data->ksSession, v, IDEA_DECRYPT);
			}
			else
			{
				idea_cbc_encrypt(&cta_res[30], &_cwe0[0], 8, &csystem_data->ksSession, v, IDEA_DECRYPT);
				memset(v, 0, sizeof(v));
				idea_cbc_encrypt(&cta_res[4], &_cwe1[0], 8, &csystem_data->ksSession, v, IDEA_DECRYPT);
			}
			rdr_log_dbg(reader, D_READER, "CW0 after IDEA decrypt: %s", cs_hexdump(1, _cwe0, 8, tmp_dbg, sizeof(tmp_dbg)));
			rdr_log_dbg(reader, D_READER, "CW1 after IDEA decrypt: %s", cs_hexdump(1, _cwe1, 8, tmp_dbg, sizeof(tmp_dbg)));

			if(CW_NEEDS_3DES())
			{
				rdr_log_dbg(reader, D_READER, "3DES encryption of CWs detected. Using CWPK index:%02X", (csystem_data->ird_info & 7));

				if(reader->cak63cwekey_length != 16)
				{
					rdr_log_dbg(reader, D_READER, "ERROR: Invalid CWPK, can not decrypt CW");
					return ERROR;
				}

				des_ecb3_decrypt(_cwe0, reader->cak63cwekey);
				des_ecb3_decrypt(_cwe1, reader->cak63cwekey);
				rdr_log_dbg(reader, D_READER, "CW0 after 3DES decrypt: %s", cs_hexdump(1, _cwe0, 8, tmp_dbg, sizeof(tmp_dbg)));
				rdr_log_dbg(reader, D_READER, "CW1 after 3DES decrypt: %s", cs_hexdump(1, _cwe1, 8, tmp_dbg, sizeof(tmp_dbg)));

				if (!cfg.disablecrccws && !reader->disablecrccws && !chk_if_ignore_checksum((ECM_REQUEST*) er, &cfg.disablecrccws_only_for) && !chk_if_ignore_checksum((ECM_REQUEST*) er, &reader->disablecrccws_only_for))
				{
					int chkok = 1;
					if(((_cwe0[0] + _cwe0[1] + _cwe0[2]) & 0xFF) != _cwe0[3])
					{
						chkok = 0;
						rdr_log_dbg(reader, D_READER, "CW0 checksum error [0]");
					}

					if(((_cwe0[4] + _cwe0[5] + _cwe0[6]) & 0xFF) != _cwe0[7])
					{
						chkok = 0;
						rdr_log_dbg(reader, D_READER, "CW0 checksum error [1]");
					}

					if(((_cwe1[0] + _cwe1[1] + _cwe1[2]) & 0xFF) != _cwe1[3])
					{
						chkok = 0;
						rdr_log_dbg(reader, D_READER, "CW1 checksum error [0]");
					}

					if(((_cwe1[4] + _cwe1[5] + _cwe1[6]) & 0xFF) != _cwe1[7])
					{
						chkok = 0;
						rdr_log_dbg(reader, D_READER, "CW1 checksum error [1]");
					}

					if(chkok == 0)
					{
						rdr_log_dbg(reader, D_READER, "CW Decrypt failed");
						return ERROR;
					}
				}
				else
				{
					rdr_log_dbg(reader, D_READER, "checksum test skipped");
				}
			}

			memcpy(ea->cw, _cwe0, 0x08);
			memcpy(ea->cw + 8, _cwe1, 0x08);

			return OK;
		}
	}
	else
	{
		// check ECM prov id
		if(memcmp(&reader->prid[0][2], er->ecm + 5, 2))
		{
			return ERROR;
		}

		// ecm_data: 80 30 89 D3 87 54 11 10 DA A6 0F 4B 92 05 34 00
		// serial_data: A0 CA 00 00 8C D3 8A 00 00 00 00 00 10 DA A6 0F
		uint8_t ecm_trim[150];
		memset(ecm_trim, 0, 150);
		memcpy(&ecm_trim[5], er->ecm + 3 + 2 + 2, er->ecm[4] + 2);

		if(do_cmd(reader, er->ecm[3], er->ecm[4] + 5, 0x53, 0x16, ecm_trim, cta_res, &cta_lr))
		{
			if(cta_res[2] == 0x01)
			{
				uint8_t v[8];
				memset(v, 0, sizeof(v));
				idea_cbc_encrypt(&cta_res[14], ea->cw, 8, &csystem_data->ksSession, v, IDEA_DECRYPT);
				memset(v, 0, sizeof(v));
				idea_cbc_encrypt(&cta_res[6], ea->cw + 8, 8, &csystem_data->ksSession, v, IDEA_DECRYPT);
				return OK;
			}
			rdr_log_dbg(reader, D_READER, "can't decode ecm");
			return ERROR;
		}
	}
	return ERROR;
}

static void bytes_to_u32_array_be(const uint8_t *src, uint32_t *dst, int32_t count)
{
	int32_t i;
	for(i = 0; i < count; i++)
	{
		dst[i] = ((uint32_t)src[i * 4] << 24) |
		         ((uint32_t)src[i * 4 + 1] << 16) |
		         ((uint32_t)src[i * 4 + 2] << 8) |
		         ((uint32_t)src[i * 4 + 3]);
	}
}

static void tiger_slot_clear(struct tiger_emm_slot *slot)
{
	memset(slot, 0, sizeof(*slot));
}

static int32_t tiger_slot_expired(struct tiger_emm_slot *slot, struct timeb *now)
{
	if(!slot->session_id || !slot->emm_frag_mask)
		{ return 0; }
	int64_t gone = comp_timeb(now, &slot->first_update);
	return (gone < 0 || gone > TIGER_EMM_TIMEOUT_MS);
}

static void tiger_invalidate_session(struct s_client *client, uint64_t session_id)
{
	if(!client || !client->tiger_rass || !session_id)
		{ return; }
	int32_t i;
	for(i = 0; i < TIGER_EMM_MAX_SLOTS; i++)
	{
		if(client->tiger_rass->slots[i].session_id == session_id)
		{
			tiger_slot_clear(&client->tiger_rass->slots[i]);
		}
	}
}

static struct tiger_emm_slot *tiger_get_slot(struct tiger_emm_rass *rass, uint64_t session_id,
                                             uint32_t cfg_gen, uint32_t provid_gen, struct timeb *now)
{
	struct tiger_emm_slot *free_slot = NULL;
	struct tiger_emm_slot *oldest_slot = &rass->slots[0];
	int32_t i;

	for(i = 0; i < TIGER_EMM_MAX_SLOTS; i++)
	{
		struct tiger_emm_slot *s = &rass->slots[i];
		if(s->session_id && tiger_slot_expired(s, now))
		{
			tiger_slot_clear(s);
		}
		if(s->session_id == session_id)
		{
			if(s->cfg_gen != cfg_gen || s->provid_gen != provid_gen)
			{
				tiger_slot_clear(s);
				s->session_id = session_id;
				s->cfg_gen = cfg_gen;
				s->provid_gen = provid_gen;
			}
			return s;
		}
		if(!s->session_id && !free_slot)
		{
			free_slot = s;
		}
		if(s->session_id && oldest_slot->session_id &&
		   comp_timeb(&oldest_slot->last_update, &s->last_update) > 0)
		{
			oldest_slot = s;
		}
	}

	struct tiger_emm_slot *target = free_slot ? free_slot : oldest_slot;
	tiger_slot_clear(target);
	target->session_id = session_id;
	target->cfg_gen = cfg_gen;
	target->provid_gen = provid_gen;
	return target;
}

static int32_t nagra_reassemble_emm(struct s_reader *reader, struct s_client *client, EMM_PACKET *ep)
{
	if(!reader || !client || !ep)
		{ return 0; }

	struct tiger_state *st = tiger_state_acquire(reader);
	if(!st)
		{ return 1; }

	int32_t rc = 0;
	int8_t enabled = __atomic_load_n(&reader->tiger_emm_reassembly, __ATOMIC_ACQUIRE);
	uint32_t cur_gen = __atomic_load_n(&reader->tiger_cfg_gen, __ATOMIC_ACQUIRE);
	if(!enabled || cur_gen != st->cfg_gen)
	{
		tiger_invalidate_session(client, st->session_id);
		if(enabled && cur_gen != st->cfg_gen &&
		   !__atomic_exchange_n(&st->cfg_dirty_logged, 1, __ATOMIC_RELAXED))
		{
			rdr_log(reader, "Tiger EMM parameters changed on running reader; reassembly paused until reader restart");
		}
		rc = 1;
		goto out;
	}

	if(ep->emmlen < 3 || ep->emmlen > MAX_EMM_SIZE)
	{
		rdr_log_dbg(reader, D_EMM, "Invalid EMM length for Tiger processing: %d bytes", ep->emmlen);
		goto out;
	}

	int32_t sct_len = SCT_LEN(ep->emm);
	if(sct_len != ep->emmlen)
	{
		rdr_log_dbg(reader, D_EMM, "Inconsistent EMM length: emmlen=%d sct_len=%d", ep->emmlen, sct_len);
		tiger_invalidate_session(client, st->session_id);
		goto out;
	}

	if(sct_len < TIGER_EMM_FRAG_MIN)
	{
		rdr_log_dbg(reader, D_EMM, "EMM too short for Tiger fragment: %d bytes", sct_len);
		rc = 1;
		goto out;
	}

	const uint32_t *round_keys = st->round_keys;
	const uint32_t *t0 = st->t0;
	const uint32_t *t1 = st->t1;
	const uint32_t *t2 = st->t2;
	const uint32_t *t3 = st->t3;

	uint8_t header_dec[8];
	tiger_descramble_block_ex(&ep->emm[12], header_dec, round_keys, t0, t1, t2, t3);

	char tmp_enc[8 * 3 + 1], tmp_dec[8 * 3 + 1];
	rdr_log_dbg(reader, D_EMM, "Header check - enc: %s dec: %s",
	        cs_hexdump(1, &ep->emm[12], 8, tmp_enc, sizeof(tmp_enc)),
	        cs_hexdump(1, header_dec, 8, tmp_dec, sizeof(tmp_dec)));

	if(header_dec[4] != 0xBD)
	{
		rdr_log_dbg(reader, D_EMM, "Not a Tiger fragment (marker=0x%02X, expected 0xBD)", header_dec[4]);
		rc = 1;
		goto out;
	}

	uint8_t fragment_id = header_dec[5] & 0x3F;
	if(fragment_id >= TIGER_EMM_FRAGS)
	{
		rdr_log_dbg(reader, D_EMM, "Invalid Tiger fragment ID: %d", fragment_id);
		tiger_invalidate_session(client, st->session_id);
		goto out;
	}

	if(sct_len > TIGER_EMM_FRAG_MAX)
	{
		rdr_log_dbg(reader, D_EMM, "Rejected Tiger fragment #%d exceeding slot capacity (sct_len=%d max=%d)",
		        fragment_id, sct_len, TIGER_EMM_FRAG_MAX);
		tiger_invalidate_session(client, st->session_id);
		goto out;
	}

	if(!client->tiger_rass && !cs_malloc(&client->tiger_rass, sizeof(struct tiger_emm_rass)))
	{
		rdr_log(reader, "ERROR: Can't allocate Tiger EMM reassembly buffer");
		goto out;
	}

	struct timeb now;
	cs_ftime(&now);
	uint32_t cur_provid_gen = __atomic_load_n(&st->provid_gen, __ATOMIC_ACQUIRE);
	struct tiger_emm_slot *slot = tiger_get_slot(client->tiger_rass, st->session_id,
	                                             st->cfg_gen, cur_provid_gen, &now);

	if(slot->emm_frag_mask != 0)
	{
		if(slot->emm_type != ep->type || slot->emm_table != ep->emm[0] ||
		   memcmp(slot->emm_addr, ep->emm + 3, 5) != 0)
		{
			rdr_log_dbg(reader, D_EMM, "Tiger fragment #%d header mismatch; resetting pending assembly", fragment_id);
			tiger_slot_clear(slot);
			slot->session_id = st->session_id;
			slot->cfg_gen = st->cfg_gen;
			slot->provid_gen = cur_provid_gen;
		}
		else if(slot->emm_frag_mask & (1U << fragment_id))
		{
			if(slot->emm_frag_len[fragment_id] == (uint16_t)sct_len &&
			   memcmp(slot->emm_fragments[fragment_id], ep->emm, sct_len) == 0)
			{
				/* Do not refresh first_update on duplicates so stale incomplete assemblies still expire. */
				rdr_log_dbg(reader, D_EMM, "Duplicate Tiger fragment #%d ignored", fragment_id);
				goto out;
			}
			rdr_log_dbg(reader, D_EMM, "Conflicting Tiger fragment #%d received; resetting pending assembly", fragment_id);
			tiger_slot_clear(slot);
			slot->session_id = st->session_id;
			slot->cfg_gen = st->cfg_gen;
			slot->provid_gen = cur_provid_gen;
		}
	}

	if(slot->emm_frag_mask == 0)
	{
		slot->first_update = now;
		slot->emm_type = ep->type;
		slot->emm_table = ep->emm[0];
		memcpy(slot->emm_addr, ep->emm + 3, 5);
	}

	memcpy(slot->emm_fragments[fragment_id], ep->emm, sct_len);
	slot->emm_frag_len[fragment_id] = (uint16_t)sct_len;
	slot->emm_frag_mask |= (uint8_t)(1U << fragment_id);
	slot->last_update = now;

	int32_t num_frags = 0;
	if(slot->emm_frag_mask & 0x01) { num_frags++; }
	if(slot->emm_frag_mask & 0x02) { num_frags++; }
	if(slot->emm_frag_mask & 0x04) { num_frags++; }

	rdr_log_dbg(reader, D_EMM, "Tiger EMM fragment #%d received (%d bytes) - Total: %d/3 fragments",
	        fragment_id, sct_len, num_frags);

	if(slot->emm_frag_mask != 0x07)
	{
		rdr_log_dbg(reader, D_EMM, "Waiting for more fragments (have %d/3)", num_frags);
		goto out;
	}

	rdr_log_dbg(reader, D_EMM, "=== Tiger EMM reassembly START (all 3/3 fragments received) ===");
	rdr_log_dbg(reader, D_EMM, "Fragment sizes: [#0]=%d [#1]=%d [#2]=%d bytes",
	        slot->emm_frag_len[0],
	        slot->emm_frag_len[1],
	        slot->emm_frag_len[2]);

	uint8_t buffer_full[TIGER_EMM_ASSEMBLED_MAX];
	uint8_t payload_clean[400];
	uint8_t final_buffer[TIGER_EMM_FINAL_LEN];
	int32_t buf_pos = 0;
	int32_t i;

	for(i = 0; i < TIGER_EMM_FRAGS; i++)
	{
		if(slot->emm_frag_len[i] < TIGER_EMM_FRAG_MIN || slot->emm_frag_len[i] > TIGER_EMM_FRAG_MAX)
		{
			rdr_log(reader, "ERROR: Invalid stored Tiger fragment #%d length (%u)", i, slot->emm_frag_len[i]);
			tiger_slot_clear(slot);
			goto out;
		}
	}

	rdr_log_dbg(reader, D_EMM, "Step 1: Decrypting metadata from fragment 0");
	if(32 > TIGER_EMM_ASSEMBLED_MAX - buf_pos)
	{
		tiger_slot_clear(slot);
		goto out;
	}
	uint8_t metadata0_dec[32];
	tiger_descramble_cbc_ex(&slot->emm_fragments[0][20], metadata0_dec, 32, round_keys, t0, t1, t2, t3);
	memcpy(buffer_full + buf_pos, metadata0_dec, 32);
	buf_pos += 32;
	rdr_log_dbg(reader, D_EMM, "  Metadata decrypted: 32 bytes at pos 0");

	int32_t payload0_len = (int32_t)slot->emm_frag_len[0] - TIGER_EMM_FRAG_MIN;
	if(payload0_len < 0 || payload0_len > TIGER_EMM_ASSEMBLED_MAX - buf_pos)
	{
		rdr_log(reader, "ERROR: Tiger fragment 0 payload exceeds assembly capacity (%d)", payload0_len);
		tiger_slot_clear(slot);
		goto out;
	}
	rdr_log_dbg(reader, D_EMM, "Step 2: Adding payload from fragment 0 (%d bytes)", payload0_len);
	if(payload0_len > 0)
	{
		memcpy(buffer_full + buf_pos, &slot->emm_fragments[0][TIGER_EMM_FRAG_MIN], payload0_len);
		buf_pos += payload0_len;
	}

	for(i = 1; i < TIGER_EMM_FRAGS; i++)
	{
		int32_t payload_len = (int32_t)slot->emm_frag_len[i] - TIGER_EMM_FRAG_MIN;
		if(payload_len < 0 || 32 > TIGER_EMM_ASSEMBLED_MAX - buf_pos ||
		   payload_len > TIGER_EMM_ASSEMBLED_MAX - (buf_pos + 32))
		{
			rdr_log(reader, "ERROR: Tiger fragment %d exceeds assembly capacity (pos=%d payload=%d)",
			        i, buf_pos, payload_len);
			tiger_slot_clear(slot);
			goto out;
		}
		rdr_log_dbg(reader, D_EMM, "Step %d: Processing fragment %d", i + 2, i);
		memcpy(buffer_full + buf_pos, &slot->emm_fragments[i][20], 32);
		buf_pos += 32;
		if(payload_len > 0)
		{
			memcpy(buffer_full + buf_pos, &slot->emm_fragments[i][TIGER_EMM_FRAG_MIN], payload_len);
			buf_pos += payload_len;
		}
		rdr_log_dbg(reader, D_EMM, "  Fragment %d: 32 bytes metadata + %d bytes payload", i, payload_len);
	}

	rdr_log_dbg(reader, D_EMM, "Step 5: Total buffer assembled: %d bytes", buf_pos);
	if(buf_pos < TIGER_EMM_ASSEMBLED_MIN)
	{
		rdr_log(reader, "ERROR: Incomplete Tiger EMM assembly (%d bytes, need at least %d)",
		        buf_pos, TIGER_EMM_ASSEMBLED_MIN);
		tiger_slot_clear(slot);
		goto out;
	}

	rdr_log_dbg(reader, D_EMM, "Step 6: RSA decryption (96 bytes -> 76+247 bytes)");
	const uint8_t *payload_enc = buffer_full + 32;
	int32_t decrypt_result = decrypt_payload_rsa_tiger(reader, st, payload_enc, payload_clean);
	rdr_log_dbg(reader, D_EMM, "  decrypt_payload_rsa_tiger returned: %d", decrypt_result);

	if(!decrypt_result)
	{
		rdr_log(reader, "ERROR: RSA Tiger decrypt failed");
		tiger_slot_clear(slot);
		goto out;
	}
	rdr_log_dbg(reader, D_EMM, "  RSA decrypt OK: 323 bytes output");

	rdr_log_dbg(reader, D_EMM, "Step 7: Preparing final buffer (355 bytes)");
	memcpy(final_buffer, buffer_full, 32);
	memcpy(final_buffer + 32, payload_clean, 323);

	rdr_log_dbg(reader, D_EMM, "Step 8: SHA1 Nagra decryption");
	decrypt_nagra_sha1(final_buffer, TIGER_EMM_FINAL_LEN);
	rdr_log_dump_dbg(reader, D_EMM, final_buffer, 120, "Final buffer (first 120 bytes):");

	uint8_t emm_ins = final_buffer[92];
	uint8_t emm_len = final_buffer[93];
	rdr_log_dbg(reader, D_EMM, "Step 9: EMM extracted - INS=0x%02X, LEN=%d", emm_ins, emm_len);

	int32_t payload_len = (int32_t)emm_len - TIGER_EMM_TRIM_HDR_LEN;
	int32_t cmd_len = payload_len + 2;
	int32_t total_len = TIGER_EMM_HDR_LEN + payload_len;
	int32_t sct_body_len = total_len - 3;

	if(emm_len < TIGER_EMM_TRIM_HDR_LEN ||
	   payload_len > (TIGER_EMM_TRIM_MAX - TIGER_EMM_TRIM_HDR_LEN) ||
	   99 + payload_len > TIGER_EMM_FINAL_LEN ||
	   total_len > MAX_EMM_SIZE ||
	   sct_body_len > 0x0FFF ||
	   cmd_len + 5 > 255)
	{
		rdr_log(reader, "ERROR: Tiger EMM decoded length out of bounds (INS=0x%02X, LEN=%d)", emm_ins, emm_len);
		tiger_slot_clear(slot);
		goto out;
	}

	uint8_t cur_provid[2];
	if(!tiger_state_get_provid_if_valid(reader, st, cur_provid_gen, cur_provid))
	{
		rdr_log_dbg(reader, D_EMM, "Tiger session disabled, modified, or torn down during reassembly; discarding result");
		tiger_slot_clear(slot);
		goto out;
	}

	rdr_log_dbg(reader, D_EMM, "Step 10: Building reassembled EMM");
	uint8_t out_emm[MAX_EMM_SIZE];
	memset(out_emm, 0, total_len);
	out_emm[0] = 0x82;
	out_emm[1] = (uint8_t)(0x70 | ((sct_body_len >> 8) & 0x0F));
	out_emm[2] = (uint8_t)(sct_body_len & 0xFF);
	out_emm[8] = emm_ins;
	out_emm[9] = (uint8_t)cmd_len;
	memcpy(out_emm + 10, cur_provid, 2);
	if(payload_len > 0)
	{
		memcpy(out_emm + 12, final_buffer + 99, payload_len);
	}

	if(SCT_LEN(out_emm) != total_len)
	{
		rdr_log(reader, "ERROR: Tiger EMM section length mismatch (%d != %d)", SCT_LEN(out_emm), total_len);
		tiger_slot_clear(slot);
		goto out;
	}

	memcpy(ep->emm, out_emm, total_len);
	ep->emmlen = (int16_t)total_len;

	rdr_log_dbg(reader, D_EMM, "Tiger EMM reassembled: %d bytes (INS=0x%02X)", ep->emmlen, emm_ins);
	rdr_log_dump_dbg(reader, D_EMM, ep->emm, ep->emmlen, "Reassembled EMM:");
	rdr_log_dbg(reader, D_EMM, "=== Tiger EMM reassembly END ===");

	save_tiger_emm(reader, st, cur_provid_gen, out_emm, total_len);

	rdr_log_dbg(reader, D_EMM, "Step 11: Resetting fragment buffer");
	tiger_slot_clear(slot);

	rc = 1;

out:
	tiger_state_put(st);
	return rc;
}

static int32_t nagra2_do_emm(struct s_reader *reader, EMM_PACKET *ep)
{
	def_resp;
	struct nagra_data *csystem_data = reader->csystem_data;

	if(!csystem_data || !ep)
		{ return ERROR; }

	if(!csystem_data->is_tiger)
	{
		if(ep->emmlen < 10 || ep->emmlen > MAX_EMM_SIZE ||
		   ep->emm[9] > ep->emmlen - 10 ||
		   ep->emm[9] + 2 + (csystem_data->is_pure_nagra == 1 ? 1 : 0) > 255)
		{
			rdr_log_dbg(reader, D_READER, "nagra2_do_emm invalid EMM length (emmlen=%d cmdlen=%u)",
			            ep->emmlen, ep->emmlen >= 10 ? ep->emm[9] : 0);
			return ERROR;
		}
		if(!do_cmd(reader, ep->emm[8], ep->emm[9] + 2, 0x84, 0x02, ep->emm + 8 + 2, cta_res, &cta_lr))
		{
			rdr_log_dbg(reader, D_READER, "nagra2_do_emm failed");
			return ERROR;
		}

		// for slow t14 nagra cards, we must do additional timeout
		if(csystem_data->is_pure_nagra == 1)
		{
			cs_sleepms(300);
		}
		cs_sleepms(250);
		nagra2_post_process(reader);
	}
	else
	{
		if(ep->emmlen < TIGER_EMM_HDR_LEN || ep->emmlen > MAX_EMM_SIZE)
		{
			rdr_log_dbg(reader, D_READER, "nagra2_do_emm invalid Tiger EMM packet length (%d)", ep->emmlen);
			return ERROR;
		}

		int32_t pkt_len = SCT_LEN(ep->emm);
		if(pkt_len < TIGER_EMM_HDR_LEN || pkt_len > ep->emmlen)
		{
			rdr_log_dbg(reader, D_READER, "nagra2_do_emm invalid Tiger EMM section length (sct=%d emmlen=%d)",
			            pkt_len, ep->emmlen);
			return ERROR;
		}

		//check EMM prov id
		if(memcmp(&reader->prid[0][2], ep->emm + 10, 2))
		{
			rdr_log_dbg(reader, D_READER, "EMM skipped since provider doesnt match!");
			return SKIPPED;
		}

		//   emm_data: 82 70 8E 00 00 00 00 00 D3 87 8D 11 C0 F4 B1 27 2C 3D 25 94 ...
		//serial_data: A0 CA 00 00 8C D3 8A 01 00 00 00 00 C0 F4 B1 27 2C 3D 25 94 ...
		uint8_t emm_trim[TIGER_EMM_TRIM_MAX] = { 0x01, 0x00, 0x00, 0x00, 0x00 };
		int32_t cmd_len = ep->emm[9];
		int32_t payload_len = cmd_len - 2;
		if(payload_len < 0 ||
		   payload_len > (int32_t)sizeof(emm_trim) - TIGER_EMM_TRIM_HDR_LEN ||
		   TIGER_EMM_HDR_LEN + payload_len > pkt_len ||
		   cmd_len + 5 > 255)
		{
			rdr_log_dbg(reader, D_READER, "nagra2_do_emm invalid Tiger EMM command length (cmd_len=%d pkt_len=%d)",
			            cmd_len, pkt_len);
			return ERROR;
		}

		if(payload_len > 0)
		{
			memcpy(&emm_trim[TIGER_EMM_TRIM_HDR_LEN], ep->emm + TIGER_EMM_HDR_LEN, payload_len);
		}

		if(!do_cmd(reader, ep->emm[8], cmd_len + 5, 0x53, 0x16, emm_trim, cta_res, &cta_lr))
		{
			rdr_log_dbg(reader, D_READER, "nagra2_do_emm failed");
			return ERROR;
		}
		cs_sleepms(300);
	}

	if(ep->type != GLOBAL)
	{
		struct timeb now;
		cs_ftime(&now);
		int64_t gone = comp_timeb(&now, &reader->emm_last);
		if(gone > 3600*1000)
		{
			add_job(reader->client, ACTION_READER_CARDINFO, NULL, 0); // refresh entitlement since it might have been changed!
		}
	}
	return OK;
}

const struct s_cardsystem reader_nagra =
{
	.desc                      = "nagra",
	.caids                     = (uint16_t[]){ 0x18, 0 },
	.do_emm_reassembly         = nagra_reassemble_emm,
	.emm_reassembly_per_reader = 1,
	.do_emm                    = nagra2_do_emm,
	.do_ecm                    = nagra2_do_ecm,
	.post_process              = nagra2_post_process,
	.card_info                 = nagra2_card_info,
	.card_init                 = nagra2_card_init,
	.card_done                 = nagra2_card_done,
	.get_emm_type              = nagra_get_emm_type,
	.get_emm_filter            = nagra_get_emm_filter,
};

#endif
