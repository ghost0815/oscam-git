#ifndef READER_IRDETO_H_
#define READER_IRDETO_H_

#ifdef READER_IRDETO
void irdeto_add_emm_header(EMM_PACKET *ep);
#ifdef BUILD_TESTS
int32_t irdeto_l2b_cw_xcrc(const uint8_t *cw16);
void irdeto_l2b_des_cbc_decrypt(const uint8_t *key, uint8_t *iv, uint8_t *data, int32_t len);
int32_t irdeto_l2b_rsa_mod_exp(uint8_t *result, uint32_t result_len,
							   const uint8_t *modulus, uint32_t mod_len,
							   const uint8_t *exponent, uint32_t exp_len);
void irdeto_l2b_build_challenge_block(uint8_t *out, const uint8_t *signkey);
void irdeto_l2b_derive_camkey(uint8_t camkey_out[8], const uint8_t challenge_tail[24],
							  const uint8_t response_tail[24]);
#endif
#else
static inline void irdeto_add_emm_header(EMM_PACKET *UNUSED(ep)) { }
#endif

#endif
