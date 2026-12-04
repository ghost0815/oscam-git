#!/bin/sh
CAMNAME="OSCam"
remove_tmp () {
    rm -rf /tmp/*.info* /tmp/*.tmp*
}
case "$1" in
    start)
        remove_tmp
        /usr/bin/oscam -b -r 2 -c /etc/tuxbox/config
        ;;
    stop)
        killall -9 oscam 2>/dev/null
        remove_tmp
        ;;
    *)
        $0 stop
        exit 0
        ;;
esac
exit 0

