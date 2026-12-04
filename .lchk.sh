# usage: bash .lchk.sh <file relative to proofs/>...   single-file check with RSS watchdog
cd .. && { [ -e FL4-a64lift3 ] || ln -s FL4 FL4-a64lift3; } && cd FL4-a64lift3/proofs || exit 1
[ "$(readlink .lake)" = /data/fl4/lake/FL4-a64lift3 ] || { echo BADLAKE $(readlink .lake); exit 1; }
export ELAN_HOME=/data/fl4/elan PATH=/data/fl4/leanq-root/bin:/data/fl4/elan/bin:$PATH
W=$(pwd -P)
(while :; do for p in $(pgrep -x lean); do case "$(readlink /proc/$p/cwd)" in "$W"/*|"$W") r=$(awk '/VmRSS/{print $2}' /proc/$p/status); [ "${r:-0}" -gt 16777216 ] && { echo WATCHDOG_KILL $p $r; kill -9 $p; };; esac; done; sleep 3; done) & WD=$!
for f in "$@"; do echo "== $f"; /usr/bin/time -f "TIME %e s RSS %M kB" timeout 1500 lake env lean -M 14000 "$f" > ../.lchk.out 2>&1; tail -1 ../.lchk.out; python3 ../.lerrsum.py ../.lchk.out; done
kill $WD
