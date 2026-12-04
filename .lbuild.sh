# usage: bash s3build.sh   -- run from the mirror dir; MODS from .mods
cd .. && { [ -e FL4-a64lift3 ] || ln -s FL4 FL4-a64lift3; } && cd FL4-a64lift3 || exit 1
pwd; readlink proofs/.lake; W=$(pwd -P)
(while :; do for p in $(pgrep -x lean); do case "$(readlink /proc/$p/cwd)" in "$W"/*|"$W") r=$(awk '/VmRSS/{print $2}' /proc/$p/status); [ "${r:-0}" -gt 18874368 ] && { echo WATCHDOG_KILL $p $r; kill -9 $p; };; esac; done; sleep 10; done) & WD=$!
MODE=mod MODS="${M:-$(cat .mods)}" bash /data/fl4/afk-build.sh
kill $WD
grep -nE '^error: Fl4' afklogs/b-mod.log | head -20
python3 - <<'PY'
t=open('afklogs/b-mod.log').read().split('\n')
n=0
for k,l in enumerate(t):
    if l.startswith('error: Fl4Proofs') and n<7:
        n+=1
        j=k+1
        while j<len(t) and not t[j].startswith(('error','warning','info','✔','✖')): j+=1
        b=t[k:j]
        print('\n'.join(b if len(b)<=14 else b[:8]+['...']+b[-5:]))
PY
readlink proofs/.lake; df -h /data | tail -1
grep -A6 "depends on axioms\|does not depend" afklogs/b-mod.log | head -30
