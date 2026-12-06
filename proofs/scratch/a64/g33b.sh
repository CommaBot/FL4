#!/bin/bash
# usage: g33b.sh "<MODS>" tag   (errors only, warnings dropped) -> afklogs/g33-<tag>.out / .err
mkdir -p afklogs
MODE=mod MODS="$1" SEED=${SEED:-FL4-int21} bash /data/fl4/afk-build.sh > afklogs/g33-$2.out 2>&1
{ grep "^error: Fl4" afklogs/b-mod.log | cut -c1-200 | head -60
echo ======
awk '/^error: Fl4/{c=60} /^warning: /{c=0} c>0{print; c--}' afklogs/b-mod.log | cut -c1-400 | head -1500
echo ======
tail -6 afklogs/g33-$2.out; } > afklogs/g33-$2.err
grep "^error: Fl4" afklogs/b-mod.log | cut -c1-200 | head -30
tail -6 afklogs/g33-$2.out
