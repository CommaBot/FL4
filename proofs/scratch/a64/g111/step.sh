#!/bin/bash
# usage: step.sh <key> "<built modules (full names)>" <files to chk (rel. to proofs/)>...
# builds the listed modules (g33b.sh), then single-file checks the rest.
k=$1; m=$2; shift 2
free -g | head -2
if [ -n "$m" ]; then
  SEED=/data/fl4/lake/FL4-int18 bash proofs/scratch/a64/g33b.sh "$m" $k
  grep -q "^error: Fl4" afklogs/b-mod.log && { awk '/^error: Fl4/{c=40} /^warning: /{c=0} c>0{print; c--}' afklogs/b-mod.log | cut -c1-220 | head -150; exit 1; }
fi
for f in "$@"; do bash proofs/scratch/a64/g59/chk.sh "$f" 2>&1 | grep -v "automatically included" | cut -c1-220 | head -150; done
