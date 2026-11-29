#!/bin/bash
# usage (worktree root): bash proofs/scratch/a64/g114/chk.sh <file rel. to proofs/>: single-file check, errors summarised
D=/data/fl4; FR=$D/leanq-root
export ELAN_HOME=$D/elan PATH=$FR/bin:$D/elan/bin:$PATH; unset LEAN_NUM_THREADS
mkdir -p afklogs; cd proofs
f=$1; o=../afklogs/chk-$(basename $f .lean).log
/usr/bin/time -f "secs=%e maxRSSk=%M" timeout 2400 lake env lean "$f" > $o 2>&1; echo "EXIT $?"
# each error: header + message lines up to the first hypothesis, plus the goal line(s)
awk '/^[^ ].*: error/{p=1; n=0; print "-----"; print; next} /^[^ ].*: (warning|info)/{p=0} p&&/⊢/{print; g=1; next} p&&g&&/^[ ]/{print; next} p{g=0; n++; if(n<=6) print}' $o | cut -c1-260 | head -300
tail -1 $o
