# usage: bash .lfull.sh N  -- lake build root, then per-file detailed errors for each failing file (max 14)
N=$1
M=${M:-Fl4ProofsA64} bash .lbuild.sh > .l$N.log 2>&1
grep -o '^error: Fl4ProofsA64/[A-Za-z0-9/]*\.lean' .l$N.log | sed 's/^error: //' | sort -u > .f$N.txt
: > .e$N.txt
echo "BUILD_TAIL: $(tail -2 .l$N.log | tr '\n' ' ')" >> .e$N.txt
for f in $(head -${MAXF:-14} .f$N.txt); do
  echo "##### $f" >> .e$N.txt
  bash .lchk.sh $f >/dev/null 2>&1
  grep -v '^$' .lchk.out | grep -v 'warning\|Hint:\|̵\|linter\|omit \|consider restr\|^  \[J7' | awk '/error/{c=0} c<20{print} {c++}' | cut -c1-210 | head -${MAXL:-70} >> .e$N.txt
done
wc -l .e$N.txt
