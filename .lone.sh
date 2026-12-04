# usage: bash .lone.sh N file...   -- per file: full lean output (hyps trimmed to goal lines), into .oN.txt
N=$1; shift
: > .o$N.txt
for f in "$@"; do
  bash .lchk.sh $f >/dev/null 2>&1
  echo "##### $f" >> .o$N.txt
  grep -v '^$' .lchk.out | grep -v 'warning\|Hint:\|linter\|omit \|consider restr' | awk '/error/{c=1} c' | grep -v '^[A-Za-zκσ0-9✝¹²³⁴⁵⁶⁷⁸⁹ ,\x27]* : ' | cut -c1-240 | head -${MAXL:-90} >> .o$N.txt
done
