# compact Lean error summary: header + message lines (until hypotheses) + goal (after ⊢, 4 lines)
import re,sys
t=open(sys.argv[1]).read().split('\n')
blocks=[];cur=None
for l in t:
    if re.match(r'^\S+:\d+:\d+: (error|warning|info)',l):
        cur=[l]; blocks.append(cur)
    elif cur is not None: cur.append(l)
n=0
for b in blocks:
    if ': error' not in b[0]: continue
    n+=1
    if n>25: break
    out=[b[0]]; i=1
    while i<len(b) and not re.match(r'^[^\s:]+( [^\s:]+)* : ',b[i]) and '⊢' not in b[i] and i<12:
        out.append(b[i]); i+=1
    g=[j for j,l in enumerate(b) if l.startswith('⊢')]
    if g: out+=b[g[0]:g[0]+4]
    print('\n'.join(x[:400] for x in out))
print('ERRORS',sum(1 for b in blocks if ': error' in b[0]))
