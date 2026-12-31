# SPDX-License-Identifier: GPL-3.0-only
"""Generate lean/HPA/M11Data.lean from verification/first14/M11-9-{2,6}.cert.
Reproduces the element order of small.cpp/medium.cpp/verify.cpp. Reads only."""
import random, sys
SRC=sys.argv[1].rstrip('/')+'/'  # verification/first14
OUT=sys.argv[2]  # lean/HPA/M11Data.lean
def cyc(p,v):
    for i in range(len(v)): p[v[i]-1]=v[(i+1)%len(v)]-1
x=list(range(11)); y=list(range(11))
for c in ([2,10],[4,11],[5,7],[8,9]): cyc(x,c)
for c in ([1,4,3,8],[2,5,6,9]): cyc(y,c)
x=tuple(x); y=tuple(y); one=tuple(range(11))
mulp=lambda a,b: tuple(a[i] for i in b)
g=[one]; ids={one:0}; words=[[]]
i=0
while i<len(g):
    for k,s in enumerate((x,y)):
        h=mulp(g[i],s)
        if h not in ids: ids[h]=len(g); g.append(h); words.append(words[i]+[k==1])
    i+=1
assert len(g)==7920
mul=lambda a,b: ids[mulp(g[a],g[b])]
def cycg(t):
    s=[0]; i=t
    while i: s.append(i); i=mul(i,t)
    return s
gen=next(i for i in range(1,7920) if len(cycg(i))==3)
X=cycg(gen); v=[]
for i in range(1,7920):
    if i!=X[1] and i!=X[2] and mul(i,gen)==mul(gen,i) and len(cycg(i))==3:
        for a in X:
            for b in cycg(i): v.append(mul(b,a))
        break
V=v; assert len(V)==9 and len(set(V))==9 and V[0]==0
cell=[None]*7920; reps=[]; H=[]
for i in range(7920):
    if cell[i] is None:
        C=set()
        for b in V:
            w=mul(i,b)
            for a in V: C.add(mul(a,w))
        if len(C)==9: ix=-1; H+=sorted(C)
        else: assert len(C)==81; ix=len(reps); reps.append(i)
        for z in C: cell[z]=ix
assert len(reps)==96 and len(H)==144
H.sort()
def cert(k):
    t=iter(map(int,open(SRC+f'M11-9-{k}.cert').read().split()))
    n,d=next(t),next(t); assert n==96 and d==k
    col=[next(t) for _ in range(n)]
    lists={}
    for a in range(k):
     for b in range(k):
      for c in range(k):
        if k==6 and (a+b)%k!=c and not (a//3==b//3==c//3): continue
        assert (next(t),next(t),next(t))==(a,b,c)
        rows=[]
        for xx in range(n):
            if col[xx]!=a: continue
            yy,h=next(t),next(t)
            zel=mul(reps[xx],mul(V[h],reps[yy])); zz=cell[zel]; assert zz>=0 and col[zz]==c and col[yy]==b
            al,be=next((al,be) for al in range(9) for be in range(9) if mul(V[al],mul(reps[zz],V[be]))==zel)
            rows.append((xx,yy,zz,h,al,be))
        assert sorted(r[1] for r in rows)==[i for i in range(n) if col[i]==b]
        assert sorted(r[2] for r in rows)==[i for i in range(n) if col[i]==c]
        lists[(a,b,c)]=rows
    assert next(t,None) is None
    return col,lists
col2,L2=cert(2); col6,L6=cert(6)
code=lambda a: sum(p<<(4*i) for i,p in enumerate(g[a]))
# witnesses: index into  D (0..143) ++ cells (144 + 81 i + 9 a + b)
wit={}
for n,h in enumerate(H): wit[h]=n
for i,r in enumerate(reps):
    for a in range(9):
        for b in range(9):
            e=mul(V[a],mul(r,V[b])); assert e not in wit; wit[e]=144+81*i+9*a+b
assert len(wit)==7920
# designs
def design(vn,cols,ok,seed):
    pairs=[(p,q) for p in range(vn) for q in range(p+1,vn)]
    def cands(p,q,c,free):
        out=[]
        for s in range(vn):
            if s in (p,q): continue
            T=tuple(sorted((p,q,s))); es=[(T[0],T[1]),(T[1],T[2]),(T[0],T[2])]
            i=es.index((p,q))
            o=[j for j in range(3) if j!=i]
            for c1 in cols:
                for c2 in cols:
                    t=[None]*3; t[i]=c; t[o[0]]=c1; t[o[1]]=c2
                    if ok(*t) and (es[o[0]],c1) in free and (es[o[1]],c2) in free: out.append((T,tuple(t)))
        return out
    rng=random.Random(seed)
    for attempt in range(200000):
        free={(e,c) for e in pairs for c in cols}; blocks=[]; steps=0
        while free:
            sample=sorted(free)
            best=None
            for e,c in sample:
                cs=cands(e[0],e[1],c,free)
                if best is None or len(cs)<len(best): best=cs
                if len(cs)<=1: break
            if not best: break
            T,t=rng.choice(best); blocks.append((T,t))
            es=[(T[0],T[1]),(T[1],T[2]),(T[0],T[2])]
            for e,c in zip(es,t): free.remove((e,c))
        if not free: return blocks
    raise SystemExit(f'no design {vn}')
any_=lambda a,b,c: True
prod=lambda a,b,c: (a+b)%6==c
D4=design(4,range(2),any_,1); D6=design(6,range(2),any_,2)
D5=design(5,range(6),prod,3); D8=design(8,range(6),prod,4)
print(len(D4),len(D6),len(D5),len(D8),file=sys.stderr)
def nl(l,per=8):
    l=list(map(str,l))
    return '['+',\n  '.join(', '.join(l[i:i+per]) for i in range(0,len(l),per))+']'
bl=lambda w: '['+', '.join('true' if b else 'false' for b in w)+']'
o=[]
o.append('''-- SPDX-License-Identifier: GPL-3.0-only
module

public import Mathlib

/-! # Data for `M11` (generated, do not edit)

Written by `lean/scripts/gen_m11.py` from the certificates `verification/first14/M11-9-2.cert` and
`M11-9-6.cert` of the paper, with the element numbering of `small.cpp` / `verify.cpp`.  A permutation `p`
of `0, ..., 10` is the number `sum p(i) 16^i`.  Nothing here is trusted: `HPA/M11.lean` checks it. -/

@[expose] public section

namespace HPA.M11Data
''')
o.append(f'def genX : Nat := {code(ids[x])}\ndef genY : Nat := {code(ids[y])}\n')
o.append(f'def vs : List Nat := {nl([code(a) for a in V],3)}\n')
o.append(f'def ds : List Nat := {nl([code(a) for a in H],6)}\n')
o.append(f'def reps : List Nat := {nl([code(a) for a in reps],6)}\n')
o.append(f'/-- Words in the two generators (`false` is the first). -/\ndef dWords : List (List Bool) := {nl([bl(words[a]) for a in H],1)}\n')
o.append(f'def repWords : List (List Bool) := {nl([bl(words[a]) for a in reps],1)}\n')
o.append('/-- For `d` in `ds` and a generator `s`: the place of `d * s` (`ds`, then cells). -/\n')
o.append(f'def dWit : List (Nat × Nat) := {nl([f"({wit[mul(h,ids[x])]}, {wit[mul(h,ids[y])]})" for h in H],6)}\n')
o.append('/-- For each representative `r` and `b` in `vs`: the places of `r * b * s`. -/\n')
for i,r in enumerate(reps):
    o.append(f'def rw{i} : List (Nat × Nat) := {nl([f"({wit[mul(mul(r,b),ids[x])]}, {wit[mul(mul(r,b),ids[y])]})" for b in V],9)}\n')
o.append(f'def repWit : List (List (Nat × Nat)) := {nl([f"rw{i}" for i in range(96)],12)}\n')
o.append(f'def col2 : List Nat := {nl(col2,32)}\n')
o.append(f'def col6 : List Nat := {nl(col6,32)}\n')
o.append('/-- A row `(x, y, z, h, a, b)`: `rep x * v h * rep y = v a * rep z * v b`. -/\n')
o.append('abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat\n')
rowt=lambda r: '('+', '.join(map(str,r))+')'
for (a,b,c),rows in L2.items():
    o.append(f'def l2_{a}{b}{c} : List Row := {nl([rowt(r) for r in rows],4)}\n')
for (a,b,c),rows in L6.items():
    if (a+b)%6==c:
        o.append(f'def l6_{a}{b} : List Row := {nl([rowt(r) for r in rows],4)}\n')
o.append('def rows2 (a b c : Nat) : List Row :=\n  match a, b, c with\n'+''.join(f'  | {a}, {b}, {c} => l2_{a}{b}{c}\n' for (a,b,c) in L2)+'  | _, _, _ => []\n')
o.append('def rows6 (a b : Nat) : List Row :=\n  match a, b with\n'+''.join(f'  | {a}, {b} => l6_{a}{b}\n' for a in range(6) for b in range(6))+'  | _, _ => []\n')
for name,D in (('b4',D4),('b6',D6),('b5',D5),('b8',D8)):
    o.append(f'/-- Blocks `(p, q, s, colour pq, colour qs, colour ps)`. -/\ndef {name} : List (Nat × Nat × Nat × Nat × Nat × Nat) := {nl([rowt(T+t) for T,t in D],4)}\n')
o.append('end HPA.M11Data\n\nend\n')
open(OUT,'w').write('\n'.join(o))
