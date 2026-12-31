# SPDX-License-Identifier: GPL-3.0-only
"""Generate lean/HPA/M11FactsData.lean: witnesses for simplicity of M11 and for all its automorphisms
being inner.  Nothing is trusted: HPA/M11Facts.lean checks every entry with the kernel.
Usage: python gen_m11_facts.py lean/HPA/M11Data.lean lean/HPA/M11FactsData.lean"""
import re, sys
src=open(sys.argv[1]).read()
def lst(name):
    m=re.search(r'def '+name+r' : List Nat := \[(.*?)\]',src,re.S); return [int(v) for v in m.group(1).replace('\n',' ').split(',')]
def num(name): return int(re.search(r'def '+name+r' : Nat := (\d+)',src).group(1))
ds,vs,reps=lst('ds'),lst('vs'),lst('reps'); gx,gy=num('genX'),num('genY')
dec=lambda c: tuple((c>>(4*i))&15 for i in range(11))
enc=lambda p: sum(v<<(4*i) for i,v in enumerate(p))
mul=lambda a,b: tuple(a[i] for i in b)
one=tuple(range(11))
def inv(a):
    r=[0]*11
    for i,v in enumerate(a): r[v]=i
    return tuple(r)
def elt(w):
    if w<144: return dec(ds[w])
    return mul(dec(vs[(w-144)//9%9]),mul(dec(reps[(w-144)//81]),dec(vs[(w-144)%9])))
els=[elt(w) for w in range(7920)]
ix={g:w for w,g in enumerate(els)}; assert len(ix)==7920
def order(a):
    n,b=1,a
    while b!=one: b=mul(b,a); n+=1
    return n
def power(a,n):
    r=one
    for _ in range(n): r=mul(r,a)
    return r
def closure(gens):
    s=[one]; seen={one}
    for a in s:
        for g in gens:
            b=mul(a,g)
            if b not in seen: seen.add(b); s.append(b)
    return s
x,y=dec(gx),dec(gy)
assert order(x)==2 and order(y)==4
# semidihedral subgroup of order 16
D=[dec(c) for c in ds]
s=next(a for a in D if order(a)==8)
t=next(b for b in D if order(b)==2 and mul(b,mul(s,b))==power(s,3))
P=closure([s,t]); assert len(P)==16
V=[dec(c) for c in vs]
z5=next(a for a in els if order(a)==5); z11=next(a for a in els if order(a)==11)
# normal closure certificates
def cert(h):
    conj={}
    for w,g in enumerate(els):
        c=mul(g,mul(h,inv(g)))
        if c not in conj: conj[c]=(w,ix[inv(g)])
    cs=list(conj)
    par={one:None}; q=[one]
    for a in q:
        if x in par and y in par: break
        for c in cs:
            b=mul(a,c)
            if b not in par: par[b]=(a,c); q.append(b)
    def path(g):
        r=[]
        while par[g] is not None:
            a,c=par[g]; r.append(conj[c]); g=a
        return r[::-1]
    return path(x),path(y)
targets=[]
for h in P+V+[z5,z11]:
    if h!=one and h not in targets: targets.append(h)
certs=[(enc(h),)+cert(h) for h in targets]
# involutions, and those of the semidihedral subgroup with a conjugator from x
invs={}
for w,g in enumerate(els):
    c=mul(g,mul(x,inv(g)))
    if c not in invs: invs[c]=(w,ix[inv(g)])
assert len(invs)==sum(1 for a in els if order(a)==2)
sdinv=[(a,)+invs[a] for a in P if order(a)==2]
# automorphisms normalized on c = x y
def word(a,b,wd):
    r=one
    for l in wd: r=mul(r,b if l else a)
    return r
c=mul(x,y); assert order(c)==11 and mul(x,c)==y
cpow=[power(c,k) for k in range(11)]
sols={}
for w,g in enumerate(els):
    cc=mul(g,mul(c,inv(g)))
    if cc in cpow:
        sols.setdefault((mul(g,mul(x,inv(g))),cc),(w,ix[inv(g)]))
cand=[(t,p) for p in cpow for t in invs if power(mul(t,p),4)==one]
rels=[([True],4)]
import itertools
for n in range(2,12):
    if all(q in sols for q in cand): break
    for wd in itertools.product((False,True),repeat=n):
        wd=list(wd); k=order(word(x,y,wd))
        new=[(t,p) for t,p in cand if power(word(t,mul(t,p),wd),k)==one]
        if len(new)<len(cand): cand=new; rels.append((wd,k))
assert all(q in sols for q in cand) and len(cand)==len(sols)
def L(l): return '['+', '.join(map(str,l))+']'
def pr(p): return '('+str(p[0])+', '+str(p[1])+')'
def wrap(items):
    out='['; line='  '
    for i,it in enumerate(items):
        piece=it+(', ' if i+1<len(items) else '')
        if len(line)+len(piece)>100: out+='\n'+line.rstrip(); line='  '
        line+=piece
    return out+'\n'+line.rstrip()+']'
o=['-- SPDX-License-Identifier: GPL-3.0-only','module','','public import Mathlib','',
 '/-! # Witnesses for two facts about `M11` (generated, do not edit)','',
 'Written by `lean/scripts/gen_m11_facts.py`.  Elements are the permutation codes of `HPA/M11Data.lean`;',
 'a pair `(w, w\')` names a conjugator and its inverse by their places in the list of the `7920` elements.',
 'Nothing here is trusted: `HPA/M11Facts.lean` checks it. -/','','@[expose] public section','',
 'namespace HPA.M11Data','']
o+=['def sdS : Nat := %d'%enc(s),'def sdT : Nat := %d'%enc(t),'',
 'def sdList : List Nat := '+wrap([str(enc(a)) for a in P]),'',
 'def five : Nat := %d'%enc(z5),'def eleven : Nat := %d'%enc(z11),'',
 '/-- Places of these two in the list of elements. -/',
 'def fiveAt : Nat := %d'%ix[z5],'def elevenAt : Nat := %d'%ix[z11],'',
 '/-- `(h, factors of genX, factors of genY)`, as products of conjugates of `h`. -/',
 'def certs : List (Nat × List (Nat × Nat) × List (Nat × Nat)) := '+
   wrap(['(%d, %s, %s)'%(h,L([pr(p) for p in a]),L([pr(p) for p in b])) for h,a,b in certs]),'',
 '/-- The involutions of the semidihedral subgroup, each with a conjugator from `genX`. -/',
 'def sdInv : List (Nat × Nat × Nat) := '+wrap(['(%d, %d, %d)'%(enc(a),w,wi) for a,w,wi in sdinv]),'',
 '/-- All involutions. -/',
 'def invols : List Nat := '+wrap([str(enc(a)) for a in invs]),'',
 '/-- The powers of `genX genY`. -/',
 'def cPows : List Nat := '+wrap([str(enc(a)) for a in cpow]),'',
 '/-- Images `(x, c)` of `(genX, genX genY)` under conjugations keeping the second in its own powers. -/',
 'def sols : List (Nat × Nat × Nat × Nat) := '+wrap(['(%d, %d, %d, %d)'%(enc(t),enc(p),q[0],q[1]) for (t,p),q in sols.items()]),'',
 '/-- Words in `(genX, genY)` with an exponent killing them. -/',
 'def rels : List (List Bool × Nat) := '+wrap(['(%s, %d)'%(L(['true' if l else 'false' for l in wd]),k) for wd,k in rels]),'',
 'end HPA.M11Data','','end','']
open(sys.argv[2],'w').write('\n'.join(o))
print(len(certs),len(invs),len(sols),rels,len([1 for p in cpow for t in invs if power(mul(t,p),4)==one]))
