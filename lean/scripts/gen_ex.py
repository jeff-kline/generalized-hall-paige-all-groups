# SPDX-License-Identifier: GPL-3.0-only
"""Data for lean/HPA/ExampleExchange.lean: an instance of exchange_list in Perm (Fin 12)."""
import itertools, random
x=[3,4,5,0,1,2,6,7,8,9,10,11]; y=[0,6,7,3,4,5,1,2,8,9,10,11]
T0=[0,1,2]
mul=lambda a,b:[a[i] for i in b]
img=lambda g:frozenset(g[i] for i in T0)
def rot(p): return [(i+p)%3 if i<3 else i for i in range(12)]
def inv(a):
    r=[0]*12
    for i,v in enumerate(a): r[v]=i
    return r
def extend(m):
    """permutation of 0..11 extending m, keeping T0 and its complement"""
    g=[None]*12
    for k,v in m.items(): g[k]=v
    for block in (range(3),range(3,12)):
        dom=[i for i in block if g[i] is None]; cod=[i for i in block if i not in g]
        assert len(dom)==len(cod)
        for i,v in zip(dom,cod): g[i]=v
    assert sorted(g)==list(range(12))
    return g
z=mul(x,y); assert img(x)=={3,4,5} and img(z)=={3,6,7} and img(y)=={0,6,7}
# 42 pairs of triples meeting in one point
tri=[frozenset(c) for c in itertools.combinations(range(3,12),3)]
rng=random.Random(1)
while True:
    free=list(tri); pairs=[]
    while free:
        a=min(free,key=lambda a:sum(len(a&b)==1 for b in free))
        c=[b for b in free if len(a&b)==1]
        if not c: break
        b=rng.choice(c); free.remove(a); free.remove(b); pairs.append((a,b))
    if not free: break
al=[]
for P,Q in pairs:
    s=P&Q; m={3:min(s)}
    for k,v in zip([4,5],sorted(P-s)): m[k]=v
    for k,v in zip([6,7],sorted(Q-s)): m[k]=v
    g=extend(m); assert img(mul(g,x))==P and img(mul(g,z))==Q; al.append(g)
# Y orbits and their matching
prs=list(itertools.combinations(range(3,12),2))
while True:
    free=list(range(36)); mu=[None]*36
    while free:
        a=free[0]; c=[b for b in free[1:] if not set(prs[a])&set(prs[b])]
        if not c: break
        b=rng.choice(c); free.remove(a); free.remove(b); mu[a]=b; mu[b]=a
    if not free: break
eta=[extend({6:b,7:c}) for b,c in prs]
for o,(b,c) in enumerate(prs):
    assert img(mul(eta[o],y))=={0,b,c}
et=[mul(e,y) for e in eta]
def rel(o,p,base):
    S=img(mul(rot(p),et[mu[o]])); U=frozenset(inv(et[o])[i] for i in S)
    W=img(base); m={}
    for part in (lambda i:i<3, lambda i:i>=3):
        d=sorted(i for i in W if part(i)); c=sorted(i for i in U if part(i)); assert len(d)==len(c),(U,W)
        m.update(zip(d,c))
    h=extend(m); assert img(mul(mul(et[o],h),base))==S
    return h
hx=[rel(o,1,x) for o in range(36)]; hy=[rel(o,0,y) for o in range(36)]
f=lambda l:'['+',\n  '.join('['+', '.join(map(str,g))+']' for g in l)+']'
print('def alphaData : List (List (Fin 12)) := '+f(al))
print('def etaData : List (List (Fin 12)) := '+f(eta))
print('def relXData : List (List (Fin 12)) := '+f(hx))
print('def relYData : List (List (Fin 12)) := '+f(hy))
print('def muData : List Nat := '+str(mu))
