"""Enumerate balanced integer weights in a short interval of scaled logarithms."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd
import sys, json
strict = "--strict" in sys.argv
bare = "--bare" in sys.argv

def shapes(total, lower=(2,1)):
    if not total:
        yield ()
    for e in range(2,total+1,2):
        for w in range(1,total//e+1):
            if (e,w) >= lower:
                for rest in shapes(total-e*w,(e,w)):
                    yield ((e,w),)+rest

def primefactors(n):
    f=[]
    for d in range(2,n+1):
        if n%d==0:
            f.append(d)
            while n%d==0:
                n//=d
    return tuple(f)

@lru_cache(None)
def rows(e,w,B):
    choices=[]
    for b,v in B:
        cap=min(b,e*w//v)
        if all((b+1)%d==0 for d in primefactors(e+1)):
            cap=0
        choices.append(range(cap+1))
    return tuple(row for row in product(*choices)
          if sum(a*v for a,(_,v) in zip(row,B))==e*w and gcd(e,*row)==1)

@lru_cache(None)
def col_ok(v,items):
    # items (exponent, weight, multiplicity) for a single target
    if bare:
        return True
    if sum(1 for e,w,m in items if e==2 and w+strict<=v)>1:
        return False
    if not strict and any(t>=e for e,t in Counter(e for e,w,m in items if w==v).items()):
        return False
    for e in set(e for e,w,m in items):
        for k in set(m for f,w,m in items if f==e):
            wts=[w for f,w,m in items if f==e and m>=k and w<=k*v]
            if len(wts)<2:
                continue
            n=[1]+[0]*(k*v-strict)
            for w in wts:
                for i in range(w,len(n)):
                    n[i]+=n[i-w]
            if sum(n)>e+1:
                return False
    return True

def matrices(A,B):
    R=[rows(e,w,B) for e,w in A]
    if not all(R):
        return
    caps=tuple(b for b,v in B)
    def fill(i,rem,used):
        if i==len(A):
            assert not any(rem)
            yield used
            return
        for row in R[i]:
            if i and A[i]==A[i-1] and row<=used[-1]:
                continue
            if any(r>s for r,s in zip(row,rem)):
                continue
            if any(B[j-1]==B[j] and row[j-1]>row[j] and all(prev[j-1]==prev[j] for prev in used)
                   for j in range(1,len(B))):
                continue
            nxt=tuple(s-r for r,s in zip(row,rem))
            new=used+(row,)
            if any(r and not col_ok(B[j][1],tuple((e,w,m[j]) for (e,w),m in zip(A,new) if m[j]))
                   for j,r in enumerate(row)):
                continue
            yield from fill(i+1,nxt,new)
    yield from fill(0,caps,())

def prune(edges):
    sizes=[]
    while True:
        sizes.append(len(edges))
        live={A for A,B,M in edges} & {B for A,B,M in edges}
        nxt=[z for z in edges if z[0] in live and z[1] in live]
        if len(nxt)==len(edges):
            return edges,sizes
        edges=nxt

@lru_cache(None)
def states(A,mod):
    return list(product(*(tuple(x for x in range(1,mod) if packet(x,e,mod)) for e,w in A)))
@lru_cache(None)
def packet(x,e,mod):
    return sum(pow(x,i,mod) for i in range(e+1))%mod

def sortstate(A,X):
    return tuple(sorted(zip(A,X)))

def relation(A,B,M,mod):
    # Backsolve each source residue independently
    need1=[any(m[j] and len(primefactors(e+1))==1 and (e+1)%mod==0 for (e,w),m in zip(A,M)) for j in range(len(B))]
    for Y in states(B,mod):
        if any(forced and y!=1 for y,forced in zip(Y,need1)):
            continue
        choices=[]
        for (e,w),row in zip(A,M):
            z=1
            for y,v in zip(Y,row):
                z=z*pow(y,v,mod)%mod
            opts=[x for x in range(1,mod) if packet(x,e,mod)==z]
            if not opts:
                break
            choices.append(opts)
        else:
            for X in product(*choices):
                yield sortstate(A,X),sortstate(B,Y)

def modular(edges,mod):
    R={z:set(relation(*z,mod)) for z in edges}
    sizes=[]
    while True:
        sizes.append([len(R),sum(map(len,R.values()))])
        good={a for r in R.values() for a,b in r} & {b for r in R.values() for a,b in r}
        R={z:{(a,b) for a,b in r if a in good and b in good} for z,r in R.items()}
        R={z:r for z,r in R.items() if r}
        if sum(map(len,R.values()))==sizes[-1][1]:
            return list(R),sizes

def search(S):
    sh=[A for A in shapes(S) if len(A)>1]
    edges=[(A,B,M) for A in sh for B in sh for M in matrices(A,B)]
    edges,stages=prune(edges)
    tests=[]
    for mod in [3,5,3,7,5,3]:
        if not edges:
            break
        edges,counts=modular(edges,mod)
        tests.append((mod,counts))
    return dict(shapes=len(sh),stages=stages,tests=tests,states=sorted({A for A,B,M in edges})[:10],samples=edges[:3])

if __name__=="__main__":
    for s in (int(t) for t in sys.argv[1:] if t.isdigit()):
        print(s,json.dumps(search(s)),flush=True)
