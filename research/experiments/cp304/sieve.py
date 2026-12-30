"""Exact controls for conditional congruences, Selberg factors and the length sum."""
from math import prod, gcd, factorial, isqrt, lcm
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
def primes(x):
    return [n for n in range(2,x+1) if all(n%p for p in range(2,isqrt(n)+1))]
def factors(n):
    return {p:next(i for i in range(1,20) if n%p**(i+1)) for p in primes(n) if n%p==0}
def packet(p,d,m):
    y=1
    for i in range(1,d):
        y=(1+y*p)%m
    return y
def sieve():
    hits=checks=0
    for d,Z in ((3,80),(15,180),(21,180),(45,180)):
        ls=tuple(factors(d))
        omega={}
        v=F(1)
        for r in primes(Z):
            roots={i for i in range(1,r) if any(l**3<r and i!=1 and pow(i,l,r)==1 for l in ls)}
            assert all(packet(i,d,r)==0 for i in roots)
            omega[r]=1+len(roots)
            assert omega[r]==1+sum(l-1 for l in ls if l**3<r and (r-1)%l==0)<r
            v*=F(r-omega[r],r)
            hits+=bool(roots)
        # Explicit sparse support, optimal Selberg weights on the AP.
        for m in (211,211**2,211*223):
            cut=55
            S=[i for i in range(1,cut+1) if all(i%(p*p) and m%p for p in factors(i))]
            def g(i):
                return prod(F(omega[p],p) for p in factors(i))
            def invh(i):
                return prod(F(omega[p],p-omega[p]) for p in factors(i))
            G=sum(map(invh,S))
            lam={i:(-1)**len(factors(i))*sum(invh(j) for j in S if j%i==0)/g(i)/G for i in S}
            assert lam[1]==1 and max(map(abs,lam.values()))==1
            assert sum(lam[i]*lam[j]*g(lcm(i,j)) for i in S for j in S)==1/G
            assert G*v<=1
            checks+=1
    print('sieve nonempty root sets',hits,'rational diagonalizations',checks)
def crt():
    cells=0
    X,Y,R=12001,17,107
    for d in (3,5,7,9,15):
        ps=[p for p in primes(X) if p*p>X and all(packet(p,d,r) for r in primes(Y))]
        counts={q:[p for p in ps if packet(p,d,q)==0] for q in primes(R) if q>Y}
        true=sum(sum(p in seq for seq in counts.values())**2 for p in ps)
        crt_total=0
        for q in counts:
            for r in counts:
                m=lcm(q,r)
                roots=[x for x in range(m) if packet(x,d,m)==0]
                assert len(roots)==prod(gcd(d,t-1)-1 for t in {q,r})
                crt_total+=sum(1 for p in ps if p%m in roots)
                cells+=1
        assert true==crt_total
        print('d',d,'sifted cardinality',len(ps),'second moment',true)
    print('ordered pairs',cells)
def union():
    D=401
    for k in (1,2,3):
        def w(p):
            return F((p%11)+1,12)
        lhs=F(0)
        for d in range(3,D+1,2):
            f=factors(d)
            if len(f)==k:
                lhs+=F(prod((j+1)**2 for j in f.values()),d)*prod(w(p) for p in f)
        major=sum(12*w(p)/p for p in primes(D)[1:])**k/factorial(k)
        assert lhs<=major
        print('k',k,'Euler bound OK, nonempty',lhs>0)
    # Formal one-interval product replacement, larger scales replaced first.
    for n in range(1,9):
        actual=[F(2+j,5+j) for j in range(n)]
        ref=[F(1,2)]*n
        assert prod(actual)-prod(ref)==sum((actual[i]-ref[i])*prod(ref[i+1:])*prod(actual[:i]) for i in range(n))
    print("telescoping identities 8")
if __name__=='__main__':
    sieve()
    crt()
    union()
