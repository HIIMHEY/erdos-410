"""Deterministic exact checks, using only the standard library."""
from math import prod, gcd, isqrt, lcm
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
from functools import cache

def primes(x):
    return [n for n in range(2,x+1) if all(n%r for r in range(2,isqrt(n)+1))]
@cache
def factors(n):
    f=Counter()
    r=2
    while r*r<=n:
        while n%r==0:
            n//=r
            f[r]+=1
        r+=1
    if n>1:
        f[n]+=1
    return f
@cache
def divisors(n):
    a=[1]
    for p,v in factors(n).items():
        a=[t*p**j for t in a for j in range(v+1)]
    return a
def phi(n):
    return prod((p-1)*p**(a-1) for p,a in factors(n).items())
def ordq(p,q):
    if p==q:
        return 0
    return min(h for h in divisors(q-1) if pow(p,h,q)==1)
def val(n,q):
    v=0
    while n%q==0:
        v+=1
        n//=q
    return v
def packet(p,d):
    return (p**d-1)//(p-1)
def rows():
    R,X=53,999
    hits=zero=ram=deep=0
    for p in primes(X):
        for d in range(3,82,2):
            assert sum(phi(h) for h in divisors(d) if h>1)==d-1
            U=packet(p,d)
            for q in primes(R)[1:]:
                if U%q:
                    continue
                h=ordq(p,q)
                assert d%h==0
                hits+=1
                nu=val(p**h-1,q) if h>1 else 0
                assert val(U,q)==nu+val(d,q)
                ram+=int(d%q==0)
                if h==1:
                    zero+=1
                else:
                    j=0
                    while q**(j+1)<=R:
                        j+=1
                    if q**nu>X:
                        deep+=1
                    else:
                        assert nu<=4*min(nu,j)  # X < R^2
                    for ell in factors(h):
                        assert U%packet(p,ell)==0
    print("incidences",hits,"order one",zero,"ramified",ram,"above X",deep)
def expansion():
    # Multiple highly composite targets and all subsets of a small prime set.
    pool=(3,5,7,11,13,17,19,31,43,61,73,109)
    it=0
    for size in range(len(pool)+1):
        for S in combinations(pool,size):
            U=primes(23)[1:]
            masks={l:sum((F(l-1,r) for r in S if (r-1)%l==0),F(0)) for l in U}
            selected=[l for l in U if masks[l]>F(1,5)]
            c={r:sum((r-1)%l==0 for l in selected) for r in pool}
            v=sum(F(c[r]**2,r) for r in pool)
            assert v==sum(F(1,r) for a in selected for b in selected for r in pool if (r-1)%lcm(a,b)==0)
            assert sum(F(1,l) for l in selected)**2<=25*sum(F(1,r) for r in S)*v
            it+=1
    print("masked prime subsets and lcm energy",it)
def truncation():
    # Use rational weights in [0,1], and a smaller power than the paper to keep integers short.
    for T in (256,4096,65536):
        a=isqrt(isqrt(T))
        b=isqrt(a)
        # Individual factors above T^(1/8) are charged separately.
        def weight(r):
            return F(r%7,7)
        def local(r,e):
            return 1+2*e*weight(r)
        def f(n):
            return prod(local(r,e) for r,e in factors(n).items())
        def increment(n,j):
            return prod(local(r,e)**j-local(r,e-1)**j for r,e in factors(n).items())
        counted=0
        for q in primes(T):
            if q*q<=T:
                continue
            n=q-1
            blocks=[1]
            large=0
            for p,e in factors(n).items():
                for _ in range(e):
                    if p>b:
                        large+=1
                    elif blocks[-1]*p>a:
                        blocks.append(p)
                    else:
                        blocks[-1]*=p
            assert large<=8 and len(blocks)<=9
            assert f(n)<=3**large*prod(f(m) for m in blocks)
            assert all(m<=a and n%m==0 for m in blocks)
            assert max(f(m)**18 for m in blocks)<=sum(increment(d,18) for d in divisors(n) if d<=a)
            for k in range(1,5):
                wk=sum(prod(weight(r) for r in factors(d)) for d in divisors(n) if len(factors(d))==k)
                assert 2**k*wk<=f(n)
            counted+=1
        print('block cap',T,'shifted primes',counted)
if __name__=="__main__":
    rows()
    expansion()
    truncation()
