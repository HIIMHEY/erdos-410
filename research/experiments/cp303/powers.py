"""Exact controls for cp303. No tracking or modification of input files."""
from math import gcd, isqrt, comb
from itertools import combinations_with_replacement, combinations
from fractions import Fraction as F
def primes(n):
    return [p for p in range(2,n+1) if all(p%r for r in range(2,isqrt(p)+1))]
def ordq(p,q):
    if p%q==0:
        return 0
    r=p%q
    h=1
    while r!=1:
        r=r*p%q
        h+=1
    return h
def v(p,h,q):
    x=pow(p,h,q)
    if x!=1:
        return 0
    a=1
    while pow(p,h,q**(a+1))==1:
        a+=1
    return a
def deep():
    cells=high=0
    for X in (80,300,1200,6000):
        for q in primes(211)[1:]:
            data=[]
            for p in primes(X):
                h=ordq(p,q)
                if h>=2:
                    a=v(p,h,q)
                    if q**a>X:
                        data.append((p,h,a))
            for D in (3,7,17,53,q):
                rows=[r for r in data if r[1]<=D]
                cells+=1
                high+=len(rows)
                size=sum(1 for u in range(2,q) if ordq(u,q)<=D)
                assert len(rows)<=size
                for j in (1,2,3):
                    bs=[p for p,h,a in rows if q**a>X**j]
                    assert comb(len(bs)+j-1,j)<=q-1
                    if j==1:
                        assert len({p%q for p in bs})==len(bs)
                    if j==2:
                        values=[a*b for a,b in combinations_with_replacement(bs,2)]
                        assert len(values)==len(set(values))
                for (p,h,a),(r,k,b) in combinations(rows,2):
                    j=0
                    while X**(j+1)<q**min(a,b):
                        j+=1
                    assert comb(j+2,2)<=q-1
                assert all(q**a<=X**D for p,h,a in rows)
    print("deep columns",cells,"row hits including nested cutoffs",high)
def second():
    cases=0
    for X in (490,2017):
        for d in range(2,52):
            qs=primes(73)[1:]
            for b in (1,2):
                m=[q**b for q in qs]
                r=[gcd(q-1,d)-1 for q in qs]
                tests=[d//q**next(a for a in range(10) if d%q**(a+1)) for q in qs]
                hit=[sum(p%q and p%q!=1 and pow(p,t,n)==1 for q,t,n in zip(qs,tests,m))
                     for p in range(1,X+1)]
                density=sum(F(a,n) for a,n in zip(r,m))
                total=sum(r)
                assert sum(a*a for a in hit)<=X*(density+density**2)+total+total**2
                cases+=1
    print("CRT integer second moments",cases)
def margins():
    c=F(1,100)
    # units of c_* b(L).
    top=c-F(1,2)*F(9,20)
    assert top<=-20*c
    assert top+c+3*c<=-16*c
    assert 2*(-c)==-2*c
    print("exponential margins in units of c_star",top,top+4*c,-2*c)
if __name__=="__main__":
    deep()
    second()
    margins()
