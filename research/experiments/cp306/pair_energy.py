"""Finite group ring and CRT controls for cp306. No floating point."""
from math import gcd, isqrt, prod
from collections import Counter
from fractions import Fraction as F
from functools import cache

def primes(n):
    return [p for p in range(2,n+1) if all(p%j for j in range(2,isqrt(p)+1))]
@cache
def roots(q,h):
    return tuple(x for x in range(1,q) if pow(x,h,q)==1 and all(pow(x,d,q)!=1 for d in range(1,h) if h%d==0))
def energy(A,q):
    return sum(v*v for v in Counter((x-y)%q for x in A for y in A).values())
def check_fourth(A,q):
    # Summing the group-ring vectors of fourth powers over the frequencies.
    diff=Counter((x-y)%q for x in A for y in A)
    corr=Counter()
    for d,v in diff.items():
        for e,w in diff.items():
            corr[(d+e)%q]+=v*w
    assert corr[0]==energy(A,q)
    # sum_t zeta^(t*d) = q if d=0, zero otherwise
    coeff=Counter()
    for t in range(q):
        for d,v in corr.items():
            coeff[t*d%q]+=v
    assert len({coeff[i] for i in range(1,q)})==1
    assert coeff[0]-coeff[1]==q*energy(A,q)
def verify():
    cells=sing=folds=0
    for h in (3,5,7,9,15,21,27):
        for q in primes(151):
            if (q-1)%h or h**3>q**2:
                continue
            A=roots(q,h)
            B=[x for x in range(1,q) if pow(x,h,q)==1]
            assert len(B)==h and len(A)==sum(gcd(i,h)==1 for i in range(1,h+1))
            assert energy(A,q)<=energy(B,q)
            check_fourth(A,q)
            Q=439
            others=[r for r in primes(Q) if r>q and (r-1)%h==0]
            for step in (1,2,5):
                if step%q==0:
                    continue
                for t in (1,2,q,2*q,223):
                    mult=Counter(t*pow(step*r,-1,q)%q for r in others)
                    if t%q==0:
                        sing+=1
                        assert set(mult)<={0}
                    else:
                        assert max(mult.values(),default=0)<=Q//q+1
                        folds+=1
                for r in others[:3]:
                    m=q*r
                    C=roots(r,h)
                    # A CRT pair has one component per prime and affine progression.
                    a=step-1
                    inv=pow(step,-1,m)
                    lhs=Counter(((v-a)*inv)%m for v in range(m) if v%q in A and v%r in C)
                    rhs=Counter(((x-a)*pow(step*r,-1,q)*r+(y-a)*pow(step*q,-1,r)*q)%m for x in A for y in C)
                    assert lhs==rhs
                    n=2*m+97
                    count=sum(1 for t in range(n) if (a+step*t)%q in A and (a+step*t)%r in C)
                    # Reconstruction by summing all nontrivial characters in integers.
                    delta=m*count-n*len(A)*len(C)
                    assert delta==sum(m*((n+m-1-z)//m)-n for z in rhs)
                    cells+=1
    print("CRT cells",cells,"frequency fold controls",folds,"singular controls",sing)
def parameters():
    # h^(-1/8) comes from the fourth root of h^(-1/2).
    theta=F(1,20)
    saving=F(1,8)-2*theta-F(1,200)
    assert saving==F(1,50)
    assert 512*saving>3
    assert F(1,2)/(1-2*theta/3)<F(53,100)
    assert F(53,100)*F(11,6)<1
    print("pair error saving",saving,"log-power budget",512*saving,"deep tail power",F(53,100)*F(11,6))
if __name__=="__main__":
    verify()
    parameters()
