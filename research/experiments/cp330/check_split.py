"""CP330: exact combinatorial, arithmetic and power controls."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt, gcd, prod

def primes(x):
    return [p for p in range(2,x+1) if all(p%i for i in range(2,isqrt(p)+1))]

def valuation(n,p):
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v

def packet():
    used=unit=none=0
    for p in primes(79):
        for d in range(2,81):
            u=sum(p**i for i in range(d))
            for q in primes(127):
                f=valuation(u,q)
                if f==0:
                    continue
                b=(p**d-1)//q**f
                w=u//q**f
                assert (p-1)*w==b
                assert p**d-q**f*b==1
                assert F(p**d,q**f*b)==1+F(1,p**d-1)
                assert q**f<p**d and b<p**d
                used+=1
                unit+=int(b==1)
                none+=int(w==1)
    print("packet incidences",used,"unit b",unit,"zero spill",none)
    assert unit and none

@cache
def ephi(x,B):
    # exp(Phi_B(x)) is rational at these integer masses.
    return F(x,B)**x if x>B else F(1)

def split():
    cells=dominant=small=0
    for B in range(1,8):
        for x,y,z,lost in product(range(10),repeat=4):
            P=x+y+z+lost
            if P<2*B:
                continue
            ratio=ephi(P,B)/(ephi(x,B)*ephi(y,B)*ephi(z,B))
            assert ratio>=1
            m=max(x,y,z)
            if 2*m<=P:
                assert ratio>=2**P
            else:
                W=P-m
                assert ratio>=ephi(P,B)/(ephi(m,B)*ephi(W,B))
                assert ratio>=F(P,max(W,B))**W
                dominant+=1
                small+=int(W<B)
            cells+=1
    # Two graph parents could create positive potential without paying imports.
    assert ephi(12,8)>ephi(6,8)**2
    print("row splits",cells,"dominant",dominant,"truncated remainders",small)

def flows():
    # Any split of two integer rows between two recipients and outside.
    # The only retained edge to either recipient comes from its assigned row.
    # Imports at recipients are independent. The Lipschitz upper bound here
    # uses e < 3 so that the exponentiated inequalities use rationals.
    cells=0
    for B in (1,2,4):
        for a,b,c,d,i,j in product(range(4),repeat=6):
            source=(a+b,c+d)
            target=(a+c+i,b+d+j)
            for parent in ((0,0),(0,1),(1,0),(1,1)):
                kept=((a,c)[parent[0]],(b,d)[parent[1]])
                incoming=sum(t-k for t,k in zip(target,kept) if t>B)
                K=F(3*max(B,*target),B)
                lhs=prod(ephi(t,B) for t in target)
                rhs=prod(ephi(k,B) for k in kept)
                assert rhs<=lhs<=rhs*K**incoming
                assert prod(ephi(x,B) for x in source)>=rhs
                cells+=1
    print("two-row graph assignments with imports",cells)

def orders():
    cells=0
    big=0
    for q in primes(151)[1:]:
        orders=Counter()
        for x in range(1,q):
            z=x
            h=1
            while z!=1:
                h+=1
                z=z*x%q
            orders[h]+=1
        for h,count in orders.items():
            assert (q-1)%h==0 and count==sum(gcd(i,h)==1 for i in range(1,h+1))
            if h**20>=q**9 and h**3<=q**2:
                big+=1
            cells+=1
    phi=[0]+[sum(gcd(i,n)==1 for i in range(1,n+1)) for n in range(1,1001)]
    Dcells=0
    for d in range(2,1001):
        ds=[h for h in range(2,d+1) if d%h==0]
        assert sum(phi[h] for h in ds)==d-1
        for D in (1,2,4,8,16,32,64,128):
            assert sum(F(1,phi[h]) for h in ds if phi[h]>D)*D**2 <= d-1
            Dcells+=1
    assert F(1,4)-F(9,20)*F(5,8)==-F(1,32)
    assert F(4,400)-F(1,40)<0
    assert F(2,3)*(1+F(9,20))==F(29,30)<F(99,100)
    # Log exponent loss: discrete root count and deep column sum at Y=H^(2/3)/A^2.
    assert -2*F(3,2)==-3 and -2-1==-3
    print("order classes",cells,"sieved range",big,"totient budgets",Dcells)

if __name__=="__main__":
    packet()
    split()
    flows()
    orders()
