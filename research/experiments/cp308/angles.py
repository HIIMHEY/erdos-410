"""Exact controls for the boundary argument. No real logarithms or trigonometry."""
from fractions import Fraction as F
from itertools import combinations,product
from collections import Counter,defaultdict
from math import isqrt
from pathlib import Path
from runpy import run_path

M=run_path(str(Path(__file__).with_name('mixed.py')))['M']

def det(rows):
    (a,b,c),(d,e,f),(g,h,i)=rows
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def signed(row):
    return product(*[(-v,v) if v else (0,) for v in row])

def controls():
    for idx,m in enumerate(M):
        assert tuple(map(sum,zip(*m)))==(4,4,6)
        assert m[:2]==((0,1,1),(1,0,1))
        counts=Counter()
        for rows in product(*map(signed,m)):
            cof=[(-1)**j*det(rows[:j]+rows[j+1:]) for j in range(4)]
            assert all(c%2 for c in cof)
            assert all(sum(a*b for a,b in zip(cof,col))==0 for col in zip(*rows))
            counts[tuple(map(abs,cof))]+=1
        margins=[]
        for u,v,w in ((1,1,1),(2,1,1),(1,2,1),(1,1,F(5,3))):
            H=4*u+4*v+6*w
            x=[sum(a*b for a,b in zip(row,(u,v,w)))*F(1,2) for row in m]
            assert 2*sum(x)==H
            margins.append(min(x[2:])-max(x[:2]))
            assert max(x[i]+x[j] for i,j in combinations(range(4),2))==3*(u+v)*F(1,2)+2*w
            assert max((x[i]+x[j])/6 for i,j in combinations(range(4),2)) < H*F(1,16)
        assert min(margins)>0
        print('M',idx,'signings',sum(counts.values()),'abs cofactors',sorted(counts.items()),'min separation',min(margins))
    for m in M:
        for z,w in [(1,1),(F(3,2),1),(1,F(5,3))]:
            a,b,c,d=[sum(j*k for j,k in zip(row,(z,z,w)))*F(1,2) for row in m]
            assert a==b==(z+w)*F(1,2)
            slack=min(c,d)-(2*a-w*F(1,2))
            assert slack==((z-w) if m==M[1] else (z+w))*F(1,2)
    print('balanced vertices and all six choices of two reverse positions checked')

def prime(n):
    return n>1 and all(n%k for k in range(2,isqrt(n)+1))

def pair():
    # For each small common divisor, choose the first two primes per residue.
    c=Counter()
    for q in range(7,600,6):
        if not prime(q):
            continue
        hits=defaultdict(list)
        for a in range(5,6000,6):
            if (a*a+a+1)%q==0 and prime(a) and len(hits[a%q])<2:
                hits[a%q].append(a)
        for a,b in combinations([x for v in hits.values() for x in v],2):
            A,B=2*a+1,2*b+1
            sign=1 if (B-A)%q==0 else -1
            assert (B-sign*A)%q==0
            for h,k in product(range(1,10),[i for i in range(-9,10) if i]):
                D=h*B+k*A
                t=sign*h+k
                assert (D*D+3*t*t)%q==0 and D*D+3*t*t>=q
                if not t:
                    assert D and D%q==0
                c[sign, bool(t)]+=1
    assert len(c)==4
    print('pair control by sign, nonzero coefficient',sorted(c.items()))

if __name__=='__main__':
    controls()
    pair()
