"""Ordered B->A->B words at limiting height 50/3."""
from collections import defaultdict, Counter
from itertools import product
from functools import cache
from math import gcd,prod
from fractions import Fraction as F
M=[((0,1,1),(1,0,1),(0,3,2),(3,0,2)),
   ((0,1,1),(1,0,1),(1,2,0),(2,1,4)),
   ((0,1,1),(1,0,1),(1,2,2),(2,1,2))]
N=[((0,0,0,1),(2,2,1,0)),((2,2,1,0),(0,0,0,1)),
   ((2,0,1,0),(0,2,0,1)),((2,0,0,1),(0,2,1,0)),
   ((0,2,1,0),(2,0,0,1)),((0,2,0,1),(2,0,1,0)),
   ((1,1,1,0),(1,1,0,1)),((1,1,0,1),(1,1,1,0))]
letters=[(i,j) for i in range(3) for j in range(8) if j>=2 or i==1]
def dot(u,v):
    return sum(a*b for a,b in zip(u,v))
def step(letter,s):
    i,j=letter
    y=(s,F(8,3)-s,F(1))
    x=tuple(dot(r,y)/2 for r in M[i])
    return dot(N[j][0],x)/4
def height_map(l):
    return step(l,F(0)),step(l,F(1))-step(l,F(0))
def raw(m,letters):
    prime=next(i for i in range(2,m+1) if m%i==0)
    def table(e):
        d=defaultdict(list)
        for x in range(1,m):
            v=sum(pow(x,j,m) for j in range(e+1))%m
            if gcd(v*x,m)==1:
                d[v].append(x)
        return d
    p2,p4,p6=[table(e) for e in (2,4,6)]
    y1=[x for xs in p4.values() for x in xs if prime!=3 or x%3==1]
    y3=[x for xs in p6.values() for x in xs if prime!=3 or x%3==1]
    edges={l:set() for l in letters}
    for i in range(3):
        ls=[l for l in letters if l[0]==i]
        if not ls:
            continue
        for y in product(y1,y1,y3):
            vals=[prod(x**k for x,k in zip(y,r))%m for r in M[i]]
            for a,b,c,d in product(*(p2.get(v,()) for v in vals)):
                if prime==5 and any(t%5!=1 for t in (a,b,c,d)):
                    continue
                if prime==7 and any(t%7!=1 for t in (c,d)):
                    continue
                if not p6.get(c*d%m):
                    continue
                u=a*a%m
                v=b*b%m
                z=a*b%m
                pairs=[(d,u*v*c),(u*v*c,d),(u*c,v*d),(u*d,v*c),(v*c,u*d),(v*d,u*c),(z*c,z*d),(z*d,z*c)]
                for l in ls:
                    r,s=pairs[l[1]]
                    for prev in product(p4.get(r%m,()),p4.get(s%m,()),p6[c*d%m]):
                        edges[l].add((prev,y))
    return edges
def trim(edges):
    rounds=0
    while True:
        src={u for e in edges.values() for u,v in e}
        dst={v for e in edges.values() for u,v in e}
        new={l:{(u,v) for u,v in e if u in dst and v in src} for l,e in edges.items() if e}
        new={l:e for l,e in new.items() if e}
        if new==edges:
            return new,rounds
        rounds+=1
        edges=new
def summarize(g):
    return sum(len(e) for e in g.values()),len({u for e in g.values() for u,v in e}),[10*i+j for i,j in g]
if __name__=="__main__":
    for l in letters:
        print(l,*height_map(l),step(l,F(1)),step(l,F(5,3)))
    for m in [7,11,13,19,17,4,8,9,25,27]:
        g,s=trim(raw(m,letters))
        print("mod",m,s,summarize(g),flush=True)
        if m==7:
            print(g)
