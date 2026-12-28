"""Exact arithmetic for cp252. Run from erdos-410 with the pinned python -I -B."""
import json
import sys
from fractions import Fraction as F
from itertools import product
from math import comb, gcd, isqrt

digits = (959, 989)
def step(r, a):
    u,w,v = r
    assert 4*u+4*w+12*v == 176
    x,y,z = (2*u+w+5*v)/2,(u+2*w+7*v)/2,(u+w)/1608
    assert 2*x+2*y+1608*z == 176
    U,W,V = (x+y+a*z)/4, (x+(1521-a)*z)/4, (y+87*z)/12
    assert 4*U+4*W+12*V == 176
    return (U,W,V),x-U-W,x-3*W

vertices = [tuple(F(176*(i==j),d) for j,d in enumerate((4,4,12))) for i in range(3)]
bounds = {}
for a,b in product(digits, repeat=2):
    margins = [step(step(r,b)[0],a)[1] for r in vertices]
    assert min(margins)>F(2,5)
    bounds[f"{a},{b}"] = list(map(str,margins))
rect = {}
for a in digits:
    corners = []
    for i,j in product((228,232),(29,31)):
        u,v = F(i,10),F(j,10)
        (U,W,V),m,n = step((u,44-u-3*v,v),a)
        assert 228<=10*U<=232 and 29<=10*V<=31
        corners.append((m,n))
    rect[a] = [str(min(col)) for col in zip(*corners)]
assert 1608*3*F(2,5)/176 > 9
assert all(sum(r**i for i in range(5))%25!=0 for r in range(25))
mod = {}
for ell in (5,13):
    mod[ell]=[(x,y) for x,y in product(range(1,ell),repeat=2)
              if (x*y**5-3)%ell==0 and (x**3*y**7-101)%ell==0]
    assert not mod[ell]
# Leading mass recurrence for SWITCH2 at total 24, r2=v, r1=6-3v.
def sw2(v,a):
    u=6-3*v
    x=(u+5*v)/2
    y=(3*u+7*v)/100
    U,W=(x+a*y)/4,(x+(100-a)*y)/12
    assert 4*U+12*W == 24
    return W
sw2_intervals = {a:[str(sw2(v,a)) for v in (F(9,10),F(11,10))] for a in (48,52)}
# Independent pressure test on all common odd prime powers from odd primes <= 2000.
def isprime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
ps = [p for p in range(3,2001,2) if isprime(p)]
def G(x):
    return sum(x**i for i in range(5))
def powers(n):
    d=3
    while d*d<=n:
        e=1
        while n%d==0:
            e*=d
            n//=d
            if d!=5: yield e
        d+=2
    if n>1 and n!=5: yield n
count=0
best=(F(0),None)
branches=[0]*5
for y in ps:
    for x in ps:
        if x>=y: break
        for m in powers(gcd(G(x),G(y))):
            count+=1
            assert max(x*y,x**3)>2*m and m<3*x*y
            a=next(j for j in range(1,5) if pow(x,j,m)==y%m)
            branches[a]+=1
            if a==3: assert (1+x+x*x+y+x*y)%m==0
            if F(m,x*y)>best[0]: best=F(m,x*y),(x,y,m)
for r in range(1,31):
    assert sum(comb(r,i)**2 for i in range(r+1))==comb(2*r,r)
print(json.dumps(dict(python=sys.version,margins=bounds,rectangle_minima=rect,
    switch2_residues=mod,switch2_intervals=sw2_intervals,
    quartic_cases=count,by_power=branches,max_ratio=[str(best[0]),best[1]]),indent=2))
