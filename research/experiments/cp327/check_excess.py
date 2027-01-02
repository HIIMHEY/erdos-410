"""Finite arithmetic controls. Python 3.12.13, standard library, assertions on."""
from fractions import Fraction as F
from itertools import product, combinations
from math import isqrt, gcd
import sys


def exponents():
    # Coordinates of exponents of H, s, Y, Q, D in each incidence bound.
    first = (0, 1, 1, -1, 1)
    row = (1, 0, 0, 1, -2)
    pair = (F(1,2), F(1,2), 0, F(2,3), F(-1,2))

    def mix(x, y, t):
        return tuple(t*a+(1-t)*b for a,b in zip(x,y))

    large = mix(first, row, F(2,3))
    small = mix(first, pair, F(1,3))
    assert large[3] < 0 < small[3]
    for m in [large, small]:
        assert m[:2] == (F(1,3), F(2,3)) and m[4] == 0
        assert m[2] + F(3,4)*m[3] == F(5,12)
    assert F(1,3)+F(2,3)*F(3,8)+F(5,12) == 1
    assert F(8,11)*2-1 == F(8,11)*F(5,8)
    # No strict saving from the three exponents at this common point.
    vertex = (1,F(3,8),1,F(3,4),F(3,8))
    for m in (first, row, pair):
        assert sum(a*b for a,b in zip(m,vertex)) == 1
    print("interpolation: exact crossover Q=Y^(3/4), s=H^(3/8) at Y=H")


def crt_counts():
    primes = [q for q in range(3,98) if all(q%i for i in range(2,isqrt(q)+1))]
    count = 0
    for q,r in combinations(primes,2):
        if r >= 2*q:
            continue
        for h in range(2,gcd(q-1,r-1)+1):
            if (q-1)%h or (r-1)%h:
                continue
            s = [x for x in range(1,q) if pow(x,h,q)==1]
            t = [x for x in range(1,r) if pow(x,h,r)==1]
            assert len(s)==len(t)==h
            z = {(x*r*pow(r,-1,q)+y*q*pow(q,-1,r))%(q*r) for x,y in product(s,t)}
            assert len(z)==h*h
            assert z == {a for a in range(1,q*r) if pow(a,h,q*r)==1}
            for Y in [q-1,r,3*q, q*r+q//2, 2*q*r+3]:
                a = sum(pow(x,h,q*r)==1 for x in range(1,Y+1))
                assert a == sum((Y-x)//(q*r)+1 for x in z if x<=Y)
            count += 1
    print("comparable odd prime pairs through 97 and common orders >1:", count)


def local_controls():
    rows = columns = 0
    for B in range(1,7):
        for a,b,c,w in product(range(10),repeat=4):
            raw = a+b+c+w
            for gain in range(min(raw,2)+1):
                m = raw-gain
                A = max(0,m-B)
                retained = [f for f in (a,b,c) if f>B]
                D = A+gain-sum(f-B for f in retained)
                assert D>=0
                if m>=2*B:
                    W = raw-sum(retained)
                    assert W<=2*D and max(0,len(retained)-1)*B<=D
                    assert raw-a <= 2*(A+gain-max(0,a-B))
                    if retained:
                        assert D==W+B*(len(retained)-1)
                    if m<=4*B and max(a,b,c)*5<=4*m:
                        assert m<=5*D
                rows += 1
        for f,g in product(range(51),repeat=2):
            J=max(0,f+g-B)-max(0,f-B)
            assert 0<=J<=g and (J==0 or f+g>B)
            columns += 1
    # If two designated edges were allowed, excess could be created from two half columns.
    B=8
    assert max(0,6+6-B)-2*max(0,6-B)==4
    print("outgoing identities",rows,"incoming identities",columns,
          "two-predecessor obstruction verified")


if __name__=="__main__":
    assert __debug__
    print("Python", ".".join(map(str,sys.version_info[:3])))
    exponents()
    crt_counts()
    local_controls()
    print("CP327 exact controls passed")
