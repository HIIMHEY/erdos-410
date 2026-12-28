"""Exact checks on the cp256 local denominator argument, including signs."""
import sys,json
from itertools import combinations,product
from math import prod,gcd
from fractions import Fraction as F
from sympy import primerange
P=list(primerange(7,20000))
count=0
cert=0
tests=0
example=None
for q in primerange(7,300):
    if q%3!=1:continue
    donors=[p for p in P if (p*p+p+1)%q==0][:9]
    for group in combinations(donors,4):
        signs=[1 if (p-group[0])%q==0 else -1 for p in group]
        X=[s*(2*p+1) for p,s in zip(group,signs)]
        assert all((v-X[0])%(2*q)==0 and gcd(v,2*q)==1 for v in X)
        small=[prod(abs((v-u)//(2*q)) for u in X if u!=v) for v in X]
        count+=1
        if not all(2*t<abs(v) for t,v in zip(small,X)):continue
        cert+=1
        for a,b,c in product(range(-2,3),repeat=3):
            d=-a-b-c
            if not(a or b or c) or abs(d)>2:continue
            assert sum(F(m,v) for m,v in zip((a,b,c,d),X))!=0
            tests+=1
        if example is None and len(set(signs))==2:example=[q,group,X,small]
assert cert and example
# On a near patch |log p/w - log q/v|<1 with v=3 or 6 and w/v=4/3.
# |X|>=2 exp(w*x-w) and |(X-X')/(2q)|<=3 exp((w-v)*x+w).
# 54*2^100 exp(4w) < exp((3v-2w)*x) suffices for T=2^100.
for w,v in [(4,3),(8,6)]:
    assert 54*2**100*3**(4*w)<2**((3*v-2*w)*200)
# Lower bound on log2 of the box fibre and upper bound per projected coordinate.
assert 100*F(119,10)-102*8>3*101
print(json.dumps(dict(python=sys.version,groups=count,passing=cert,relations=tests,
    example=example),indent=2))
