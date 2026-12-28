"""Exact algebra, finite arithmetic examples and constants for cp255."""
import json,sys
from fractions import Fraction as R
import sympy as sy
x,w=sy.symbols('x w')
F=lambda t:t*t+t+1
G=lambda t:t**4+t**3+t**2+t+1
J=sy.div(F(G(x)),F(x-1),x)
assert J[1]==0
assert sy.rem(G(w+1)-w,F(w),w)==0
assert sy.cancel(sy.diff(G(x),x)*F(x-1)/F(G(x)))==sy.cancel(sy.diff(G(x),x)/J[0])
assert sy.expand(J[0]-x**6).is_polynomial(x)
assert all(a>=0 for a in sy.Poly(J[0]-x**6,x).all_coeffs())
examples=[]
for p in sy.primerange(7,500):
    q=int(G(p))
    if p%3!=1 or not sy.isprime(q):continue
    p=int(p)
    assert int(F(q))%int(F(p-1))==0
    assert int(F(q))%3!=0
    assert (q-(p-1))%F(p-1)==0
    examples.append([p,q,int(F(p-1)),int(J[0].subs(x,p))])
assert examples
# Rank loss d/r <= log(12)/log(1/delta), delta<=10/Y^3.
Y=10**100
assert 12**200*10<Y**3
assert (R(1,25)-R(1,200))/2-R(1,200) > R(1,100)
assert R(5,4)-R(5,4)*R(1,25)==R(6,5)
assert 6**8*5>5**8*16
# A clean count-only extreme with V prime quartic rows and A=B.
# Each block has a degree-1 vertex and a degree-3 vertex bearing a loop.
# Binary-valued prime data are not asserted.
assert 2*2==1+3
print(json.dumps(dict(python=sys.version,sympy=sy.__version__,cofactor=str(J[0]),
    quartic_prime_examples=examples,threshold_digits=len(str(Y))-1,
    jacobian_fraction=">1/100",count_example=dict(B=2,V=1,A=2,R=3)),indent=2))
