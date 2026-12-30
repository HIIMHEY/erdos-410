"""Check the cyclotomic determinant and small capacity budgets exactly."""
from itertools import combinations, permutations, product
from math import prod, isqrt
from fractions import Fraction as F

def primes(N):
    return (n for n in range(2,N+1) if all(n%r for r in range(2,isqrt(n)+1)))
def step(x):
    return (*x[1:],-sum(x))
def det(M):
    return sum((-1)**sum(i>j for i,j in combinations(s,2))*prod(M[i][s[i]] for i in range(4)) for s in permutations(range(4)))
def fourth(q):
    a=next(pow(n,(q-1)//5,q) for n in range(2,q) if pow(n,(q-1)//5,q)!=1)
    return [pow(a,j,q) for j in range(1,5)]
def check():
    active=0
    tests=0
    for q in primes(20000):
        if q%5!=1:
            continue
        roots=fourth(q)
        even=lambda a:a if a%2==0 else a-q
        for omit in range(4):
            u=[even(a) for a in roots]
            u[omit]=-1-sum(u[:omit]+u[omit+1:])
            assert u[omit]%q==roots[omit]
            D=max(abs(x) for j,x in enumerate(u) if j!=omit)
            M=[(1,*u[:3])]
            for _ in range(3):
                M.append(step(M[-1]))
            assert all(abs(x)<=1+3*D for v in M for x in v)
            assert all((b-roots[0]*a)%q==0 for v,w in zip(M,M[1:]) for a,b in zip(v,w))
            n=det(M)
            assert n!=0 and n%q**3==0
            assert abs(n)<=16*(1+3*D)**4
            assert (8*D)**4>=q**3
            tests+=1
            active+=int(10*D<q)
    print("fifth-root subsets",tests,"with all three within one tenth",active)
def budget():
    # D_t is the squared displacement in p^(-1/4). For a far copy it bounds
    # the larger reciprocal weight. For |p/q-1|<1/100 use derivative 1/5.
    assert F(1,4)**4*F(100,101)**5>F(1,5)**4
    assert F(1,8)**2*F(1,5)**2==F(1,1600)
    # Each possible all-near partition at a 6 must use three distinct quartics.
    good=[]
    for two,a,b,c in product(range(2),range(4),range(4),range(4)):
        if two+a+b+c!=6 or not(a>=b>=c) or b>1:
            continue
        good.append((two,a,b,c))
    assert good==[(1,3,1,1)]
    print("all-near six partitions",good)
    # three-step elimination coefficients, with a deliberately coarse common C
    t=10**8
    # W6' <= t D, W4' <= t(D+W6), W2' <= t(D+W6+W4)
    assert 3*t+3*t**2+t**3<2*t**3
    assert (1+t+t**2)*(2*t**4+t)<4*t**6
    print("three-step comparison <= 4 C^6 with C",t)
if __name__=="__main__":
    check()
    budget()
