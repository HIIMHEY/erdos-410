"""CP329 exact controls. Standard library, no floating arithmetic."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod

def primes(n):
    return [p for p in range(2,n+1) if all(p % j for j in range(2,isqrt(p)+1))]

@cache
def divisors(h):
    return tuple(i for i in range(1,h+1) if h % i == 0)

@cache
def mu(n):
    ps = [p for p in primes(n) if n % p == 0]
    return (-1)**len(ps) if prod(ps) == n else 0

@cache
def subgroup(q,d):
    return tuple(i for i in range(1,q) if pow(i,d,q) == 1)

@cache
def exact(q,h):
    return tuple(i for i in subgroup(q,h)
                 if all(pow(i,d,q) != 1 for d in divisors(h) if d < h))

def coset_moments():
    cells = upper = 0
    for q in primes(71)[1:]:
        for d in divisors(q-1):
            H = subgroup(q,d)
            assert len(H) == d
            classes = {pow(i,d,q) for i in range(1,q)}
            assert len(classes)*d == q-1
            for i in range(1,q):
                assert sum(mu(d//j) for j in divisors(d) if i in subgroup(q,j)) == (i in exact(q,d))
            dif = Counter((x-y) % q for x in H for y in H)
            energy = sum(m*m for m in dif.values())
            # Orthogonality, with zero frequency removed explicitly.
            second = F(q*d-d*d,d)
            fourth = F(q*energy-d**4,d)
            assert 0 <= second <= q and fourth >= 0
            if d**3 > q**2:
                assert fourth <= q*second <= q**2
                upper += 1
            for c in classes:
                reps = [x for x in range(1,q) if pow(x,d,q)==c]
                assert len(reps) == d
                assert all(sorted(x*i % q for i in H) == reps for x in reps)
            cells += 1
    print("subgroup and exact-order cells",cells,"above q^(2/3)",upper)

def triangle(J):
    return {j:J-abs(j) for j in range(1-J,J)}

def dual():
    # Unnormalized kernels |sum e(jx)|^2. Test the product transform by
    # direct group-ring sums (no integration approximations). For y != 0
    # and g=x/y the exponent is (j*g+k)*y.
    tests = cells = 0
    for q in primes(31)[1:]:
        for J,K in ((1,1),(2,3),(3,2),(3,3),(4,5),(5,5)):
            if max(J,K) >= q:
                continue
            a,b = triangle(J),triangle(K)
            by_ratio = {}
            for g in range(1,q):
                vec=Counter()
                for j,w in a.items():
                    for k,z in b.items():
                        for y in range(1,q):
                            vec[((j*g+k)*y)%q] += w*z
                assert len({vec[i] for i in range(1,q)}) == 1
                by_ratio[g] = vec[0]-vec[1]
                cells += 1
            for d in divisors(q-1):
                n,dual_n = Counter(),Counter()
                for g,v in by_ratio.items():
                    n[pow(g,d,q)] += v
                for j,w in a.items():
                    for k,z in b.items():
                        if j*k:
                            dual_n[pow(-k*pow(j,-1,q),d,q)] += w*z
                assert sum(n.values()) == (q*J-J**2)*(q*K-K**2)
                for c in n:
                    assert n[c] == q*dual_n[c] + d*(q*J*K-J**2*K**2)
                    assert n[c] >= 0
                count=(q-1)//d
                var=lambda t: sum(v*v for v in t.values())-F(sum(t.values())**2,count)
                assert var(n)==q*q*var(dual_n)
                tests += 1
    print("completed product vectors",cells,"coset variance identities",tests)

def pairs():
    cells = hits = singular = shifted = 0
    for Q in (18,32,54,84):
        ps = [q for q in primes(Q) if q*2 > Q]
        for q,r in combinations(ps,2):
            mod=q*r
            for h in divisors(gcd(q-1,r-1)):
                if h==1:
                    continue
                D=1 << (h.bit_length()-1)
                m=(r-q)//h
                assert r-q==m*h and 1<=m<=(Q+D-1)//D
                X,Y=exact(q,h),exact(r,h)
                for v in (1,2,5):
                    if gcd(v,mod)!=1:
                        continue
                    a=(q+h+r) % v
                    # List every CRT class first. Then independently count
                    # original integers for complete and partial periods.
                    classes = Counter(((x*pow(r,-1,q)*r+y*pow(q,-1,r)*q-a)*pow(v,-1,mod))%mod
                                      for x in X for y in Y)
                    assert len(classes)==len(X)*len(Y)
                    for t in (1,2,q,r,mod//2):
                        lhs=Counter(t*j % mod for j in classes)
                        rhs=Counter((r*t*(x-a)*pow(v*h*m,-1,q)-q*t*(y-a)*pow(v*h*m,-1,r))%mod
                                    for x in X for y in Y)
                        assert lhs==rhs
                        singular+=int(t%q==0 or t%r==0)
                        cells+=1
                    for limit in (1,2*v+1,mod//3,2*v*mod+7):
                        first=(1-a+v-1)//v
                        last=(limit-a)//v
                        true=sum(i%q in X and i%r in Y for i in range(a+first*v,limit+1,v))
                        from_crt=sum((last-x)//mod-(first-1-x)//mod for x in classes)
                        assert true==from_crt
                        assert abs(F(last-first+1)-F(limit,v))<=1
                        hits += true
                        shifted += 1
    print("CRT frequency vectors",cells,"singular",singular,"progressions",shifted,"hits",hits)

def balances():
    # Exponents of L,s,Q,D,Y in both interpolation formulae.
    def mix(a,b,r):
        return tuple(r*x+(1-r)*y for x,y in zip(a,b))
    first=(0,1,-1,1,1)
    left=(F(1,2),F(1,2),F(1,2),F(-1,2),0)
    right=(F(1,2),F(3,8),F(1,8),F(-1,4),F(1,4))
    assert mix(first,left,F(1,3))==(F(1,3),F(2,3),0,0,F(1,3))
    assert mix(first,right,F(1,5))==(F(2,5),F(1,2),F(-1,10),0,F(2,5))
    trials = 0
    for Q in (10009,20011,45971):
        for M in range(1, Q//100+1):
            for T in range(1,Q//100+1):
                if T*M<=Q:
                    continue
                J,K=Q//(100*T),Q//(100*M)
                assert J*K<=Q and J*T*100<=Q and K*M*100<=Q
                assert 40000*J*K*T*M>=Q*Q
                trials+=1
    assert trials>0 and F(6,100)<F(1,2)
    assert F(1,2)+F(1,2)==1
    print("dual length cells",trials,"interpolation weights",F(1,3),F(1,5))

if __name__=="__main__":
    coset_moments()
    dual()
    pairs()
    balances()
