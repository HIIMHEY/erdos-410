"""CP328. Deterministic finite controls using only integers and fractions."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod

def prime(p):
    return p > 1 and all(p % j for j in range(2, isqrt(p) + 1))

@cache
def factors(n):
    return [p for p in range(2, n + 1) if n % p == 0 and prime(p)]

@cache
def phi(n):
    return sum(gcd(i, n) == 1 for i in range(1, n + 1))

def mu(n):
    return (-1)**len(factors(n)) if prod(factors(n)) == n else 0

@cache
def roots(q, h):
    return tuple(x for x in range(1, q) if pow(x, h, q) == 1 and
                 all(pow(x, h // p, q) != 1 for p in factors(h)))

def moment():
    # The coefficient of z^j is indexed by j mod q. At a primitive
    # q-th root, a constant vector across all residue classes vanishes.
    cells = 0
    for q in range(3, 26):
        if not prime(q):
            continue
        units = range(1, q)
        inv = {x: pow(x, -1, q) for x in units}
        sums = Counter(((x+y) % q, (inv[x]+inv[y]) % q) for x in units for y in units)
        count = sum(m*m for m in sums.values())
        assert count == (q-1)*(3*q-6)
        assert count <= 3*(q-1)**2
        vector = Counter()
        for a in range(q):
            for c in range(q):
                phases = [(a*x+c*inv[x]) % q for x in units]
                if a*c:
                    assert Counter(phases) == Counter((x+a*c*inv[x]) % q for x in units)
                dif = Counter((i-j) % q for i in phases for j in phases)
                for i, v in dif.items():
                    for j, w in dif.items():
                        vector[(i+j) % q] += v*w
                cells += 1
        assert len({vector[t] for t in units}) == 1
        assert vector[0]-vector[1] == count*q*q
    print("complete Kloosterman moment: (q,a,c) cells", cells)

@cache
def weights(h, z):
    divs = [n for n in range(1, z+1) if gcd(h,n) == 1 and mu(n)]
    G = sum(F(1, phi(n)) for n in divs)
    lam = {d: mu(d)*d*sum(F(1, phi(n)) for n in divs if n % d == 0)/G for d in divs}
    assert lam[1] == 1 and all(abs(lam[d]) <= d for d in divs)
    assert G*h/phi(h) >= sum(F(1, n) for n in range(1, z+1))
    for j in divs:
        assert sum(lam[d]/d for d in divs if d % j == 0) == F(mu(j), phi(j))/G
    assert sum(lam[d]*lam[e]/lcm(d,e) for d in divs for e in divs) == 1/G
    return lam

def sieve():
    for h in range(1, 37):
        for z in range(1, 34):
            weights(h, z)
    print("sieve denominators and quadratic forms", 36*33)
    # Use larger supports than the asymptotic choice, to get actual
    # composite terms and exercise deletion of the zero residue.
    cells = removed = 0
    for Q in (48, 84, 120):
        for q in range(Q//2+1, Q+1):
            if not prime(q):
                continue
            for h in range(2, 13):
                if (q-1) % h:
                    continue
                D = roots(q,h)
                assert len(D) == phi(h)
                lam = weights(h, 11)
                terms = [r for r in range(Q//2+1, Q+1) if (r-1) % h == 0]
                for t in (1, 2, q-1):
                    direct, expanded = Counter(), Counter()
                    for r in terms:
                        if r % q == 0:
                            removed += 1
                            continue
                        val = sum(lam[d] for d in lam if r % d == 0)**2
                        assert val >= int(prime(r))
                        for x in D:
                            for y in D:
                                direct[(t*(x-y)*pow(r,-1,q)) % q] += val
                    for d in lam:
                        for e in lam:
                            m = lcm(d,e)
                            step = h*m
                            start = m*pow(m,-1,h)
                            assert gcd(step,q) == 1
                            start += ((Q//2-start)//step+1)*step
                            seq = list(range(start,Q+1,step))
                            assert seq == [r for r in terms if r % m == 0]
                            assert len(seq) <= q
                            seq = [r for r in seq if r % q]
                            assert abs(len(seq)-F(Q,2*step)) <= 2
                            for r in seq:
                                for x in D:
                                    for y in D:
                                        expanded[(t*(x-y)*pow(r,-1,q)) % q] += lam[d]*lam[e]
                    assert direct == expanded
                    cells += 1
    print("reciprocal sieve expansions", cells, "zero residues excluded", removed)

def pair():
    cells = count = 0
    for Q in (32, 64, 96, 128, 192):
        primes = [q for q in range(Q//2+1, Q+1) if prime(q)]
        for q,r in combinations(primes, 2):
            m = q*r
            for h in range(2, min(20,gcd(q-1,r-1))+1):
                if gcd(q-1,r-1) % h:
                    continue
                X,Y = roots(q,h), roots(r,h)
                true = [x for x in range(m) if x % q in X and x % r in Y]
                assert len(true) == phi(h)**2
                for T0 in (2, 3, 5):
                    P = Q*Q//(100*T0)
                    T = Q*Q//(100*P)
                    assert 1 <= T < min(q,r) and 25*T*P <= m
                    # Expand T^2 W directly, then by the two CRT factors.
                    lhs = Counter(((i-j)*x) % m for x in true for i in range(T) for j in range(T))
                    rhs = Counter()
                    for t in range(1-T,T):
                        for x in X:
                            for y in Y:
                                u = (t*pow(r,-1,q)*x*r + t*pow(q,-1,r)*y*q) % m
                                rhs[u] += T-abs(t)
                    assert lhs == rhs
                    assert sum(lhs.values()) == T*T*phi(h)**2
                    assert rhs[0] == T*phi(h)**2
                    count += sum(x <= P for x in true)
                    cells += 1
    print("positive kernel CRT cells", cells, "actual hits in [1,P]", count)
    # CP322's witness to the old center uses unequal interval endpoints.
    for k in range(1, 9):
        M = 91*k
        classes = [x for x in range(91) if x % 7 in roots(7,3) and x % 13 in roots(13,3)]
        u = Counter(x % 91 for x in range(1,2*M+1))
        v = Counter(x % 91 for x in range(1-M,M+1))
        value = sum(F(u[i]*v[(x-i)%91],M) for x in classes for i in u)
        assert value == 16*k and value != 8*k
    print("old center counterexample, k=1..8: 16k, not 8k")

def weights_and_balance():
    # Exhaust all assignments of the three E bands at the indicated primes.
    ps = (3,5,7,11,13)
    hs = [(h, factors(h)) for h in range(3,1001,2) if set(factors(h)) <= set(ps)]
    for code in range(3**len(ps)):
        level = {p: code//3**i % 3 for i,p in enumerate(ps)}
        groups = [[],[],[],[]]
        for h,fs in hs:
            levels = [level[p] for p in fs]
            flags = [len(fs)==1 and max(levels)==0, len(fs)>1 and max(levels)==0,
                     max(levels)>0 and min(levels)<2, min(levels)==2]
            assert sum(flags) == 1
            groups[flags.index(True)].append(h)
        for h in groups[3]:
            m = h//max(factors(h))
            assert all(level[p] == 2 for p in factors(m))
            assert F(h,phi(h)) <= prod(F(p,p-1) for p in ps if level[p]==2)
        assert sum(F(h,phi(h))**2 for h in groups[2]) <= sum(
            4*sum(F(i,phi(i))**2 for i in range(1,1000//p+1)) for p in ps if level[p])
    print("order partitions", 3**len(ps), "orders per partition", len(hs))
    assert F(3,4)+F(4,40) < 1
    assert F(1,8)-F(4,100) == F(17,200)
    assert 6-512*F(17,200) < -30
    cells = 0
    for A in (101, 1024, 10000):
        for delta in (F(1,4),F(1,10),F(1,101)):
            for rho in (delta, 2*delta, F(1,2), F(1)):
                for zroot in (F(1),F(1,2),F(2,7),F(1,101)):
                    z = zroot**3
                    D = A*rho*zroot**2/delta**2
                    y = (A*z/delta)**2
                    assert D*delta**2/(A*rho) == zroot**2
                    assert y*rho/(A*D) == zroot**4
                    cells += 1
    print("rational balance cells", cells, "tail exponent", 6-512*F(17,200))

if __name__ == "__main__":
    moment()
    sieve()
    pair()
    weights_and_balance()
