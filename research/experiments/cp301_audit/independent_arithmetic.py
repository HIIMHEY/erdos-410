"""Finite controls for the cp301 paper audit, independent of submissions."""

from collections import Counter
from decimal import Decimal as Dec, localcontext
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt, lcm, prod
from flint import arb, ctx, fmpq, fmpq_mat


def primes(n):
    return [x for x in range(2, n+1) if all(x % y for y in range(2, isqrt(x)+1))]


def factors(n):
    return {p for p in primes(n) if n % p == 0}


def divisors(n):
    return [d for d in range(1,n+1) if n % d == 0]


def phi(n):
    return sum(gcd(a,n)==1 for a in range(1,n+1))


def v(n,q):
    j = 0
    while n % q == 0:
        n //= q
        j += 1
    return j


def u(p,d,mod=None):
    if mod is None:
        return (p**d-1)//(p-1) if p != 1 else d
    return sum(pow(p,j,mod) for j in range(d)) % mod


def count_orders():
    counted, odd_square, ramified, lift = 0, 0, 0, 0
    for q in primes(127)[1:]:
        powers_of_x = {x: [pow(x,d,q) for d in range(1,q)] for x in range(1,q)}
        class_size = Counter(values.index(1)+1 for values in powers_of_x.values())
        assert all(class_size[d] == (phi(d) if (q-1) % d == 0 else 0) for d in range(1,q))
        for d in range(2,79):
            d0 = d//q**v(d,q)
            roots = {x for x in range(1,q) if u(x,d0,q)==0}
            assert len(roots)==gcd(d,q-1)-1
            if d < q:
                orders = [h for h in divisors(d) if h > 1 and (q-1) % h == 0]
                # Count unions of every subset by direct residue membership.
                for bits in product((0,1),repeat=len(orders)):
                    chosen = {h for h,bit in zip(orders,bits) if bit}
                    actual = 1 + sum(vals.index(1)+1 in chosen for vals in powers_of_x.values())
                    assert actual == 1 + sum(phi(h) for h in chosen)
                    counted += 1
            if q <= 29:
                root_q2 = [x for x in range(1,q*q) if u(x,d0,q*q)==0]
                assert len(root_q2)==len(roots)
                assert all(x%q != 1 and pow(x,q-1,q*q)==1 for x in root_q2)
                assert all(sum(u(x+j*q,d0,q*q)==0 for j in range(q))==1 for x in roots)
                lift += 1
            for p in primes(73):
                actual = v(u(p,d),q)
                expect = 0 if pow(p,d0,q)!=1 else v(d,q)+v(u(p,d0),q)
                assert actual == expect
                if p != 2 and d % 2 and actual:
                    assert q != p and pow(p,(q-1)//2,q)==1
                    odd_square += 1
                    ramified += (d % q == 0)
    for p in primes(113)[1:]:
        for d in range(2,101):
            assert v(u(p,d),2)==(v(d,2)+v(p+1,2)-1 if d%2==0 else 0)
    print("subset order counts",counted,"q^2 lifts",lift,
          "QR cases",odd_square,"of which q|d",ramified)


def selberg():
    for d, z in [(9,35),(15,37),(21,45),(45,41)]:
        qs = primes(z)
        # Restrict root sifting to q>d for the master setup. A second case
        # places q above max(h) but below the full length d.
        hs = [h for h in divisors(d) if 1<h<=21]
        w = {}
        for q in qs:
            # Use exact orders to form disjoint sets, rather than formula.
            w[q] = 1 + sum(next((j for j in divisors(q-1) if pow(x,j,q)==1)) in hs
                           for x in range(1,q)) if q>max(hs) else 1
        ms = [m for m in range(1,z+1) if all(m%(q*q) for q in qs)]
        def density(m):
            return prod((fmpq(w[q],q) for q in qs if m%q==0),start=fmpq(1))
        mat = fmpq_mat([[density(lcm(i,j)) for j in ms] for i in ms])
        target = fmpq_mat([[int(j==1)] for j in ms])
        col = mat.solve(target)
        weights = col/col[0,0]
        G = sum(prod((fmpq(w[q],q-w[q]) for q in qs if m%q==0),start=fmpq(1))
                for m in ms)
        assert col[0,0]==G
        assert (weights.transpose()*mat*weights)[0,0] == 1/G
        assert all(abs(weights[j,0])<=1 for j in range(len(ms)))
        R = sum(prod(w[q] for q in qs if m%q==0) for m in ms)
        assert R <= z*prod((1+F(w[q],q) for q in qs if w[q]>1),start=F(1))
        q2 = {q for q in qs if w[q]>1}
        q1 = set(qs)-q2
        s1,s2 = [sum(prod((fmpq(w[q],q-w[q]) for q in pool if m%q==0),start=fmpq(1))
                     for m in ms if m<=isqrt(z) and all(m%q for q in set(qs)-pool))
                 for pool in (q1,q2)]
        assert s1*s2<=G
        print("Selberg direct Gram system",d,z,len(ms),"G",G,"nontrivial q",len(q2))
    examined = 0
    for d0 in range(3,250,2):
        ds = divisors(d0)[1:]
        min_avoid = min(len(divisors(d0//p**v(d0,p)))-1 for p in factors(d0))
        for r in range(3,d0+1):
            assert sum(h%r != 0 for h in ds)>=min_avoid
            examined += 1
    print("exceptional conductor pairs",examined)


def analytic_constants():
    ctx.prec = 192
    log = lambda x: arb(x).log()
    e = arb(1).exp()
    assert 4/log(2)<6 and 3*log(2)>2
    assert -33+18*(e-1)<-2
    assert 2*log(500)*(-9*log(500)/22).exp()<1
    assert log(100)-2*log(log(100))>log(100)/3
    assert 11*log(100)**2/100<3
    assert 4/log(arb(3)/2)+1<11
    assert log(33)+log(49)<16
    s=arb(43)
    a=s/log(s+log(16))
    assert 2*a+8*log(a+log(3))<s
    assert (2+8/(a+log(3)))/log(s+log(16))<1
    assert 8 - 8*log(arb(8)/3)+2*log(3)>0
    assert 2*(4*5)/2**3 + 8*(10*2+4)/2**4 < 20
    assert 36*F(15,2)*5==1350 < 1920
    assert F(3,28)>F(1,10)
    for den in range(3,127):
        for num in range(1,(den+1)//2):
            delta=F(num,den)
            k=(5*den+num-1)//num + 2
            assert 1-delta-(k-2)*delta/4 < -F(1,4)
            assert 2*delta/4 + 1-delta -(1-delta/4) == -delta/4
            assert F(1,5*(k+1)) < delta/4
    print("certified logarithmic constants and exact fusion exponents passed")


def moments():
    for k in range(1,7):
        count = sum(all(f[f[j]]==f[j] for j in range(k)) for f in product(range(k),repeat=k))
        assert count == sum(comb(k,r)*r**(k-r) for r in range(1,k+1))<=k**k
        for a in range(251):
            assert (a+1)**k <= comb(a+2**k-1,2**k-1)
    # Compare a direct diagonal/off-diagonal expansion over prime powers
    # with direct incidence, using positive exact integer weights in place
    # of log q to verify the combinatorics.
    ps = primes(460)
    for d in (2,3,4,6,9,12,15,21,30):
        qs = primes(23)[1:]
        pp = [(q,b) for q in qs for b in (1,2,3) if q**b<=23]
        events = {Q: {p for p in ps if u(p,d//Q[0]**v(d,Q[0]),Q[0]**Q[1])==0}
                  for Q in pp}
        direct = sum(sum(q for q,b in pp if p in events[q,b])**3 for p in ps)
        expanded = sum(prod(q for q,b in tup)*len(set.intersection(*(events[Q] for Q in tup)))
                       for tup in product(pp,repeat=3))
        assert direct == expanded
    # Literal lcm display in cp300 line 122 fails at d=6, q=3 and 7:
    # p=23 has order two mod 3 and order three mod 7.
    p,d,q1,q2=23,6,3,7
    assert u(p,d//3,3)==0 and u(p,d,7)==0
    assert u(p,d//3,21)!=0
    print("idempotents, binomial bounds, and moment expansion passed; literal lcm witness",p,d,q1,q2)


A = (2,2,2,2)
B = (4,4,6)
AB1 = ((0,1,1),(1,0,1),(1,2,0),(2,1,4))
AB2 = ((0,1,1),(1,0,1),(1,2,2),(2,1,2))
BA1 = ((2,0,0,1),(0,2,1,0),(0,0,1,1))
BA2 = ((0,1,1,1),(1,0,1,1),(1,1,0,0))


def check_step(shape,rmat,x,y,m):
    return all(u(t,e+1,m)==prod(pow(z,i,m) for z,i in zip(y,row))%m
               for e,t,row in zip(shape,x,rmat))


def fixed(mod,x,y,ab=AB1,ba=BA1):
    return check_step(A,ab,x,y,mod) and check_step(B,ba,y,x,mod)


def local_boundaries():
    states = [((1,)*4,(1,)*3)]
    for m in (2,4,8,16,32,64,128,256,512):
        grown=[]
        for a,b in states:
            for bits in product((0,1),repeat=7):
                aa = tuple(v+m*t for v,t in zip(a,bits[:4]))
                bb = tuple(v+m*t for v,t in zip(b,bits[4:]))
                if fixed(2*m,aa,bb):
                    grown.append((aa,bb))
        states=grown
        assert len(states)==1
        if 2*m==64:
            assert states==[((59,59,17,17),(11,11,31))]
        print("lift modulus",2*m,"ALL fixed points in units",len(states),states[0])
    x7,y7=(3,5,1,1),(5,3,2)
    assert not fixed(7,x7,y7)
    assert fixed(7,x7,y7,ba=(BA1[1],BA1[0],BA1[2]))
    # Independent labelled graph at characteristic 7, including order
    # restrictions on the two receivers of the length-7 row.
    units=tuple(range(1,7))
    ab=[]
    ba=[]
    for xx,yy in product(product(units,repeat=4),product(units,repeat=3)):
        if check_step(A,AB1,xx,yy,7):
            ab.append((xx,yy))
        if xx[2:]==(1,1) and check_step(B,BA1,yy,xx,7):
            ba.append((yy,xx))
    arcs={(0,a,1,b) for a,b in ab}|{(1,a,0,b) for a,b in ba}
    begin=len(arcs)
    while True:
        starts={(s,x) for s,x,_,_ in arcs}
        ends={(s,y) for _,_,s,y in arcs}
        new={arc for arc in arcs if arc[:2] in ends and arc[2:] in starts}
        if new==arcs:
            break
        arcs=new
    print("literal AB1/BA1 mod-7 graph",begin,"->",len(arcs),
          "fixed points",sum((1,b,0,a) in arcs for s,a,_,b in arcs if s==0))
    # At the submitted height, enumerate every matching of equal-exponent
    # A coordinates compatible with the height floor and the ABC inequalities.
    y=(F(43,30),F(37,30),F(1))
    def received(exp, mat, vec):
        return tuple(sum(c*h for c,h in zip(row,vec))/e for e,row in zip(exp,mat))
    x=received(A,AB2,y)
    bc=(((0,0,1,2),(1,2,0,0),(1,0,1,0)),BA2)
    for i,mat in enumerate(bc,1):
        slopes=set()
        for p in permutations(x):
            yp=received(B,mat,p)
            if min(yp)<1:
                continue
            if any(sum((c-1)*v for c,v in zip(row,p) if c)>source
                   for row,source in zip(mat,yp)):
                continue
            slopes.add((yp[0]-yp[1])/(y[0]-y[1]))
        assert slopes==({F(-3,8),F(-1,8),F(1,8),F(3,8)} if i==1 else {F(-1,8),F(1,8)})
        print("BA",i,"slopes across admissible alignments",sorted(slopes))


def real_control():
    wa = tuple(F(t,300) for t in (19,23,34,74))
    wb = tuple(F(t,300) for t in (28,20,18))
    for shape,mat,src,dst in ((A,AB1,wa,wb),(B,BA1,wb,wa)):
        assert sum(e*w for e,w in zip(shape,src))==1
        assert len(src)==len(set(src))
        for e,row,w in zip(shape,mat,src):
            assert gcd(*row)==1 and sum(k>0 for k in row)>=2
            assert sum(k*v for k,v in zip(row,dst))==e*w
    with localcontext() as ctxt:
        ctxt.prec=90
        H0=Dec(1500)
        # Work in log p, without normalization or Newton differentiation.
        def dec(r):
            return Dec(r.numerator)/r.denominator
        cur=tuple(H0*dec(w) for w in wa)
        resid=Dec(0)
        for t in reversed(range(200)):
            a,mat=(A,AB1) if t%2==0 else (B,BA1)
            nex=[]
            for e,row in zip(a,mat):
                target=sum(k*v for k,v in zip(row,cur))
                v=target/e
                for _ in range(4):
                    z=(-v).exp()
                    v=(target-sum(z**j for j in range(e+1)).ln())/e
                resid=max(resid,abs(e*v+sum((-j*v).exp() for j in range(e+1)).ln()-target))
                nex.append(v)
            cur=tuple(nex)
        assert resid < Dec("1e-82")
        print("independent 200-step real residual",resid)


if __name__ == "__main__":
    count_orders()
    selberg()
    analytic_constants()
    moments()
    local_boundaries()
    real_control()
