# cp030 — Short multiplicative orders and changing sources on true orbits

**Paper results, solver work, 5–6 December 2026.** The reciprocal sum of prime labels admitting a two-edge self-return through multiplicative orders 2,3,4,6 is finite. In a different direction an explicit construction makes an arbitrarily large set of marked odd prime powers present at three genuine consecutive vertices, while every two-edge path from a marked source to a marked final recipient is absent. Both statements concern actual divisor-sum factors. Neither controls their frequency along one fixed infinite orbit.

## What constitutes a return

At time j an edge p→q means p divides a_j and q divides σ(p^e) for the exact e=v_p(a_j). In particular q≠p. On the next step use the **total** exponent of q in a_(j+1), including any other contributing factors. A path means these two divisibilities occur; two distinct prime occurrences arriving at the same q do not remain independent after they fuse. Merely finding the label p at j and j+2 does not supply a path p→q→p.

## A global restriction on a class of two-edge paths

Let D={2,3,4,6}. The set of primes p for which there exists another prime q with both ord_q(p) and ord_p(q) in D has convergent sum of reciprocals. This arithmetic set contains every actual two-edge self-return with those two orders, regardless of the exponents or orbit. Thus the weight of labels using such paths is bounded in each window, and the contribution of those labels above Y tends uniformly to zero as Y→∞. It does not bound the weight of other labels in the same states.

The cyclotomic factors for these four orders are X+1 and X²+aX+1 for a∈{1,0,−1}. Neither prime can be 2 since the unit group modulo 2 has order 1. If the two factors are linear, the larger odd prime would have to divide the smaller plus one, an even integer strictly below that larger prime. In a mixed case write q|p+1, p|q²+bq+1. Put p=kq−1 and (q²+bq+1)/p=lq−1; here k≥2 is even and l≥1. Then (kl−1)q=k+l+b. If l≥2 the right side divided by kl−1 is at most 5/3. If l=1 the parity of the quotient forces b=0, and q=(k+1)/(k−1) leaves only q=3,k=2,p=5. This is a finite exception.

For the quadratic pairs it suffices to study all positive integer solutions

    y | x²+a x+1,     x | y²+b y+1,     a,b∈{−1,0,1}.

They are coprime, and K=(x²+y²+a x+b y+1)/(xy) is integral. Replace y by y'=(x²+a x+1)/y=Kx−b−y, a positive integer. The same quadratic identity in y' gives both divisibilities and the unchanged K. The mutation in x is symmetric with coefficients interchanged. If y>x≥2 then y'≤(x²+x+1)/(x+1)<x+1; equality y'=x would imply x|1 and is excluded. Mutating the larger coordinate therefore descends strictly until a coordinate is 1. At x=1 the other coordinate is a positive divisor of 2+a∈{1,2,3}, hence equals 1 or 2+a. Either gives K=3+a+b; likewise at y=1. This determines K everywhere.

- When K≥3, every pair can be generated from the finitely many seeds by the two involutions. Away from seeds the downward mutation is unique; mutating the smaller coordinate replaces x<y by Ky−a−x≥2y, or its symmetric version. Hence the solution graph consists outside the finite seed region of finitely many rays with doubling maximum. Both coordinates on such a ray are consecutive terms of a geometrically growing sequence. Their reciprocal sums converge. In particular the σ_(2,2) case a=b=1 is the classical quasisolution descent. [Zelinsky, sections on σ_(2,2) pairs](https://math.colgate.edu/~integers/v115/v115.pdf)
- If K=2 then (a,b) is (−1,0) or (0,−1). In the first case (x−y)²=x−1. Both coordinates therefore have the forms d²+1 and d²+1±d. Their reciprocal sums over d≥1 converge. Interchanging x,y gives the other case. If K=1, then a=b=−1 and the equation reduces to (x−1)²+(y−1)²−(x−1)(y−1)=0, forcing x=y=1.

This exhausts the four orders. As a corollary, all actual self-return paths whose two source exponents belong to {1,2,3,5} have reciprocal-summable labels. Indeed each relevant order divides e+1∈{2,3,4,6}, unless it is 1 (also a divisor). At order 1, the recipient prime must divide e+1, so it is 2 or 3. The other label then divides one of the finitely many σ(2^e) or σ(3^e) with e in that fixed set. The main theorem permits arbitrarily large exponents when its two order conditions hold.

## Switched sources can account for an arbitrarily large actual returning weight

Fix r≥1, Y≥3, and any nonempty set P of odd primes ≤Y. Put M=∏_(p∈P)p. There is an integer n>1 with

1. M^r dividing **each** of n, σ(n), σ²(n);
2. no two-edge path p→q→p' for **any** p,p'∈P in these three vertices;
3. log n = O_r(Y²).

Here is a construction. Write X=σ(M^(2r)), which is odd. Let J be the set of odd primes dividing XM. Choose a prime Q≡−1 mod M^r, and Q≡1 mod every prime of J outside P and every prime ≤Y outside P (including 2). The class is reduced and compatible. These prescriptions exclude every element of J and all primes ≤Y. Linnik's theorem gives log Q=O_r(Y): log M=O(Y) by Chebyshev, log X=O_r(Y) by the product formula, and the additional primorial also has log O(Y). [Linnik's least-prime theorem](https://www.mathnet.ru/eng/sm6196)

Choose an odd prime ℓ larger than max(Y, r+1, 2+max_(q∈J) v_q(X)). Bertrand's postulate allows ℓ=O_r(Y). For each q∈J let b_q=ℓ−1−v_q(X)≥1. Choose an odd prime u by the reduced CRT prescriptions

    u ≡ q^(b_q)−1 mod q^(b_q+1) for every q∈J,
    u ≡ Q−1 mod Q².

Then v_q(u+1)=b_q for every q∈J, v_Q(u+1)=1, and u is distinct from every prime of M. Put n=M^(2r)u. The logarithm of the second modulus is O(log Q+ℓ log(rad(XM)))=O_r(Y²). Linnik again gives the asserted initial height.

The middle state is exactly X(u+1) with all J-labels at exact valuation ℓ−1 and Q at exact valuation 1. Thus M^r divides the middle. For every q∈J, σ(q^(ℓ−1))=Φ_ℓ(q) has no divisor p≤Y: if p|q the value is 1 mod p; if q≡1 mod p it equals ℓ mod p; in every other case divisibility would require order ℓ dividing p−1, impossible since ℓ>Y. Every middle label emitted by an initial marked prime divides X, so is in J. None can emit any final marked prime, even after all cofactor contributions are included. Nevertheless σ(Q)=Q+1 supplies M^r in the final vertex. All required paths and their absences therefore hold on this one exact segment.

Example: P={3}, r=1, X=13, Q=53, ℓ=5, u=132044093 (prime), u+1=14·3^4·13³·53. The three vertices are 1188396837, 1716573222=2·3⁴·7·13⁴·53, and 4852043856. The initial 3² emits only 13; σ(13⁴) is 2 modulo 3. The intervening 53 nevertheless returns 3 via 54.

Taking all odd p≤Y gives returning reciprocal weight tending to infinity with no marked-to-marked ancestry. Removing a fixed low-defect set still leaves divergent weights by cp026. These locally high-occupation triples actually **favor growth** on those particular edges. They refute interpreting recurrence of a label as persistence of its own source ancestry and refute a uniform per-window bound on switched returning weight. The starts depend on Y; no frequency statement follows. The initial reservoir is polynomial in Y in logarithmic units and can pay for all three edges.

## Reproduction on the received start-2 orbit and decision

From the problem directory run computation/.venv/Scripts/python.exe -I research/experiments/cp030_two_edge_sources.py. Exit 0. The 294 fully factored vertices give 292 two-edge windows; input SHA-256 and exact counts are in two-edge-data.json. For each eligible odd p occurring at both endpoints, the script checks **all** intermediate prime divisors of the initial p-packet and tests their actual outgoing packets. The categories are disjoint by priority: any D-order path first, otherwise any path via 2, otherwise other odd path, otherwise no path from the initial p. For endpoint valuations at least 2, the mean weights are respectively 0.10015, 0.07568, 0.18720, 0.32214. The last category comprises 728 of 1,287 incidences. These are finite data; they do not distinguish divergence from bounded average. The input proof correlations are divisibility-based and give no token-by-token assignment at fused middle primes.

For the target, cp027 permits using high-valuation prime labels that recur within growing lags. The short-order paper bound controls genuine self-return paths of length two only. The explicit switched-source construction shows why it cannot be transferred to all short-lag overlaps or prove a disproof. To prove the conjecture via this approach requires a frequency lower bound on **replenishment** of marked labels from other actual sources on a fixed orbit, or other lags. The construction shows replenishment can be extensive; it does not force it to occur often. The alternative inverse-depth route was also checked against the incoming inverse_depth_and_lineages.md: a bound on the cardinality of each fixed-depth fiber is compatible with an exceptional long chain having just one ancestor, so that literature supplies no bridge here. [Fixed-depth preimage bounds](https://arxiv.org/abs/2401.04073)
