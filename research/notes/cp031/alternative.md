# Fixed-start growth reconstructed from a single residue modulus at each horizon

Solver branch following cp030. This is a prospective approach through the observed integers modulo a growing modulus. It quantifies how little residue information determines the actual logarithmic gain, then tests whether that information determines the next gain.

For m≥1 put A(m)=σ(m)/m. For integer Y≥2 let L(Y)=lcm(1,...,Y), and let G_Y(m)=gcd(m,L(Y)). All logarithms are natural. Let n>1 be fixed and a_j=σ^[j](n).

## Uniform approximation on a real orbit

For every fixed 0<ε<1, as T→∞, uniformly for 0≤j<T,

    0 ≤ log A(a_j) − log A(G_floor(T^ε)(a_j)) ≤ log(1/ε)+o_n,ε(1).

Replacing Y by floor(T/(log T)^2) makes the upper bound o_n(1). In this second case log L(Y)=O(T/(log T)^2)=o(T), by Chebyshev's bound for the second Chebyshev function. In particular

    log(a_T/n)/T = (1/T) Σ_{j<T} log A(G_Y(a_j)) + o_n(1).

Thus growth of the original orbit is determined on its real log scale by residues at one explicit finite modulus of sublinear logarithmic size. Even the modulus with cutoff T^ε suffices to decide divergence to infinity, because its uniform additive error is bounded. It is the time distribution of the observed residues, or only their gcds with this modulus, that would need to be proved.

**Proof.** The elementary fixed-start height bound log a_j=O_n(T log log(T+3)) for j≤T follows from the Euler-product estimate in cp030/flow.md §2. Write Z=T(log T)^2. For p≤Y the cap on the p-adic exponent in G_Y is k_p=floor(log Y/log p). Omitting all exponents beyond k_p costs at most −log(1−p^(−k_p−1)) in log A. For p≤√Y this is at most 2/Y per prime. For √Y<p≤Y it is at most 2/p². Summing both gives O(1/√Y). For Y<p≤Z, bound the omitted log Euler factors by 1/p+O(1/p²), uniformly. Their total is at most log log Z−log log Y+o(1), by the prime harmonic sum with its Mertens constant and remainder o(1). For p>Z, the number of distinct such divisors of m=a_j is at most log m/log Z. Their cost is O(log m/(Z log Z))=o_n(1). The claimed bounds follow by inserting Y and telescoping. Only fixed ε is used. [Mertens theorem, Theorem 9.24](https://personal.science.psu.edu/rcv4/FACPRIM.pdf#page=154)

**Sharpness on the ambient integers.** Fix ε∈(0,1). The product of the primes T^ε<p≤T has log size O(T), gcd one with L(floor(T^ε)), and log abundance tending to log(1/ε), by the same Mertens estimate applied to log(1+1/p). Thus the constant cannot be reduced using the height bound alone. These test integers need not belong to a common orbit.

One concrete disproof criterion is now available. Suppose for some fixed n,ε>0 with ε<1, and arbitrarily large T, the empirical divisibility frequencies by all primes p≤T^ε are at most C p^(−δ)+C/T with fixed positive C,δ; any fixed finite set of exceptional primes is allowed. Then the mean of log A(G_Y(a_j)) is bounded by twice the weighted sum of these frequencies with weights 1/p. The sum of the main terms converges; the remainder is O(log log T/T). Hence the roots along this fixed orbit have a bounded subsequence. No actual fixed start satisfying this quantitative frequency estimate has been identified. Equidistribution in every individually fixed modulus would not justify the required uniformity in p.

## Testing closure of the projected transition

For *every* Y→∞ there are two actual inputs n and n′ with n≡n′≡1 modulo L(Y), log n,log n′=O(Y), and A(n),A(n′)→1, while

    A(σ(n)) → 3/2,                 A(σ(n′)) ≥ ∑_{d≤Y}1/d → ∞.

Indeed set M=L(Y), and choose a prime q≡1 mod M and distinct primes a,b≡−1 mod M. To distinguish the last two, use residues −1 and M−1 modulo M²; they are distinct and both coprime to M². By Linnik one can take log q,log a,log b=O(log M)=O(Y). All exceed Y since any prime ≤Y divides M. Take n=q, n′=ab. Then σ(q)=q+1≡2 mod M. For Y≥4, it has binary valuation exactly one, and all its odd prime factors exceed Y. Their reciprocal sum is O(log(q+1)/(Y log Y))=O(1/log Y). In contrast M divides σ(ab)=(a+1)(b+1). Every d≤Y divides σ(ab), so summing their reciprocals yields the lower bound. This construction is with independent starts, and it does not impose long common orbit histories. [Linnik's theorem, Xylouris introduction](https://www.impan.pl/shop/en/publication/transaction/download/product/83078)

This defeats an attempt to close the growth dynamics on the current residue even as the information retained increases to the horizon-dependent scale in the first theorem. The two inputs even cost o(T) logarithmic height for the indicated cutoff Y=T/(log T)^2. A proof via this projection would need information about *linked consecutive states* or an external distribution estimate on a single fixed orbit.

## Actual arithmetic checks

`research/experiments/cp031_modulus_projection.py` recomputes the clipped gcds and exact rational gain ratios using the 294 certified transitions from 2. The worst error is selected by exact comparison; values in the JSON are then reported as real logarithms. At T=294 and Y=123, the mean omitted log gain was 0.05175, the worst 0.11364 at index 289. These figures measure this one sample and establish no asymptotic error rate. An additional integer-only example uses Y=10 and M=2520: 2521 and 38,089,801 are both 1 mod M. Their next values are 2522 and 38,102,400, whose gcds with M are respectively 2 and 2520. The script checks the divisor sums by paired divisors through the integer square root. [Exact inputs and results](projection.json)

```powershell
& 'computation/.venv/Scripts/python.exe' -I research/experiments/cp031_modulus_projection.py
```

The earlier finite-modulus monotone-certificate obstruction concerned subsolutions. This calculation concerns approximation of the actual log gain uniformly through each horizon and an opposite-next-gain example with identical current residue. Neither provides the missing frequency estimate. No candidate for either polarity follows.
