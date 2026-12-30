# The quadratic depth boundary and the observable B

Independently checked extension to SHALLOW_RADICAL. For 0≤c<1/52, put D_c(q)=q² exp(−c log q/log log q) for sufficiently large q, choosing any positive cutoff on the finitely many smaller primes. The deep F-weight above D_c is o(ΣR) at all endpoints of each fixed actual orbit. Also limsup Σ log τ(a_t)/Σ log rad(a_t) ≤2.

In Stewart, Theorem 2, equation (9), take (a,b,n,p)=(r,1,e+1,q). Here r and q are distinct primes and e≥1. The threshold depends only on the number of distinct prime divisors of r, exactly one. Dividing r^(e+1)−1 by r−1 cannot increase its q-valuation. Thus for every sufficiently large q the first term in (2) of SHALLOW_RADICAL is replaceable by q log q exp(−log q/(52 log log q)) log r; retain the same clock term v_q(e+1)log q. The diagonal contributes zero. [Stewart, *On divisors of Lucas and Lehmer numbers*, Theorem 2](https://projecteuclid.org/journals/acta-mathematica/volume-211/issue-2/On-divisors-of-Lucas-and-Lehmer-numbers/10.1007/s11511-013-0105-y.pdf#page=4)

The decreasing function (1+log(1+E)/log q)/E at E=D_c(q) is ≤4/D_c(q) eventually. The intrinsic coefficient sums to a vanishing tail since the terms are at most

    (4 log q /q) exp(−(1/52−c) log q/log log q).

Even the sum over all integers converges by comparison with 1/[q(log q)^2] eventually. The clock coefficient is bounded by 4 sup_{q>Y} 1/D_c(q)→0. All small-destination bounds, absorption, and calendars are as in SHALLOW_RADICAL. The case c=0 gives the exact cutoff q². At c=1/52 this particular summation stops working; no endpoint assertion for that constant is made.

For B, on the shallow states log(E+1)≤2log q+log2 for all sufficiently large q when c≥0. The sum of all deep F costs is already o(ΣR); the entire F cost at any fixed set of small primes is o(ΣR) by the small-prime proof. Finally Σ_t ω(a_t)=o(Σ_t R(a_t)) since the contribution of q≤Y is ≤π(Y)T and the ratio for q>Y is ≤1/log Y. Divide by ΣR, take T→∞ first and Y→∞ second. This proves the limsup 2. The same conclusion follows without Stewart by first using any a>2 and taking its infimum.

A slowly moving lower prime cutoff is also permitted in the slow-subsequence occupation conclusion. Cp106 gives E sum h<1 at a common terminal and hence E sum_{p≤Y}1/e≤max_{p≤Y} log p/log(1+1/p)≤2Y log Y. Choosing Y=(log log T)^(1/2) costs o(log log T); by cp113 the all-label credit is at least (1/(2c0))log log T+O(1) on L_T≤c0 T, and (1) removes only a vanishing fraction of that total. This is an expectation of all-label credit on one terminal ancestry. The fixed-seed high-probability gain question remains open.

Primary proof and adviser contributions: Solver 8 coordinator, with independent checks and quantitative observations from the Noether and Selberg lanes. Stewart's estimate was used in Solver 6 on a different, single-packet problem. No uniform bound on fresh gain is asserted.

