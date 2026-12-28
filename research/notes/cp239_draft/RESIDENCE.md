# Logarithmic height and slow windows

Solo solver, unpublished cp239 draft. The published parent cp237 has digest 7389c7f5758a0f2374290a09912d9e61837d4efc6d97457d4ed5cdf0edc10283. The mathematical starting point is the later protected acceptance of Audit238.uniformSuperpolynomial, proof snapshot d0a38c242234d9cd776a29955411655c1c274ea4, [audit](../cp238_work/FINAL_VERIFICATION_AUDIT.md), paper revision 2f46df2cd56acf540f68188dddbafd3a0965c231. I used the completed [paper](../../../Erdos410_Uniform_Superpolynomial_Growth.pdf), SHA-256 d3a4745fb72161842c994ad70d093e25abd1d4b23b943e43bc2384a494562a14. All new claims here are solo paper deductions. No new formal verdict.

## R1. Residence for one fixed seed

For the inclusive divisor sum and $n>1$ let $a_t=\sigma^{[t]}(n)$, $L_t=\log a_t$, $g_t=L_{t+1}-L_t$. Put $s(H)=\min\{t:L_t\ge H\}$ and $N(H)=s(2H)-s(H)$ for real $H>0$. These are well-defined by $a_t\ge n+t$. The dates in the band $[H,2H)$ are exactly $[s(H),s(2H))$ in integers, including the possibility of an empty interval. Let $D=\limsup_{k\to\infty}N(2^k)/2^k$, $B=\limsup_{t\to\infty}t/L_t$. In extended reals,
\[
 D/2\le B\le 2D.
\]
For the first bound use $t=s(2H)-1\ge N(H)-1$ whenever $N(H)>0$, and $L_t<2H$. For the second, if $D$ is finite and $L_t\in[2^k,2^{k+1})$, then $t<s(1)+\sum_{j=0}^k N(2^j)\le O_{n,\epsilon}(1)+2(D+\epsilon)2^k$. Equality with a band edge places a date in the upper band. The bound $N(H)=O_n(H)$ on dyadic arguments extends to all large real $H$ by covering with two consecutive dyadic bands.

Thus a strictly positive lower exponential rate is equivalent to bounded dyadic ratios, and #410 for this seed to ratios tending to zero. The exact failure of the first criterion gives a sequence of complete bands with $H\to\infty$ and $M=N(H)/H\to\infty$. The converse uses the same seed throughout. In fact $g_t\le\log(1+L_t)$ by bounding the divisor reciprocal sum by the harmonic sum. Consequently for $H>L_0$, $L_{s(H)}<H+\log(1+H)$, so all large bands are occupied. With $l=s(H)$ and $r=s(2H)-1$ we have
\[
 H-\log(1+H)-\log(1+2H)\le L_r-L_l=\sum_{t=l}^{r-1}g_t<H.
\]
The cost of the outgoing step at $r$ lies outside this budget. Cp238 applied from $a_l$ gives $\log N=o(H)$ uniformly as $H\to\infty$ (use $\log(N-1)<2H/d$ for each fixed positive degree once $N-1$ passes its cutoff).

The dyadic summation and two-sided maximal estimates already appear for bounded slopes in [cp046](../cp046/sparse-orbits.md). [Cp063](../cp063/clean-bands.md) studies a restricted palette on these bands and [cp167](../cp167/FREQUENCIES.md) uses the crossing error. R1 records the exact zero-slope version with endpoints.

## R2. Simultaneous scales

In the slow bands above, $\sum_{l\le t<r}\sum_{p\mid a_t}1/p\le 2H$ by the prime Euler factors and $\log(1+x)\ge x/2$ for $0\le x\le 1$. Even dates cost at least $\log(3/2)$ each before $r$. Every odd nonsquare forces an even successor by parity of the geometric series. For $Y\ge2$ the number of dates in the band which are not odd squares having all primes $>Y$ is at most $2YH+H/\log(3/2)+2$. A window of $R$ consecutive dates starting at a uniform band date therefore succeeds except with probability $O(RY/M+R/N)$, counting protrusion as failure. This tends to zero simultaneously for integer $R\ge1$ and real $Y\ge2$ with $RY=o(M)$. For the original prefixes the same estimate holds with $H=L_T$, $N=T$, $M=T/L_T$ and outgoing steps through $T-1$. This quantifies [cp201 §1](../cp201/SLOW.md).

For every $\lambda>0$ the number of dates in the band violating one of
$L_{t+k}-L_t\le\lambda k$, $L_t-L_{t-k}\le\lambda k$ for any available positive $k$ is at most $2H/\lambda$. Indeed for forward failure take the maximal consecutive runs of indices at which $L_t-\lambda t$ is strictly less than its suffix maximum. The maximum is attained at the first nonfailing index after each run, so the growth over each run exceeds its length times $\lambda$. Reverse increments for the other inequality. Hence with $\lambda M\to\infty$ these hold simultaneously on density one. Taking $\lambda\to0$ and $k$ of order $H$ controls relative log height over an interval long enough to compare against the entire stock of log mass. It does not guarantee small *absolute* growth over that interval.

## R3. Implications

Positive lower density of even dates gives a strictly positive lower exponential rate by their fixed cost and precludes an eventually odd tail. Absence of a zero-slope subsequence is equivalent to that rate because $L_t/t\ge0$. Full #410 implies this rate. An eventually odd tail would consist of odd squares, but neither roughness nor small average gain follows just from oddness. Infinitely many even dates alone yield no density bound. A disproof of #410 needs one fixed seed and a subsequence with bounded $L_T/T$, possibly with strictly positive slope.

## R4. A local consequence of the accepted theorem

On any actual segment of $R$ steps, every connected component in the undirected graph of full transfers meets every date and evolves by $\sigma$ on its own, by the full row and column equations. At the last date of a segment in the band every such component has log mass $>d\log R$ once $R$ exceeds the uniform cp238 cutoff for $d$. Thus there are $o(H/\log R)$ components as $R\to\infty$, uniformly in the seed. More generally the descendants of any nonempty union of full initial powers have product $D_{t+1}=\sigma(D_t)E_t$ with all incoming extra powers included. On any segment of $R$ steps for which $\log D_R\le b\log R$ for **fixed** $b$, there are at most $b\log R/\log 2$ steps with $E_t>1$. A remaining consecutive piece has at least $(R-O_b(\log R))/(1+O_b(\log R))$ steps. It is an actual orbit, contradicting cp238 at any fixed integer degree $>b$ for large $R$. Hence even this forward closed set with unrestricted incoming transfers has final log mass $\omega(\log R)$. The same argument works if successive pieces start with arbitrary nonunit products and the number of breaks is bounded by a fixed positive power $R^{1-\delta}$, for fixed $\delta>0$. The conclusion does not add over overlapping descendants. Cp238 gives no reason for a small closed component to exist in a slow band.

A witness of the limitation is the symbolic repaired pattern of [cp231](../cp231/BARRIER_AND_SLOPE.md) whose graph connects rapidly. Its modular tests and leading balances supply no actual primes realizing the complete identities. [Leka's finite pair](../cp157/POSITIVE_DIRECTION.md) shows the importance of the extra powers even for three primes. The changing-seed examples in the same note exclude a two-step uniform gain deduced just from a large support.
