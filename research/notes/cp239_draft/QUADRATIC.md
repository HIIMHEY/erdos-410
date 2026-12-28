# An injective assignment from rising quadratic rows and a width budget

**Q1–Q3. New unconditional solo paper deductions.** These apply to actual integers with unrestricted width and full merged exponents, without a word representation. The date $t$ has $C_t$ primes of exponent two and $B_t$ primes of exponent at least four. Put $W_t=\omega(a_t)$. In a band $H\le L_t<2H$ use $A=\log H$, for $H$ sufficiently large. Averages below are over all $N$ dates in the band, $M=N/H\ge1$. The estimates are uniform in the seed. In the bounds with additive errors one can also use a consecutive interval within the band having $N\ge H$ dates.

## Q1. Larger receivers

Take two successive odd squares $a,a'=\sigma(a)$ with $3\nmid aa'\sigma(a')$. Every quadratic source $p$ (meaning $p^2\parallel a$) has $p\equiv2\pmod3$, and every factor $q$ of $F(p)=p^2+p+1$ is $1\bmod3$ by order three. Its full exponent $f_q$ in $a'$ is therefore at least four, since exponent two would force $3\mid\sigma(a')$.

If $q>p$ it occurs just once in $F(p)$ and no other factor is greater than $p$, since $F(p)<(p+1)^2$. No two different quadratic sources less than $q$ can supply it. They would be the two distinct roots of $x^2+x+1$ modulo $q$, and their sum in $[2,2q-2]$ would equal $q-1$, impossible modulo 3. Thus the quadratic rows having a larger output inject into the $B'$ nonquadratic rows at the next date. Every remaining quadratic row has at least three outgoing prime copies, since none equals $p$ and $F(p)>p^2$.

This also applies to the intrinsic factor $F(p)$ of every row with $3\mid(e+1)$ in the same situation. When assigning one larger output per such row use only its intrinsic copy. The other factors of the packet can add further copies. The elementary injection is separate from the order test that underlies [cp210 §5](../cp210/LOG_PROFILE.md) and from the near-scale prime-pair sieve of [cp151](../cp151/QUADRATIC_SOURCE_SIEVE.md).

## Q2. Quantitative cost

Write $X_t=\sum_{p^2\parallel a_t}2\log p$, $Y_t=L_t-X_t$. Put $r_t=\min(A,\log P^-(a_{t+1}))$, where $P^-$ is the least prime. At a pair as in Q1 one has
\[
 r_t(C_t-B_{t+1})_+
 \le X_t-2A C_t+Y_{t+1}-4A B_{t+1}
                 + O(H/A)+g_t .                                    \tag{1}
\]
For every row without a larger output first check whether some factor $q$ is at most $\sqrt H$. If so one copy pays $r_t$ by $\log q$. Otherwise at least three copies of larger factors occur, and
\[
 A\le (2\log p-2A)_+ + \log(F(p)/p^2)
             + \sum_{q\mid F(p)} v_q(F(p))(A-\log q)_+ .
\]
Indeed $\sum v_q(F(p))\log q=\log F(p)$, and each of at least three copies is brought up to $A$ in this comparison. Both cases are covered by charging each copy $\min(\log q,(A-\log q)_+)$, using the first two terms also. The source excess sums to at most $X_t-2AC_t+2\sum_{p<H}\log(H/p)$. In the target list each receiver pays at most
\[
 f_q\min(\log q,(A-\log q)_+)
     \le f_q\log q-4A+8(A-\log q)_+
              \qquad(f_q\ge4).
\]
For $q<H$ subtract the contributions of $f_q-4$ copies using the first bound and use the second bound on the remaining four. For $q\ge H$ use zero. The error sums are $O(H/A)$ by $\sum_{p<H}\log(H/p)=\int_2^H\pi(x)\,dx/x=O(H/A)$ from Chebyshev's upper bound. Summation proves (1), counting each incoming occurrence only from its true source.

There is also a version with $A$ in place of $r_t$ and the following additional term on the right,
\[
                 A R_{t+1},\qquad
 R_u=\sum_{q\le\sqrt H,\ q\mid a_u} v_q(a_u).
                                                                    \tag{2}
\]
Simply pay for each source using a small copy by one such copy, with arbitrary mergers allowed. One can take in (2) only the copies supplied by quadratic rows having no larger receiver.

## Q3. Consequence on a slow band

Put $s=\min(1,\log M/A)$ and use $\langle\cdot\rangle$ for the average over the $N$ dates. Then
\[
 \boxed{\quad\left\langle\frac{A W_t}{L_t}\right\rangle
          \le \frac{3-s}{2(4-s)}
                        +O(1/A+1/M).\quad}                          \tag{3}
\]
A second, simultaneous bound is
\[
 \left\langle\frac{A W_t}{L_t}\right\rangle
       \le \frac13+\frac13
          \left\langle\min\left(1,\frac{A R_t}{L_t}\right)\right\rangle
                  +O(1/A+1/M).                                      \tag{4}
\]
The clipping in (4) is permissible since the purchase by small copies need not exceed $AC_{t-1}$, and $AC_{t-1}\le L_{t-1}/2+O(H/A)\le L_t$.

Here are the averaging details. There are $O(H+1)$ exceptional dates for Q1 including end effects. Each occurrence of 2 or 3 pays a fixed positive log gain, and each odd nonsquare precedes an even term. The total internal gain is at most $H$. The width of every term is $O(H/A)$ by separating the primes below $\sqrt H$. Thus removing these dates costs $O(1/M)$ in the bounded normalized quantities, and replacing $L_t$ by $L_{t+1}$ in their denominators on good steps costs $O(1/N)$ on average, by telescoping the relative gains. Write $c=\langle AC_t/L_t\rangle$, $b_0=\langle AB_t/L_t\rangle$, $x=\langle X_t/L_t\rangle$. We have
\[
       2c\le x+O(1/A),\qquad
       x\le\tfrac12+O(1/M),\qquad
       \langle AW_t/L_t\rangle=c+b_0+O(1/M).
\]
The middle inequality follows from $X_t\le Y_{t+1}$ at every good step by the order restriction, including all the received copies. The first follows from the source excess estimate. At either end of any averaging argument simply omit the last two dates if needed for the gain budget.

For $0\le u\le sA$, the fraction of retained dates with $\log P^-(a_{t+1})<sA-u$ is at most $2e^{-u}$ measured against $N$, by $g_{t+1}\ge1/(2P^-(a_{t+1}))$ and $e^{sA}\le M$. Integrating shows the mean shortfall of $r_t$ below $sA$ is $O(1)$. Dividing (1) by $L_t$ and averaging, using the uniform width bound, yields
\[
       (2+s)c+(4-s)b_0\le1+O(1/A+1/M).
\]
Use $c\le1/4+O(1/A+1/M)$ and $2+s\le4-s$ to obtain (3). With (2) instead, the two coefficients are both three, giving (4).

**Interpretation.** When $M\to\infty$, a mean width approaching $3/8$ in these units forces $\log M=o(\log H)$ and a mean clipped small-prime copy count at least $1/8-o(1)$ in (4). Those copies are carried by $O(\sqrt H)$ distinct primes at any date, so they require growing merged exponents. The same conclusion holds for near saturation along subsequences of slow bands. Ordinary fixed-prime density zero alone gives no upper bound on this moving copy count. In particular a lone formal $u=1,v=w=0$ scale law from cp210 does not specify this information. When $M\ge H$, (3) gives $1/3+o(1)$ regardless of the copy count. The result controls width, not the number of dates itself. It does not exclude a zero-slope subsequence.

**Controls.** The proof would fail if the two roots modulo $q$ were admitted without the common source congruence modulo 3. The collision of 2 and 4 at 7 illustrates the residue issue without prime-source hypotheses. The exponent floor at the receiver also needs the third term to avoid 3, as in [Leka's example](../cp157/POSITIVE_DIRECTION.md). The repaired high-exponent pattern in [cp231](../cp231/BARRIER_AND_SLOPE.md) has no guarantee of a small copy count. These estimates concern actual terms and place no parity restriction on the last outgoing term beyond the explicitly used exclusions.
