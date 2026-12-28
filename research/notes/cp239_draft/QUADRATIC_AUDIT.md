# Review of Q1–Q3 and a bound at the time scale

Unpublished solo calculations. The argument below uses [R1–R2](RESIDENCE.md) and [Q1–Q3](QUADRATIC.md). No formal verification of these estimates. Fix any consecutive interval of $N\ge H$ dates in $[H,2H)$ in logarithmic height. Write $M=N/H$, $A=\log H$, $J=\log N$ and use $H$ sufficiently large. All constants below are absolute.

## Checks on Q1–Q3

* If $p\equiv2\bmod3$ and $q\mid p^2+p+1$ with $q\ne3$, then $q\equiv1\bmod3$. Two distinct roots represented by such primes below $q$ would sum to $q-1$ by the coefficient of $x$, whereas their sum is $1\bmod3$. There is no use here of a bound on **all** suppliers to $q$. A competing supplier above $q$ or with a different length is allowed.
* For a nonrising row the number of copies with multiplicity is at least three. In Q2 if $\log q\le A/2$, one copy pays $r_t$ and otherwise the chosen charge is $(A-\log q)_+$. At a receiver of full exponent $f\ge4$, write $\lambda=\log q$. For $0<\lambda<A$ the inequality follows from
  \[
  f\min(\lambda,A-\lambda)\le (f-4)\lambda+4(A-\lambda)=f\lambda-4A+8(A-\lambda).
  \]
  For $\lambda\ge A$ both the zero charge and the surplus have the required sign. This is also why a large merged exponent at one small prime does not enter the error multiplied by $f$. Each discriminant or order exception is dealt with at the date level.
* Q3 has a minor endpoint convention. Omit three final dates when necessary so even a test for parity of $a_{t+1}$ via $a_{t+2}$ and the charge of $g_{t+2}$ remain internal. This changes the bounds by $O(1/N)$. No moving cutoff is controlled by fixed-prime density alone. The tail estimate for $r_t$ follows directly from the internal gain budget. In averaging the positive part in (1) one first uses $r_t(C_t-B_{t+1})_+\ge sA(C_t-B_{t+1})-(sA-r_t)_+ C_t$. The sum of the negative errors after normalization is $O(N/A)$. The resulting linear inequality and (3)–(4) follow. In particular the upper bound $3/8+o(1)$ at small $\log M/A$ does not imply a bound on $M$.

## Q4. A stronger scale when residence is long

Put $\sigma_*=\log M/J\in[0,1]$. Uniformly one has
\[
 \boxed{\quad
 \left\langle\frac{J\,\omega(a_t)}{L_t}\right\rangle
 \le\frac{3-\sigma_*}{2(4-\sigma_*)}
       +O\left(\frac{\log(2J)}{J}+\frac1M\right).
 \quad}
\]
In particular in bands of greater than every polynomial residence in $H$, the average width is at most $(2/3+o(1))H/\log N$ when $M\to\infty$. The gain in this estimate over using only $A$ can be unbounded.

**Proof.** Take $K=J-\log J$, so $e^K=N/J$. Let $D_t=\sum_{p\mid a_t}(K-\log p)_+$. By $\log^+ x\le x$ and R2,
\[
       \sum_{t<\mathrm{last}}D_t\le 2He^K=2HN/J.
\]
Omit the last three dates for the good-step tests. On all internal dates $K W_t\le L_t+D_t$. For any set of $O(H)$ internal dates, its contribution to the average of $K W_t/L_t$ is therefore $O(1/M+1/J)$. The single last date costs at most $O(J/N)$ since $W_t\le L_t/\log2$. The same statements hold for shifted dates. As $H\to\infty$, $J/N=O(1/J)$.

Use Q2 with $A$ replaced by $K$ and the split at $e^{K/2}$. Keep its errors as $2D_t+8D_{t+1}$. The mean after division by $L_t$ is $O(1/J)$. Set $r_t=\min(K,\log P^-(a_{t+1}))$, $r_*=\min(K,\log M)$ and $s_*=r_*/K$. The internal gain budget as in Q3 gives $\langle(r_*-r_t)_+\rangle=O(1)$ on the good indices with denominator $N$. Even though the individual normalized widths can now be large,
\[
 (r_*-r_t)_+ C_t/L_t\le (r_*-r_t)_+/K+D_t/L_t.
\]
Its mean is $O(1/J)$. For changing a normalization from $L_t$ to $L_{t+1}$, a numerator bounded by $L_{t+1}+D_{t+1}$ incurs error at most $g_t/L_t+D_{t+1}/L_t$. This is sufficient for all width and mass shifts. Thus with $c=\langle KC_t/L_t\rangle$, $b_0=\langle KB_t/L_t\rangle$ and error $E=1/J+1/M$ we obtain
\[
             (2+s_*)c+(4-s_*)b_0\le 1+O(E),\qquad c\le 1/4+O(E).
\]
Here $c\le1/4+O(E)$ follows from $2KC_t\le X_t+2D_t$ and $X_t\le Y_{t+1}$ on good steps. Also $\langle KW_t/L_t\rangle=c+b_0+O(E)$. Use $2+s_*\le4-s_*$ and then $J/K=1+O(\log J/J)$, $s_*=\sigma_*+O(\log J/J)$ to finish.

**Limits.** At $M=1$ the estimate is intentionally coarse. For $M\to\infty$ every bounded prime has vanishing date density. Q4 uses the simultaneous reciprocal bound, so it also applies when $M$ and $H$ vary at unrelated rates. Cp238 implies $\log N=o(H)$, hence the Q4 upper bound can still tend to infinity. A model with a few very large primes at each date escapes the width test. No inequality forcing a minimum number of distinct primes on the order $H/\log N$ is available here.
