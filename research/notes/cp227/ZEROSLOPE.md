# Positive time density against width two and a zero-slope stationary dichotomy

This note combines the zero-slope assumption \(L_{T_j}/T_j\to0\) (for one fixed seed \(n>1\), \(a_t=\sigma^t(n),\ L_t=\log a_t\)) with [cp201 SLOW](../cp201/SLOW.md), [cp210 LOG_PROFILE](../cp210/LOG_PROFILE.md), OVERLAP (local archive), and MULTICLASS (local archive). All results here are **unconditional**; conditional consequences under classical `abc`, `EffectiveABC`, and GRH are separated in CONDITIONAL (local archive).

## 1. Five-term 3-free exclusion of width two (macroscopic height, density \(\ge 1/4\))

In cp205 HEIGHTS (local archive), ten consecutive odd squares of width at most two were excluded via a compactness argument (forcing lower density \(\ge 1/10\) without assuming 3-freeness), while cp225 SINGLE (local archive)–MARGINS (local archive) excluded ten 3-free odd squares with one odd recipient at explicit loss \(\eta=1/100\) and height \(\ge\frac{1}{21}\log_3 a_t\) (density \(\ge1/9\)). Using `CP227.goormaghtigh` to eliminate the `HH -> QQ` equal-packet transition directly, we sharpen the 3-free width-\(\le2\) exclusion from ten dates to **four width-2 dates on a five-term window**, with **explicit** loss \(\eta=1/100\) (quality \(>100/99\)) and **macroscopic height \(\ge 0.009 L_t\)**, lifting the zero-slope lower time density from \(1/10\) to **\(1/4\)**.

**Theorem 1 (Local width-2 exclusion).** For all sufficiently large \(a_0\) (writing \(L=\log a_0\)), if \(a_0,a_1,a_2,a_3,a_4\) are five consecutive 3-free odd squares with \(\omega(a_i)\le 2\) for \(i=0,1,2,3\), then at least one update \(i\in\{0,1,2\}\) produces a primitive `abc` triple of quality strictly above \(100/99\) and log height at least \(0.01 L\): either

* a full row \(p^e\parallel a_i\) of height \(H=e\log p\ge 0.01 L\) with \(\log\operatorname{rad}(p(p-1)U_{e+1}(p))<0.99(e+1)\log p\), or
* two distinct rows \(p^e,q^f\parallel a_i\) (\(e,f\ge4\) even) with \(U_{e+1}(p)=U_{f+1}(q)\), which yields a primitive triple of quality \(>14/13>100/99\) and log height \(>0.5 L\) by OVERLAP §1.3 (local archive) (`CP227.goormaghtigh`).

**Proof.** Take \(L\) large enough that \(L_i\in[L,1.001L]\) for \(0\le i\le 4\) and \(0.01 L\ge 1000\). Suppose neither alternative holds at \(i\in\{0,1,2\}\). Then every row of height \(H\ge 0.01 L\) at \(i\in\{0,1,2\}\) satisfies cp225 MARGINS (2) (local archive):
\[
  \log\operatorname{rad} U \ge (0.985-1/e)H,\qquad
  \log\operatorname{sf} U \ge (0.969-2/e)H.                          \tag{1}
\]
Since \(3\nmid a_i\) and \(a_{i+1}\) is a square, [Bennett–Levin, Proposition 1](https://arxiv.org/pdf/1312.4037#page=1) rules out \(\omega(a_i)=1\), so \(\omega(a_i)=2\) for \(i=0,1,2,3\).

*Step A (Excluding a mixed state \((2,\ge4)\) at \(k\in\{0,1,2\}\)).* Suppose \(a_k=Q_1^2 Q_2^f\) with \(f\ge4\) even, and write \(a_{k+1}=R_1^{g_1}R_2^{g_2}\) (note \(k+2\le 4\), so \(3\nmid a_{k+1}a_{k+2}\)). Every prime dividing \(F(Q_1)=Q_1^2+Q_1+1\) is \(\equiv1\pmod3\) and must have exponent \(\ge4\) in \(a_{k+1}\) (else \(3\mid a_{k+2}\)).

* *Subcase A1:* Both \(R_1,R_2\) divide \(F(Q_1)\). Then \(g_1,g_2\ge4\), so \(X:=\log(R_1R_2)\le L_{k+1}/4\le 0.25025L\). For \(Q_2^f\) (\(f\ge4\)), (1) gives \(H(Q_2)\le\max(0.01L,\,X/0.735)\le 0.34048L\). Hence \(H(Q_1)=L_k-H(Q_2)\ge 0.65952L>0.01L\), and (1) on \(Q_1^2\) forces \(X\ge\log\operatorname{rad}F(Q_1)\ge 0.485\cdot 0.65952L>0.3198L>0.25025L\), contradiction.
* *Subcase A2:* Only one prime, say \(R_1\), divides \(F(Q_1)\). Then \(F(Q_1)=R_1^c\) with \(c\) odd (since \(Q_1^2<F(Q_1)<(Q_1+1)^2\) is never a square), \(g_1\ge4\), so \(\log R_1\le 0.25025L\), and \(R_1\) is the unique odd recipient of \(U_{f+1}(Q_2)\).
  * If \(c=1\), then \(H(Q_1)<\log F(Q_1)=\log R_1\le 0.25025L\), so \(H(Q_2)=L_k-H(Q_1)>0.74975L>0.01L\), and (1) on \(Q_2^f\) gives \(\log R_1\ge 0.469\cdot 0.74975L>0.3516L>0.25025L\), contradiction.
  * If \(c\ge3\) and \(H(Q_1)\ge 0.01L\), then \(\log R_1=\frac1c\log F(Q_1)<\frac13(H(Q_1)+1)<0.485 H(Q_1)\), contradicting (1) on \(Q_1^2\).
  * If \(c\ge3\) and \(H(Q_1)<0.01L\), then \(\log R_1<0.004L\) while \(H(Q_2)>0.99L\), and (1) on \(Q_2^f\) forces \(\log R_1\ge 0.469\cdot 0.99L>0.464L\), contradiction.

Thus **no** date \(k\in\{0,1,2\}\) can have exponents \((2,\ge4)\).

*Step B (Excluding \((\ge4,\ge4)\) at \(j\in\{0,1\}\)).* Suppose \(a_j=p^e q^f\) with \(e,f\ge4\) even, and write \(a_{j+1}=Q_1^{e_1}Q_2^{e_2}\). Put \(X_j=\log(Q_1Q_2)\). If both \(H(p),H(q)\ge 0.01L\), summing (1) gives \(2X_j\ge 0.735 L_j\ge 0.735L\), so \(4X_j\ge 1.47L>1.001L\). If one height is \(<0.01L\), the other exceeds \(0.99L\) and (1) gives \(2X_j\ge 2\cdot 0.735\cdot 0.99L>1.455L>1.001L\). In either case \(e_1,e_2\) cannot both be \(\ge4\). By Step A at \(k=j+1\le2\), \((e_1,e_2)\) cannot be \((2,\ge4)\) either. Hence \(a_{j+1}=Q_1^2 Q_2^2\).

Since neither packet \(U_{e+1}(p),U_{f+1}(q)\) is a square (Bennett–Levin, \(3\nmid a_j\)), the factorization \(U_{e+1}(p)U_{f+1}(q)=Q_1^2 Q_2^2\) has only two possibilities:
* \(U_{e+1}(p)=Q_1 Q_2=U_{f+1}(q)\): then \(e,f\ge4\) are even, contradicting absence of the second alternative (`CP227.goormaghtigh`, where \(2\log D=L_{j+1}\ge L\implies\log z>\log D\ge 0.5L\)).
* Up to relabeling, \(U_{e+1}(p)=Q_1^2 Q_2\) and \(U_{f+1}(q)=Q_2\): then \(H(q)<\log Q_2\), so \(H(p)=L_j-H(q)>L-\log Q_2\). If \(H(p)<0.01L\), then \(\log Q_2>0.99L\) contradicts \(2\log Q_2\le L_{j+1}\le 1.001L\). Otherwise \(H(p)\ge 0.01L\), and since \(Q_2\) is the unique odd recipient of \(U_{e+1}(p)\), (1) gives \(\log Q_2\ge 0.469(L-\log Q_2)\), hence \(\log Q_2\ge\frac{469}{1469}L>0.31926L\). Now at \(a_{j+1}=Q_1^2 Q_2^2\) (\(j+1\le2\)), every prime of \(a_{j+2}=R_1^{g_1}R_2^{g_2}\) is \(\equiv1\pmod3\) and must have exponent \(\ge4\) (since \(3\nmid a_{j+3},\ j+3\le4\)), so \(\log(R_1R_2)\le L_{j+2}/4\le 0.25025L\). Meanwhile \(H(Q_2)=2\log Q_2>0.6385L>0.01L\), so (1) on \(Q_2^2\) forces \(\log(R_1R_2)\ge 0.485\cdot 0.6385L>0.3096L>0.25025L\), contradiction.

*Step C (Completing all cases at \(a_0\)).* If \(a_0\) has exponents \((2,\ge4)\), Step A at \(k=0\) contradicts. If \(a_0\) has exponents \((\ge4,\ge4)\), Step B at \(j=0\) contradicts. Finally, if \(a_0=p_0^2 q_0^2\), then since \(3\nmid a_1 a_2\), every prime of \(a_1\) is \(\equiv1\pmod3\) and has exponent \(\ge4\), so \(a_1\) has exponents \((\ge4,\ge4)\), contradicting Step B at \(j=1\). All margins are checked in exact rational arithmetic in replay.py (local archive). \(\square\)

**Corollary (Positive lower time density \(\ge1/4\)).** On every zero-slope subsequence \(L_{T_j}/T_j\to0\) of a fixed seed \(n>1\), the union of dates \(t<T_j\) where \(\omega(a_t)\ge3\) and dates where an update yields a primitive `abc` triple of quality \(>100/99\) and log height \(\ge 0.009 L_t\) has **lower time density at least \(1/4\)**.

Indeed by [cp201 SLOW §1](../cp201/SLOW.md), \((1-o(1))T_j\) starting dates \(t<T_j-4\) produce five consecutive 3-free odd squares. Each sufficiently large window contains at least one failing date \(s\in\{t,t+1,t+2,t+3\}\) (using \(0.01 L_t>0.009 L_s\) for \(s\le t+2\)), and each failing date covers at most four starts. On an arbitrary orbit (including positive slope), the union with dates failing to be 3-free odd squares has lower Banach density \(\ge1/4\).

## 2. Sharpness barrier at width three (resolution of the 3-free complete-coverage test)

Can the 5-term argument above be pushed to width \(3\) (or to all 3-free `cp226`-unmarked windows) using only height, radical, and paired-triple bounds? **No.** Consider the symmetric width-3 quartic cycle:
\[
  a_i = p_1^4 p_2^4 p_3^4,\qquad
  U_5(p_1)=Q_1^2 Q_2 Q_3,\qquad
  U_5(p_2)=Q_1 Q_2^2 Q_3,\qquad
  U_5(p_3)=Q_1 Q_2 Q_3^2,                                          \tag{2}
\]
with \(\log p_j\approx\log Q_j\approx L/12\) and \(a_{i+1}=Q_1^4 Q_2^4 Q_3^4\). This symbolic system satisfies **every** local constraint at once:
* 3-free odd squares at every date, width \(3\), exponents all \(4\);
* complete `cp226` coverage: \(D_i=Q_1 Q_2 Q_3\) divides every packet \(U_5(p_j)\);
* single-row `abc` quality \((5L/12)/(2L/12+3L/12)=1\) (passes Mark 3 for every fixed \(\eta>0\));
* paired square-part ratio in OVERLAP (6) (local archive) (with \(D=Q_1Q_2Q_3,\ S_1=Q_1,\ S_2=Q_2\)): LHS \(=17L/12<23L/12=\) RHS (passes Mark 4 and sharpened Mark 4 with quality \(<1\)).

Thus Theorem 1 is **sharp in width**: purely size/radical/paired-triple inequalities exclude 3-free odd-square runs at width \(2\) in 5 steps, but cannot forbid 3-free complete-coverage runs at width \(3\) without genuine Diophantine input (such as the recovery/sparsity mechanism of `cp224` and `cp226`).

## 3. Zero-slope \(r\)-group dichotomy and `cp210` stationary-law rigidity

Combine MULTICLASS Theorem 1 (local archive) with [cp201 SLOW](../cp201/SLOW.md) and [cp210 LOG_PROFILE](../cp210/LOG_PROFILE.md) along any zero-slope subsequence \(L_{T_j}/T_j\to0\) of a fixed seed \(n>1\). Fix any \(Y\ge5,\ M\ge1000,\ r\ge1\), and use the \(r\)-marks of MULTICLASS (local archive).

**Theorem 2 (Zero-slope dichotomy).** Along \(T_j\):

1. **Unbounded width forces positive time density of \(r\)-marks.** If a set of dates \(A\subset\mathbb N\) has lower density \(\alpha>0\) along \(T_j\) and \(\omega(a_t)>K(Y,M,r)\) for all \(t\in A\) (in particular if \(\omega(a_t)\to\infty\) on \(A\)), then the set of \(r\)-marked dates has **lower time density at least \(\alpha/3\)** along \(T_j\).
2. **Zero-density \(r\)-marks force bounded width and `cp210` rigidity.** Conversely, if the \(r\)-marked dates have density \(0\) along \(T_j\), then:
   * \(\omega(a_t)\le K=K(Y,M,r)\) on a set of dates of density \(1-o(1)\) along \(T_j\);
   * in every subsequential stationary log-mass limit \((u,v,w)\) of [cp210 LOG_PROFILE](../cp210/LOG_PROFILE.md) extracted along \(T_j\), we have
\[
  v+w=1\quad\text{a.s.},\qquad
  \Pr(v'=0\mid v>0)\ge 0.96,\qquad
  \Pr(v=0,\ w=1)\ge\frac{24}{49}>0.4897.                           \tag{3}
\]

**Proof.**
*(1)* On \(T_j\), dates \(t\) with \(3\mid a_{t+2}\) have count \(O(L_{T_j})=o(T_j)\) by [cp201 SLOW §1](../cp201/SLOW.md). Every remaining \(t\in A\) has \(\omega(a_t)>K(Y,M,r)\) and \(v_3(a_{t+2})=0<E\). By MULTICLASS Theorem 1 (local archive), at least one date in \(\{t,t+1,t+2\}\) is \(r\)-marked. Each \(r\)-marked date covers at most three \(t\in A\), giving lower density \(\ge\alpha/3\).

*(2)* When \(r\)-marks have density \(0\), \((1-o(1))T_j\) dates \(t<T_j\) start an \(r\)-unmarked triple \((t,t+1,t+2)\) with \(3\nmid a_{t+2}\), hence \(\omega(a_t)\le K\) on density \(1-o(1)\). On any date with \(\omega(a_t)\le K\), rows with \(e\log p<\varepsilon L_t\) carry total log mass at most \(K\varepsilon L_t\). Hence in any subsequential `cp210` limit, \(\log d+\log\log p=\log L_t+O_\varepsilon(1)\) with probability \(\ge 1-K\varepsilon\); dividing by \(\log L_t\to\infty\) and letting \(\varepsilon\downarrow0\) yields \(v+w=1\) a.s.

Next fix rational \(\delta,\delta',\varepsilon>0\). On a large \(r\)-unmarked date \(t\) with \(\omega(a_t),\omega(a_{t+1})\le K\), consider any row \(p^e\parallel a_t\) with \(H=e\log p\ge\varepsilon L_t\ge M\) and \(d=e+1\ge L_t^\delta\) (so \(e\ge 1000\) for large \(t\)). Absence of Mark 3 gives \(\log\operatorname{rad} U_d(p)\ge (0.985-1/e)H\ge 0.984 H\), while \(\log U_d(p)\le H+1\le 1.0001 H\). Using \(m\le 2(m-1)\) for \(m\ge2\), repeated-prime receipts in \(U_d(p)\) carry log mass at most
\[
  2\bigl(\log U_d(p)-\log\operatorname{rad} U_d(p)\bigr)\le 0.0322 H.
\]
Hence singleton primes \(q\parallel U_d(p)\) carry at least \(0.9678\) of the edge law \(P_t(p,\cdot)\). Among the at most \(K\) primes dividing \(a_{t+1}\), those with \(\log q<\theta H\) carry singleton mass at most \(K\theta H\). Taking \(\theta=0.0078/K\), singleton primes with \(\log q\ge\theta H\ge\theta\varepsilon L_t\) carry at least \(0.96\) of \(P_t(p,\cdot)\). Every such prime has full receiving exponent \(f_q\le L_{t+1}/\log q\le 2/(\theta\varepsilon)=O_{K,\varepsilon}(1)\), hence \(v'=\log(f_q+1)/\log L_t\le\delta'\) once \(L_t\) is large. Since artificial edges in [cp210 §2](../cp210/LOG_PROFILE.md) and bad dates have total probability \(o(1)\) on \([0,T_j)\), the empirical law \(\Pr_j\) satisfies \(\Pr_j(v>\delta,\ v'>\delta')\le K\varepsilon+0.04\Pr_j(v\ge\delta)+o(1)\). Applying the Portmanteau theorem to the open set \(\{v>\delta,\ v'>\delta'\}\) on the left and the closed set \(\{v\ge\delta\}\) on the right yields \(\Pr(v>\delta,\ v'>\delta')\le K\varepsilon+0.04\Pr(v\ge\delta)\). Letting \(\varepsilon\downarrow0\), then \(\delta'\downarrow0\) and \(\delta\downarrow0\) (both \(\{v>\delta\}\) and \(\{v\ge\delta\}\) increase monotonically to \(\{v>0\}\)), gives \(\Pr(v>0,\ v'>0)\le 0.04\Pr(v>0)\), i.e. \(\Pr(v'=0\mid v>0)\ge 0.96\).

Finally let \(\beta=\Pr(v>0)\). By stationarity,
\[
  1-\beta=\Pr(v'=0)\ge\Pr(v>0,\ v'=0)\ge 0.96\beta
  \implies \beta\le\frac{1}{1.96}=\frac{25}{49},
\]
so \(\Pr(v=0,\ w=1)=\Pr(v=0)=1-\beta\ge 24/49\). \(\square\)

## 4. What remains open for Erdős #410

Neither Theorem 1 nor Theorem 2 yields a positive time density of bounded-prime appearances (which would contradict \(L_{T_j}/T_j\to0\)) or addresses positive bounded-slope subsequences \(L_{T_j}/T_j\to c\in(0,\infty)\) without width tightness. Theorem 2 narrows any zero-slope odd-square orbit to two concrete regimes: either widths diverge on positive density and the number of distinct large-odd packet classes exceeds every fixed \(r\) on positive density (modulo Mark 3/4), or widths remain uniformly bounded on density \(1-o(1)\) with at least \(48.97\%\) of stationary log mass carried by huge primes \(\log p=L_t^{1-o(1)}\) at subpolynomial exponents (\(v=0\)), as exemplified symbolically by (2). Both frozen polarities of Erdős #410 remain open.
