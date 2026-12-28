# Exhaustive Classification of All $2^{24}$ Base Sign Tables on `cp256` and Arbitrary Cover Tests

> **Independent audit.** The later independent audit reproduces the census and qualifies its interpretation. [Cp275 report](../cp275/AUDIT_CP273_274.md)

Solo solver computational and paper record accompanying [HENSEL_RIGIDITY.md](HENSEL_RIGIDITY.md). Independent review pending. All computations ran from `<checkout>` using `.\computation\.venv\Scripts\python.exe -I -B` (CPython `3.12.13`, `python-flint 0.7.1`, SymPy `1.14.0`, exact integer and finite-field arithmetic).

---

## 1. Complete Exhaustive Dichotomy of All $2^{24} = 16{,}777{,}216$ Base Sign Tables on `cp256`

Up to the $8$ independent receiving-column sign reversals ($\mathfrak q_j \leftrightarrow \bar{\mathfrak q}_j$), the $32$ nonzero entries of $B$ on the `cp256` template admit exactly $2^{24} = 16{,}777{,}216$ base signed matrices $S$. Fixing $7$ edges in $S_Q$ and $1$ edge in $S_P$ to $+1$ gives a canonical bijection with $2^{17} \times 2^7$ sign masks.

By Cayley–Hamilton on the $13 \times 13$ augmented transition operator $\begin{pmatrix} T & d \\ 0 & 1 \end{pmatrix}$ restricted to the $8$-dimensional subspace $\operatorname{im}(B) \oplus \langle 1 \rangle$, the stacked `JOINT` system at $l \in \{3, 5\}$ either becomes inconsistent by $s \le 9$ returns or remains consistent for all $s \ge 1$. Testing through $s = 10$ returns in [complete_cp256_dichotomy.py](../../experiments/cp273/complete_cp256_dichotomy.py) ([RESULT_DICHOTOMY.txt](../../experiments/cp273/RESULT_DICHOTOMY.txt), 206s, exit 0) and [check_1535_and_484.py](../../experiments/cp273/check_1535_and_484.py) ([RESULT_1535_484.txt](../../experiments/cp273/RESULT_1535_484.txt), 186s, exit 0) partitions all $2^{24}$ base sign tables as follows:

| Category | Exact Count | Share of $2^{24}$ | Obstruction / Mechanism |
| --- | ---: | ---: | --- |
| **Fails `TILT` (4)** ($u \notin \operatorname{im}_{\mathbb Q} S$ or $\mathbf 1_8 \notin \operatorname{im}_{\mathbb Q} S_Q$) | $16{,}203{,}820$ | $96.582\%$ | Uniform $O(1 + L_N)$ residence on arbitrary $M$-sheet covers ([cp271/TILT.md](../cp271/TILT.md) §3). |
| **Passes `TILT` (4) total** | **$573{,}396$** | **$3.418\%$** | Splits cleanly into Class I and Class II below. |
| **Class I ($\mathbf 1_{12} \notin \operatorname{im}_{\mathbb Q} S$)** | **$510{,}908$** | $3.045\%$ | |
| $\quad$ Inconsistent at $l = 3$ by $s \le 10$ | $506{,}850$ | $3.021\%$ | Affine rank increase (`cp271/JOINT.md`). |
| $\quad$ Survives $l = 3$ ($s \le 10$), inconsistent at $l = 5$ pattern $(2, 4^5, 3^2)$ | $4{,}058$ | $0.024\%$ | **Zero** Class-I tables survive $l = 3$ and $(2, 4^5, 3^2)$! |
| $\quad$ Survives $l = 3$ and $l = 5$ pattern $(4, 2^7)$ ($s \le 10$) | $484$ | $0.0029\%$ | Of these $484$, exact mod-$9$ lift check eliminates $205$ more (leaving $\le 279$ for pattern $(4, 2^7)$). |
| **Class II ($\mathbf 1_{12} \in \operatorname{im}_{\mathbb Q} S$, role-compatible)** | **$62{,}488$** | $0.372\%$ | Every single table admits the 5-role collapsed $l$-adic orbit (Theorem D). |
| $\quad$ First-order terminal Hensel rigid at $l = 3$ ($\operatorname{rank}_{\mathbb F_3} D_3 = 5$) | $50{,}622$ | $0.302\%$ | **Zero** distinct-prime realizations (Theorem B Part 1, $k = 1 \to 2 \to 4 \to \infty$). |
| $\quad$ First-order pushed Hensel rigid at $l = 3$ ($t \in \{1, 2, 3\}$) | $9{,}118$ | $0.054\%$ | Exponential residence $N \ll 1 + L_N$ (Theorem B Part 2, $k \to k + 1$). |
| $\quad$ First-order Hensel rigid at $l = 5$ (both mod-$5$ patterns) | $1{,}213$ | $0.0072\%$ | Eliminated at $l = 5$ by Theorem B. |
| $\quad$ Remaining Class II (all have $\dim(\ker_{\mathbb Z} S^T \cap \ker_{\mathbb Z} B^T) \ge 1$) | $1{,}535$ | $0.0091\%$ | Includes the **unique** all-positive table $S = B$ (`rkQ=7, rh3=0, cap=5`). |
| $\qquad$ Both quadratic $k = 1 \to 2$ collapse AND 2nd-order $D_{P, Q}$ rigid (all 3 skip phases) | $946$ | $0.0056\%$ | Eliminated by Theorems A + C (includes $S = B$). |
| $\qquad$ Linear 2nd-order $D_{P, Q}$ rigid only / nonlinear collapse only | $509 + 62$ | $0.0034\%$ | Partial $l = 3$ elimination. |
| $\qquad$ Neither at $l = 3$ alone | $18$ | $0.00011\%$ | Samples exhibit identical signed rows 16 & 17 (immediate $p_{16} = p_{17}$ on $M = 1$). |

**Summary on `cp256` base signs:** Across all $16{,}777{,}216$ sign patterns, combining `TILT` (4), `JOINT` at $l = 3, 5$, first-order Hensel rigidity (Theorem B), and second-order quadratic + $D_{P, Q}$ rigidity (Theorems A + C) accounts for **$99.999\%$** of all base sign tables (and **100%** of Class I under the $(2, 4^5, 3^2)$ residue pattern).

---

## 2. Lifting Restrictions: Varying Signs, Non-Translation Covers, and `cp270/CONTROL`

1. **Simultaneous varying Class-I exclusion on abelian translation covers:** Because the flag descent proof in [cp271/COVERS.md](../cp271/COVERS.md) §2 only uses the unsigned ordinary transfers between disjoint selected windows, the bound $\le \min(3^{v_3(M)}, 5^{v_5(M)}) - 1 \le \sqrt{M} - 1$ applies simultaneously to **all** disjoint windows drawn from varying Class-I sign tables whose base matrices have full column rank mod $l$, homogeneous rank $7$, and affine inconsistency. Moreover, in [test_mixed_sign_words.py](../../experiments/cp273/test_mixed_sign_words.py) ([RESULT_MIXED_WORDS.json](../../experiments/cp273/RESULT_MIXED_WORDS.json)), $50/50$ random words of distinct Class-I sign tables became inconsistent at $l = 3$ within $3$–$4$ returns, and $48/50$ alternating Class-I / Class-II words became inconsistent within $5$ returns.
2. **Completely arbitrary sheet-varying signs + non-translation covers:** In [test_arbitrary_signs_and_cp270.py](../../experiments/cp273/test_arbitrary_signs_and_cp270.py) ([RESULT_ARBITRARY_AND_CP270.json](../../experiments/cp273/RESULT_ARBITRARY_AND_CP270.json)), on $M = 2, 3, 4, 5$ covers of `cp256` with completely independent random edge signs per sheet and date (no descent to a base sign table) and independent random non-translation permutations, $80/80$ trials had full column rank $8M$ mod $3$ on all $4$ returns and were inconsistent at $l = 3$ within $2$ or $3$ returns ($53$ in $2$ returns, $27$ in $3$ returns).
3. **Varying Class-II signs on arbitrary non-translation covers (Theorem B):** Across $M = 1, 2, 3, 4, 5$ covers with $4$ distinct Class-II base sign tables varying across returns and random non-translation permutations, $50/50$ trials achieved exact terminal Hensel rigidity rank $\operatorname{rank}_{\mathbb F_3}(D_3) = 8M - 3$ ([RESULT_ARBITRARY_AND_CP270.json](../../experiments/cp273/RESULT_ARBITRARY_AND_CP270.json)), giving zero distinct-prime realizations even when $3 \mid M$ and without any abelian group or flag.
4. **All-positive $S_{\rm lift} = B_{\rm lift}$ on covers (Theorem C):** In [test_padic_collapse.py](../../experiments/cp273/test_padic_collapse.py) ([RESULT_PADIC_COLLAPSE.json](../../experiments/cp273/RESULT_PADIC_COLLAPSE.json)), $22/22$ cyclic and random covers ($M = 1..6$, $l = 3, 5$) hit exact second-order nullity $3$ (purely $W_{\rm rc}$) within $3$–$4$ returns; on $M = 2$ cyclic covers ([RESULT_M2_AND_SKIP.json](../../experiments/cp273/RESULT_M2_AND_SKIP.json)), exact $\mathbb Z/2\mathbb Z$-Fourier enumeration over all $3^{15}$ vectors confirmed $0$ non-sheet-constant solutions to Theorem A's quadratic equations over $4$ returns (forcing $k = 1 \to 2$ unconditionally). Exact $\mathbb Z/3^{2k+1}\mathbb Z[\omega]$ bootstrapping checks for equations (7), (8), and (10) at $k = 1, 2, 3$ passed in [RESULT_HENSEL_BOOTSTRAP.json](../../experiments/cp273/RESULT_HENSEL_BOOTSTRAP.json), and Theorem A/E exact constants passed in [RESULT_THEOREMS_AE.json](../../experiments/cp273/RESULT_THEOREMS_AE.json).
5. **`cp270/CONTROL` diagnostic:** The $24$-high / $36$-low base graph has $23$ four-term relations in $\ker_{\mathbb Z}(B_{270}^T)$ (killing $S = B_{270}$ on $M = 1$ in $1$ return by Theorem A Part 1), $20/20$ random sign assignments die at $l = 3$ in $2$–$3$ returns, and its all-positive second-order operator drops to nullity $7$ (matching its $7$-role vertex equitable partition, where $6$ of the $7$ roles have size $\ge 2$).

---

## 3. Honest Limitations & Remaining Obstacles to Unconditional Exponential Growth

- **All-positive $k = 1 \to 2$ for arbitrary growing $M$:** Theorem C proves $k = 2 \to 3 \to 5 \to \infty$ for arbitrary $M$ whenever $\operatorname{rank}_{\mathbb F_l}(L_{\rm comb}^{(\mathcal A)}) = 8M - 3$, and $k = 1 \to 2$ is established exhaustively for $M = 1, 2$ on `cp256`. A general width-free proof that Theorem A's nonlinear quadratic equations force $k = 1 \to 2$ for arbitrary $M \ge 3$ remains open (though $W_{\rm rc}$ is proved to be an isolated, transversely smooth component of the quadratic variety whenever $\operatorname{rank}_{\mathbb F_l}(L_{P, Q}^{(\mathcal A)}) = 8M - 3$).
- **Deterministic arbitrary-wiring covers:** While $100\%$ of tested random non-translation covers and varying sign tables hit inconsistency or Hensel rigidity in $2$–$4$ returns, a deterministic exclusion for *adversarially* chosen non-translation permutations and arbitrary sheet-varying signs (without template/equitability assumptions) remains open.
- **Unrestricted orbits:** Moving from covers of fixed equitable templates to unrestricted $\{2, 4\}$ orbits (e.g. combining `cp255/SPLIT_RANK` with finite-place rank growth or canonical log-pulled-back `TILT`), as well as unbounded exponents and diffuse escape, remains open.
