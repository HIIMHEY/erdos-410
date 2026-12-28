# Independent Verifier Audit of cp269, cp270, and cp271

Independent solo paper and computational audit in **Verifier then Solver** mode, executed before any solver repairs or new solver investigations. All sealed checkpoints (`cp261`–`cp271`), the Comparator-accepted `cp238` proof, and the frozen targets remain untouched.

## Summary Verdicts

| Checkpoint | Files Audited | Verdict | Category / Notes |
| --- | --- | --- | --- |
| `cp271` | `JOINT.md`, `COVERS.md`, `TILT.md`, `joint.py`, `RESULT.json` | **Accepted** (paper-checked mathematics; finite certificates independently reproduced) | All finite-place identities at $l=3,5$, covering flag proof, real relative-entropy inequalities, and stated limitations hold without mathematical defect. |
| `cp270` | `DISPERSION.md`, `CONTROL.md`, `EXTREME_WEIGHTS.md`, `verify_control.py`, `RESULTS.txt` | **Accepted** (paper-checked mathematics; symbolic graph & mod-4 lift independently verified) | Threshold $\beta<29/18$, matching budget, weighted dispersion, $O(1+\log P)$ extreme-weight stopping bound, and $5/3$ symbolic control all hold. |
| `cp269` | `TWO_STEP.md`, `FRONTIERS.md`, `REPAIRS.md` | **Accepted with minor expository/prose qualifications** | All theorem statements hold. Two localized prose issues identified below (`TWO_STEP.md` §2 phrasing; `REPAIRS.md` §3 line 28 mischaracterizing bucket sums as bucket differences in 5 of the 7 disjoint double-star cases, though the exclusion still holds directly). |

No unconditional exponential growth proof or full Erdős #410 proof was claimed in `cp269`–`cp271`, and none is implied.

## Reproduction Record

- **Working directory:** `<checkout>`
- **Environment:** Windows PowerShell 5.1, CPython `3.12.13`, SymPy `1.14.0`
- **Commands executed (all exit code `0`):**
  1. `.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp271/joint.py` — output matched [cp271/RESULT.json](../../experiments/cp271/RESULT.json) verbatim.
  2. `.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp270/verify_control.py` — output matched [cp270/RESULTS.txt](../../experiments/cp270/RESULTS.txt) verbatim.
  3. `.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp272/audit_cp269_271.py > research/experiments/cp272/RESULT.json` — independent from-scratch replay and stress test, recorded in [audit_cp269_271.py](../../experiments/cp272/audit_cp269_271.py) and [RESULT.json](../../experiments/cp272/RESULT.json).

## Detailed Findings

### 1. Audit of `cp271`

1. **[JOINT.md](../cp271/JOINT.md) — Verified.**
   - *Marked factor and unit relation (1)–(3):* Direct computation confirms $G(1+\omega)=\omega$, so $(h-1-\omega)\mid(G(h)-\omega)$ in $\mathbb Z[\omega]$ with norm $F(h-1)\mid F(G(h))$ coprime to $3$ for $h\equiv 1\pmod 3$. Unique prime-ideal factorization gives $U\in\mu_6$. Differentiation gives $\delta^{-1}d\log R(y)=y\,d\log y / F(y)$ (and $h\,d\log h/F(h-1)$ for $y=h-1$), matching (2) and (3) with denominators $F(p), F(h-1), p(2p+1), h G'(h)$ all coprime to $15$ under clean interior residues ($h\equiv 1\pmod 3$, $h\not\equiv 1\pmod 5$, $p\equiv -1\pmod 3$, $p\equiv 1\pmod 5$).
   - *Computation at $l=3$ (§2):* Verified $F(-1-3y)\equiv 1+3y\pmod 9$, $G(1+3x)\equiv 5+3x\pmod 9$, $x_h=1-y_i\pmod 3$ on prime outputs $p_i=G(h_i)$, $R(r+3z)/R(r)\equiv 1+3\delta z\pmod{9\delta}$ for $r\in\{-1,0\}$, exact unit $U=\omega^{\sum a_i+2\sum b_i}$ (since $\mu_6$ injects mod $3\delta$), and mod-5 unit comparison (5) from $R(1)=-\omega$, $R(2)\equiv -1$, $R(3)\equiv -\omega^2\pmod 5$. Negative exponents are valid since $(3\delta)^2\in 9\delta\mathbb Z[\omega]$.
   - *Computation at $l=5$ (§3):* Verified Teichmüller lifts $[1,2,3,4]\equiv [1,7,18,24]\pmod{25}$, $G([r])\equiv 1\pmod{25}$ for $r\in\{2,3,4\}$, additivity of $d(u)=(u^4-1)/20\pmod 5$, $y=Bx'+\mathbf 1$ (from $d(F(1))=d(3)=4\equiv -1\pmod 5$), $x=\Lambda A y$ with $\Lambda_{hh}=(h-1)/(4h)\pmod 5$, and $\psi(v)=(R(v)^6-1)/(30\delta)\in\mathbb F_5$ yielding $\psi(p)=y/3$ and $\psi(h-1)=\psi([r]-1)+\frac{r}{F(r-1)}x_h\pmod 5$ (with $\psi([2]-1)=2, \psi([3]-1)=3, \psi([4]-1)=0$). Both $D_3$ and $D_5$ match exact reductions of (2) after (3).
   - *Integral kernel reduction & §4 Smith profile:* Full column rank mod $l$ guarantees $(\ker_{\mathbb Z} S^T)\bmod l = \ker_{\mathbb F_l} S^T$ via adjugate elimination on a minor prime to $l$. Section 4's Smith-factor formulas and the $T=[l^2], f=[l]$ counterexample are exact.

2. **[COVERS.md](../cp271/COVERS.md) — Verified.**
   - Rebuilt $A, B$ directly from [cp256/THREE_CYCLES.md](../cp256/THREE_CYCLES.md) §1 (respecting row 16 `(5,1,7)` vs row 17 `(1,5,7)` ordering in `S`), independently confirming $KS=0$, ranks $(S,K,B)=(8,4,7)$ at $l=3,5$, affine recurrences $(T,d)$ with $B(1,0,0,0,0,0,1,1)^T=\mathbf 1$, stacked ranks $(4,4),(7,7),(7,8)$, and both left annihilators. Note that $(4,2^7)$ and $(2,4^5,3^2)$ are the only two base high-residue vectors mod $5$ compatible with $F(p)\equiv 3\pmod 5$ and $h\not\equiv 1\pmod 5$.
   - *Covering theorem (2) and $7M$ rank bound:* Prime-to-$l$ averaging preserves unsigned equations (and $\Lambda$ when high residues mod $5$ depend only on type) and the affine constant; copying integral kernel coefficients across prime-to-$l$ fibers produces genuine integral kernel vectors on the full cover; on the $l$-primary group of order $m=l^{v_l(M)}$, a common invariant flag $0=V_0<V_1=\langle\mathbf 1\rangle<\cdots<V_m=\mathbb F_l^m$ makes every selected signed matrix block upper triangular with injective diagonal blocks $S$, so $\operatorname{rank}_{\mathbb F_l}\bar S = 8m$ and each disjoint triple drops the filtration index by at least $1$ for $j>1$ and contradicts (1) at $j=1$, yielding $\le \min(3^{v_3(M)}, 5^{v_5(M)})-1\le \sqrt M - 1$. Independently checked on explicit random time-varying translation covers ($M=2,3,4,5,6$) in [RESULT.json](../../experiments/cp272/RESULT.json).
   - *Mod-4 bit check (§3) and overlapping-pair remark (§2):* Verified $(p-\omega)/\omega^2 = 1+(p+1)\omega$, reality of $\prod((p_i-\omega)/\omega^2)^{c_i}$ via $U=\omega^{\sum c_i}$, positivity mod $1-\omega$, constant coefficient $1\pmod 4$ in $\mathbb Z[\omega]_{(2)}$ including negative exponents, and the two-pair remark when $d\in\operatorname{im}\bar S_{r-1}$.

3. **[TILT.md](../cp271/TILT.md) — Verified.**
   - Exact algebraic verification (and numerical sanity check to $2.2\times 10^{-16}$) of relative entropy identity (1), Hellinger-plus-Cauchy-Schwarz bound (2) $\|\nu_t-\rho_t\|_1^2\le 4\mathcal D_t$, Jensen lower bound $Z_0\ge S_0\exp(-\sigma L_0/S_0)$, and $\sum_t (\sum_i Y_i g_i)/Z_t \le (L_N-L_0)/m$ (valid also on closed full-column components since complementary prime powers are nondecreasing under $\sigma$).
   - Verified width-uniformity of (3) via $\sum_i Y_i^*\le 1/m$, weighted $\ell_1$-contraction of $P_t$, uniform $O(1+L_N)$ window counting, and base image conditions (4) $u\in\operatorname{im}_{\mathbb Q}S$ and $\mathbf 1_8\in\operatorname{im}_{\mathbb Q}S_Q$ across arbitrary time-varying sheet bijections of `cp256`.

### 2. Audit of `cp270`

1. **[DISPERSION.md](../cp270/DISPERSION.md) — Verified.**
   - Verified both strict inequalities giving $\beta<29/18$ ($14-8\beta>\beta-1/2$ and $2(14-8\beta)+1>2\beta$), $4\rho<5$ and $3\rho<4$ forcing 3-factor quartics with counts in $\{7,8,9\}$, unmatched rising budget (3) $\sum E_i\le 9B_{\max}$ and $E_i\ge 1$ whenever $z_i>0$, and the weight-$5$/$6$ bound (4) (the exceptional triple count $\le 4E_i$ yields $\sum (b_p-a_p)_+ \le R_i + 16E_i$ with a factor of $2$ to spare, and keeping the signed sum telescopes $-\sum(b_p-a_p)=8(S_0-S_m)\le 8S_0$).
   - Verified 2-Lipschitzness of $\mathcal G(Z)$ on equal-length lists, single-entry insertion/deletion bound $\le 2C\ell\le 3C\ell$, mixed-weight two-factor bound $\le 5E_i$, $J_i\ll D_i+E_i$, multiplication by $S_{i+1}\le 6B_{\max}$ to deduce $\sum B_i\ll B_{\max}(1+L_{\rm end}+\ell\sum R_i)$, dyadic-band reduction to (1), and $\beta=5/3$ one-sided localization (§5).

2. **[CONTROL.md](../cp270/CONTROL.md) — Verified.**
   - Independent replay of `verify_control.py` passed; additionally explicitly constructed and verified the $8\times$ mod-4 clone lift (480 vertices, 192 high + 288 quadratic, distinct factors in every row, exact mod-4 packet products and full incoming degrees) in [audit_cp269_271.py](../../experiments/cp272/audit_cp269_271.py).

3. **[EXTREME_WEIGHTS.md](../cp270/EXTREME_WEIGHTS.md) — Verified.**
   - Verified the submartingale inequality $\mathbb E[x_{t+1,q}\mid(t,p)]\ge x_{t,p}+\log(\sigma(p^{e_p})/p^{e_p})/(e_p w_{t,p})$ under $\sum_q m_{pq}w_{t+1,q}\le e_p w_{t,p}$, the initial drift $\ge 1/(2e_* m P^\beta)$ (using $\log(1+u)\ge u/2$ on $(0,1]$), optional stopping at $w\ge\beta m$, survival probability $\le(1-\epsilon)^{\lfloor N/k\rfloor}$, and the $k=2,\epsilon=1/3$ application excluding exact role realizations of `CONTROL` beyond $O(1+\log P)$ steps.

### 3. Audit of `cp269`

1. **[TWO_STEP.md](../cp269/TWO_STEP.md) — Accepted (minor expository clarification).**
   - Every mathematical step for $[P,P^{8/5}]\implies N\ll 1+L_N$ and for §4's $[P,P^{5/3}]$ deficit row configuration is sound.
   - *Minor expository note:* §2 line 17 states *"Denote their counts by $B, A, B'$ respectively. Empty groups propagate together. Count each copy."* Throughout §3 ($2A\ge 3B$, $U=3A-4B'$, $D=B'-2U+J$, $B_{\max}\le L_N/(4\log P)$), $B, A, B'$ unambiguously count distinct primes in each group, while factor multiplicities are counted inside row counts $c_p$. Clarifying that sentence avoids misreading $B,A,B'$ as exponent-weighted counts.

2. **[FRONTIERS.md](../cp269/FRONTIERS.md) — Verified.**
   - Verified $dB\le 2B+3d\pi(Y)$ and $A\le B+d\pi(Y)$ ($Y=(X^2+X+1)^{1/3}$) refuting the `cp267` benchmark, second-supplier inequalities $p>2q$ and $z>6q$ (using $q=\Phi_\ell(p)\equiv\ell\not\equiv 0\pmod 3$ for prime $\ell\ge 5$ to get $3\mid k$ and hence $k\ge 6$), and the five-weight chain $m<b<db=l(q)<l(z)<l(y)$ ruling out $\le 4$-weight square invertible stationary components under $r=1$.

3. **[REPAIRS.md](../cp269/REPAIRS.md) — Accepted with localized prose defect in §3 line 28.**
   - §§1, 2, 4 and the star, matched double-star (`1212`, `1414`), and non-disjoint double-star (`1112`, `1223`, `1113`, `1213`, `1114`, `1214`) cases of §3 are verified (including checking `1414` against [cp268/HOSTILE.json](../../experiments/cp268/HOSTILE.json), where subtracting minor 2 from minor 1 gives $(a-c)+d(a-c)+c(d-b)+ac(d-b)$ with nonlinear error $\le 3UD\le 6UD$).
   - **Localized prose defect (§3 line 28, seven disjoint double-star cases):** Line 28 claims that in all seven disjoint cases (`1122`, `1123`, `1124`, `1134`, `1144`, `1234`, `1423`), *"the linear terms are bucket differences, and each remaining polynomial has coefficient absolute sum $\le 16$. Thus all bucket differences from bucket four have size $\le \varepsilon + 16U^2$, while the range is at least $U$, impossible."* Direct symbolic extraction of `leaf_minors` in [cp268/HOSTILE.json](../../experiments/cp268/HOSTILE.json) (recorded in [RESULT.json](../../experiments/cp272/RESULT.json)) shows:
     - `1122` (`a+b`, `-c-d`, `0`) and `1123` (`a+b`, `-c`, `-d`): literally bucket differences from bucket 4.
     - `1124` (`a+b+d`, `-c+d`, `d`), `1134` (`a+b+d`, `d`, `-c+d`), `1144` (`a+b+c+d`, `c+d`, `c+d`), `1234` (`a+d`, `b+d`, `-c+d`), and `1423` (`a-b`, `-b-c`, `-b-d`): one or more linear terms are bucket **sums**, not bucket differences from bucket 4.
   - *Mathematical impact:* **None** — the exclusion of all seven disjoint cases holds even more directly. *Labelled repair suggestion for §3 line 28:* since $a,b,c,d>0$ and every nonlinear part has $\ell_1$-coefficient sum $\le 4$, each positive-sum minor directly bounds its summands by $\varepsilon+4U^2$, and any remaining difference minor then bounds the remaining variable by $2\varepsilon+4U^2 < U$ (as $\varepsilon \le 20U^2/Q$ with $U<10^{-10}, Q>316$), contradicting $\max(a,b,c,d)=U$.
