# Cp298. Exploration of `constantterm/gln`: Verification Taxonomy, Universal `abc` Radical-Transfer Flux & Bounded-Width Exponent Collapse, GRH Composite-Length Sieve, and `abc` / `SharpHigherABC` Analysis of the `cp296` $50/3$ Barrier

Solo solver investigation of [constantterm/gln](https://github.com/constantterm/gln) for Erdős Problem #410 (independent audit pending). Every theorem below explicitly separates **unconditional results** from results **conditional on classical integer `abc`**, **effective integer `abc`**, **rational `SharpHigherABC`**, or **Dirichlet/Dedekind GRH**, and records the exact provenance and independent verification status of each external result in `constantterm/gln` as of 2026-12-29. All helper bounds, Stieltjes GRH constants, exact `Fraction` `(ABC-EXCESS)` LP eliminations at $H = 50/3$, contraction rates, prime-power congruence survival counts, and unconditional odd-square Legendre reciprocity checks are verified in [verify_gln_erdos410.py](../../experiments/cp298/verify_gln_erdos410.py) ([CP298_RECEIPT.json](../../experiments/cp298/CP298_RECEIPT.json)).

---

## 1. Selective Provenance and Verification Map of `constantterm/gln`

We inspected `constantterm/gln` (`129,503` files, ~18.16M lines of Lean 4 v4.34.1; released 2026-12-25) selectively via a blobless directory-tree index and targeted raw file reads, cross-referenced against Andrew V. Sutherland's independent MIT verification record ([math.mit.edu/~drew/gln/](https://math.mit.edu/~drew/gln/), updated `2026-12-29 06:34 UTC`). To prevent conflating unverified claims, conditional scaffolding, and machine-checked proofs, we classify the relevant parts of `constantterm/gln` into four strict categories:

| Category | Modules / Declarations in `constantterm/gln` | Independent Verification Status (2026-12-29) | Relevance to Erdős #410 |
|---|---|---|---|
| **A. Kernel-checked in `Results.All` (`Challenge.lean`)** | `Results.riemann_hypothesis_standard_and_pairs` (including Mathlib's native `_root_.RiemannHypothesis`, `Challenge.lean` L37640), `Results.grandRiemann`, `Results.base_change_induction_strong_artin`, `Results.ramanujan_selberg`, `Results.riemann_hypothesis_automorphic_and_sato_tate`; backed by `GaussianModel/AbcAndZeta/Zeta/RiemannHypothesis/Main.lean` (`NumberField.riemannHypothesis K` via `ExplicitFormula.exists_castelnuovoSeveri`, `FiltrationCone`, `CatZeroCone`). | Sutherland MIT check on `Results-solution.ndjson` (2,314,919 declarations, axioms `propext`, `Classical.choice`, `Quot.sound`): `challenge export`, `con-leche`, `con-leche --compare`, and `nanoda` **PASSED**; `comparator` and `Lean paranoid` **running**; `con-ron` hit arena capacity after accepting 69%. **Human semantic peer review** of the 37,779-line custom definitions in `Challenge.lean` is **pending** (note `_root_.RiemannHypothesis` uses Mathlib's standard built-in definition). | **High (via Dirichlet/Dedekind GRH):** `NumberField.riemannHypothesis` for cyclotomic fields $\mathbb{Q}(\zeta_h)$ yields effective zero-exceptional-modulus Dirichlet GRH, directly upgrading `cp297`'s composite-length Selberg sieve (Theorem 2). Langlands/Sato–Tate/Ramanujan–Selberg/Section Conjecture/$p$-curvature do not directly obstruct unbounded-width divisor-sum orbits. |
| **B. Proved inside library `s17_L0` (separate from `Results.All`)** | `AbcConjecture/NumberFields/Main.lean` (`AbcNumberFields.uniform`), `AbcConjecture/NumberFields/Effective/Main.lean` (`abcQTower`, `uniformTower`, `abcQEff`, `uniformEff`, `uniformOne`), `ZilberPink/ModularCurves/Main.lean` (`zilberPinkModularCurves_holds`). | Built during `build-gln3`, **NOT** listed as top-level targets in `Challenge.lean` / `Results-solution.ndjson`. (Classical integer `abc` and rational `SharpHigherABC` had separate Sutherland checks in `abc-lean`, recorded in `cp179` & `cp244`; semantic peer review remains a separate question.) | **High (via `abc` & effective `abc`):** Yields the Universal `abc` Radical-Transfer Flux Law, Dual Exponent Ceiling, Bounded-Width Exponent Collapse (Theorem 1), and exact collapse of `cp296`'s `AB[1] <-> BA[1]` barrier at $H^* = 50/3$ (Theorem 3). `ZilberPink/ModularCurves` does not directly apply to $\sigma(p^e)$. |
| **C. Conditional `_of` / scaffolding modules** | `AbcConjecture/NumberFields/SharpBound/Main.lean` (`deficiencyLe_of`, `natAt_of`), `TripleExponential/Main.lean`, `Vojta/TripleExponential/Main.lean`, `Vojta/Effective/Statement.lean` (`IntTermsWith`, `VojtaWith`), `Vojta/EffectiveSharp/Statement.lean`, `Roth/SubspaceTheorem/Statement.lean`, `Consequences/NumberFields/Statement.lean` (`SUnitLinear`, `ThueMahler`, `Superelliptic`, `SchinzelTijdeman`), `UniformBoundedness` (`PreperiodicBoundOverOf`), `ZilberPink/Tori/Statement.lean` (`TermsRel -> ZilberPinkAtypicalInTori`). | Statements and conditional implication lemmas (`..._of`), **not** standalone unconditionally instantiated theorem endpoints in `gln`. | Must NOT be cited as proved theorems of `gln` without auditing full instantiation. (`SharpHigherABC` / `NTermAbcInequality` is used in Theorem 3(2) strictly as an explicit conditional hypothesis via `cp244`.) |
| **D. Classical / elementary `ForMathlib/` tools** | `ForMathlib/NumberTheory/LargeSieve/Quadratic/` (Heath-Brown's quadratic large sieve), `Nagell/`, `SixExponentials/`, `LFunction/Artin/Chebotarev.lean`, `GeometryOfNumbers/SmallKernel.lean` (`freiman_rectification`), `Entropy/MethodOfTypes.lean`, `Arithmetic/DivisorBound.lean`. | Standard classical theorems formalized in Lean. | Inspired our unconditional Odd-Square Quadratic Reciprocity Law (Proposition 4.1) and exact negative control on Heath-Brown's quadratic large sieve (§4). |

---

## 2. Main Mathematical Results

Maintain the notation of [cp291](../cp291/SELBERG_SIEVE_AND_MESOSCOPIC_FUSION.md), [cp296](../cp296/THRESHOLD_50_3_AND_ODD_SLOTS.md), and [cp297](../cp297/COMPOSITE_SIEVE_DIFFUSE_EXTINCTION.md): along an inclusive divisor-sum orbit $a_{t+1} = \sigma(a_t)$ ($n > 1$), $L_t := \log a_t$, $g_t := L_{t+1} - L_t = \log(\sigma(a_t)/a_t)$, $U_d(p) := (p^d - 1)/(p - 1)$, $r_t := (\log\operatorname{rad}(a_t))/L_t$, and for $a_{t+1} = \prod_q q^{f_q}$ define the **distinct-supplier multiplicity**
\[
   c_t(q) \;:=\; \#\bigl\{p \mid a_t : q \mid U_{e_p + 1}(p)\bigr\} \;\in\; \bigl[1,\, \min(f_q, \omega(a_t))\bigr].
\]

### Theorem 1 (Universal `abc` Radical-Transfer Flux Law, Dual Exponent Ceiling, and Bounded-Width Exponent Collapse — Conditional on Plain Classical Integer `abc`)

*Assume the classical integer `abc` conjecture (for every $\varepsilon > 0$ there exists $K_\varepsilon \ge 1$ such that every coprime $A + B = C$ with $A, B > 0$ obeys $C \le K_\varepsilon \operatorname{rad}(ABC)^{1 + \varepsilon}$; proved in `constantterm/gln` at `AbcConjecture/NumberFields/Effective/Main.lean` with effective $K_{1/(n+1)} = \mathrm{tower}(10, 2^{15}(n + 2))$).*

1. *(Exact Pointwise Flux Law — zero width, weight, exponent, or slow-band assumptions.)* *For every $\varepsilon > 0$ and every odd square $a_t = \prod_{p} p^{e_p} > 1$ ($a_{t+1} = \sigma(a_t) = \prod_q q^{f_q}$),*
   \[
      \sum_{q \mid a_{t+1}} \bigl(f_q - c_t(q)\bigr)\log q
      \;<\; \log\operatorname{rad}(a_t) + g_t + \frac{3}{2}\varepsilon\, L_t + (\log K_\varepsilon)\,\omega(a_t). \tag{1}
   \]
   *Consequently, for every $\varepsilon > 0$ there exists $L_0(\varepsilon) \ge 200$ (effective from `abcQTower`) such that for **every** odd square $a_t$ with $L_t \ge L_0(\varepsilon)$,*
   \[
      \sum_{q \mid a_{t+1}} \bigl(f_q - c_t(q)\bigr)\log q \;\le\; \log\operatorname{rad}(a_t) + 2\varepsilon\, L_t. \tag{2}
   \]
2. *(Dual Exponent-Ceiling Law.)* *For every odd square $a_t$ with $L_t \ge L_0(\varepsilon)$ and every threshold $K > \omega(a_t)$,*
   \[
      \mathcal{E}_{t+1}(K) \;:=\; \frac{1}{L_{t+1}}\sum_{\substack{q \mid a_{t+1} \\ f_q \ge K}} f_q\log q
      \;\le\; \frac{K}{K - \omega(a_t)}\bigl(r_t + 2\varepsilon\bigr). \tag{3}
   \]
   *In particular, whenever $a_t$ has diverging exponents ($r_t \to 0$, as on `cp297`'s residual diffuse cloud), $a_{t+1}$ carries $o(1)$ mass on exponents $\ge 2\omega(a_t)$, and $c_t(q) = (1 - o(1)) f_q$ holds on $100\% - o(1)$ of the log-mass of $a_{t+1}$.*
3. *(Universal Bounded-Width Radical Floor, Bounded-Exponent Mass Floor, and Unrestricted-Exponent Exponential Growth Criterion.)* *Fix any width $W \ge 2$ and $\varepsilon \in (0, \frac{1}{16})$. On every odd-square step $a_t \to a_{t+1}$ with $L_t \ge L_0(\varepsilon)$ and $\omega(a_t) \le W$ (**no bound on $\omega(a_{t+1})$ or on any exponent**):*
   - *Radical transfer:* $r_t + W\, r_{t+1} \ge 1 - 2\varepsilon$, hence (as $r_t \le \frac{1}{2}$)
     \[
        r_{t+1} \;=\; \frac{\log\operatorname{rad}(a_{t+1})}{L_{t+1}} \;\ge\; \frac{1 - 4\varepsilon}{2 W}. \tag{4}
     \]
   - *Bounded-exponent mass floor:* If $a_{t+1}$ is also an odd square, then
     \[
        \mu_{t+1}^{\le 4 W - 2}(a_{t+1}) \;=\; \frac{1}{L_{t+1}}\sum_{\substack{q \mid a_{t+1} \\ f_q \le 4 W - 2}} f_q\log q \;\ge\; \frac{1 - 8\varepsilon}{2 W}. \tag{5}
     \]
   - *Heavy-row exponent-kill when $\omega(a_{t+1}) \le W$ too:* $\log P^+(a_{t+1}) \ge \frac{1 - 4\varepsilon}{2 W^2} L_{t+1}$, and every prime power $p^e \parallel a_t$ obeys $\max_{q \mid U_{e+1}(p)}\log q \ge \frac{1 - 3\varepsilon}{2 W} x_{t,p} - \frac{\log K_\varepsilon}{W}$ (instantly converting arbitrarily huge exponents at $p$ into bounded-exponent primes of weight $\ge \frac{x_{t,p}}{3 W L_{t+1}}$).
   - *Unrestricted-exponent bounded-width exponential growth criterion:* Fix any seed $n > 1$, any width $W \ge 2$, and any $\delta > 0$. If the set of dates $t$ with $\omega(a_t) \le W$ and $\mu_{t+1}(L_{t+1}) \ge 1 - \frac{1}{2 W} + \delta$ has positive lower density (with **no exponent bound**), then $\liminf_{T \to \infty} L_T / T > 0$.

*Proof.*
1. For each $p^e \parallel a_t$, $d := e + 1 \ge 3$ is odd and $1 + (p - 1) U_d(p) = p^d$ is coprime. Classical `abc` gives $p^d \le K_\varepsilon (p(p - 1)\operatorname{rad}(U_d(p)))^{1 + \varepsilon} < K_\varepsilon (p^2 \operatorname{rad}(U_d(p)))^{1 + \varepsilon}$, so
   \[
      \log\operatorname{rad}(U_d(p)) \;>\; \frac{d}{1 + \varepsilon}\log p - 2\log p - \log K_\varepsilon
      \;\ge\; (e - 1)\log p - \frac{3}{2}\varepsilon\, e\log p - \log K_\varepsilon
   \]
   (since $e \ge 2 \implies e + 1 \le \frac{3}{2} e$). Subtracting from $\log U_d(p) = e\log p + g_{t,p}$ yields $\sum_{q \mid U_d(p)} (v_q(U_d(p)) - 1)\log q < \log p + g_{t,p} + \frac{3}{2}\varepsilon\, e\log p + \log K_\varepsilon$. Summing over $p \mid a_t$ and swapping sums gives (1). Unconditionally, $\sigma(a_t)/a_t \le \sum_{m=1}^{a_t} 1/m \le 1 + L_t$ gives $g_t \le \log(1 + L_t)$, and $a_t \ge \omega(a_t)! > (\omega(a_t)/e)^{\omega(a_t)}$ gives $\omega(a_t) < 2 L_t / \log L_t$ for all $L_t \ge 200$ (since $2\sqrt{L} > e\log L$ for $L \ge 200$). Choosing $L_0(\varepsilon) \ge 200$ so $\frac{\log(1 + L)}{L} + \frac{2\log K_\varepsilon}{\log L} \le \frac{1}{2}\varepsilon$ for all $L \ge L_0(\varepsilon)$ yields (2).
2. Whenever $f_q \ge K > \omega(a_t)$, $f_q - c_t(q) \ge f_q - \omega(a_t) \ge (1 - \omega(a_t)/K) f_q$. Dividing (2) by $L_{t+1} > L_t$ yields (3).
3. When $\omega(a_t) \le W$, $c_t(q) \le W$ gives $L_{t+1} - W\log\operatorname{rad}(a_{t+1}) \le \sum_q (f_q - c_t(q))\log q \le \log\operatorname{rad}(a_t) + 2\varepsilon L_t$, so dividing by $L_{t+1} > L_t$ gives $1 - W r_{t+1} \le r_t + 2\varepsilon$. Since $a_t$ is an odd square, $r_t \le \frac{1}{2}$, proving (4). If $a_{t+1}$ is also an odd square ($f_q \ge 2$), then $\sum_{f_q \ge 4 W} \log q \le \frac{1}{4 W} L_{t+1}$; subtracting from (4) leaves $\sum_{f_q \le 4 W - 2}\log q \ge \frac{1 - 8\varepsilon}{4 W} L_{t+1}$, and multiplying by $2 \le f_q$ proves (5). When $\omega(a_{t+1}) \le W$, $\log P^+(a_{t+1}) \ge \frac{1}{W}\log\operatorname{rad}(a_{t+1})$ and $\max_{q \mid U_{e+1}(p)}\log q \ge \frac{1}{W}\log\operatorname{rad}(U_{e+1}(p))$ are immediate. Finally, if $\liminf L_T/T = 0$, on a zero-slope subsequence $T_j \to \infty$ the density of non-odd-square dates is $o(1)$ (`cp291` eq. (15)), while on every remaining witness date $t$ (choosing $\varepsilon = \delta W / 16$), $\mu_{t+1}^{\le 4 W - 2}(L_{t+1}) \ge \mu_{t+1}^{\le 4 W - 2}(a_{t+1}) - (1 - \mu_{t+1}(L_{t+1})) \ge \frac{\delta}{2}$, contradicting `cp291` Corollary 1.1 Part 1 at $E = 4 W - 2$. $\square$

---

### Theorem 2 (Effective GRH-Upgraded Composite-Length Selberg $\Lambda^2$ Sieve — Conditional on Dirichlet/Dedekind GRH)

*Assume GRH for Dirichlet $L$-functions (implied by `NumberField.riemannHypothesis` for cyclotomic fields $\mathbb{Q}(\zeta_h)$ in `GaussianModel/AbcAndZeta/Zeta/RiemannHypothesis/Main.lean` and by `Results.grandRiemann` in `Challenge.lean`), in the standard effective form $|\theta(t; h, 1) - t/\varphi(h)| \le C_{\mathrm{GRH}}\, t^{1/2}(\log(h t))^2$ for all $h \ge 3$ and $t \ge 3$ (Davenport Ch. 20; Montgomery–Vaughan Theorem 13.1; Iwaniec–Kowalski Theorem 5.15).*

1. *(Uniform GRH Composite-Length Sieve — zero exceptional modulus, effective constants.)* *Set $c_0 := \frac{1}{5}\exp(-20 C_{\mathrm{GRH}}) > 0$. Let $d \ge 3$ be odd, let $\mathcal{H} \subseteq \{h \mid d : h > 1\}$ be nonempty with $k := |\mathcal{H}|$ and $H_{\max} := \max\mathcal{H}$. For all $X \ge 500$ and $Y \ge 3$ such that $Y' := \min(Y, X^{1/(264 k)}) \ge 16$, $k \le \frac{\log X}{264\log\log(16 X)}$, $H_{\max} \le \exp\bigl(\frac{\log Y'}{\log\log(16 Y')}\bigr)$, and $H_{\max}^2 (\log(3 H_{\max}))^8 \le Y'$ (automatically implied by the preceding inequality whenever $Y' \ge e^{43}$),*
   \[
      \#\bigl\{p \le X : p \text{ prime},\; P^-(U_d(p)) > Y\bigr\}
      \;\le\; \frac{17\, X}{(\log X)\,\left(c_0\,\frac{\log Y'}{\log(3 H_{\max})}\right)^k}. \tag{6}
   \]
2. *(Upgraded Slow-Band Extinction — removing Landau–Page's $(\log Y_*)^{1/4}$ cap and divisor halving.)* *On every nonempty dyadic slow band $[l, r) = [s(H), s(2H))$ ($H \ge 500$, $M = N/H \ge 100$), let $1 \le k \le \frac{\log H}{264\log\log(16 H)}$, $Y_* := \min(M/(\log M)^2, H^{1/(264 k)}) \ge e^{43}$, and let $Q \in \bigl[3,\, \exp\bigl(\frac{\log Y_*}{\log\log(16 Y_*)}\bigr)\bigr]$ satisfy $c_0 \log Y_* > \log(3 Q)$. Then for every $D \ge 2$ and $\Psi \ge 1$,*
   \[
      \frac{1}{N}\sum_{t = l}^{r - 1} \mu_t^{\le D,\, (Q,\, \tau \ge k + 1)}(L_t \Psi)
      \;\le\; \frac{9\, D \Psi\, Q}{\left(c_0\,\frac{\log Y_*}{\log(3 Q)}\right)^k} + \frac{5}{(\log M)^2}. \tag{7}
   \]
   *In particular, compared with unconditional `cp297` Theorem 3(3): (i) every divisor cutoff $Q = \exp((\log Y_*)^\theta)$ with arbitrary $\theta \in (0, 1)$ (vs $\theta = 1/4$ in Landau–Page) achieves the full saving $(c_0 (\log Y_*)^{1 - \theta})^{\tau(d_0) - 1}$ with zero exceptional modulus and applies to prime powers $d_0 = q^a$ as well as squarefree $d_0$; (ii) at the maximal Rankin cutoff $Q = \exp\bigl(\frac{\log Y_*}{\log\log(16 Y_*)}\bigr)$, the base remains $\ge (1 - o(1)) c_0 \log\log(16 Y_*) \to \infty$.*

*Proof.* Set $t_0 := H_{\max}^2 (\log(3 H_{\max}))^8 \in (H_{\max}, Y']$. For every $h \in \mathcal{H}$, since $H_{\max} \ge 3$ ($\log(3 H_{\max}) \ge \log 9 > 2.19$), we have $\log t_0 = 2\log H_{\max} + 8\log\log(3 H_{\max}) \le 5\log(3 H_{\max})$ (verified ratio $\le 0.8472$), so $\log\log Y' - \log\log t_0 \ge \log\bigl(\frac{\log Y'}{5\log(3 H_{\max})}\bigr)$. On $[t_0, Y']$, $t > H_{\max}$ gives $\log(h t) < 2\log t$, so $\varphi(h)|E_h(t)| \le 4 C_{\mathrm{GRH}}\, H_{\max}\, t^{1/2}(\log t)^2$. In `cp297` Stieltjes identity eq. (15):
- Boundary term: $\varphi(h)\frac{|E_h(t)|}{t\log t} \le 4 C_{\mathrm{GRH}}\, H_{\max}\frac{\log t}{t^{1/2}} \le 4 C_{\mathrm{GRH}}\frac{\log t_0}{(\log(3 H_{\max}))^4} \le 4 C_{\mathrm{GRH}}$ (since $t \mapsto (\log t)/t^{1/2}$ decreases on $[e^2, \infty)$ and $t_0 > 4800$).
- Integral term: $\varphi(h)\int_{t_0}^{Y'} |E_h(t)|\frac{2}{t^2\log t}\, dt \le 8 C_{\mathrm{GRH}}\, H_{\max}\int_{t_0}^{\infty}\frac{\log t}{t^{3/2}}\, dt = 8 C_{\mathrm{GRH}}\, H_{\max}\frac{2\log t_0 + 4}{t_0^{1/2}} < 16 C_{\mathrm{GRH}}$ (verified factor $< 0.9006 < 2$).
Thus $\varphi(h)\sum_{H_{\max} < q \le Y',\, q \equiv 1 \pmod h}\frac{1}{q} \ge \log\bigl(\frac{\log Y'}{5\log(3 H_{\max})}\bigr) - 20 C_{\mathrm{GRH}} = \log\bigl(c_0\frac{\log Y'}{\log(3 H_{\max})}\bigr)$. Summing over $h \in \mathcal{H}$ and applying unconditional `cp297` Proposition 1 proves (6). Part 2 follows by the union bound over at most $\frac{1}{2} Q$ odd $d_0 \le Q$ with $\tau(d_0) \ge k + 1$ (selecting a fixed $k$-element subset $\mathcal{H}$) plus the `cp297` bad-date bound $\le 5/(\log M)^2$. $\square$

---

### Theorem 3 (Exact `abc` Collapse and `SharpHigherABC` Resolution of `cp296`'s $H^* = 50/3$ Barrier)

*Consider the relative-window real-weight automaton of [cp294](../cp294/RELATIVE_BOUNDARY.md) and [cp296](../cp296/THRESHOLD_50_3_AND_ODD_SLOTS.md) at the sharp unconditional barrier $H^* = 50/3$ ($\lambda^* = 3/50$).*

1. *(Plain classical `abc` — `(ABC-EXCESS)`.)* *Under plain classical integer `abc`, every row $i$ ($e_i \ge 2$ even) of every transfer matrix $M$ on an asymptotic relative-window orbit obeys the exact linear inequality*
   \[
      \sum_{j : M_{ij} \ge 1} (M_{ij} - 1)\, y_j \;\le\; x_i
      \qquad\Longleftrightarrow\qquad
      \sum_{j : M_{ij} \ge 1} \bigl(e_i (M_{ij} - 1) - M_{ij}\bigr)\, y_j \;\le\; 0. \tag{8}
   \]
   *At $H = 50/3$ (across all 66 even shapes, without invoking `cp296`'s separate $e \in \{8, 14\}$ exclusion):*
   - *(8) immediately eliminates `11,576` of `13,310` initial edges (`87.0%`), killing `AB[0]`, `AB[1]`, and `BA[0]` — and destroying `cp296`'s pairwise-distinct barrier `AB[1] <-> BA[1]` outright (row 4 of `AB[1]` yields the classical `abc` triple $3 + 4 q_1^2 q_2 q_3^4 = (2 p_4 + 1)^2$ of quality $37/35 > 1$; row 1 of `BA[1]` violates (8) by a factor of 4 at `cp296`'s weights).*
   - *After reachability (`1,575`), modular peel mod `3, 5, 7, 11, 13` (`1073 -> 13 -> 11 -> 11 -> 11`), stitch, and exact `Fraction` 2-step and 3-step ABC-LP, **exactly 3 edges** survive at $H = 50/3$:*
     - *Unique `A -> B` edge:* `AB[2]` $= ((0,1,1), (1,0,1), (1,2,2), (2,1,2))$ on $(2,2,2,2) \to (4,4,6)$;
     - *Two `B -> A` edges:* `BA[1]` $= ((0,0,1,2), (1,2,0,0), (1,0,1,0))$ (via column permutation $(x_3, x_1, x_4, x_2)$) and `BA[2]` $= ((0,1,1,1), (1,0,1,1), (1,1,0,0))$ (via column permutation $(x_3, x_4, x_1, x_2)$).
   - *Every infinite orbit at $H = 50/3$ under (8) forces $y_3 = 1$, $y_1 + y_2 = 8/3$, and contracts exponentially ($y'_1 - y'_2 = \frac{3}{8}(y_1 - y_2)$ on `BA[1]`, $\frac{1}{8}(y_1 - y_2)$ on `BA[2]`) to the **unique symmetric fixed point** $y = (\frac{4}{3}, \frac{4}{3}, 1)$, $x = (\frac{7}{6}, \frac{7}{6}, 3, 3)$, while surviving prime-power congruences mod $4, 8, 16, 32, 9, 27, 25, 49$ (`512`, `729`, `236`, `1050` recurrent `B`-states).*
2. *(Rational `SharpHigherABC` via `cp244` $k = 2$ expansion.)* *On the unique surviving `A -> B` edge `AB[2]`, the two quadratic rows $\{3, 4\}$ satisfy $2(h_3 + h_4) = 6(y_1 + y_2) + 8 y_3 > 4(y_1 + y_2) + 6 y_3 = L_{t+1}$ (and $R(\{3, 4\}) = y_1 + y_2 + y_3 < \frac{3}{2}(y_1 + y_2) + 2 y_3 = x_3 + x_4$) for **every** positive weight vector $(y_1, y_2, y_3) > 0$ (at the fixed point: $24 > 50/3$ and $11/3 < 6$). Thus conditional on rational `SharpHigherABC` (`cp244` §1 & §3, `NTermAbcInequality`), every sufficiently large realization of `AB[2]` forces $(p_3^3, p_4^3)$ onto a fixed exceptional algebraic curve $P(X_3, X_4) = 0$.*

*Proof.* (8) is the asymptotic scaling limit of $\sum_{q \mid U_d(p)}(v_q(U_d(p)) - 1)\log q \le (1 + o(1))\log p$ from Theorem 1. The finite elimination, 2-step and 3-step exact `Fraction` LP feasibility, fixed point, contraction factors $1/8$ and $3/8$, `AB[1]` quality $37/35$, and prime-power congruence survival are verified in `verify_gln_erdos410.py` (`CP298_RECEIPT.json`). Part 2 is immediate from `cp244` eq. (1) with $I = I_2 = \{3, 4\}$ ($c_2 = 2$). $\square$

---

## 3. Unconditional Transfer Reciprocity and Negative Controls from `ForMathlib/`

**Proposition 4.1 (Universal Odd-Square Quadratic Reciprocity Law — 100% Unconditional).** *For every odd square $a_t = \prod p^{e_p}$, every prime $p \mid a_t$, and every prime $q \mid \sigma(p^{e_p})$ (including $q \mid (e_p + 1)$), the Legendre symbol obeys $\left(\frac{p}{q}\right) = +1$.*

*Proof.* Since $a_t$ is an odd square, $p \ge 3$ and $d := e_p + 1 \ge 3$ are odd, and $q \ne p$ (as $U_d(p) \equiv 1 \pmod p$) and $q \ge 3$ (as $U_d(p) \equiv d \equiv 1 \pmod 2$). If $p \equiv 1 \pmod q$, then $\left(\frac{p}{q}\right) = \left(\frac{1}{q}\right) = +1$. Otherwise $r := \operatorname{ord}_q(p) > 1$ divides both the odd integer $d$ and the even integer $q - 1$, hence $r \mid \frac{q - 1}{2}$, so $p^{(q - 1)/2} \equiv 1 \pmod q$ and Euler's criterion gives $\left(\frac{p}{q}\right) = +1$. $\square$

- **Negative control on Heath-Brown's Quadratic Large Sieve (`ForMathlib/NumberTheory/LargeSieve/Quadratic/`):** Combining Proposition 4.1 with Heath-Brown (1995) bounds any complete bipartite transfer block $P \times Q \subseteq E(a_t \to a_{t+1})$ ($P \subseteq [1, N]$, $Q \subseteq [1, M]$) by $|P|\,|Q| \ll_\varepsilon (M N)^\varepsilon (M + N)$. However, on the sub-linear regime $M = N = L_t$, this is already dominated by the elementary energy bound $|P|\,|Q| \le \sum_{p \in P} e_p \le L_t/\log P^-(a_t)$, and on sparse transfer graphs ($|E| \approx L_t/\log L_t$) half of all pairs $(p, q)$ already satisfy $\left(\frac{p}{q}\right) = +1$.
- **Why neither `GRH` nor plain `abc` alone yet resolves full Erdős #410 (exact remaining barriers):**
  1. *Sub-linear growing prime-length diffuse cloud (Regime II):* On $p \le L_t$ with $e_p = \ell_p - 1 \gg (\log U)^{1/2 - \delta}$ ($\ell_p$ prime, e.g. $M = (\log L_t)^2$, $\ell_p \approx \log L_t$), even under GRH the true prime count $\#\{p \le L_t : P^-(\Phi_\ell(p)) > Y\} \asymp \frac{L_t}{(\log L_t)\log Y}$ exceeds the required $\sim \frac{L_t}{\ell \log L_t}$ primes whenever $\ell > \log Y$. Plain `abc` forces $c_t(q) = (1 - o(1)) f_q$ (Theorem 1), but does not by itself forbid $L_t$-smooth realizations of $U_\ell(p)$ with high multiplicity collisions.
  2. *Super-linear diffuse prime cloud (Regime III):* On $p \approx L_t^B$ ($B > 1$) with $e_p = 2$, $1 + p + p^2 = q_1 q_2$ is already squarefree ($c_t(q) = f_q$, obeying plain `abc` with zero excess) and escapes both `cp297`/Theorem 2 sifting and `cp291`/`cp293` repulsion cutoffs.
  3. *Real-weight barrier beyond $H = 50/3$:* Plain `abc` `(ABC-EXCESS)` does not eliminate `AB[2] <-> BA[2]` at $H = 50/3$; resolving `AB[2]` requires `SharpHigherABC` (`cp244` $k = 2$ expansion) plus exceptional-curve control (`cp250`).

Both unconditional exponential growth ($\liminf L_T / T > 0$) and full Erdős #410 ($L_T / T \to \infty$) remain open.
