# CP324 · An arithmetic deficit for short locked returns

Codex, solo solver. Unconditional paper arguments with exact finite controls. The original task is [Erdős #410](../../../reference/410.lean), the divergence of `log a_T / T` on every fixed orbit, where `a_(t+1) = σ(a_t)`. The immediate milestone is a positive lower limit. This checkpoint treats the proposed mechanism in which most of the height can circulate through short high-valuation returns without paying for new prime factors. It uses the static graph from [CP310](../cp310/STATIC_GRAPH_TWO_THIRDS.md), but it does not use its Heavy-Light time estimate, a new transfer cutoff, or polynomial abc.

## 1. An exact bound on the input deficit of a batch

Take a nonempty finite list of prime powers `p_i^e_i` with `e_i ≥ 1`. A prime or a whole row can repeat in this list. Put

\[
 M=\prod_i p_i^{e_i},\qquad S=\prod_i\sigma(p_i^{e_i}),\qquad C=\gcd(M,S),\qquad I=M/C,\qquad O=S/C,
\]
\[
 A=\prod_i p_i,\qquad B=\prod_i(p_i-1),\qquad d=\gcd(A,B),\qquad Y_i=p_i^{e_i+1}.
\]

No assertion that `S = σ(M)` is made when bases repeat. The packet identities give the **positive integer**

\[
 \frac{AI-BO}{d}=\frac{AI}{d}\left[1-\prod_i(1-Y_i^{-1})\right]\ge 1.
\]

Consequently, for `r` rows,

\[
 \boxed{\displaystyle
 \log I\ \ge\ -\log\left(\sum_iY_i^{-1}\right)-\log(A/d)
 \ge \min_i\log Y_i-\log r-\log(A/d).}                         \tag{1}
\]

Indeed, `MA = ∏ Y_i`, `SB = ∏ (Y_i − 1)`, and `0 < 1 − ∏(1 − u_i) ≤ ∑u_i` for the present `u_i = 1/Y_i`. The factor `d` divides the integer difference. Equation (1) has no size, exponent, square, or distinctness hypothesis. It bounds the missing log mass on the input side, not the divisor-sum gain. For any integer divisor `D` of both `M` and `S`, the left side can be weakened to `log(M/D)`.

One application is a selected set of dated vertices. For each prime `q`, internal transfers into selected `q` vertices supply at most the total selected input exponent at `q`. They also use at most the total copies of `q` in the selected outgoing packets. Their product over `q` therefore divides `gcd(M,S)`. The input not covered by these internal transfers must have log mass at least the right side of (1). No identification between distinct dates is needed in this application. A fully followed static return below is different: the last recipient is identified with the first source only after verifying equality of their full exponents.

## 2. One chronological lap

Use `m_t(p) = v_p(a_t) log p` and `f_t(p,q) = v_q(σ(p^v_p(a_t))) log q`, with zero flow from an absent prime. Let `φ` be a static partial injection of primes. Write `Δ_t(p)` for all outgoing flow other than to `φ(p)`. Write `g_t(p)` for the nonnegative row gain. The identities used are

\[
 m_t(p)+g_t(p)=f_t(p,\phi(p))+\Delta_t(p),\qquad m_{t+1}(\phi(p))\ge f_t(p,\phi(p)).       \tag{2}
\]

Consider a cycle `p_0, …, p_(k−1)` of `φ` and follow it from time `t` through `t+k`. Suppose all these `k+1` vertices are occupied, and their full exponents use a fixed value at each label along this lap. In particular the occurrences of `p_0` at `t` and `t+k` have the same exponent. Number the `k` source rows in order. The product of the `k` designated prime-power outputs divides both `M` and `S` in §1. For `M`, each such output is at most the actual receiving exponent by (2). The closing edge uses the equality of the two exponents of `p_0`. For `S`, each comes from its own packet. Thus (1) gives

\[
 \boxed{\displaystyle
 \sum_{j=0}^{k-1}\Delta_{t+j}(p_j)\ \ge
 \min_{0\le j<k}(e_j+1)\log p_j-\log k-\log(A/d).}             \tag{3}
\]

In fact the left side is `log(S/D)` for the product `D` of the designated prime powers. It exceeds `log(M/D)` since `S>M`. No assumption that the cycle is occupied at any one date is used. Neither `q` being a primitive divisor nor largeness of a valuation is required in (3). Fixed exponents at the closing prime are essential to using the entire closing valuation.

**Why the single product gives one minimum, rather than a width-free fraction.** In the distinct-label cycle consider only multilinear polynomials in formal variables `Y_0, …, Y_(k−1)` that vanish on every face `Y_j=0, Y_(j−1)=1` (indices cyclic). Any nonconstant Boolean vector lies on one of these faces. Multilinear interpolation leaves precisely the span of `∏Y_j` and `∏(1−Y_j)`. Cancelling the monomial involving all variables leaves a multiple of `∏Y_j−∏(Y_j−1)`. Each monomial missing just one variable has nonzero coefficient. Thus this class of polynomial identities can save the smallest weight, but cannot force cancellation of all terms of that weight. This limitation is only for the stated class of identities. The control also shows that an abstract cycle supplied from outside at rate `1/k` can pay the one-block deficit on every lap. Such a flow has no claim to arise from integers.

## 3. Actual-window estimate for short static cycles

Fix `0<α<2/3`, `H≥10`, and an exact orbit window `a_0,…,a_N` with `H ≤ L_t = log a_t < 2H` for all `0≤t≤N`, `N≥1`. Put `X=(2H)^α`; take `H` large enough that `X≥3`. Let `G_X` be CP310's in-degree-at-most-one graph on primes at most `X` and `φ` its chosen partial injection. Every directed cycle of `G_X` is retained by `φ`. For an integer `K≥1` let `C_K` be the union of the vertices of all its cycles with length at most `K`. Define

\[
 \begin{split}
 M_t(C_K)&=\sum_{p\in C_K}m_t(p),\\
 U_K&=\sum_{t<N}\sum_{p>X,\ q\in C_K} f_t(p,q),\\
 d(H)&=\max_{2\le j\le 6H}\tau(j),\qquad
 \bar\eta=\frac1N\sum_{t=0}^{N}\frac{\sum_{p>X}m_t(p)}{L_t}.
 \end{split}
\]

Here `j` is integral. There is a constant depending only on `α` such that

\[
 \boxed{\displaystyle
 \frac1N\sum_{t<N}\frac{M_t(C_K)}{L_t}
 \ll_\alpha K\left(\frac1N+\frac{U_K}{NH}+H^{3\alpha/2-1}d(H)\right)
       +K^2 H^{\alpha-1}.}                                      \tag{4}
\]

In particular `U_K ≤ 2HN barη + H`, so `U_K/(NH)` may be replaced by `2 barη + 1/N`. For every fixed `K`, the indicated share vanishes if `H→∞`, `N→∞` and `barη→0`. This does not require `barη log H→0`, zero slope, or an odd-square condition. For varying `K` the displayed right-hand side gives sufficient joint conditions. This result concerns the mass on the cycles, even on dates where individual rows are not locked.

**Spill budget for a union of cycles.** Put `D_t = ∑_(p∈C_K) Δ_t(p)`. The exact balance is
\[
 M_{t+1}(C_K)=M_t(C_K)+\sum_{p\in C_K}g_t(p)-D_t+J_t,
\]
where `J_t` counts all incoming transfers to `C_K` other than from each target's one designated predecessor. This includes non-designated transfers originating inside `C_K`. If their source is at most `X` they are nonedges of `G_X`, because the inherited in-degree bound reserves each column for its cycle predecessor. Otherwise they enter `U_K`. Summing telescopes. Since `M_0(C_K)≤L_0` and total gain through the window is `L_N−L_0`,
\[
 D:=\sum_{t<N}D_t\le L_N+U_K+\sum_{t<N} F_t^{\rm out}(X,X)
 \ll_\alpha H+U_K+NH\,H^{3\alpha/2-1}d(H).                     \tag{5}
\]
The last bound inserts `Y=X=(2H)^α` and `L_t<2H` into CP310 Theorem 1(8). Also `U_K≤∑_(t<N)∑_(p>X)(m_t(p)+g_t(p)) ≤ 2HN barη+(L_N−L_0)`, as asserted. There is no Heavy-Light nesting factor in (5).

**Local exact exponents.** Let `b=(4K+12) log(3H)`. Mark a vertex at a source date `t<N` good if `p∈C_K`, `m_t(p)>b` and `Δ_t(p)<m_t(p)/4`. Let `B_t` be the total mass on other `C_K` vertices, including the absent vertices with mass zero. Then `B_t≤|C_K|b+4D_t`. At a good vertex put `q=φ(p)`, `e=v_p(a_t)`, `h=ord_q(p)`. By construction `q` is odd and different from `p`, and `e≥11`. The lifting term contributes at most `log(e+1)<log(3H)<m_t(p)/6`. By odd-prime lifting, (2) implies `h>1`, `h | e+1`, and `v_q(p^h−1) log q > 7m_t(p)/12`. Since `q^v_q(p^h−1) ≤ p^h−1 < p^h`, we have `h > 7e/12`. If `h` were a proper divisor of `e+1`, then `h ≤ (e+1)/2 ≤ 6e/11`. Therefore `e = ord_q(p)−1`, fixed by the label. This is CP321's local locking inference with the threshold written here explicitly.

**Cap the multiplicity of each charge.** Discard the last `min(K,N)` source dates in the forward count, costing at most `2HK`. From each remaining `(t,p)` with `p∈C_K`, follow the deterministic cycle for `k` steps, through `(t+k,p)` inclusive, where `k≤K` is the cycle's length. Write `m_j=m_(t+j)(φ^j(p))` and `δ_j=Δ_(t+j)(φ^j(p))`. Equation (2) gives `m_j ≤ m_(j+1)+δ_j`. If `j≤k` is the first bad vertex, charge `m_0 ≤ m_j+∑_(i<j)δ_i`. If all vertices are good, the exponents satisfy §2. Let `m_*` be the minimum of the source masses. We have `∑ log p_i + log k ≤ 2K log(3H) ≤ m_*/2`. By (3), `∑_(j<k)δ_j ≥ m_*/2`, and (2) gives `m_0 ≤ m_*+∑_(j<k)δ_j ≤ 3∑_(j<k)δ_j`.

At a fixed offset `j` a charged date determines the starting date and `φ^j` is injective on `C_K`, so each dated vertex can be charged at most once at that offset. Spill uses offsets `0,…,K−1`; bad mass uses `0,…,K`. This includes the last check at `t+k`, which was a source date in the retained window by the trim. Summing and applying (5),
\[
 \sum_{t<N} M_t(C_K)
 \le 2HK+3KD+(K+1)\sum_{t<N} B_t
 \le 2HK+(7K+4)D+(K+1)N|C_K|b.
\]
Divide by `NH`, use `L_t≥H` and `|C_K|≤π(X)≪X/log X`. This proves (4). The trivial case `K≥N` is included by the trimmed term.

## 4. Consequence and stopping boundary

For fixed `K`, (4) independently excludes a positive average log-mass share on cycles of length at most `K` whenever those cycles receive `o(NH)` log mass from above `X` in long windows. Quantitatively a persistent share `ρ>0` forces `U_K/(NH) ≫_α ρ/K` along such windows once the remaining terms in (4) have decayed below `ρ/2`, and hence `barη ≫_α ρ/K`. Large-prime mass elsewhere can be arbitrary in the bound for `U_K`. If the total upper mass is small, the remaining sub-`X` mechanisms must use long cycles or travel down noncyclic parts of the graph. Arbitrarily long cycles can dilute the one-block spill budget, and an estimate converting the remaining flow to Euler gain is still open.

Prior connections and what transfers from them are recorded in [the literature search](RELATED_WORK.md). CP033's [integer-return estimate](../cp033/integer-returns.md) compared the output and input products themselves and used their difference to lower bound gain from a prescribed return. Here the comparison is with the rational product of the limiting Euler factors, which provides the exponentially small gap in (1) and forces missing return mass. The [integer controls](../../experiments/cp324/check_return_deficit.py) exercise repeated bases, compatible primitive-order cycles and the dependence on cycle length. The [saved output](../../experiments/cp324/OUTPUT.txt) records the finite scopes; the cycles are made of genuine row packets with capped receiving exponents, not actual chronological orbit realizations. A useful next arithmetic test is whether overlapping returns can pay a deficit for each disjoint subblock, or whether cheaper mixing routes can sustain the one-block barrier. A different attack on the large quadratic cloud is to match odd target copies on the same date and quantify the required input from rows outside the cloud.
