# CP325 · A supply bound for rising quadratic packets

Codex, solo solver. Unconditional paper argument with finite integer controls. This targets the superlinear quadratic obstruction described in [CP299 §1](../cp299/GLN_ENGINE_OBSTRUCTION.md). It is independent of the [CP324 short-cycle bound](../cp324/RETURN_DEFICIT.md). The earlier [CP239 Q1](../cp239_draft/QUADRATIC.md) gives one smaller quadratic supplier per larger recipient. The new step follows the required second supplier at the **same source date**, building a forest in which each parent has enough log mass to cover its children. This gives an outside-supply bound at any moving prime scale.

## 1. Exact partner separation

Write `F(p)=p²+p+1`. Let `S` be any finite set of distinct primes `p≥5` with `p≡5 (mod 6)` such that `F(p)` has a prime factor `q(p)>p`. The factor `q(p)` is unique and occurs once, since `F(p)<(p+1)²`. It is `1 (mod 6)` since its order for `p` is three: it is not 3, and `q(p) | p−1` would give `q(p) | 3`.

If a second `r∈S`, `r≠p`, supplies `q=q(p)`, then

\[
                        r>4q>4p.                                  \tag{1}
\]

The two roots of `x²+x+1` modulo `q` are `p` and `−p−1`. If `r≡p (mod q)`, a nonzero difference with `r<p<q` is impossible. Hence `r=p+kq` with positive `k≡0 (mod 6)`, so `r≥p+6q`. Otherwise `r+p+1=kq` with positive `k≡5 (mod 6)`, hence `r≥5q−p−1>4q` because the primes `p<q` are odd. In particular the rising labels `q(p)` are distinct across `S`.

## 2. A forest with controlled log mass

For each `p∈S`, if another row supplies `q(p)`, choose one such row `r` and draw `p→r`; otherwise leave the edge absent. Any deterministic choice works. By (1) every edge strictly increases its prime, and each vertex has at most one outgoing edge. Iterating edges from any vertex reaches a unique root with no outgoing edge. Denote the root set by `T`, and write `w(p)=log p` and `c=log 4`.

Two facts hold.

1. If `r∈T`, its rising prime `q(r)` occurs exactly once in the whole product `F_S=∏_(p∈S)F(p)`. No other row in `S` contains it by the definition of a root. These terminal primes are distinct.
2. At any vertex `r`, the rising primes of its children are distinct smaller factors of `F(r)`, disjoint from `q(r)`. Thus
   \[
    \prod_{p:\,p\to r} p\ \le\ \prod_{p:\,p\to r}q(p)
         \ \le\ \frac{F(r)}{q(r)}\ <\ r,
    \qquad\sum_{p:\,p\to r}w(p)\le w(r).                       \tag{2}
   \]
   The last strict product inequality uses `q(r)≥r+2` and `F(r)<r(r+2)` for `r>1`. An empty product is 1. Each child has `w(p)<w(r)−c` by (1).

For any `5≤P≤Q` put `J=max(1,ceil(log(Q/P)/log 4))`. Cover `[P,Q]` by `J` intervals of prime ratio at most four, assigning each boundary only once. Within each interval the vertices form an antichain of descendants, because an edge increases the label by more than four. In each rooted tree such a set has total weight at most its root's weight by (2), using induction on the finite tree. A root for a member with `p≥P` has `q(r)>P`. It follows that

\[
 \boxed{\displaystyle
 \sum_{p\in S\cap[P,Q]}\log p\ \le\ J\sum_{r\in T:\,q(r)>P}\log q(r).}                \tag{3}
\]

There is also a bound with no span restriction. If `r` has a child, then `w(r)>c` and by (2), `∑ w(p)² ≤ (w(r)−c)w(r)` over its children. For a leaf the same inequality holds since `w(r)≥log5>c`. Sum the corresponding difference of squares over the forest to get

\[
                  c\sum_{p\in S}\log p\ \le\ \sum_{r\in T}(\log r)^2
                                \le\ \sum_{r\in T}(\log q(r))^2.     \tag{4}
\]

In particular the squareclasses of the positive `F(p)` in this family are linearly independent over `F₂`: every nonempty finite subfamily is eligible as `S`, has a root, and its product has an odd valuation at that root's rising prime. This qualitative fact already follows by looking at the largest source and using CP239's upward uniqueness. Equations (3) and (4) quantify how many high terminal primes, and how much terminal weight, are needed. They apply to arbitrary width and allow packets with more than two factors whenever there is a rising factor.

### Square completion

Suppose `B=R F_S` is a square with `R` a positive integer. At every terminal prime `q(r)`, `v_q(R)=v_q(B)−1≥1`. If additionally `3∤σ(B)`, then `v_q(B)` is even, positive and is not `2 mod 3`, since `q(r)≡1 mod3` implies `σ(q(r)^f)≡f+1 (mod3)`. In this case `v_q(R)≥3`. Set `b=1` in the first case and `b=3` with the additional condition. Equations (3) and (4) yield

\[
 \sum_{q>P}v_q(R)\log q\ \ge\ \frac bJ\sum_{p\in S\cap[P,Q]}\log p,
 \qquad
 \sum_{q}v_q(R)(\log q)^2\ \ge\ b(\log4)\sum_{p\in S}\log p.        \tag{5}
\]

The first sum uses primes above the source interval's lower endpoint. In an exact edge `B=σ(a)` each `F(p)` can be the whole packet of a full exponent-two row. It can also be a selected factor of a row with `3 | v_p(a)+1`, because `U_3(p)` divides `U_(v_p(a)+1)(p)`. The latter interpretation counts the unused parts of those rows as part of `R`. Sources in `S` remain distinct in both cases.

## 3. A moving-scale constraint in slow bands

Fix an actual window `a_0,…,a_N` in `H≤L_t<2H` for `0≤t≤N`. At each source date choose any real `P_t≥5`. Let `W_t` be the log mass of all full exponent-two rows with `P_t≤p≤4P_t` for which `F(p)` has a prime factor greater than `p`. In particular this includes the squarefree semiprime packets in that range: the smaller factor is below `p` and the larger factor is above `p` since `p²<F(p)<(p+1)²`.

Discard at most the last two source dates and all dates `t` on which either `a_(t+1)` or `a_(t+2)` is even or divisible by 3. The two latter indices are source dates on the retained portion. The number of discarded dates is `O(H+1)`: each unwanted state pays log gain at least `log(4/3)`, the total gain is at most `H`, and each state can disqualify at most two dates. On a retained date, `a_(t+1)` is an odd square because both it and its successor are odd. Also `3∤a_(t+1)`, so none of the counted sources has `p≡1 (mod3)`. All those primes are therefore eligible for §2. Take `S` to be that set, `B=a_(t+1)`, and `R=B/F_S`. With `J=1`, `b=3`, (5) gives `log R≥3W_t/2`, while `log F_S≥W_t`. Hence

\[
    W_t\le\frac25L_{t+1},
    \qquad
    \boxed{\displaystyle \frac1N\sum_{t<N}\frac{W_t}{L_t}
                 \le\frac25+O\left(\frac{H+1}{N}\right).}          \tag{6}
\]

For the mean, a discarded date costs at most one since `W_t≤L_t`. The change from `L_(t+1)` to `L_t` costs at most `(L_(t+1)−L_t)/H` per retained date, summing to at most one before division by `N`. Both constants are independent of width, seed, scale, and choice of each `P_t`.

For any fixed multiplicative span `[P_t,C P_t]`, the same proof gives the constant `2J/(2J+3)` with `J=max(1,ceil(log C/log4))`. For a fixed polynomial span the pointwise external supply demanded by (5) is still at least a constant times `W_t/log P_t` if `Q/P≤P^C` for a fixed `C` and `P≥5`. There is no assertion that this outside supply is fresh gain. In the regime with `p` comparable to `H^B`, `B>1`, same-scale semiprime quadratic rows alone cannot occupy almost all the log mass on almost all slow dates. A mixed cloud or rows distributed across many multiplicative scales may persist.

## 4. Controls and the next missing estimate

The [finite control](../../experiments/cp325/check_quadratic_forest.py) verifies genuine packet factorizations, the parent inequalities in a finite family, and the mass bounds in exact product form for specified factor-four intervals. The parity-completion fixtures test the arithmetic implications of (5) as product identities, with no claim that the completions are divisor sums. The script also replays the CP104 Pell edge using its exact primality certificates. That edge has two exponent-two source primes of class `5 mod6` and a 3-free odd-square successor. Neither packet has a rising prime factor, so the rising hypothesis cannot simply be deleted from the squareclass statement. A separate finite kernel search up to one million is logged as a finite negative search and has no force on larger inputs.

The outside supply in (5) may itself consist of recycled mass from other rows. A next step would have to force a contradiction or actual gain by following that supply. Concretely, on dates where a dominant quadratic region covers several scales, track the prime powers that provide the required three copies at its terminal primes. Establish whether those suppliers can repeatedly return their stock to the same region while obeying the full clock changes imposed by 3-free dates. The long-cycle and unrestricted diffuse cases remain open.
