# Minimal-clock collisions in a near-critical column

cp129 bounded solver investigation, Sophie branch, 8 December 2026. This is a new paper derivation extending the cp128 path mask. It reuses the simultaneous-prime-product idea recorded in cp104 and the simplex count recorded in cp120. No claim of external mathematical novelty is made. The new ingredient relative to the inspected cp104 statement is to replace the whole Teichmuller group of size q-1 by the H-torsion group, where H is the least common multiple of the selected minimal clocks.

**Status:** paper proof plus exact finite diagnostics. No Lean or protected Comparator acceptance is claimed for this result. It is an auxiliary estimate for specified path columns, not either polarity of Erdos #410.

## Original target and precise scope

The frozen target remains that every fixed inclusive-sigma orbit starting from n>=2 has kth root tending to infinity. Its full negation requires one fixed n>=2 and one fixed C>1 with a_k(n)<=C^k at arbitrarily late k. The results below establish neither conclusion.

Fix an odd receiving prime q and distinct supplier primes p_1,...,p_d, where d>=2. Let h_i=ord_q(p_i)>1, and use the full source exponent e_i=h_i-1. Thus these are minimal clocks. Define

    R_h(p) = (p^h-1)/(p-1),
    nu_i = v_q(R_(h_i)(p_i)) = v_q(p_i^(h_i)-1),
    pi_i = nu_i log q / log R_(h_i)(p_i),
    H = lcm(h_1,...,h_d),
    B = min_i ((h_i-1) log p_i).

Since h_i>1 is the order, q does not divide p_i-1. Every h_i divides q-1, so H divides q-1. No assumption about other suppliers or the merged q-exponent is used.

## 1. An exact simultaneous bound

For the above suppliers,

    min_i pi_i < (d! H product_i(log p_i))^(1/d) / B.        (1)

In particular, if the right-hand side is at most alpha, then one selected edge has pi_i<alpha. This estimate uses the full actual packet weights.

**Proof.** Put k=min_i nu_i>=1. All p_i satisfy p_i^H=1 modulo q^k. The polynomial X^H-1 has at most H roots modulo q^k. Indeed it has at most H roots modulo q; because q does not divide H and no root is zero, each root lifts uniquely at every higher power. Uniqueness follows directly from

    (x+t q^j)^H = x^H + H x^(H-1) t q^j mod q^(j+1).

All products product_i p_i^(j_i), with nonnegative integer j_i and

    sum_i j_i log p_i < k log q,

are distinct positive integers less than q^k by unique prime factorization. They give distinct residues modulo q^k, each a root of X^H-1. Their number N is therefore at most H.

Write a_i=log p_i and T=k log q. The open simplex of nonnegative real x_i satisfying sum a_i x_i<T has volume T^d/(d! product a_i). Coordinatewise flooring maps it into the union of the N unit cubes anchored at the admissible integer vectors: flooring only decreases the weighted sum. Thus

    (k log q)^d <= d! H product_i(log p_i).                 (2)

Choose an index j with nu_j=k. Since R_(h_j)(p_j)>p_j^(h_j-1),

    min_i pi_i <= pi_j
      < k log q / ((h_j-1)log p_j)
      <= (d! H product_i(log p_i))^(1/d)/B.

This proves (1). The simplex boundary has measure zero, so use of strict inequalities causes no endpoint loss.

**Relation to the old source.** cp104/solver-extended/GENERIC_INTRINSIC.md bounds k log q using q-1 and a box with coefficient d. Its proof applies to a wider group but misses the extra order information used here. cp120/coordinator/CORRELATED_EDGE.md already uses the two-dimensional simplex count for a different two-edge relation and a subgroup of size at most 2(e+1). These arguments motivate (2); they do not themselves state the present full-width result.

## 2. A convenient integer criterion

Suppose q<p_i<=q^2 and put m=min_i(h_i-1). Then min log p_i>log q and max log p_i<=2log q, so

    product_i(log p_i) <= 2^(d-1) (min_i log p_i)^d.

Equation (1) implies

    min_i pi_i < (2^(d-1) d! H)^(1/d)/m.                  (3)

Consequently one edge has pi_i<3/4 whenever

    (3m)^d >= 2^(3d-1) d! H.                             (4)

For a pair, this is simply

    9 min(h_1-1,h_2-1)^2 >= 64 lcm(h_1,h_2).             (5)

The criterion accommodates different clocks. For example, the lcm is reduced when large common factors occur. It also immediately recovers a q^(1/d)-scale test by using H<=q-1. It is not necessary to use that weaker replacement.

## 3. Equal clocks of arbitrarily large size

For two suppliers with the same minimal clock h, (3) gives

    min(pi_1,pi_2) < rho(h) := 2 sqrt(h)/(h-1).            (6)

For every h>=9, rho(h)<=3/4. The exact integer verification is

    9(h-1)^2 - 64h = (h-9)(9h-1) >= 0.

Thus **two distinct suppliers with a common minimal clock h>=9 force a uniform packet gap**, with no upper bound on h. This treats genuinely unbounded minimal clocks outside the finite-exponent alternative in cp128.

For a class of r>=2 suppliers all having this same h, (6) applies to every pair. At most one share can be at least rho(h), and each share is at most 1. Hence

    sum_i pi_i <= 1+(r-1)rho(h).                          (7)

For a full-width b column with all b clocks equal to h>=9, the normalized reciprocal-weight column sum is at most

    [1+(b-1)rho(h)]/b <= 1-(b-1)/(4b).

As h increases the displayed bound tends to 1/b. The statement controls a column with its unmodified edge weights; it does not replace the full q-exponent by a count of selected suppliers.

## 4. Extension of the cp128 capture theorem

Retain all parameters, birth rules, first-hit convention and column restrictions in cp128/CRITICAL_DESCENT.md. Increase Y to at least b+1 if necessary. At any width-b nonterminal column, add the following alternative to its three admission conditions:

4. Some subset I of d>=2 selected suppliers has minimal clocks h_i, and satisfies (4), with H=lcm_(i in I)(h_i) and m=min_(i in I)(h_i-1).

To justify this without an extra size assumption, first use cp128's far-edge alternative if present. Otherwise every selected supplier satisfies

    b <= (p_i-1)/(q-1) < b+epsilon,

where epsilon<1. Consequently

    q < p_i < (b+1)q <= q^2,

and (4) applies. There is an edge of share <3/4. Thus the same normalized column estimate vartheta_z in cp128 applies. Its two envelopes and its entire all-delay first-capture estimate (2) remain valid with this enlarged path mask and the same constants. This is an actual rigorous consequence of the new lemma.

In particular, a near-critical full column with a pair of equal minimal clocks h>=9 is now admitted, including unbounded h. The same holds for sufficiently overlapping unequal clocks by (5), or for any larger subset meeting (4).

## 5. Other arithmetic tests and their limitations

### Bounded prime divisors of a minimal clock

If ell is a prime divisor of h, put a=h/ell. The factorization

    R_h(p) = R_a(p) R_ell(p^a)

has q not dividing its first factor because the order is h. Thus q^nu divides R_ell(p^a). Since R_ell(p^a)<2p^(h-a), and log p>=log 2,

    pi_q(p,h-1) < (h-a+1)/(h-1)
                    = 1-(a-2)/(h-1).

When a>=4 this is at most 1-1/(2ell). Therefore clocks with a bounded prime divisor have a uniform gap once the clock is sufficiently large. A bounded list of the remaining clocks is already covered by cp128's finite-exponent argument. This alone leaves prime clocks and clocks whose least prime divisor tends to infinity.

### Yamada and Stewart, kept separate from (1)--(7)

The primary PDF of Yamada, arXiv:math/0607072v3, physical PDF p.2, Theorem 1.2, displayed (6), states for an odd prime base x and a distinct valuation prime q:

    v_q(x^(q-1)-1)
      <= floor(283(q-1) log 2 log(2x)/(log q)^2)+4.

The published article is T. Yamada, *A note on the paper by Bugeaud and Laurent ...*, Journal of Number Theory 130 (2010), 1889--1897, DOI 10.1016/j.jnt.2010.02.018; the published numbering is Theorem 2, equation (7). The application uses x=p>q>=3, hence two distinct odd primes. No ordering of the two primes, exclusion of Wieferich primes, or extra hypothesis about the valuation occurs in the special prime-base statement. On a minimal clock h|q-1, LTE gives nu=v_q(p^(q-1)-1), so this controls the share for clocks on the q/log q scale. It is weaker asymptotically than the Stewart estimate already used at cp102.

Primary URLs:

- https://arxiv.org/pdf/math/0607072v3 (physical p.2, Theorem 1.2 and (6)).
- https://doi.org/10.1016/j.jnt.2010.02.018 (publisher metadata; publisher full-text open failed in this session).
- https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6781-11511_2013_Article_105.pdf (Stewart, published Theorem 1.2, (1.9), already transcribed and independently reviewed at cp102; direct open failed here).

A targeted correction search found no published erratum. It did find a November 2026 Hexagon note, *Yamada's constant 283 lowered to 69*, whose site identifies it as primarily AI-generated with no human-understood portion. Remark 9 alleges a defect in the published intermediate inequality (24) for small x and y=2, while claiming the constant 283 survives. Neither that allegation's proposed repair nor the constant 69 is used here. Equations (1)--(7) and the capture extension are independent of both Yamada and Stewart. The correction lead is preserved at https://hexagonmath.org/pdf/2610.00707v1 (physical p.5, Remark 9) for separate review if an explicit Yamada-only result is later desired.

## 6. Exact finite diagnostics

The companion script uses CPython 3.12.13 and SymPy 1.14.0 from the problem's pinned environment. It enumerates primes 3<=q<=503 and all supplier primes 2q-1<=p<3q. This is a deliberately wider band containing the near-critical width-two columns with epsilon<1. It checks all pairs meeting the integer condition (5) and all equal-clock pairs with h>=9. The comparison pi>3/4 is evaluated exactly as q^(4nu)>R_h(p)^3. The result is:

- 3,284 minimal source packets;
- 75,001 distinct supplier pairs;
- 60,975 pairs satisfying (5);
- 22,048 equal-clock pairs with h>=9;
- 144 independent H-torsion root counts for q<=31, H|q-1 and k=1,2,3;
- every assertion passed; largest clock seen was 502.

The script also checks the higher-precision fixture q=7, p_1=19, p_2=31, h=6, with intrinsic valuations 3 and 2. An initial fixture assertion incorrectly expected both valuations to be 2; exact arithmetic showed v_7(19^6-1)=3 and the fixture was corrected before the successful run. This correction does not affect any theorem or claimed inequality.

Command, run from the erdos-410 problem folder:

    .\computation\.venv\Scripts\python.exe -I research/experiments/cp129/check_minimal_clock_collision.py

Output: MINIMAL_CLOCK_CHECKS.json. Script SHA-256 is recorded in that output. These computations are finite diagnostics, not formal verification of the theorem.

## 7. Residual and the next decisive obstacle

The full-width minimal-clock residual is smaller. A column that remains unadmitted has no far edge and no bounded/nonminimal-clock edge, and every subset of its distinct suppliers fails (4). Its large clocks must therefore have sufficiently large least common multiples relative to their smallest clock. Pairwise equal large minimal clocks are excluded from this residual.

The estimate does not bound the frequency or transported birth mass of columns with distinct, arithmetically dispersed minimal clocks. For example, different large prime clocks can have H equal to their product and can fail (4); h_i|q-1 alone does not exclude this. Small-prime-divisor factorization does not handle such prime clocks. The remaining decisive obligation in this lane is a capture bound or paid rarity theorem for these dispersed-clock columns, followed by a bridge to the entire unrestricted residual on one fixed orbit. Wider/upward mergers and no-hit or high-burden paths remain separate obstructions. No fixed seed witnessing the full negation has been constructed.

The canonical research tree, live head, registries, frozen target and protected verifier were not changed by this branch. Files are staged in the allowed Documents/Codex directory for the coordinator to preserve under research/notes/cp129/sophie and research/experiments/cp129 if desired.
