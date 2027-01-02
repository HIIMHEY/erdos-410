# Large-factor returns through actual prime-power sources

Write a_j for a fixed σ orbit. To study cancellation between fractions for consecutive orbit steps, count one unit (p,i) for each positive integer i≤v_p(a_j). Removing or restoring that unit has logarithmic weight log p. Attribution of a middle prime power with several incoming sources depends on the convention. The divisibility statements below use its actual total exponent, whatever the sources.

## First visits versus recycling

For any fixed set S and T edges, let L be the lcm of the parts outside S of all T+1 vertices. Let J be the product of p over upward unit crossings outside S for which that unit had appeared at some previous vertex. Let d_j denote the reduced denominator outside S on edge j. Then

    (a_T)_outside · ∏_{j<T} d_j = L · J.

Prime by prime, count the runs of consecutive presence of each unit. The first run contributes once to the lcm. Each further run contributes once to J. Each run ends in a downward crossing or is still present at the final vertex. This proves the identity without allowing the initial height to be reused.

By the [fixed-set theorem](turnover.md), on a bounded-root subsequence log(L·J)/T diverges for every fixed S. If log L=O(T) on that subsequence then mean genuine re-entry weight diverges. Without the inventory assumption, newly encountered prime levels may themselves account for this. In 293 actual edges from 2, on primes >1000 the mean downward log weight was 74.3691, the lcm contribution per edge 20.1888, re-entries 55.0531, and the final inventory per edge 0.8728. Reproduce with computation/.venv/Scripts/python.exe research/experiments/cp030_inventory.py. [Integer checks and output](inventory.json)

## Two edges through one intermediate prime

Fix p^e exactly dividing a_j, e≥1. Put R=σ(p^e), take q^u exactly dividing R, u≥1; q is necessarily different from p. Write f=v_q(a_(j+1))=u+h, h≥0, and c=R/q^u. Let g=v_p(σ(q^f)) and k=min(e,g). Then

    p^k divides q^(h+1)+(p−1)c.                              (1)

Indeed (p−1)c q^u=p^(e+1)−1≡−1 modulo p^k, and q^(u+h+1)≡1 by (q−1)σ(q^f)=q^(f+1)−1. Multiplying and eliminating q^u proves (1), including k=0. The [pinned Lean check](lean-packet.md) verifies the algebraic core.

Except when p=2, c=1, u=f=1 (the Mersenne prime return), one has

    p^k ≤ 2 sqrt((p−1)R) q^h.                                 (2)

If q^(h+1)≤(p−1)c, (1) gives p^k≤2(p−1)c, and p^k≤σ(q^f)≤2q^(u+h). Multiply the two estimates. If q^(h+1) dominates and u≥2, then q≤sqrt(R), and use (1) again. If u=1 and h≥1, the same argument works when q≤sqrt(R); when q>sqrt(R), q^h sqrt(R)>R≥p^e. Finally, for u=1, h=0, q≡−1 modulo p^k. Substitution into (p−1)c q=p^(e+1)−1 shows p^k divides (p−1)c−1. Except in the stated case the latter integer is positive. Multiply p^k≤(p−1)c by p^k≤q+1≤2q. This proves (2). Bound (2) controls a *single* intermediate supplier. It cannot be summed as though no two suppliers could contribute to the same returning prime.

## Several suppliers at once

For each q^u exactly dividing R, use its actual f and g as above. Fix k≤e+1, k≥1, call g≥k strong, and let C_k be the product of original powers q^u over the other recipients. Put m=max_strong v_p(f+1), taking zero for the empty set. For an odd p we have

    k ≤ v_p(((p−1)C_k)^(p−1)−1) + m.                          (3)

With D the lcm of the strong f+1 values (1 for the empty lcm), all strong q have q^D≡1 mod p^k. Since (1−p)R≡1 mod p^k, the same holds for ((1−p)C_k)^D. Raise to p−1 then apply the odd-prime lifting-the-exponent identity to separate v_p(D)=m. The integer inside the valuation is nonzero since p is odd and (p−1)C_k≥2. In particular, for fixed p, large k−m requires a large weak cofactor. This is an estimate for the original source mass among weakly returning labels, even after arbitrary fusion.

For p=2, all strong q are odd with odd f. The binary valuation formula gives v₂(q+1)=g−v₂(f+1)+1. When κ=min(e+1,k−m+1)≥1, every strong q is −1 mod 2^κ. Thus C_k equals (−1)^(1+sum of strong u) modulo 2^κ. For κ≥2 this either forces C_k≥2^κ−1 or permits C_k=1 with odd total strong multiplicity. These restrictions leave many individually small g's and external replenishment entirely possible. See the companion [threshold analysis](threshold-review.md) for the CRT test of the necessity of m.

## What happened in one actual orbit

We reconstructed all source-to-recipient prime edges between consecutive fully factored vertices from 2. A directed edge records q|σ(p^e) for the **exact** input exponent e. At a merger, a subsequent outgoing edge depends on the combined exponent; graph reachability is only the existence of a divisibility path.

For each of the first 229 edges, every lost level above p>1000 received a complete 64-vertex follow-up. Among 1,025 losses, 137 levels stayed absent throughout follow-up; 60 returned without any graph path from the departing p. The other 828 returned with a path, but every such path passed through a prime ≤100. Within that group, 423 had no path avoiding 2. The division by ancestry is exhaustive only on the stated prefix and horizon. Reproduce with computation/.venv/Scripts/python.exe research/experiments/cp030_ancestry.py. [Reachability census](ancestry.json)

In all 292 fully factored two-edge windows, we also isolated p>1000 present initially, absent in the middle, and present at the end. For its returned p-adic exponent the exact incoming contributions were about 71.89% from middle primes that the initial p never supplied and 28.11% from primes with mixed inputs, weighted by log p. No contribution in this test came from a middle prime supplied solely by the initial p. This is a different population and denominator from the 64-vertex test. The script checked (1) and (2), with the stated exception, on 20,475 incidences and checked the multi-supplier congruences at 37,764 thresholds. Reproduce with computation/.venv/Scripts/python.exe research/experiments/cp030_packets.py. [Exact-check counts and diagnostics](packets.json)

## Decision

High primes really do disappear and return on this orbit. Explaining a repeat by following the same high prime's own branch loses most of the observed mechanism. The full theorem would require showing the new source activity forces unbounded average reciprocal weight on every fixed orbit, or constructing an orbit with a bounded subsequence of that average. (1)–(3) constrain a return but do not bound the full temporal import of competing sources.
