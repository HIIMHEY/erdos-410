# How sparse an exceptional set would have to be

**Fixed-orbit paper results.** A single explicit forward-invariant set with counting function at most x^(1/10+o(1)) contains a tail of **every** actual σ-orbit. This provides a simultaneous obstruction even to exceptional-set bounds far stronger than natural density zero. In the other direction, if #410 fails, one fixed orbit has many positions with an exponential ceiling simultaneously over forward and backward intervals whose lengths are proportional to the logarithm of the current value. These statements do not identify the exceptional sets of any named normal-order theorem with the constructed invariant set.

## A sparse common trap for every start

For any nondecreasing unbounded positive function w on [2,∞), take

    B_w = {m : there exist a start n≥2 and j≥0 with m=σ^j(n) and n≤w(m)}.

It is forward invariant because σ(m)>m. For every fixed n, all sufficiently late iterates belong to B_w since their sizes increase without bound. The cp026 paper theorem a_j≥(j/700)^10 therefore gives

    # {m≤x : m∈B_w} ≤ floor(w(x))(1+700 x^(1/10)).

The stronger local form σ⁷(m)≥m+m^(9/10)/7 for m≥2 gives at all x≥2,y≥0

    # (B_w∩[x,x+y]) ≤ floor(w(x+y))(7+49y/x^(9/10)).

For one start take its seven time residue classes. Consecutive members of one class in the interval are spaced by at least x^(9/10)/7, and distinctness is automatic by strict increase. Sum over classes and over the possible starts. Choosing, for instance, w(x)=log log(10+x) yields the stated globally power-sparse set. It can be removed from a density-one set without altering its density, and the remaining set then contains no points sufficiently late on any fixed orbit. This does not say that a specific published exceptional set contains an orbit. Degree-ten growth and seven-step drift audit (local archive)

The logarithmic scale is precise for such a common trap: #410 is equivalent to existence of a forward-invariant B with counting function o(log x) that contains a tail of every orbit. If B exists, evaluation at x=a_T gives T−O_n(1)≤#B(x)=o(log a_T). Conversely if #410 holds for each n, the orbit counting function N_n(x)=#{j≥0:a_j(n)≤x} satisfies N_n(x)=o(log x), using the last visited iterate before x and the given fixed-start limit. For each integer m≥2 choose X_m growing without bound, with X_m≥m, so that Σ_(2≤n≤m) N_n(x)≤(log x)/m whenever x≥X_m. Set w(x)=max{m:X_m≤x}, with w=1 below X₂. The previous construction then gives #B_w(x)≤(log x)/w(x). This is an equivalent threshold and does not establish the required o(log x) bound.

## Long simultaneous windows are compulsory on one putative counterexample

Suppose there is a fixed n>1, a constant C>0 and arbitrarily large T with L_T=log a_T≤CT. Write g_j=L_(j+1)−L_j≥0. For any B>0, a source date j<T is forward-bad if for some j<t≤T the sum of the g's between them exceeds B(t−j). There are at most (L_T−L₀)/B forward-bad dates. To prove this put S_j=L_j−Bj. A date is bad exactly when S_j is strictly below its maximum over j,…,T. A maximal run of consecutive bad indices [i,k) is followed by a nonbad k, possibly T, with S_k>S_i: the suffix maximum at i is unchanged until the first nonbad date. Thus Σ_(i≤j<k)g_j>B(k−i). These runs are disjoint and the remaining increments are nonnegative. Reversing the finite list of increments gives the same bound for dates 1≤j≤T with an overly large past block ending at j.

Choose B=16C. In the interior T/4≤j≤3T/4 there are consequently at least T/4 distinct good dates for every sufficiently large such T, even after deleting both types of bad dates. At all of them, simultaneously for 1≤k≤floor(T/4),

    a_(j+k) ≤ a_j exp(Bk),       a_(j−k) ≥ a_j exp(−Bk).

This statement applies to the actual prehistory and future on the **same** trajectory. Put c=1/(8C). Since log a_j≤CT, the allowed lengths include every integer k≤c log a_j for all sufficiently large T. The number of such distinct integers up to a_T is at least T/4≥(log a_T)/(4C).

There are infinitely many dyadic log-height bands U≤log m<2U, U=2^l, containing at least c'_C U such positions with the simultaneous forward and backward inequalities through k≤c log m. Otherwise summing the geometric series of all band sizes through log a_T gives o(log a_T), or at most (log a_T)/(8C) after choosing c'_C sufficiently small; finitely many initial bands contain only finitely many integers. This contradicts the bound just obtained. In particular an absolute o(U) bound in every sufficiently high band for the inputs having these bounded-growth windows, for every B and c>0, would exclude a slow orbit. A count for a fixed small number of independent iterations does not test this necessary condition. Maier's count even supplies ≫exp(2U)/U² ambient inputs in the band with a bounded *three*-step ratio, by subtracting at most exp U initial integers from his estimate at exp(2U). It supplies no such length-proportional windows or compatible long prehistories. Maier's theorem and its earlier scope check (local archive)
