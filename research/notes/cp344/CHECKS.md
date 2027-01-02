# CP344 · Three-update controls

[One dominant predecessor](ONE_PREDECESSOR.md) · [Three updates](THREE_UPDATES.md) · [Exact script](../../experiments/cp344/check_orders.py) · [Output](../../experiments/cp344/OUTPUT.txt)

From the problem directory in pinned Python 3.12.13, with the standard library and CP343's trial division and CP335's certified orbit loader, the following exited zero.

~~~powershell
.\computation\.venv\Scripts\python.exe -B -I -X utf8 research/experiments/cp344/check_orders.py
~~~

* For all odd primes \(r<1000,\ p\le201,\ p\ne r\) with odd order \(3\le d\le101\), check the order through the entire transferred power, and for composite \(d\) verify that the proper subpacket divides the remaining integer. The 1,092 cases include 10 with several copies and 528 composite orders.
* All 6,891 unordered pairs at a common recipient check the rectangle of (4) via integer powers. The LCM of the orders is the subgroup bound. In 60 cases both directions have a nonzero exponent in the rectangle. Among 4,410 same-order pairs, nine satisfy the explicit \(0.9m\) premise for (10). The script checks the resulting ratio without rounding logarithms.
* On 291 three-update segments from the saved orbit of 2, successively retain individual source rows in order of mass. Each of the 22,666 partial products is checked by direct rational multiplication, including the omitted inverse gains and the separately expanded endpoint powers. The upper bound on the difference from one and the lower bound from the reduced denominator both hold. The exact residual and the congruence modulo \(q-1\) are checked for each segment. The finite orbit exercises the identities without imposing the asymptotic concentration assumptions.
* The last check covers a rational mesh of 1,155 admissible pairs \((\rho,x)\), with denominator 300 as specified in the script, and the stated example. The inequalities in the proof itself apply to the full real parameter range.

## Limit checks

An earlier route tried to count only the rows with mass above a fixed near-linear power of \(H\). It lacked any bound on the total mass below that cutoff. Section 6 avoids that step. The entire sum of the squares of the individual spills is bounded by the square of the total spill, and the short orders are counted separately. Only after obtaining (11) do we use a count of retained sources. The lower count permits a slow distribution of mass across many prime lengths.

A perfect-power theorem alone would not handle the moving cofactor. For comparison, [Bennett and Levin](https://arxiv.org/abs/1312.4037) consider a repunit equal to an exact power. The later [OpenAI preprint, section on repunits](https://github.com/openai/math/blob/main/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L2950) states a low-valuation conclusion for a long repunit. Even that conclusion permits such a prime in the omitted part. No assertion from that preprint, from abc, or from a computational fit enters the proof.

The preceding state is determined only up to its residual. The length restriction is a necessary condition on a three-update route with two odd ending dates. It does not prove that the required smooth part of \(q-1\) is impossible, nor does it estimate the contribution of more general delays. These are solo paper results awaiting independent review.
