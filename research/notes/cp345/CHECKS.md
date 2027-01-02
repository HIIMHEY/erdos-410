# CP345 · Exact controls and scope

[Predecessor across heights](PREDECESSOR_ACROSS_HEIGHTS.md) · [Distinct initial powers](DISTINCT_STARTS.md) · [Script](../../experiments/cp345/check_distinct_starts.py) · [Output](../../experiments/cp345/OUTPUT.txt)

Run from the problem directory with pinned Python 3.12.13. The command exited zero.

~~~powershell
.\computation\.venv\Scripts\python.exe -B -I -X utf8 research/experiments/cp345/check_distinct_starts.py
~~~

* The exact rational mesh checks 1,155 admissible pairs of height exponents, including \(u+x/v<2\) and the strict mass exponents after discarding rows below the new threshold. The proof of these inequalities covers the full real ranges.
* The inputs \(81\) and \(81\cdot38423^2\) give two genuine middle squares with the full factor \(11^2\) supplied by \(3^4\). The next packet at \(11^2\) contributes to \(19\) with order three. The final total valuation of \(19\) is one in the first example and two in the second. This exercises reuse of one full intermediate power with changing supplies elsewhere. It does not impose a common dominant penultimate row or an odd fourth date.
* The finite search counts products in one cyclic subgroup when lengths share a divisor. It groups actual repunit divisibilities at the odd primes through 301, bases \(2,3,5,7,11,13,17,19\), lengths 3 through 78 and common divisors \(3,5,7,11\). It keeps one eligible length per base, considers subsets of two through four bases, and tests the product sets that fit below the common receiving power. The checks cover 405 boxes with two bases and 56 with three. They retain the exact subgroup size bound, including any ramification in a length.
* The standard-library loader from CP335 checks the saved 294 transitions and their 775 certified primes. On the fully factored prefix the new script records 3,561 actual linked incidences \(r_0\to p\to q\), where \(r_0\) is the largest input power by size. At repeated triples of labels it compares the two original packets, then verifies the separate divisibility bound when the other packets are included. There are 14,437 changed-length comparisons and 2,688 unchanged-length comparisons. These are checks of the packet identity and the handling of merges. The examples are not tests of the large-height hypotheses.

## Boundaries of the argument

The decisive comparison across different heights is (2) of the [predecessor note](PREDECESSOR_ACROSS_HEIGHTS.md). It uses the prime length of the largest source at each height both to bound the height ratio and to fix the exponent once the base agrees. The mass threshold in the [three-update count](DISTINCT_STARTS.md) requires \(\rho_0<1/2\) and \(\eta<1/2\). The number bound \(f\) counts actual arriving copies of \(q\), even when many sources contribute. In the rational comparison the grouped term includes endpoint residuals and suppressed Euler gains. Only initial powers that differ are charged to the finite supplier list. Reusing one identical initial power remains possible within these estimates. All conclusions are solo paper arguments pending independent review.
