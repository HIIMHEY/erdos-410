# CP342 · Checks, prior art and scope

[Quadratic projection](QUADRATIC_PROJECTION.md) · [One update](ODD_VALUES.md) · [Two updates](TWO_UPDATES.md) · [Script](../../experiments/cp342/check_projection.py) · [Output](../../experiments/cp342/OUTPUT.txt)

Run from the problem directory in pinned Python 3.12.13.

~~~powershell
.\computation\.venv\Scripts\python.exe -B -I -X utf8 research/experiments/cp342/check_projection.py
~~~

Exit 0. Only the Python standard library and the existing [CP335 orbit loader](../../experiments/cp335/check_net_returns.py) are used.

* For all odd primes through 127 the script multiplies the quadratic period factors in the integral cyclic group ring at each integer 2 through 102 and two extra inputs \(\ell^2+1,2^{61}-1\), with repetitions counted. It extracts the two coefficients in the Gauss basis, checks the integral norm, the nonzero difference and the common-divisor obstruction. Among 3,090 cases there were 160 with the ramified prime in the norm. For 283 inputs above \(\ell^2\) it checks two rational comparisons on the coefficient sizes.
* At discriminant \(-23\), \(\Phi_{23}(2)=47\cdot178481\). Direct enumeration gives no algebraic integer of norm 47. The two displayed factors after cubing have norms \(47^3\) and \(178481^3\). Their product equals the cube of the computed period. Thus using the two pure cube directions in the lattice of principal relations requires an index of three. At discriminant 5 the computed period at 3 equals \((4-\sqrt5)^2((1+\sqrt5)/2)^2\). Dropping the unit direction would miss the relation.
* The loader checks the 775 certified primes and 294 steps from the saved seed 2 orbit. For all 292 triples with factorizations, four endpoint cutoffs and four source power thresholds, 4,548 nonempty choices check the corrected gain identity and height inequality directly as rational equalities and integer comparisons. They include 4,544 choices with a retained binary source. The finite prefix supplies arithmetic controls. It does not have to meet the large-height hypotheses.
* The script also reproduces the [earlier draft's clock comparison](../cp341_draft/RADICAL_AND_CLOCK_CONTROLS.md#2-revisiting-one-dominant-prime-with-a-different-clock) on 23,289 shared odd labels at distance at most eight. Its radical argument correctly sums the high-base radical with at most one charge per initial row and uses a stock-weighted average on the large rows. The pair exclusion here dispenses with that draft's abc assumption in the overlap of the width ranges. Equation (11) has its own joint width condition. Neither draft observation is needed to prove CP342.

## Paper checks

[Yamada, §§2–3](https://arxiv.org/pdf/1802.09195#page=3) uses the two quadratic factors of a prime-index repunit in a problem with two prescribed primes. We derive the nonvanishing by a Gauss sum for every odd prime, including 3 and 5. We take a single lattice with the entire unselected ideal as one coordinate, even when the latter has many prime factors. The determinant uses the ordinary class group and ordinary regulator. In the real case requiring totally positive generators could change the index and is unnecessary. [Minkowski's second theorem](https://arxiv.org/pdf/math/0204158#page=2) controls the product of independent sup norms. The proof clears their possible finite index before using [Matveev's product bound](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21). The form cannot vanish by a wrap of its argument because the powered logarithm is small in the nontrivial range. Negative coefficients are permitted. At the real endpoint comparison [Bugeaud, Theorem 1.1 (1.2)](https://arxiv.org/pdf/2209.00275#page=2) suffices with a nonzero real form.

The two-step proof uses (3) of CP339 with the base logarithm bound from (8). The density consequence omits only finitely many initial dates for a fixed seed. The result leaves open triples of dates separated by larger delays and states with a less concentrated distribution of prime powers. All new results are solo paper arguments awaiting independent review.
