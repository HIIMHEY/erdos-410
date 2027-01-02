# CP343 · Finite controls and limitations

[Static supplier proof](STATIC_SUPPLIERS.md) · [Height and time estimates](OCCUPIED_HEIGHTS.md) · [Script](../../experiments/cp343/check_suppliers.py) · [Output](../../experiments/cp343/OUTPUT.txt)

Run in the problem directory with pinned Python 3.12.13.

~~~powershell
.\computation\.venv\Scripts\python.exe -B -I -X utf8 research/experiments/cp343/check_suppliers.py
~~~

Exit 0. The script uses the standard library and [CP335's saved orbit loader](../../experiments/cp335/check_net_returns.py).

* Enumerate \(z^2,2z^2\) for \(1\le z\le2000\), excluding 1. Trial division and exact orders check the valuation formula on 16,748 incidences. For the finite selection keep odd rows \(p^e\ge81\) when each has a recipient with \(q^{3\nu}\ge p^{2e}\). With the full nontrivial order fixed, this controls the claim that \(h=e+1\) in a large single contribution. For positive even \(e\) a proper divisor of \(e+1\) is at most \((e+1)/3<2e/3\). Of the 2,260 covered values, 464 have multiple retained sources. The 299 different products of assigned primes give 301 distinct pairs of product and center. As many as 70 inputs use the same pair. Direct multiplication checks divisibility by the predicted center and the remaining factor bound.
* Group encountered primes by receiving prime and positive intrinsic depth, cap the source base at 3, 7, 31 or 113 and take all exponents from zero through a common bound from one to five whenever every product is below the modulus. The 509 boxes include 13 with two or more bases. All products are distinct roots at the required modulus.
* The archived seed 2 steps give 144 checks of interval enlargement, total gain and neighborhood counts. These use prescribed covers with strides \(2,5,11,27\), multiplicative widths \(2,11,67\), radii \(0,1,3,6\) and small-prime bounds \(3,7,13\). All comparisons multiply rational gains and measure intervals in the original positive variable. These covers exercise the time argument independently of the asymptotic selection.

The proof uses the quadratic estimate of CP342 on a single full row with its actual log spill, then applies a bounded product count to a set indexed by the entire height range. Full exponents at recurring bases can vary by the multiplier in (2), so the cover explicitly counts those choices. The uncovered small rows in the predecessor can have larger total log size than the spill. Equation (6) requires a fixed margin in the exponent. In (10)–(11) the gain sum charges a neighborhood only once per date before counting possible witness marks. The asymptotic claims remain solo paper results. In particular a power improvement in the visit count only applies to the profiles in (9).
