# CP331 · Checks, sources, and scope

[Asymmetric inflow and the band estimate](ASYMMETRIC_INFLOW.md) use [CP329's pair estimate](../cp329/COSET_PAIRS.md), whose interval length is arbitrary, [CP310's graph and deep column bound](../cp310/STATIC_GRAPH_TWO_THIRDS.md), and [CP330's row-splitting proof](../cp330/SPLITTING.md). The latter invokes [Matveev II, equation (1.3) and Corollary 2.3](https://www.mathnet.ru/links/ece4aa0032f96dfaf141673d5dc77324/im314_eng.pdf#page=2). The [outside-supply construction](POINTWISE_OBSTRUCTION.md) uses Linnik in the uniform form in the [introduction to Xylouris](https://www.impan.pl/shop/en/publication/transaction/download/product/83078#page=1). It gives a single transition and two small successive gains for each independent start.

The analytic theorem excludes the whole exceptional pair, even if lifting also occurs. In §3 the ordinary upper bound is at every date and uses the actual successor. The band energy tracks both boundary dates and retains the actual external inputs. The tangent continuation is needed to get the single-slice bound while keeping the potential convex on the full interval of possible masses.

Replay from the problem root in PowerShell:

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp331/check_inflow.py
~~~

[Recorded output](../../experiments/cp331/OUTPUT.txt) on the pinned CPython 3.12.13. Exit 0. The script verifies both interpolation exponent vectors and the sample margins over exact rationals, 194,481 integer instances of the clipped-column length bound, and 77 nonroot valuations for primes \(q<100\), order-three roots and exponents \(2\) through \(8\). The finite CRT example finds and trial-divides \(p=106908671\), checks the successor \(p^2+p+1=11429464041894913\), the exact valuation two at 7, exclusion of the other primes through 11 and the size of the next marked packet. Its small bounds exercise the construction without testing an asymptotic gain claim.

Both arguments are solo paper proofs pending independent review. The finite controls do not establish the analytic estimates or Linnik's theorem.
