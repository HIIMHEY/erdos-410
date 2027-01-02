# CP333 · Exact exclusion in bounded source pools

These finite exclusions test the true square condition left by [the predecessor construction](PREDECESSOR_AND_SQUARE.md). They concern actual divisor sums and retain the full exponent at every receiving prime.

For each row in the table take any input \(u>1\) whose prime factors lie in \((Y,X]\), with each full exponent in the given palette. Exhaust the candidate rows \(p^e\) for which \(\sigma(p^e)\) has no prime factor through \(Y\). Ask whether one can choose a nonempty subset with at most one row per prime, whose total divisor sum \(a=\sigma(u)\) is square and whose next value \(\sigma(a)\) has no prime factor through \(Y\).

| Source cutoff \(X\) | \(Y\) | Exponent palette | Initial rows | Rows after exact elimination |
|---:|---:|---|---:|---:|
| 20,000 | 3 | 2, 4, 6 | 5,656 | 0 |
| 50,000 | 11 | 2, 4, 6 | 8,311 | 0 |
| 100,000 | 5 | 2, 4 | 12,007 | 0 |

An empty last column of candidates proves absence of the specified two-step segment within that row pool. The scope includes mixed choices of exponents at the distinct source primes and does not impose a bound on the number of prime factors of \(u\).

## Elimination rule

For a recipient \(q\) let \(f\) be its eventual number of copies. If some selected packet supplies \(q\), then \(f\) is positive and even, and \(U_{f+1}(q)\) avoids the primes through \(Y\). For each possible source prime, the contribution to \(f\) is either zero or one of its packet valuations at \(q\). To determine if a given row can be selected, fix its contribution and compute all attainable sums from the other source primes. The Python bit mask records those sums. If none yields an allowable \(f\), remove the row and repeat at all affected targets. Deleting a row by this rule cannot delete a solution. The local sums may allow incompatible choices when combined across different targets, so a nonempty residue after elimination would be inconclusive. All three runs end with zero rows.

This is a stronger finite test than testing parity only. It also excludes the next small gain caused by an odd prime. For a quadratic donor feeding a 3-free state, every packet prime is \(1\bmod3\); if retained in the square middle state, it needs at least four total copies to keep 3 out of the following state. In a mixed palette the algorithm uses the exact small-prime test at the actual merged count instead of using a uniform minimum.

## How to replay

Run from the problem root in PowerShell using pinned Python 3.12.13 and python-flint 0.7.1:

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp333/search_square_middle.py 20000 3 2 4 6
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp333/search_square_middle.py 50000 11 2 4 6
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp333/search_square_middle.py 100000 5 2 4
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp333/check_predecessors.py
~~~

[20,000 output](../../experiments/cp333/POOL_20000.txt) · [50,000 output](../../experiments/cp333/POOL_50000.txt) · [100,000 output](../../experiments/cp333/POOL_100000.txt) · [Predecessor controls](../../experiments/cp333/PREDECESSOR_OUTPUT.txt).

Every factored packet is multiplied back and each listed prime passes FLINT's primality predicate. The predecessor replay gives the actual marked packet \(U_5(261112545207359)\) with local square residues and a nonsquare integer value. For \(p=9404159\) it checks all 64 candidate packets left by the order argument for an odd divisor sum with preceding integer at most \(p^2\). These computations certify only their stated finite scopes. The two asymptotic families in the accompanying note use Linnik.

Previously [CP104](../cp104/solver-extended/slow-power/ODD_SQUARE_CONSTRUCTIONS.md) gave a true Pell edge between two odd squares free of 3, and its next state acquires 3. Its large source also lies outside these pools. The finite exclusions do not extend to unbounded prime sizes or other palettes.
