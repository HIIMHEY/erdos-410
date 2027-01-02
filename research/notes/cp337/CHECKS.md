# CP337 · Exact checks and scope

[Backward compression and the return bound](REBUILD_WITH_WIDE_INTERMEDIATES.md)

Replay from the Erdős #410 root:

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp337/check_descendant_budget.py
~~~

The script exited zero under pinned Python 3.12.13. It uses the CP335 loader to certify the 775 primes and reconstruct the 293 fully factored edges of the archived seed-2 orbit. It starts descendants from each occupied prime on the available prefix and follows up to seven more steps. On these segments it checks 52,228 cumulative prefix budgets. For each subinterval with reappearing descendant labels whose powers have not decreased, it selects those labels at both ends and compares its imports with the single descendant budget. This gives 142,780 block comparisons. Additional trims retain at most the two largest intermediate labels. Altogether there are 308,356 exact stock identities and 150,379 exact nested-trimming checks. The divisibility comparisons count all copies using the certified full receiving exponents.

The additional genuine triple has
\[
  2\cdot13^2\cdot2819^2 =2686005218
    \ \longmapsto\ 3^2\cdot19^4\cdot61^2=4364319969
    \ \longmapsto\ 6765112419 .
\]
The start and finish both have \(13^2\) exactly. The script verifies primality at the start and factors every packet in both updates by exact trial division. The descendant path from the initial \(13^2\) goes through \(3^2\) and \(61^2\). One copy of each was originally supplied by \(\sigma(13^2)=183\); the other copies are outside input of product 183. Both actual middle rows supply one copy of 13 each. With endpoint 13 only, the last spill has product 291 and the corrected rational is \(3880/3721\). This is a finite control of the endpoint trimming, nonshrinking comparison and parity, without imposing the asymptotic size cutoffs on these small states.

[Script](../../experiments/cp337/check_descendant_budget.py) · [Exact output](../../experiments/cp337/OUTPUT.txt)

The compression begins with the dyadic count and rank bounds of CP336 and the CRT count of CP332. That count is used with fixed rounding and a length cutoff depending on the number of selected receivers. The long-row allowance is restricted to rows outside the union of the preferred lists. Every short row is even in the exponent, so a contribution of at most \(5\log p/4\) leaves a definite share of its stock outside the screen. The geometric gap argument and the budget for disjoint short returns are paper proofs. Neither growth target is claimed.
