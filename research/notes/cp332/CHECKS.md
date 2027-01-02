# CP332 · Checks and scope

The [product threshold](PRODUCT_THRESHOLD.md) uses an upper count on all integer representatives of the exact simultaneous residue constraints. It does not assume prime distribution in any such progression. The proof uses odd recipient primes for the cyclic unit groups. A target so large that its first power exceeds the source cutoff is allowed. In the band application the prime interval only contains odd primes once \(H\) is large.

The finite controls exercise the full prime-power roots, including cases where the packet length is divisible by the recipient prime. They test the floor and ceiling choices, strict inequality for the combined product, divisibility by the product, and the bound on the count of representatives for each fixed vector. All logarithmic comparisons in these controls are exact integer power comparisons with base two. Sources run through all integers in six stated small shells and lengths 2 through 13, with five recipient sets and two values of \(\eta\). They include 724 exceptional source cases. The independent root count exhausts residues at five odd primes through the fourth powers and lengths 2 through 14.

From the problem root in PowerShell:

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp332/check_product_threshold.py
~~~

Exit 0 on pinned CPython 3.12.13. [Recorded output](../../experiments/cp332/OUTPUT.txt). The asymptotic and time bounds are paper arguments, pending independent review. The logarithmic-form dependency and convex inequality are inherited from [CP330](../cp330/SPLITTING.md) and [CP331](../cp331/ASYMMETRIC_INFLOW.md).
