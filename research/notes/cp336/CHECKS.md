# CP336 · Exact controls and limits

[Supplier count and two-update application](DEEP_SUPPLIERS.md) · [Band proof](LIGHT_IMPORTS_ON_A_BAND.md)

Replay from the Erdős #410 root with the pinned environment:

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp336/check_deep_suppliers.py
~~~

The script exited zero under Python 3.12.13. It reuses CP335's certificate and orbit loader to check the 775 prime certificates and the 294 saved steps from seed 2, with full row factorizations for the 293 edges with both endpoints factored. The new calculations recover intrinsic depths from packet valuations, check the lifting-only case, verify the claimed root modulo the depth and the failure one level above it, and check the product bounds and rank inequalities with integers. This yielded 14,131 positive depths, 10,914 order-one checks, 928 positive lifting terms, 3,865 rank checks, 5,979 dyadic count checks and 18,293 individually checked root products. These totals include the synthetic columns below.

The column checks use \(\exp((\log n-\log M)_+)=\max(1,n/M)\), so the potential balances are exact rational inequalities. The script makes 9,936 column comparisons and 879 one-date potential balances. In 1,277 of the column comparisons a preferred contribution from outside the selected set is at or below the cutoff and the merged column lies above it. The four extra columns at \(q=7,13,19,31\) come from odd square starts built from all odd primes below 2,200 with \(p^3\equiv1\bmod q\). Their complete input packets are computed by summation. Every third source uses length 3, with remaining sources of length \(3q\) for \(q=7,13\) and length 9 for \(q=19,31\). In each case the cutoff equals the full preferred supplier's packet and the merged column is larger. These starts vary with the receiving prime.

In the separate genuine triple \(64009=(11\cdot23)^2\to 7^2\cdot19\cdot79\to91200\), the two suppliers each give one copy of 7. At cutoff \(\log7\), the sum lies above the cutoff while each contribution lies at it. The \(7^2\) row sends one copy of 19 in the next update. Neither singleton packet at 7 does. This checks why the band proof selects only one preferred supplier for the free below-cutoff treatment, and why the next date uses the full receiving exponent.

[Script](../../experiments/cp336/check_deep_suppliers.py) · [Saved output](../../experiments/cp336/OUTPUT.txt)

The computations check finite arithmetic and accounting. The asymptotic depth and band bounds rely on the paper arguments. At the smallest permitted band cutoff the number of inspected receivers is \(O(A^2(1+\log A))\), so the high-exponent part of (3) is used without the restriction \(r<1\). The short-exponent CRT bound and the odd-square factor one half are used only in the two-date application. The band itself allows arbitrary parity. Large selected stock can still be supplied by short-exponent rows, larger bases, or a preferred outside row above the depth cutoff. Neither growth target is settled.
