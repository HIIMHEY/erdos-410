# CP327 · Scope and reproduction

The [sparse column estimate](SPARSE_RECIPIENTS.md) is for arbitrary selected receiving primes. The [time argument](EXCESS_FLOW.md) uses this flexibility to select large columns after all their contributions have merged. Both parts have solo paper status. Only the stated consequence about polynomial abc assumes an unproved bound.

The [finite controls](../../experiments/cp327/check_excess.py) use integer and rational arithmetic. From the problem root, on the pinned CPython 3.12.13, run

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp327/check_excess.py
~~~

[Saved output](../../experiments/cp327/OUTPUT.txt), exit status 0. The interpolation calculation checks both symbolic exponents and the common equality point. At Y of order H, boxes of size Q = H^(3/4), D = H^(3/8) with H^(3/8) selected primes are where the three upper bounds have exponent one. This concerns only these estimates. There is no known actual construction saturating them.

For comparable distinct odd prime moduli through 97 the calculation reconstructs every pair of subgroup root sets for every common order above one, including complete periods. For the excess argument it enumerates thresholds 1 through 6 with three graph transfers and a residual transfer each in 0 through 9, and all gains from zero through the lesser of two and the row total. It checks the incoming one-predecessor identities separately with each number of copies from zero through 50. Two graph predecessors of size six each could create four units of excess at threshold eight with no incoming excess. In-degree at most one is needed for the incoming estimate. The script has no asymptotic or formal verification role.

The use of pair counts comes from [CP311](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) and the cardinality of the actual support also occurs in [CP316](../cp316/BEYOND_TWO_THIRDS_TO_LINEAR.md). Their earlier scopes and qualifications are in [CP322](../cp322/AUDIT_CP310_321.md). Here counting only the selected columns, before summing over orders, allows interpolation with both single-column and single-row bounds. [Xie §5](https://arxiv.org/pdf/2611.00075#page=25) also uses small neighborhoods of source sets in a matching argument for a common index. That matching result is not used here. The external input to the pair calculation is [Shkredov's Theorem 1](https://arxiv.org/pdf/1311.5726#page=2). The argument in CP327 applies it only for subgroups of size at most the two-thirds power of the modulus.
