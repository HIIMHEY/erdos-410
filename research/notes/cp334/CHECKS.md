# CP334 · Reproduction and scope

The [cyclotomic bound](CYCLOTOMIC_SPILL.md) removes the very large source base from the height product in the logarithmic-form bound. The inequalities use [Bugeaud, Theorem 1.1 (1.4)](https://arxiv.org/pdf/2209.00275#page=2) at fixed index and the complex inequality of [Bugeaud–Mignotte–Siksek, Theorem 9.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21) for the growing index. The selected primes in the product are exactly the unramified ones dividing the chosen cyclotomic factor. All other valuations are retained in the residual norm, with the bounded ramified contribution accounted for separately. The principal arguments in the first proof are corrected by a multiple of \(i\pi\). The second proof instead uses the exponentiated ratio and avoids the branch.

The [return theorem](TWO_STEP_SPILL.md) uses the same normalized logarithmic-form bound in degree one. Its ratio stays nonzero by parity regardless of the number of donors to an intermediate prime. The terminal factor uses only the actual deliveries from the selected intermediate set. Both the input deficit and the output spill are included at the intermediate dates.

Replay from the problem root:

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp334/check_spill.py
~~~

[Output](../../experiments/cp334/OUTPUT.txt). Exit 0 with pinned Python 3.12.13 and python-flint 0.7.1. The exact ring code checks 30 factorizations with cyclotomic indices 3 and 5, up to three selected primes and exact valuations as high as 60. It checks the norm of a generator over each split prime, integral removal of the marked ideal powers, the exact remaining norm and the conjugate identity. The bound on ramified valuations is checked separately on 2,301 integer base, index and prime triples. The chronological code checks 180 selections on genuine two-, three- and four-step segments, including 51 with both spill and outside supply. It multiplies back every full factorization, verifies the rational equality and checks the parity that gives nonvanishing. These are finite algebra controls. The analytic estimates have paper proofs.

Both results are solo paper proofs awaiting independent review. They rule out the specified nearly complete transfers. They neither decide whether the CP333 marked import can coexist with three consecutive small gains nor price repeated partial replenishment on a fixed orbit.
