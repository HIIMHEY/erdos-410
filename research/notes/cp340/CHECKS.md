# CP340 · Exact controls for the smaller-base bridge

[Deterministic projection, residual debit and interval attribution](TWO_STEP_SCALE_SPILL.md)

Replay from the Erdős #410 root:

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp340/check_scale_spill.py
~~~

The command exited zero using pinned Python 3.12.13. It rechecks 775 archived prime certificates and 293 fully factored seed-2 edges with CP335's loader. It tests every available triple at three finite cutoffs, with the starting odd powers selected and up to two terminal odd powers selected. A split is checked only when the initial outside packet product does not exceed its cutoff. The script verifies the decomposition of the intermediate stock, the exact output from its two parts, the terminal input \(J\), the spill \(K\), and the parity of the corrected rational after collecting the endpoint factors. It checks that the divisibility and full receiving exponents used for any identified interval agree with the actual packets.

There are 72 corrected residual exchange identities, including one with the following separate genuine odd-square intermediate:
\[
   2\cdot13^2\cdot2819^2=2686005218\to
   4364319969\to6765112419.
\]
At cutoff \(\log5\) use \(M_0=13^2\cdot2819^2\) and terminal \(M_2=13^2\). The initial residual is 2 and supplies one copy of 3. The selected initial packets supply another, with \(C=3\). Thus the low part has the full row \(3^2\), which contributes \(J=13\) on the second step. The larger part has a spill product \(K=40030251\). The script finds four exact splits with a nonempty high part, 60 with outside initial input, five with a smaller-base interval supplied exclusively by the selected original packets, and one selected intrinsic valuation in such an interval for which the modulus exceeds the starting full length. None of these small controls is an asymptotic instance of the theorem.

[Script](../../experiments/cp340/check_scale_spill.py) · [Exact output](../../experiments/cp340/OUTPUT.txt)

The asymptotic lower bound uses a degree-one real logarithm form with the actual endpoint primes and one remaining rational factor. Polynomial size factors of \(C\) on the selected support are combined with the endpoint terms before estimating that rational's height. The lower bound on intermediate supply uses the full row at the intermediate date and the upper bound from CP339 for the smaller part of the interval. The arithmetic is local to two updates. It does not bound how often such intervals occur or tie their cumulative return to net growth.
