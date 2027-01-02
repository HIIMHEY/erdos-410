# CP338 · Reproduction and scope

[Width and delay estimate](LONGER_RETURN_CORRIDORS.md) · [Changing polynomial size endpoints](CHANGING_SMALLER_ENDPOINTS.md)

Run from the problem root:

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp338/check_traffic_width.py
~~~

The command exited zero under pinned Python 3.12.13. It uses the CP335 loader to recheck the 775 prime certificates and the 293 fully factored edges in the saved orbit from seed 2. It tests the traffic recurrence on linked windows of up to 12 steps, using the entire starting support or the descendants of its largest prime, with three finite size cutoffs. For each choice it tests both a one-preferred and a two-preferred supplier rule, with and without smaller terminal bases. It checks 6,632 exact backward width bounds. The weighted traffic bound is strictly smaller than treating every date as having the maximum observed traffic in 6,580 of those choices. The finite cutoffs and packet choices test the width bookkeeping, not the asymptotic hypotheses.

The script also checks 199 returns to the same dominant label, including 49 decreases of its exponent. In each case exact monotonicity of the entire stock bounds the loss of original prime copies by the terminal residual. It checks six repeated-inventory intervals and the matching six distinct even dates in their respective inventory classes. The separate endpoint comparison checks 289 exact corrected rationals, including 253 with different chosen prime labels at the ends. It tests their stock identity, rational parity, and bound on a decrease of endpoint stock. These comparisons rely on complete actual receiving powers.

[Script](../../experiments/cp338/check_traffic_width.py) · [Exact output](../../experiments/cp338/OUTPUT.txt)

The width and delay estimates use the paper inequalities from CP336 and CP337. The extension to replacing smaller endpoint labels applies Bugeaud's real logarithm bound in degree one to the actual endpoint ratio expanded over its distinct prime labels and one rational made from spill, imports and Euler corrections. The maximum coefficient is \(O(H)\), the endpoint log heights are at most \(A^{C_0}\), and the form is nonzero by parity of the corrected product. The estimates are uniform for sequences with the stated width and length bounds. They are not an asymptotic conclusion from the finite controls. The frequency criterion also needs sufficiently concentrated endpoint dates and a bound on intermediate size stock. Neither requirement has been established for an unrestricted fixed orbit.
