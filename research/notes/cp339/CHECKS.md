# CP339 · Exact controls and scope

[Collective spill estimate and its orbit application](PREDECESSOR_OF_A_CONCENTRATED_STATE.md)

Replay from the problem root:

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp339/check_spill_packets.py
~~~

The command exited zero under pinned Python 3.12.13. It uses the CP335 loader to recheck the 775 prime certificates and 293 fully factored steps of the archived orbit from seed 2. The script selects finite sets of odd receivers at three size cutoffs and by largest prime labels. It sums log spill by multiplying the corresponding factors of each selected even-exponent packet on an odd base. The 3,516 column comparisons check that the selected-row spill divides the full unselected receiving stock. This uses the full exponent at every receiving prime.

On those rows and on two separate genuine packets, 12,590 cofactor identities check \(p^{e+1}-(p-1)\prod_{q\in S}q^{f_q}\exp(W_p)=1\) as an integer identity. Of those, 3,671 have no spill on the chosen finite set. The 14,446 further checks compute \(\Phi_d(p)\) for odd \(3\le d\le31\) dividing the full packet length and verify that its unselected part divides the unselected part of the full packet. The genuine update \(81\mapsto121\) is a finite zero-spill control, while the quadratic packet on 13 spills exactly a factor 3 when the recipient set is \(\{61\}\). These cases do not impose the asymptotic stock conditions of (1)–(4).

[Script](../../experiments/cp339/check_spill_packets.py) · [Exact output](../../experiments/cp339/OUTPUT.txt)

The paper argument uses the dyadic rank count of CP336 and the truncated CRT count of CP332 with the rounding error kept separate from the log-base allowance. The individual packet comparison applies a real logarithm bound in degree one; the form is nonzero because the exact integer difference is one. The rough length exclusion uses CP334's growing-index cyclotomic estimate under its restriction \(r+\kappa<1\). No assertion about how often a fixed seed meets the concentration premise follows from these controls.
