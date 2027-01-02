# CP341 · Exact controls for the square-completion bound

[Class order proof and orbit consequences](SQUARE_COMPLETION_CLASS_ORDER.md)

Replay from the problem root:

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B -X utf8 research/experiments/cp341/check_class_order.py
~~~

The script exited zero under pinned Python 3.12.13. It checks every odd \(j\) from 3 through 15, \(a=1,2\), and target \(V_j=\pm2\). For trace \(a\) and norm \(Q\), the condition \(V_j\equiv a^j\bmod Q\) leaves only odd divisors of the nonzero \(|a^j-V_j|\). The enumeration visits 81 divisors with the required coprimality and finds only \(j=5,a=2,Q=3,V_j=2\). This is the only finite enumeration needed in the class order proof.

As an independent control, the script enumerates primitive reduced positive binary quadratic forms for 21 selected small discriminants from \(q^d-1\). It finds the prime ideal order separately by checking least exponents \(j\mid d\) for a norm \(q^j\) of an algebraic integer indivisible by \(q\). The only exceptional row is \(q=3,d=5,b=2\), with order and class number both one. It gives the genuine transition \(81\mapsto121\). These cases exercise the algebraic conclusion and do not test the large-height recurrence conditions.

[Script](../../experiments/cp341/check_class_order.py) · [Exact output](../../experiments/cp341/OUTPUT.txt)

The class number divisibility is classical. The paper proof checks the splitting, the unit at discriminant \(-3\), and the hypotheses of the primitive-divisor theorem before using the finite trace check. The orbit condition in (1) follows from the square class of the actual residual packet, regardless of its width. The resulting even-date criterion assumes an overwhelmingly dominant prime power with a numerical polynomial bound on the remaining factor. It establishes no frequency of this profile on a fixed orbit.
