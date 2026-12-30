# Cp276. The next digit when two low roles tie

Solo solver paper argument and finite computation. Independent review pending. Throughout, \(F(X)=X^2+X+1\), \(G(X)=1+X+\dots+X^4\). I use [cp271](../cp271/JOINT.md), the [cp274 conjugate ratios](../cp274/TEMPLATE_FREE_MECHANISMS.md) and the qualified [cp275 verdict](../cp275/AUDIT_CP273_274.md). The overcount of active dates in cp273 is a real issue. The zero linear observation on a tied pair can be replaced by a quadratic restriction.

## 1. A test at arbitrary depth

Consider full transfers on clean alternating high (exponent 4) and low (exponent 2) dates as in cp271 §1. On a low-to-high step let \(B\) be the ordinary matrix and \(S\) its signed Eisenstein matrix. Take any integral rows \(c^T B=c^T S=0\), assembled as rows of \(K\), and restrict to rows whose coefficients sum to zero separately on each of two classes \(P,Q\) covering their support. There is no sign pattern assumption. For any such row
\[
                  \prod_i(p_i-\omega)^{c_i}=1,\qquad \omega^2+\omega+1=0.
\]
The two equalities on matrices cancel the two valuations at each output as in cp273 A, and reduction modulo 3 fixes the unit since the sum is zero. Take \(l=3\) or \(5\), and suppose the primes are constant *within* each class modulo \(l^k\), \(k\ge1\). Write them \(p_i=u_{C(i)}+l^k z_i\) with chosen unit representatives. All \(F(u_C)\) are units. Write \(D\) for the diagonal mask of P.

* If \(d=v_l(u_P-u_Q)<k\), then \(KDz=0\bmod l\).
* If the classes agree modulo \(l^k\), then for some **single** \(b\in\mathbb F_l\) for the whole matrix,
\[
                    K(z^{\circ 2}+bDz)=0\bmod l.                 \tag{1}
\]
  With a common representative take \(b=0\). Here the square is coordinatewise.

For the first claim expand around the two representatives modulo \(l^{2k}\) and divide by \(l^k\). The result after clearing denominators is
\[
        (u_Q-\omega)KDz+(u_P-\omega)K(I-D)z=0\bmod l^k.
\]
Compare both coordinates in the free integral basis \(1,\omega\), including at 3. Thus \((u_Q-u_P)KDz=0\bmod l^k\). For the second claim put \(p_i=u_Q+l^k w_i\). The expansion through degree two for one row, after multiplication by \((u_Q-\omega)^2/l^k\) on the difference from 1, gives
\[
    (u_Q-\omega)c^Tw+\tfrac12 l^k((c^Tw)^2-c^T w^{\circ2})
                          =0\bmod l^{2k}.
\]
The integral binomial expansion works for negative powers since the perturbations are divisible by \(l\). The second basis coordinate forces \(l^{2k}\mid c^Tw\), and the first now gives \(c^Tw^{\circ2}=0\bmod l^k\). Substitute \(w=z+((u_P-u_Q)/l^k)D{\bf1}\). Class sums kill the constant, proving (1). The proof with one common representative only needs zero total sum. Thus one may also take arbitrary supported common relations on a cluster of equal residues without predefined roles.

## 2. Joint test and its time cost

Permit time-varying partitions at high and low dates. Require that rows in each class have the same counts to each next class, and that the actual residues modulo \(l\) be constant on each class on each date. These conditions need only concern the ordinary matrices. At 3 all clean high residues are 1 and all clean low residues are \(-1\). At 5 use the actual branches through the entire interval.

For a backward window ending at a high tuple constant on the terminal classes modulo \(l^k\), replicate a representative in each class and solve the ordinary equations backwards in the actual residue balls. The unit derivatives of \(F,G\) give a unique lift in those balls by successive digits. Equitable counts preserve class constancy. The lifted centers agree with the actual primes modulo \(l^k\) throughout. In multiplicative deviations \(1+l^k v\), the next digits propagate by the [cp271 Jacobians (3)](../cp271/JOINT.md) reduced modulo \(l\), because \(2k\ge k+1\). All low residues at the chosen place coincide, so replacing additive \(z\) by multiplicative deviations in §1 just rescales the free scalar \(b\).

Pull all observations to the **same terminal vector** \(v\), by applying the full intervening maps in order. On a pair already separated modulo \(l\) or any known precision at most \(k\), require the first test. On any other pair allow the union of the first test and (1) if its separation at depth \(k\) is unknown. When a tie at depth \(k\) is known, require (1). Use only the true first-digit active dates if applying the stronger linear condition on the basis of that digit. For any integral signed relation with zero sums per low class one can also impose the cp273 B linear test by expanding the ratio at the replicated centers. The class sums make its base value 1 and the unit in cp274 (10) is 1. For marked split factors one may do the same when coefficients of the extra rows sum to zero in each parent class, using both terms of cp271 (2). Indeed for \(R(x)=(x-\omega)/(x-\bar\omega)\) the exact increment \(R(x+u)/R(x)-1\) is \((\omega-\bar\omega)u/(F(x)+u(x-\omega))\). Subtract 1 before dividing by \(l^k(\omega-\bar\omega)\), also at 3. No kernel formed solely after reduction is substituted for an integral relation.

A window earns a digit if the allowed terminal vectors all map into the class-constant subspace at the earlier high end. One can use a shorter push inside the window since earlier ordinary maps preserve the subspaces. Test modulo the terminal class-constant subspace, since adding a class constant shifts the scalar in (1) and preserves the linear tests. A result uniform in the allowed cases at all \(k\ge k_0\) gives the following count. Start with agreement to \(k_0\) at the latest end. Traverse the interval backwards, retaining the class partitions across gaps. Every disjoint successful window raises agreement by one, and intervening steps never lower it. If the earliest high date has a class of size at least two, then for \(s\) successes
\[
                   4(k_0+s)\log l\le L_{\rm end}.
\]
Indeed two distinct primes differ by a nonzero multiple of \(l^{k_0+s}\). Here \(L_{\rm end}\) is the log of the final actual iterate, which dominates every earlier log height. Density of successes would suffice within these hypotheses. This needs neither ordinary invertibility nor a success on every window. A test forcing terminal class constancy itself for all \(k\ge k_0\) can be iterated on that very window, excluding distinct primes in any nonsingleton terminal class.

## 3. Stress test on the exact cp275 word

Use the four lifted returns in [cp275 checks](../../experiments/cp275_audit/checks.py) with seed 27304 in backward order and all-positive \(S=B\). Use only the three earlier returns after the shift in [cp275 C(4)](../cp275/AUDIT_CP273_274.md). The low roles are P and Q, the high roles are \(0,c,d\) as in [cp256](../cp256/THREE_CYCLES.md). Every common kernel row sums to zero on each low role by the columns of high types 0 and 6,7. At \(l=3\), assume within-role agreement modulo 9 at the shifted high tuple. The cp275 base calculation supplies that premise for this example. The first low digits \(y=-(p+1)/3\bmod3\) satisfy the collapsed backward recurrence
\[
     (y_P,y_Q)\mapsto(2-y_P-2y_Q,\,-2y_P-4y_Q)\pmod3.
\]
Its image consists of \((2,0),(0,2),(1,1)\) in cyclic order. Each pair outside this image with \(y_P=y_Q\) maps to \((2,0)\). Hence in three returns there is exactly one first-digit tie. At that position allow **either** prior separation below \(k\) **or** a tie at \(k\) with all offsets. The other two returns have the linear condition. The high to low backward matrix is \(B\) and the low to high backward matrix is \(-A\) in multiplicative deviations at 3.

| First-digit tie index, latest first | Linear nullity | Linear classes modulo roles | Classes after §1 | Nonconstant one return earlier |
|---:|---:|---:|---:|---:|
| 0 | 6 | 27 | 3 | 0 |
| 1 | 6 | 27 | 1 | 0 |
| 2 | 5 | 9 | 1 | 0 |

The two extra vectors in the first line place a common nonzero digit on the two sheets of high type 3 alone after gauge fixing. These give a real loss in terminal precision for this test. All three phases give a pushed digit. For the last two phases the same phase persists as \(k\) increases, so even the terminal conclusion iterates. The sampled word was already excluded by duplicate ordinary rows. This calculation concerns the reach of the digit test. It proves no general coverage for other wirings. The separate mod 5 negative control was replayed by direct inversion starting at \((22,24,3)\) and has exactly one active return in four.

Run from the problem folder with the pinned CPython and python-flint versions recorded in the [result](../../experiments/cp276_draft/TIED.json). The [script](../../experiments/cp276_draft/tied.py) uses the audit's incidence generator, HNF kernel and ordinary inversion. The kernel basis is reduced after integral computation. The script enumerates the entire indicated quotient for this word. Omit the output argument to print a summary or use a fresh filename for a replay.

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp276_draft/tied.py research/experiments/cp276_draft/TIED.json
~~~

The three Gemini scripts under research/experiments/cp275 are separate unindexed intake. I inspected their topics and used none of their solver claims. The first missing general inference here is forcing repeated successes with nontrivial compatible partitions on the actual maps. Full local split rank does not imply this. In particular common ordinary and signed kernels may be trivial and the coarsest partitions respecting all future counts may be singletons.
