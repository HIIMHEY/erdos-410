# CP336 · How light rows can assemble a large power

Solo paper argument with [exact controls](CHECKS.md), pending independent review. Write \(U_d(p)=1+p+\cdots+p^{d-1}\), \(d_p=e_p+1\) for the full exponent \(e_p=v_p(a)>0\), and \(F(p,q)=v_q(U_{d_p}(p))\log q\). This is the actual contribution of \(p\) to the next power on \(q\).

## 1. Bounded lists of deep suppliers

Fix an odd prime \(q\), any set of full source rows with \(\log p\le U\), \(U\ge\log 2\), and integers \(k\ge1\), \(m\ge2\). Write \(v_q(U_{d_p}(p))=\nu_p+\lambda_p\) as follows. If \(p=q\), both terms are zero. At order one modulo \(q\), \(\nu_p=0\) and \(\lambda_p=v_q(d_p)\). At order \(h>1\) with \(h\mid d_p\), take \(\nu_p=v_q(p^h-1)\) and \(\lambda_p=v_q(d_p)\). At any other order both are zero. These formulas follow by lifting the exponent at the odd prime \(q\), with the denominator \(p-1\) removed at order one. In all cases \(0\le\lambda_p\le v_q(d_p)\).

Select \(E_q\) to consist of the \(m-1\) largest *positive* values of \(\nu_p\), or all positive values if fewer, breaking ties by increasing \(p\). Then
\[
 \boxed{\displaystyle
 \sum_{p\notin E_q} F(p,q)
 \ \le\ 2k\sum_p\log p+\sum_p v_q(d_p)\log q
   + O\!\left(km(1+\log(1+U))\,U(q-1)^{1/k+1/m}\right).}       \tag{1}
\]
The implied constant is absolute. All sums refer to the specified source set.

For a positive intrinsic depth \(\nu_p\), \(p\) is a \((q-1)\)-st root of one modulo \(q^{\nu_p}\). This follows because its order \(h\) modulo \(q\) divides \(q-1\). There are exactly \(q-1\) roots of \(X^{q-1}=1\) modulo every \(q^v\), \(v\ge1\). Each nonzero residue modulo \(q\) is a root and lifts uniquely by the unit derivative. Products of the roots stay in the group.

Partition the source base logarithms into \([y,2y)\) with \(y=2^j\log2\), \(j\ge0\). In one interval consider \(n\) rows with \(\nu_p\log q>2k\log p\). If \(n>0\), take \(v\) to be their minimum depth. Then \(v\log q>2ky\). The \(\binom{n+k}{k}\) products of their bases with nonnegative exponent vectors of sum at most \(k\) are distinct integers by unique factorisation. They are all \(<q^v\) by the log-size bound, and all are roots modulo \(q^v\). In particular \(n^k/k!\le q-1\) and \(n\le k(q-1)^{1/k}\).

For a bound on the \(m\)-th largest positive depth \(v_*\), if it exists, put \(b=\lfloor(q-1)^{1/m}\rfloor\). If \(v_*\log q>mbU\), the \(m\) corresponding primes give \((b+1)^m>q-1\) distinct root products below \(q^{v_*}\) by taking each exponent in \([0,b]\). Hence
\[
                        v_*\log q\le mU\lfloor(q-1)^{1/m}\rfloor.    \tag{2}
\]
Bound the exceptional-size terms outside \(E_q\) by the product of the row count per interval and (2), and sum over the \(O(1+\log(1+U))\) occupied intervals. Every other term costs at most \(2k\log p\) in intrinsic depth. Add the lifting terms to prove (1). The use of different bases as distinct products is related to [CP277](../cp277_draft/CONDENSATION.md). Here the strongest suppliers are selected across all sizes, and the bound also controls the combined depth of the other suppliers.

## 2. Any exponents into a sparse set of polynomial size primes

Fix \(x>0,\ 0<\theta<1,\ 0<r<1,\ b>0,\ C_0>0\). Let \(H\le L=\log a<2H\), \(A=\log H\) and \(U=H^\theta\). Let \(S\) be any set of \(s\le C_0 A^r\) odd recipient primes \(q\le H^x\). Take any subset \(\mathcal P\) of the actual source rows with \(\log p\le U\). Set \(E=\lceil A^{b+4}\rceil\). For each \(q\in S\) choose \(E_q\) from the rows in \(\mathcal P\) of exponent \(e_p\ge E\) as in §1. Choose fixed \(k,m\) with \(\theta+x(1/k+1/m)<1\). In particular \(m=2\) is available if \(\theta+x/2<1\).

Write \(F_S^*(p)=\sum_{q\in S:\,p\notin E_q}F(p,q)\). Uniformly for large \(H\),
\[
 \sum_{\substack{p\in\mathcal P\\e_p\ge E}} F_S^*(p)\ll H/A^b,
 \qquad
 \boxed{\displaystyle
 \sum_{p\in\mathcal P}\big(F_S^*(p)-\log p\big)_+\ll H/A^b.}          \tag{3}
\]
Constants can depend on the fixed parameters. Indeed the first term of (1) summed over \(S\) is at most \(2ksL/E\). Across \(q\) the lifting terms per row cost at most \(\log(d_p)\ll A\), so together they cost \(O(HA/E)\). The last terms cost \(O_{k,m}(sA H^{1-c})\) for \(c=1-\theta-x(1/k+1/m)>0\). These three bounds give the first assertion. For the lower exponents apply [CP332 (1)](../cp332/PRODUCT_THRESHOLD.md#1-a-product-threshold-for-selected-recipients) with \(D=E+1\) and \(\eta=A^{-b-1}\). Its nonlocal error is \(H^\theta\exp(O(A^r\log A))=o(H/A^b)\). The short rows were never selected in \(E_q\). This proves (3). The first assertion alone also holds for \(s\ll A^3\) by the same choice of \(E\), without using CP332.

The positive part in (3) controls every further subset of these rows. If the full source mass of each eligible row is at most \(X\), the entire contribution of the omitted pairs is at most \((m-1)s(X+\log2)\), since the packet at a row weighs at most \(e_p\log p+\log2\). In an odd square, \(e_p\ge2\) on every row. For the set \(\mathcal P\) of all sources with \(\log p\le U\) and \(e_p\log p\le X\), this gives
\[
 \sum_{p\in\mathcal P,\ q\in S} F(p,q)
 \le \frac12\sum_{p\in\mathcal P}e_p\log p
      +(m-1)s(X+\log2)+O(H/A^b).                                  \tag{4}
\]
Thus an arbitrarily wide light class with \(sX=o(H)\) cannot supply more than half its stock, up to \(o(H)\), to the specified receivers. With exponents at least \(E\), its contribution is \(o(H)\) even before the factor one half. Formula (1) still allows an individually large source to supply a large power.

## 3. A limit to rebuilding a large square power in two updates

Consider an actual triple \(a_0,a_1,a_2\) with \(H\le L_i=\log a_i<2H\) and \(a_0\) an odd square. Suppose \(S\) consists of primes of \(a_1\) satisfying §2. Put \(J=\sum_{p\notin\mathcal P,\,q\in S}F_0(p,q)\), where \(F_0\) is the first transition and \(\mathcal P\) is as in (4) at \(a_0\). For any set \(R\) of primes of \(a_2\), let \(Z=\sum_{q\in S,\,v\in R}F_1(q,v)\), using the full receiving exponent in the second transition. Then
\[
                   J\ \ge\ 2Z-L_0-2(m-1)s(X+\log2)-O(H/A^b+A).
                                                                         \tag{5}
\]
Indeed \(M=\sum_{p\notin\mathcal P}e_p\log p\) satisfies \(J\le M+g_0\), where \(g_i=L_{i+1}-L_i\). The stock on \(S\) at date 1 is at most \(J+(L_0-M)/2\) plus the two errors in (4). Its whole second packet weighs at most that stock plus \(g_1\). Substitute \(M\ge J-g_0\) and use \(g_i\le\log(1+L_i)=O(A)\), by the reciprocal divisor sum. This calculation includes all inputs into the intermediate powers. The second transfer is never computed from an exponent assigned to a particular first supplier.

For example, fix \(\epsilon>0\), and at date 2 let \(v\) satisfy \(\log v\ge (1/4+\epsilon)L_0\), \(v_v(a_2)\ge2\). If all of its suppliers at date 1 have bases \(\le H^x\) and are odd, take them for \(S\). There are at most \(2/(1/4+\epsilon)\) of them. Each of their packets weighs at least \(\log v\), and all packet weights at date 1 total \(L_2<2H\). Here \(Z\ge 2\log v\). For \(X=o(H)\), (5) requires \(J\ge 4\epsilon L_0-o(H)\) uniformly in the triple. Complete two-step rebuilding in this case cannot pass entirely through light incoming rows below the base cutoff. A change of the huge prime label does not affect the argument. For a smaller share at the output, or for a longer return in which different light populations can feed in on successive dates, this debit need not be positive. The [band estimate](LIGHT_IMPORTS_ON_A_BAND.md) addresses the latter issue for the long-exponent part of the supply in its specified range.
