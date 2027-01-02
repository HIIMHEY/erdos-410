# CP329 · Large receiving powers and the order threshold

Solo paper argument by Codex, awaiting independent review. We use [the two-prime estimate](COSET_PAIRS.md). There are two applications. The first treats an arbitrary small set of recipients. The second works at arbitrarily slow decay of the reciprocal sum, with a size condition on the order in place of a bound on the number of recipients.

Let \(a>1,\ L=\log a,\ b=\sigma(a),\ A=\log L,\ G=\sum_{q\mid b}1/q\), with \(p,q\) prime throughout. Write \(p^{d_p-1}\parallel a\) on occupied rows and \(F(p,q)=v_q(U_{d_p}(p))\log q,\ U_d(p)=(p^d-1)/(p-1)\). At an odd prime \(q\ne p\) write \(h=\operatorname{ord}_q(p)\), \(\nu=v_q(p^h-1)\) if \(h>1\), and \(\nu=0\) at order one. A hit requires \(h\mid d_p\), and then its valuation is \(\nu+v_q(d_p)\). In particular \(q=p\) gives no hit and can be left out.

Fix \(C\ge1\) and \(Y\le CL\). Use the [CP310 graph](../cp310/STATIC_GRAPH_TWO_THIRDS.md) on primes through \(Y\). The edge criterion is
\[
 q\text{ odd},\quad p\ne q,\qquad \nu\log q>\sqrt{2q}\log Y.
\]
There is at most one such predecessor of each \(q\). Below, transfer outside the graph excludes the entire contribution from each such pair, even if a lifting term is present. Exclusion of the graph is essential to the present statements. In this note \(L^{o(1)}\) in upper bounds allows \(O_{\epsilon,C}(L^\epsilon)\) for each fixed \(\epsilon>0\).

## 1. A selected set of recipients

Let \(3\le Y\le CL\). Take any \(s\) selected primes at most \(Y\) and denote the total log size from \(p\le Y\) to these primes outside the graph by \(R_s\). For \(s\ge1\), put \(\theta=s\sqrt Y/L\). At every integer \(a\),
\[
 \boxed{\displaystyle
   R_s/L\ \le L^{o(1)}
      \left(\sqrt{Y/L}+\theta+\theta^{2/3}
                        +\theta^{2/5}(Y/L)^{1/5}\right).}            \tag{1}
\]
If all selected primes exceed \(R\ge3\), the first term may be replaced by
\[
                  \sqrt{\frac YL\min(1,s/R)}+1/R+1/L.
\]
In particular for \(Y\le L^{1-\kappa}\) and \(s\sqrt Y\le L^{1-\kappa}\), fixed \(0<\kappa<1/2\), (1) saves a power of \(L\). The empty set costs zero.

For \(Y=CL\), every fixed \(\kappa\in(0,1/2)\) and any choice of \(s\le L^{1/2-\kappa}\) recipients,
\[
         \boxed{\displaystyle R_s/L\ll_{\kappa,C} L^{-c_\kappa}+G^{1/4}}   \tag{2}
\]
for some \(c_\kappa>0\). This improves the restriction \(s\le L^{3/8-\kappa}\) underlying [CP327 §3](../cp327/SPARSE_RECIPIENTS.md). The choice may be made after observing the entire successor.

**Proof.** The lifting and binary terms together are \(O_C(Y\log L)\) by summing \(\log d_p+\log(p+1)\) on each row. For the restricted version there is no binary term and any lifting needs \(d_p>R\), giving \(O_C((1+L/R)\log L)\) since \(\sum d_p\ll L\). For \(\nu\log q>2\log Y\) outside the graph, [CP310 Lemma 2](../cp310/STATIC_GRAPH_TWO_THIRDS.md) charges at most \(16\sqrt q\log Y\) per selected column. These terms fit the stated bounds.

For the remaining intrinsic contributions count at most \(2\log Y\) per incidence. Use dyadic boxes \(Q/2<q\le Q,\ D\le h<2D\) with \(Q\le 2Y\) and \(D\ge2\). Write \(s_Q\le\min(s,Q)\) for the local count. The elementary count for every box is
\[
           I\le L^{o(1)}\min\{s_Q D Y/Q,\ LQ/D^2\}.                  \tag{3}
\]
The first estimate counts \(O(D(1+Y/Q))\) possible representatives per order at one prime, with at most \(\tau(q-1)\) orders. For the second there are \(O(L/D)\) possible rows, at most \(\tau(d_p)\) orders per row and \(O(Q/D)\) primes per order.

Use Cauchy on the actual pairs \((p,h)\) with \(h\mid d_p\), of total weight \(\sum_{p,h}\varphi(h)\ll L\). Enlarge to all integers \(1\le x\le Y\) after Cauchy. If \(n_h(x)\) counts selected \(q\) in this box where \(x\) has exact order \(h\), then
\[
 I^2\ll L \sum_h \frac1{\varphi(h)}\sum_{x\le Y} n_h(x)^2
 \le L^{1+o(1)}\left(\frac{s_Q Y}Q+
                \frac{s_Q Q}D+s_Q^{3/4}Q^{1/4}\sqrt{Y/D}\right).      \tag{4}
\]
Indeed \(N_h\), the number of eligible primes, satisfies \(N_h\le Q/h,\ \sum_h N_h\le s_Q L^{o(1)}\). The diagonal costs \(O(\sum_h N_h Y/Q)\) inside the first sum. The distinct-pair main terms cost \(O(Y\sum_h N_h^2\varphi(h)/Q^2)\), of the same size. Apply [the pair estimate (1)](COSET_PAIRS.md) at \(v=1\) for the errors. Bounded \(Q\) also satisfies (4) by the diagonal count and boundedly many choices of a second prime.

After taking the square root of (4) and dividing by \(L\), the first term gives the leading term of (1), with the claimed improvement for \(q>R\). Interpolate the first bound of (3) with the square root of each of the other two terms including the factor \(L\), using respective exponents \(1/3,1/5\) on (3). The results are
\[
       L^{1/3}s_Q^{2/3}Y^{1/3},\qquad
       L^{2/5}s_Q^{1/2}Q^{-1/10}Y^{2/5}
                        \le L^{2/5}s^{2/5}Y^{2/5}.
\]
One may do this separately since the minimum against a sum is at most the sum of the minima. After division by \(L\) these are exactly the two fractional powers in (1).

Summing the \(O_C((\log L)^2)\) boxes proves (1). For (2), take \(R=L^{1/2-\kappa/2}\). Use the restricted version above \(R\). Below \(R\) use [CP305 (1)](../cp305/TARGET_SIEVE.md) with \(X=CL,\ \epsilon=\kappa/8,\ \xi=1/2\). All terms other than \(G^{1/4}\) save a fixed power. This proves (2).

## 2. Consequences on bands and prefixes

For \(0<\beta<1\) choose exactly the \(q\le Y\) with \(v_q(b)\log q>L^\beta\). There are at most \(2L^{1-\beta}\) for large \(L\). For \(Y=L^\alpha,\ 0<\alpha<1\), (1) gives a power saving **at every step** once \(\beta>\alpha/2\). At \(Y=CL\) and \(\beta>1/2\), (2) gives vanishing normalized mean on every slow band or zero-slope prefix. Indeed \(G_{t+1}\le2g_{t+1}\), where \(g_t=L_{t+1}-L_t\). On \(N\) steps with \(H\le L_t<2H\) including endpoints and \(M=N/H\), exclude the last step and use \(\sum_{t<N-1}g_{t+1}\le H\). The bound for the mean is \(O_{\beta,C}(H^{-c}+M^{-1/4}+1/N)\). This also works with fixed cutoff \(Y=CH\) and fixed mass threshold \(H^\beta\) on the band, since \(Y/L_t\) is bounded above and below and all inequalities have a fixed margin. For the sublinear conclusion on a band use the same comparison with \(H^\alpha\). The prefix case takes \(M=T/L_T\) and uses \(L_t\to\infty\) to average the power error. The last step costs \(O(1/T)\).

Thus [CP327's excess estimates (1)–(5)](../cp327/EXCESS_FLOW.md) apply with the improved range for the error term \(V\) from ordinary sources. They still charge the actual imports \(I\) from above the input cutoff. In particular, at \(Y=CH\), any fixed cycle length bound and \(\beta>1/2\), the mean mass on those cycles above \(2H^\beta\) vanishes if imports to their columns above \(H^\beta\) are \(o(NH)\). This follows directly by division of CP327 (5) by \(NH\).

There is a second consequence, using **all** recipient primes \(q\le Q_*\le CL\). For \(0<\gamma\le1\), suppose \(G\le L^{-\gamma}\) and \(Q_*\le L^{1/2+\gamma-\epsilon}\) with fixed \(\epsilon>0\). The number of such occupied primes is at most \(Q_*G\le L^{1/2-\epsilon}\), so (2) saves a power for the entire transfer outside the graph from \(p\le CL\) to \(q\le Q_*\). For the time version take a band with \(N/H\ge H^\gamma\). For every fixed
\[
                    0<\alpha<1/2+\gamma,\qquad \alpha\le1,          \tag{5}
\]
the mean normalized transfer outside the graph from \(p\le CH\) to \(q\le H^\alpha\) saves a power of \(H\). Take \(0<\gamma'<\gamma\) with \(\alpha<1/2+\gamma'\), and discard the dates with \(G_{t+1}>H^{-\gamma'}\) at cost \(O(H^{\gamma'-\gamma}+1/N)\). On other dates apply (2) since \(s\le H^{\alpha-\gamma'}\). If \(\gamma>1/2\) the same proof reaches \(q\le CH\) itself. For \(\gamma=1/2\) every fixed \(\alpha<1\) is allowed. This strengthens the power regime in [CP316 Theorem 2](../cp316/BEYOND_TWO_THIRDS_TO_LINEAR.md), with the graph exception kept explicit. No assertion of emptiness of that graph follows.

## 3. Orders that are large relative to the prime

For \(p\le CL\), \(q\) odd and \(h>1\), call an intrinsic contribution shallow if \(\nu\log q\le2\log(CL)\). The whole intrinsic contribution is counted in that case. Let \(0<\epsilon<1/4\) be fixed. Along any sequence with \(L\to\infty,\ G\to0\), the normalized sum of the shallow contributions on
\[
                       q^2\le L^{1-\epsilon}h                       \tag{6}
\]
tends to zero. The claim also holds for the once-counted log size \(\log q\) on **every** such incidence. In particular all intrinsic contributions outside the graph on (6) with \(q\le L^{2/3-\epsilon'}\), for fixed \(\epsilon'>0\), have vanishing normalized size. This last assertion uses [CP310 Lemma 2](../cp310/STATIC_GRAPH_TWO_THIRDS.md) to sum the deeper part for \(q\le L^{2/3-\epsilon'}\). The same limit applies to the mean on slow bands and vanishing-slope prefixes, by the sequential implication as in [CP328 §6](../cp328/ALL_ORDERS.md).

**Proof.** Below \(R_-=\sqrt{LA}/\log A\), use [CP306 (1)(i)](../cp306/PAIR_ENERGY.md) for all contributions. Above it, (6) and \(h<q\) imply \(q<L^{1-\epsilon}\) and \(h>L^\epsilon\) eventually. All lifting terms at these primes cost \(O(L A/R_-)\) in total, independently of (6). Terms from \(p\le L^{\epsilon/4}\) in the stated once-counted or shallow sum cost \(O_C(L^{1-3\epsilon/4}A)\) by counting pairs. Orders \(h>q^{2/3}\) cost \(o(L)\) in these two sums by the row argument of [CP328 §2](../cp328/ALL_ORDERS.md), using \(\log p>(\epsilon/4)A\). The rest have odd lengths on the sources since \(G<1/2\).

Divide the target range into dyadic intervals \((Q/2,Q]\) as before. We are free to restrict \(\mathcal Q_h\) to the primes in the interval satisfying (6), \(q\mid b\), \(h\mid q-1\), \(h\le q^{2/3}\). The bound \(N_h\ll Q/(A\varphi(h))\) follows from Brun–Titchmarsh. Let \(n_h(p)\) count the primes of this set at which \(p\) has order \(h\). The \(n_h=1\) contributions cost \(O_\epsilon(L A L^{-\epsilon/2})\) over all intervals by the totient weight, as in [CP328 §3](../cp328/ALL_ORDERS.md). For \(n_h\ge2\), apply Cauchy on each target interval with the actual source weight \(\sum\varphi(h)\ll_\epsilon L/A\). The square of the normalized sum in that interval is bounded up to a fixed factor by
\[
       \frac{A}{L}\sum_h\frac1{\varphi(h)}
       \sum_{q\ne r\in\mathcal Q_h}
       \#\{p\in\mathcal P_h:\operatorname{ord}_q(p)=\operatorname{ord}_r(p)=h\}, \tag{7}
\]
where \(S\) is the set of prime factors of \(b\) and \(\mathcal P_h\) consists of primes \(L^{\epsilon/4}<p\le CL\) with every prime factor of \(U_h(p)\) in the output set \(S\). Actual \(h\mid d_p\) ensure this restriction.

Here is the needed source sieve, with level fixed by the saving in (6). Take \(z=L^{\epsilon/100}\) and a sufficiently small fixed \(\gamma_0>0\) depending on \(\epsilon\). Use the classes at primes \(l\le L^{\gamma_0}\) of [CP305 §4](../cp305/TARGET_SIEVE.md) with weight \(w(h)\) as there, using \(\gamma_0\). These forbid zero and, for \(l\notin S,\ l\le L^{\gamma_0/\omega(h)}\), all residues of prime orders \(j\mid h,\ j^3<l\). They are disjoint and leave 1. If \(b_l\) counts these classes, the Brun–Titchmarsh log estimate there gives, for sufficiently small \(\gamma_0\),
\[
 \sum b_l\log l/l\le(\log z)/10,\quad
 \sum b_l/l\le\log z,\quad
 \left(\sum_{d\le z} b_d\right)^2\le z^4 ,
\]
where \(b_d\) is multiplicative on squarefree products of these primes, zero otherwise. The last inequality follows by bounding the sum by \(z\prod_l(1+b_l/l)\). The Selberg square used in [CP306 §4](../cp306/PAIR_ENERGY.md) has coefficients of modulus at most one. Its truncated denominator retains at least \(9/10\) of the full product by the first inequality and Markov. Its reciprocal is therefore \(O_\epsilon(w(h)/A)\) by the zero-class product and the remaining forbidden classes. All selected \(q,r\) exceed the sieve primes.

For a fixed pair the main term after sifting is at most
\(O_{\epsilon,C}(L\varphi(h)^2 w(h)/(qrA))\). For the errors, group \(h\) in intervals \([D,2D)\). In the expansion at \(d,e\le z\) the step is \(v=[d,e]\) and there are at most \(b_d b_e\) residue classes, possibly different at each order. For each order, \(\sum_{d,e\le z} b_d b_e\le z^4\). Sum over all possible steps \(1\le v\le z^2\), using \(z^4\) for the total absolute coefficient weight at each step. For that fixed step and each pair and order, take the largest absolute error over residue classes. Now (1) of [the pair estimate](COSET_PAIRS.md) applies with the same step throughout the order interval and independently selected maximizing classes. This costs at most \(z^6\) times its right side with \(Y=CL\) and \(Y/v\) bounded by \(CL\).

Since \(s_Q\le Q\), the unsifted bound per order interval is
\[
     L^{o(1)}\left(Q^2/D+ Q\sqrt{CL/D}\right)
                           \ll_C L^{1-\epsilon/2+o(1)}
\]
by \(Q^2\le8 L^{1-\epsilon}D\) whenever there is a hit. The factor \(z^6\), the \(O(A)\) order intervals and the normalization \(A/L\) in (7) leave a fixed power saving.

Write \(B_h=\sum_{q\in\mathcal Q_h}1/q\). The main terms in (7) within this target interval cost
\[
 \ll_{\epsilon,C}\sum_h \varphi(h)w(h)B_h^2
 \ll_{\epsilon,C} A^{-1}\sum_{q\in S\cap(Q/2,Q]}\frac{W(q-1)}q,\qquad
 W(n)=\sum_{1<h\mid n}w(h).
\]
This uses \(\varphi(h)B_h\ll 1/A\) once. Sum over target intervals. All \(q\) used are above \(R_-\), so \(\log q/A\gg1\). By [CP305 (5)](../cp305/TARGET_SIEVE.md), the total of these squared bounds is \(O_{\epsilon,C}(G^{1/2}/A)\). Taking square roots over \(O(A)\) intervals costs at most \(O_{\epsilon,C}(G^{1/4})\) by Cauchy. The power errors still vanish. This proves (6).

## 4. What an ordinary return would require

For any \(0<\alpha<2/3\) and \(\lambda>\max(0,2\alpha-1)\), transfers from \(p\le CL,\ d_p\ge L^\lambda\) to \(q\le L^\alpha\) outside the graph have normalized size tending to zero when \(G\to0\). Indeed choose \(0<\epsilon<1/4\) with \(2\alpha-1+2\epsilon<\lambda\). Orders \(h\ge L^{\lambda-\epsilon}\) satisfy (6). The smaller orders above \(R_-\) cost \(o(L)\) even before excluding graph edges. For one row the primes of true order \(h\) divide \(p^h-1\), and the additional lifting over all orders costs at most \(\log d_p\). Thus the intrinsic size at smaller orders is at most \(\tau(d_p)L^{\lambda-\epsilon}\log p=o((d_p-1)\log p)\) uniformly since \(d_p\ll L\). The part below \(R_-\) is again covered by CP306.

For example, for \(q\le L^{3/5}\) the only possible appreciable ordinary supply from \(p\le CL\) comes from lengths below \(L^{1/5+\eta}\), for every fixed \(\eta>0\). At \(p\le L^{4/5-2\eta}\) these short lengths have negligible total size by counting rows, leaving larger bases, longer exceptional graph transfers, and imports from beyond the linear cutoff. None of these estimates proves exponential growth.
