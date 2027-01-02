# CP329 · Averaging the frequency and the difference of the two primes

Solo Codex solver, unconditional paper proof pending independent review. The target is the error for two simultaneous order tests at orders that grow as powers. The [transfer consequences](SPARSE_AND_ORDER.md) use this average over **all** orders in a size interval. The estimate is not asserted for a single prescribed order with a saving proportional to the length of the interval.

## 1. The pair estimate

Use \(Q\) large, \(2\le D\le Q\), and \(s\) selected primes in \((Q/2,Q]\). For each integer \(D\le h<2D\) let \(\mathcal Q_h\) be any subset of those primes satisfying \(h\mid q-1\). Any of the sets can be empty. Use the notation \(\lesssim\) for a factor \(O_\epsilon(Q^\epsilon)\) for each \(\epsilon>0\). In particular a bounded number of divisor functions of integers of polynomial size in \(Q\) and any fixed power of \(\log Q\) are absorbed.

For \(Y\ge1\) and a positive integer \(v\) coprime to the selected primes, count integers in \([1,Y]\) in a prescribed residue class modulo \(v\) with exact order \(h\) at both \(q,r\), distinct members of \(\mathcal Q_h\). The residue class can depend on all three indices. Write \(E_{q,r,h}\) for this count minus
\(Y\varphi(h)^2/(vqr)\). Then, for ordered pairs,
\[
 \boxed{\displaystyle
  \sum_h\frac1{\varphi(h)}\sum_{q\ne r\in\mathcal Q_h}|E_{q,r,h}|
   \ \lesssim\ \frac{sQ}D+
                s^{3/4}Q^{1/4}\sqrt{Y/(vD)} .}                       \tag{1}
\]

The new step is to write the other prime as \(r=q\pm hm\). On the first field the inverse frequency \(t/r\) becomes \(\pm h^{-1}t/m\). The Fourier sum of a subgroup is constant on its multiplicative cosets. We bound the variance of the counts of \(t/m\) in these cosets by applying the multiplicative large sieve to an auxiliary product polynomial. When the product of the two interval lengths is too large, both intervals are first majorized by positive kernels as in [CP328](../cp328/INVERSE_FREQUENCIES.md).

## 2. A variance bound for two intervals

For each tuple \((q,h,d)\) with \(q\in\mathcal Q_h,\ d\mid h\), let \(H_d\) be the order-\(d\) subgroup in \(\mathbb F_q^*\) and \(b_d=(q-1)/d\) its index. There are \(\lesssim s\) tuples, since \(h\mid q-1\) and \(d\mid h\). Let \(1\le T,M\le 4Q^2\) be integers, the same for all tuples. On nonzero residues of each field take two nonnegative weights \(w_{T,q},w_{M,q}\). We will choose them to majorize the counts of representatives in \([1,T]\), \([1,M]\) respectively, with total weights \(O(T)\), \(O(M)\).

For cosets \(C\) of \(H_d\) put
\[
 n_C=\sum_{x,y\in\mathbb F_q^*} w_{T,q}(x)w_{M,q}(y)\,{\bf1}_{x/y\in C},
 \qquad \bar n=b_d^{-1}\sum_C n_C .
\]
There is a choice with
\[
             \sum_{q,h,d}\sum_C (n_C-\bar n)^2
                  \lesssim (sD/Q)^{1/2}\,Q T M .                    \tag{2}
\]
The weights may depend on both lengths. The centers here are the actual means of the majorants.

To prove it, let \(\chi\) run over multiplicative characters modulo the prime \(q\), and write \(W_N(\chi)=\sum_{x\ne0}w_{N,q}(x)\chi(x)\). By orthogonality on \(\mathbb F_q^*/H_d\), the variance for the tuple equals
\[
           \frac1{b_d}\sum_{\substack{\chi|_{H_d}=1\\\chi\ne\chi_0}}
                         |W_T(\chi) W_M(\chi)|^2 .
\]
The reciprocal of \(y\) conjugates its character, which disappears in the squared magnitude. The sum of the squares of the coefficients \(1/b_d\) over the tuples and characters is at most \(\sum_{q,h,d}1/b_d\lesssim sD/Q\). Any \((q,\chi)\) occurs at most \(Q^{o(1)}\) times. Thus Cauchy reduces (2) to
\[
       \sum_{q}\sum_{\chi\ne\chi_0}|W_T(\chi)W_M(\chi)|^4
                    \lesssim Q^2 (TM)^2,                            \tag{3}
\]
where \(q\) ranges over the selected primes.

We use the following elementary form of the large sieve. For two initial intervals of lengths \(U,V\) with \(UV\le Q\) and arbitrary common coefficients of modulus at most one,
\[
 \sum_{q}\sum_{\chi\ne\chi_0}
     \left|\left(\sum_{j\le U}a_j\chi(j)\right)
           \left(\sum_{k\le V}b_k\chi(k)\right)\right|^4
                  \lesssim Q^2(UV)^2 .                              \tag{4}
\]
In fact square the product, obtaining coefficients of modulus at most the fourfold divisor function through \(N=(UV)^2\), with squared sum \(\lesssim N\). A nonprincipal character has Gauss sum of modulus \(\sqrt q\). This follows by writing the two nonzero variables as \(xy,y\) in its squared magnitude. Character orthogonality on the units then bounds the sum of the squares of the resulting character polynomials at each \(q\) by the sum of squared additive polynomials at \(j/q,\ 1\le j<q\). The fractions over distinct primes are \(Q^{-2}\)-separated on the circle. For completeness, at each such point the squared magnitude of the trigonometric polynomial \(P\) is bounded by its average square on the centered arc of length \(Q^{-2}\) plus the integral of \(2|P P'|\) on that arc. The arcs have disjoint interiors. Parseval gives the bound \((Q^2+4\pi N)\sum |c_i|^2\) for coefficients \(c_i\), proving (4). This is the standard large sieve principle of [Montgomery–Vaughan](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf). Characters are zero on multiples of their modulus.

If \(T\) or \(M\) is at least \(Q/100\), use the constant weight \(1+N/q\) on nonzero residues for that length \(N\), and actual counts for the other length. The total is \(O(N)\) and the variance is zero. Otherwise both lengths are below \(Q/100\). For \(TM\le Q\), use the actual counts in both intervals and apply (4).

If \(TM>Q\) and both lengths are below \(Q/100\), set \(J_N=\lfloor Q/(100N)\rfloor\) for \(N=T,M\). Use
\[
 w_{N,q}(x)=\frac4{J_N^2}\left|\sum_{i=0}^{J_N-1}e_q(ix)\right|^2 ,
 \qquad e_q(z)=\exp(2\pi i z/q).
\]
The phases for \(1\le x\le N\) have angles between zero and \(2\pi/50\), so the weights suffice. Their total over the field is \(4q/J_N\ll N\), and \(J_N\asymp Q/N\). For \(\chi\ne\chi_0\) the constant term disappears, giving
\[
 W_N(\chi)=\frac{4\tau(\chi)}{J_N}(1+\overline{\chi(-1)})
      \sum_{1\le j<J_N}(1-j/J_N)\overline{\chi(j)}
\]
with \(\tau(\chi)=\sum_{x\ne0}\chi(x)e_q(x)\). This identity still holds for \(J_N=1\). Both new intervals have coefficients independent of \(q\). Put \(K=J_T J_M\asymp Q^2/(TM)\), so \(K\le Q\). Applying (4) to the conjugate characters, with zero endpoints, bounds the left of (3) by
\[
             \lesssim (Q/K)^4 Q^2 K^2\ll Q^2(TM)^2 .
\]
This proves (2) in all cases. The completion uses a majorant **before** centering. It would be invalid to compare variances simply by pointwise domination.

## 3. The Fourier sum on each coset

Write \(S_{q,d}(u)=\sum_{x\in H_d}e_q(ux)\). It is constant on each multiplicative coset of \(H_d\). For any multiplier \(c\ne0\bmod q\), which may vary from tuple to tuple, Parseval and the fourth moment give
\[
 \sum_C |S_{q,d}(c C)|^2\le q,\qquad
 \sum_C |S_{q,d}(c C)|^4\ll q d^{3/2}.
\]
Here the argument denotes an arbitrary member of the coset. For the latter inequality when \(d\le q^{2/3}\), the sum over **all** field frequencies equals \(qE(H_d)\) by additive orthogonality, with \(E\) counting equal sums of two subgroup elements. Apply [Shkredov–Vyugin, Statement 5.3 (50)](https://arxiv.org/pdf/1102.1172#page=15) with both sets equal to \(H_d\), using \(d^{3/2}\le q\). Discard the zero frequency and divide by \(d\). For \(d=1\) use the direct value.

For \(d>q^{2/3}\) use only nonzero frequencies. The indicator of \(H_d\) on the units is the average of the characters trivial on \(H_d\). Their Gauss sums at nonzero frequencies have magnitude at most \(\sqrt q\), including the principal sum of magnitude one. Thus the fourth moment on the cosets is at most \(q\) times the second moment, giving \(q^2\le q d^{3/2}\). This also covers \(d=q-1\).

Use the weights from §2 to majorize the nonnegative squares. On summing over tuples, the means \(\bar n\ll TM d/q\) cost \(\lesssim s TM D\). Apply Cauchy to the deviations, pairing (2) with \(\sum_{q,h,d} q d^{3/2}\lesssim sQ D^{3/2}\). We obtain
\[
 \sum_{q,h,d}\ \sum_{\substack{1\le t\le T,\ 1\le m\le M\\ q\nmid tm}}
                   |S_{q,d}(c t/m)|^2
          \lesssim s TM D+s^{3/4}Q^{3/4}D\sqrt{TM}.                 \tag{5}
\]
Here and below divisions inside a field are multiplicative inverses. The analogous estimate summed over \(q,h\) for the exact-order Fourier sum \(B_{q,h}\) follows by
\(B_{q,h}(u)=\sum_{d\mid h}\mu(h/d)S_{q,d}(u)\) and Cauchy at cost \(\tau(h)\). We use subgroup invariance only **after** this decomposition.

## 4. Inserting the interval and progression

Parametrize the test integers by \(a+v j\) in the prescribed progression. The constant Fourier term has rounding error at most \(\varphi(h)^2/(qr)\). At a nonzero frequency represented by \(0<|t|\le qr/2\), the two factors have magnitudes
\[
            |B_{q,h}(t/(vr))|,\qquad |B_{r,h}(t/(vq))|.
\]
This is CRT followed by translation, as in [CP306 §3](../cp306/PAIR_ENERGY.md). For **any** progression, even one with very few terms, the normalized interval Fourier coefficient is
\[
              \ll\min\big((Y/v+1)/Q^2,\ 1/|t|\big).
\]
There are at most \(Q/h\) candidates per prime set \(\mathcal Q_h\), and \(\sum_h|\mathcal Q_h|\lesssim s\). The rounding and nonzero multiples of either prime together cost \(\lesssim s\) in (1), using the trivial product \(h^2\) and \(\sum_{t\le Q^2,\ q\mid t}1/t\ll(\log Q)/Q\) for the latter. This fits \(sQ/D\).

For all other frequencies use \(2|uv|\le |u|^2+|v|^2\) and symmetry. For a fixed first prime \(q\), replace \(r\) by \(q\pm hm\), so \(m\le M=\lceil Q/D\rceil\). For either sign the right multiplier in (5) is \(c=\pm1/(vh)\bmod q\). Enlarge the second prime choices to all such \(m\), and the frequency range within a dyadic block \(T/2<|t|\le T\) to \(1\le |t|\le T\), retaining \(q\nmid tm\). These enlargements occur on nonnegative squares. Choose powers of two up to \(2Q^2\). Since \(M\asymp Q/D\), (5), divided by the order weight \(\varphi(h)\gg_\epsilon D Q^{-\epsilon}\), costs per block at most
\[
 \lesssim \left(\frac{sQ}D T+
                     s^{3/4} Q^{5/4} \sqrt{T/D}\right)
                        \min\left((Y/v+1)/Q^2,\ 1/T\right).
\]
Sum over the logarithmically many blocks. For the second term use \(\sqrt T\min(b,1/T)\le\sqrt b\). Its part involving \(1\) instead of \(Y/v\) costs \(s^{3/4}Q^{1/4}/\sqrt D\le sQ/D\) when \(s\ge1\). This proves (1), including the trivial empty case.

The interval count is signed around its true center only in this last step, where its nonconstant frequencies are bounded absolutely. The earlier positive weights majorize auxiliary counts of the frequency and the prime difference. This permits signed sieve coefficients on the source progression later.
