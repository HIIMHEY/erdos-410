# Cp258. Recovering a prime ideal from cyclotomic factors forces growth

Unconditional solo paper proof. Independent review pending. This extends the quadratic angle test in [cp253 Section 1](../cp253/LOCAL_INDEPENDENCE.md) to all odd cyclotomic indices. A choice of minimum that remembers the residue modulo three gives a uniform orbit consequence. The number of rows, their full exponents and the wiring may all vary.

## 1. Local data

Fix an odd integer \(d\ge3\), put \(n=\varphi(d)\), \(K=\mathbb Q(\zeta_d)\), and let a bar denote complex conjugation. A source prime \(p\) at the current date is eligible if \(d\mid e_p+1\) for its **full** exponent \(e_p\). Then \(\Phi_d(p)\mid U_{e_p}(p)=1+\cdots+p^{e_p}\). For one choice of \(a\) from each pair \(\{a,-a\}\) of units modulo \(d\), set
\[
        R_{p,a}=\frac{p-\zeta_d^a}{p-\zeta_d^{-a}},\qquad
        V_{p,a}={\rm div}_{\rm fin}(R_{p,a}).
\]
Here the divisor is the list of integer valuations at prime ideals of \(K\). The list changes sign under conjugation. All nonzero entries lie over rational prime factors of \(\Phi_d(p)\), by the norm. Keep the full valuations. In particular one cannot delete small prime factors or other recipients in a given row.

For a receiving prime \(q\equiv1\bmod d\), let \(\mathfrak q\) be any prime above it. Say \(q\) has a certificate at index \(d\) if for some integers \(c_{p,a}\), and \(k>0\),
\[
        \sum_{p,a} c_{p,a} V_{p,a}
               = k([\mathfrak q]-[\bar{\mathfrak q}]).                 \tag{1}
\]
For the dynamical application require also that every used source for \(d=3\) is \(p\not\equiv1\bmod3\). This last condition is automatic if three is absent from the receiving date. Put \(B=\sum |c_{p,a}|\) and \(\delta=\sum |c_{p,a}|/p\). Galois translates of (1) give certificates for all primes above \(q\), with the same \(k,B,\delta\), since replacing an index by its negative negates a row. The test may use other suppliers than the direct suppliers of \(q\), but some used row must supply \(q\).

**Theorem 1.** Fix \(d\), an upper bound \(k_0\) for \(k\), and \(\epsilon>0\). There is a constant \(C=C(d,k_0,\epsilon)\) such that every instance of (1) satisfies
\[
                  \log(1/\delta)\le
                         \frac{2+\epsilon}{\varphi(d)}\log q+C .        \tag{2}
\]
There is no bound on \(B\) in (2). No bound on the sizes of the other output primes is required. The proof is ineffective. In particular when \(B\) is bounded and all used sources exceed \(P\), the lower exponent for \(q\) can be taken arbitrarily close to \(\varphi(d)/2\) with a fixed implied constant.

## 2. Proof of the number field estimate

The input from Diophantine approximation is the number field version of Roth's theorem with one fixed algebraic target per archimedean place. See [the normalized statement, Theorem 5, (9)–(10)](https://www.math.uh.edu/~minru/fields/dictionary.pdf#page=5) and [Evertse and Ferretti, Section 1.1, (1.1)](https://arxiv.org/pdf/1008.2340#page=2) for the projective formulation of the Subspace Theorem. Specifically, for \(z\in K\) and a fixed algebraic \(\tau_\sigma\) at one embedding from each conjugate pair, outside a finite set,
\[
        \frac1n\sum_{\sigma\ {\rm one\ per\ pair}}
          2\log^+\frac1{|\sigma z-\tau_\sigma|}
                \le(2+\epsilon)h(z).                                \tag{3}
\]
Here \(h\) is the absolute logarithmic height. We only need this when all archimedean errors are small. In that case the dimension-two subspace inequality can also be applied in a fixed normal extension containing all targets. Assign at each archimedean place with embedding \(\iota\) the forms \(X-\iota^{-1}(\tau_{\iota|K})Y,Y\), with conjugate targets on conjugate embeddings, evaluated at \((z,1)\). The normalized place weights over each place of \(K\) sum to its weight. Each exceptional proper subspace supplies at most one such \(z\).

Write \(W=\prod R_{p,a}^{c_{p,a}}\). Each conjugate of each factor has modulus one and distance from one at most \(2/(p-1)\le4/p\). Telescoping on the unit circle, including negative powers, gives
\[
                        |\sigma W-1|\le4\delta.
\]
We explain why the cost in (2) does not multiply by \(k\), even when the field has nontrivial class group. As \(q\equiv1\bmod d\), the prime splits completely, with distinct conjugate primes and residue fields of order \(q\). Equivalently the primitive \(d\)-th roots are distinct modulo \(q\) and all lie in \(\mathbb F_q\). Choose a nonzero \(\pi\in\mathfrak q\) with all conjugates bounded by \(C_d q^{1/n}\). Indeed reduce the sums of the first \(n\) powers \(1,\zeta_d,\ldots,\zeta_d^{n-1}\) with integer coefficients in \([0,\lfloor q^{1/n}\rfloor]\) modulo \(\mathfrak q\). Two reduce to the same element by counting, and their difference is nonzero by linear independence.

Thus \((\pi)=\mathfrak q I\) with \(I\) integral of bounded norm, from a fixed finite list. For \(z=\pi/\bar\pi\), all conjugates have modulus one, and its denominator ideal divides \(\bar{\mathfrak q}\bar I\). Consequently
\[
                        h(z)\le n^{-1}\log q+O_d(1).
\]
For \(q\) exceeding the bound on the norm of \(I\), its valuation at \(\mathfrak q\) is one. The element \(W/z^k\) has a fractional ideal from a finite list by (1), and all its archimedean absolute values equal one. There are only finitely many such elements \(\gamma\). For example multiply by a fixed integer clearing the finite list of denominators. The resulting algebraic integers in the fixed field have bounded conjugates, hence bounded integral characteristic polynomial coefficients.

At each embedding \(\sigma\), the identity \(W=\gamma z^k\) places \(\sigma z\) within \(O_{k_0}(\delta)\) of one of the \(k\)-th roots of \((\sigma\gamma)^{-1}\). This follows by taking the closest argument modulo \(2\pi/k\). The list of target tuples is finite. For large \(q\) our \(z\)'s avoid the finite exceptional set of (3), by their nonzero valuations over \(q\) and the bounded norm of \(I\). Equations (3) and the height bound give (2). For the finitely many remaining \(q\), the ideal of \(W\) comes from a fixed finite list and all its conjugates have modulus one, so \(W\) comes from a finite list. None equals one by the nonzero right side of (1). The bound \(|W-1|\le4\delta\) finishes the proof.

In particular the simultaneous use of the embeddings matters. Using a generator only for a large power of the ideal can lose the whole gain. The proof has not provided uniform Roth constants as \(d\) or \(k_0\) grows.

## 3. A minimum that grows at every covered step

For a prime \(p\) define
\[
       b(p)=\begin{cases}\sqrt2,&p\equiv1\bmod3,\\1,&\text{otherwise},\end{cases}
       \qquad Z_t=\min_{p\mid a_t} b(p)\log p .
\]
Fix \(D\ge3,\ k_0\ge1\), and a real \(\lambda\) with \(1<\lambda<\sqrt2\). Take any minimizer \(q\) at date \(t+1\) with a certificate of index \(d\le D\) and \(k\le k_0\), imposing the condition at three in Section 1. Then
\[
                    Z_{t+1}\ge\lambda Z_t-C(1+\log B).               \tag{4}
\]
All constants here may depend on the three fixed parameters. In fact at \(d=3\), \(b(q)=\sqrt2\) and all the used \(p\)'s have \(b(p)=1\), so \(\delta\le B\exp(-Z_t)\). For odd \(d\ge5\), \(\varphi(d)\ge4\) and \(\delta\le B\exp(-Z_t/\sqrt2)\). Both versions of (2) give coefficient at least \(2\sqrt2/(2+\epsilon)\) on \(Z_t\). Choose \(\epsilon\) sufficiently small.

**Theorem 2.** On any actual interval \(a_0,\ldots,a_N\) above one, suppose at each step **one** minimizer of \(b(q)\log q\) on the next date has a certificate as above with \(B\le B_0\) fixed. Then
\[
                         N\ll_{D,k_0,B_0} 1+L_N .                    \tag{5}
\]
If \(Z_0\) is above a fixed threshold depending only on those parameters, then \(N\ll_{D,k_0,B_0}1+\log(1+L_N)\). These bounds are uniform in initial integer, width, exponents and changes of the matrices. The assumption only concerns the specified rows and minimizer. It does not require all output primes to have certificates.

Indeed choose \(\lambda'=(1+\lambda)/2\) and a constant \(A>1\) such that (4) gives \(Z_{t+1}\ge\lambda' Z_t\) for \(Z_t\ge A\). Once there the sequence stays there, and \(Z_N\le\sqrt2 L_N\) bounds the remaining steps logarithmically. Each earlier step costs at least \(\log(1+\exp(-A))\) in log gain. This proves both assertions. On an infinite tail satisfying the hypothesis, either the gain stays bounded below at all dates or \(L_t\) eventually grows at least geometrically. Only the latter case implies the full root limit by this argument.

The bounded-\(B\) condition may be relaxed to \(\log B\le C_0+\eta Z_t\) with \(C_0\) fixed and \(\eta>0\) sufficiently small, by (4) with slack. In particular a small power of the least prime is allowed for the norm of the representing vector, with the multiplier \(k\) still bounded.

## 4. Losses in unrestricted orbits

Declare a step exceptional if no minimizer admits the fixed bounds in Theorem 2. Put \(J_t=(\log(Z_t/Z_{t+1}))_+\). For all intervals, with the same fixed parameters,
\[
       N\ll 1+L_N+\sum_{t\ {\rm exceptional}}(1+J_t).                 \tag{6}
\]
Indeed \(Z_t\ge\log2\), so steps with \(Z_t<A\) cost a fixed amount of log gain and have bounded \(J_t\). Telescope \(\log Z_t\) on the remaining steps, retaining the negative increments on the exceptional steps. Thus a sequence with \(L_N=o(N)\) requires a sum of exceptional costs at least a positive constant times \(N\). This need not imply positive density of exceptional steps. A rare fall to a very small prime can have large \(J_t\). The restriction on \(k\) also cannot be removed from (2) by clearing arbitrarily large determinants.

For a stationary limit of actual slow intervals with finite shapes and **positive normalized masses at every label**, one can instead pass to the exact inequality on the leading fractions. Record all orientation data for fixed indices on every finite shape. When the minimizing recipient is in the rational row span as in (1), the coefficients at this fixed step are finite. A positive leading log fraction gives a prime tending to infinity. Let \(z_t=\lim Z_t/L_t>0\). Then \(z_{t+1}\ge\sqrt2 z_t\) at a covered step by (4) for each fixed \(\lambda<\sqrt2\). In using this statement for ties, take a minimizing label in the **limit** with (1), since (4) first bounds its own \(b(q)\log q\). Therefore almost surely no such stationary path is covered at every step. Formally the event of coverage everywhere is invariant. Conditional on that event, the inequality would iterate to contradict \(z_t\le\sqrt2\) on every path. The argument also applies separately to any closed component with its own normalization as in [cp257](../cp257/STATIONARY_ERRORS.md).

The uniform estimate (5) and the last stationary conclusion have distinct hypotheses. Neither gives coverage of the minimizing prime in unrestricted slow orbits. In particular a single \(d=3\) row with two distinct unshared recipients gives one signed equation on two coordinates, insufficient to isolate either. In the [alternating model](../cp256/THREE_CYCLES.md), on a return at the proposed scales the small anchor has weight 3 and all quadratic suppliers have weights 4 or 8. For bounded systems (2) already prohibits its isolation at those scales. Large systems can fail through the size of the coefficients or multiplier even if the row span is full.

## 5. Checks on scope

For a prime input to \(U_2\) with \(\Phi_3(p)=q\) prime, one row suffices with \(k=B=1\) when \(q\ne3\). At \(p=2,q=7\) the local ideal identity holds at the split prime and \(b(7)=\sqrt2\). At \(p=3,\Phi_5(3)=11^2\) the local multiplier is two, and one must not replace the packet by a squarefree row. For an odd index \(d\), a prime \(q\nmid d\) dividing \(\Phi_d(p)\) has exact order \(d\) for \(p\bmod q\) since \(X^d-1\) is separable in characteristic \(q\). Thus at a prime over \(q\) precisely one primitive factor vanishes, and its valuation is the full rational multiplicity, by multiplying the primitive factors. This explains the signed entries and checks these examples. If \(p\equiv1\bmod3\) then the factor \(\Phi_3(p)\) contains 3, and the argument for the coefficient \(\sqrt2\) at that row fails without the stated exclusion.

No unproved Diophantine conjecture, class number one assumption or formal verification is used. The logarithmic residue weight is chosen to handle changes of the cyclotomic index. It has no relation to a conserved integer weight on a chain.
