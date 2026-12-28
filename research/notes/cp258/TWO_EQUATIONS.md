# Cp258. At least two independent algebraic restrictions in the absence of mixed prime orders

Unconditional solo paper proof, independent audit pending. This strengthens Section 5 of [RETURN](RETURN.md). In particular ordinary transfers may be singular. The new steps are continuation through a critical point of \(U_2\), and a restriction on Galois conjugates of a relation in codimension one.

## 1. Statement

Use a connected component of the stationary equality law of [RETURN Section 1](RETURN.md), with all shapes finite and all normalized log masses positive on the component at each date. The width \(w_t\) is allowed to change, with no specified bound. Let \(h\) be the common algebraic dimension of its single-date tuples. For an input \(p_i^{e_i}\) and every **prime** \(\ell\mid e_i+1\), count the packet \(\Phi_\ell(p_i)\). Since all exponents are even in this law, these indices are odd.

For a receiving label \(q\), consider the set of prime indices \(\ell\) for which \(q\) divides a counted packet, from any supplier. All such data can be included in the stationary sampling by countably many tests. Assume throughout the component that every such set has size at most one. This permits a recipient to take from arbitrarily many sources. Other factors at **composite** indices are unrestricted. The assertion is on the invariant event where this assumption holds.

**Theorem 5.** Almost surely there is a date with \(w_t\ge h+2\). In fact such dates recur in both directions. In particular a component on which every tuple has codimension at most one cannot occur under the assumption.

If the only primes ever dividing the lengths \(e_i+1\) are two fixed odd primes, the assumption is automatic, also for powers and products. A mixed recipient would be one modulo both possible primes. Its own full exponent plus one is divisible by at least one of them, forcing a bounded prime at the next date. The same applies to a path-dependent pair by countable union. With more primes the hypothesis need not follow from the order test.

The proof is by contradiction on the invariant event \(w_t\le h+1\) everywhere. It gives a dichotomy on arbitrary components as well. Almost surely, either a date of codimension at least two or a merger involving distinct prime orders occurs, with the union of those events recurrent in both directions. Recurrence follows by excluding a finite first or last occurrence by stationarity. This is a statement about the limiting system. It does not bound the time between occurrences in actual samples.

## 2. Rank of a prime-index matrix in codimension at most one

Use the full matrix \(S_\ell\) from [RETURN Section 4](RETURN.md) for the counted packets of that index. Write \(r_\ell\) for their number and \(s_\ell\) for the number of different recipients of these packets. The matrix has \(r_\ell(\ell-1)/2\) rows and \(s_\ell(\ell-1)/2\) columns. This uses splitting and the complete conjugate pairs of ideals. Prime factors in the realizations go to infinity at every fixed offset, so every factor of these packets has exact order \(\ell\) for its supplier modulo that factor, and is one modulo \(\ell\).

If \(w_t=h\), all these matrices have independent rows. Suppose \(w_t=h+1\). We claim that the left nullity of each \(S_\ell\) is at most one. If nonzero, the coefficients at each contributing label transform under the unique odd rational character of \((\mathbb Z/\ell)^\times\), which can only exist for \(\ell\equiv3\bmod4\).

Indeed any nonzero rational relation, cleared of denominators, gives (11) in RETURN, supported on at least three coordinates. The reciprocal image of the single-date locus has dimension \(w_t-1\). Near any sufficiently late smooth sample it is relatively open in the smooth real hypersurface (11), by equal dimension. Consequently any other relation and any Galois conjugate hold on the entire connected positive patch near zero from Section 3 there. Their linear parts are proportional. For example, substituting the rays in the \(z\) coordinates used there shows that each linear part vanishes on an open part of the first tangent hyperplane. Thus all their supports are the same.

For clarity, let \(f_i\) be the functions for one relation and \(g_i\) for another, or for a Galois translate. Galois translation here permutes the roots in the displayed logarithmic functions, reversing a sign when switching the chosen member of a pair. It acts on the exact multiplicative identity, so gives a valid real angle equation. On the common patch the gradient rows are proportional. In particular
\[
               g_i'(y_i)/f_i'(y_i)=g_j'(y_j)/f_j'(y_j)
\]
for any two supported labels, where all denominators are nonzero close to zero. Since a third supported variable can be solved for, the two displayed variables vary independently on an open set. Hence all the ratios are the same constant. The derivatives are rational functions, and their residues at the distinct primitive roots recover the signed coefficients up to a common nonzero scalar. Thus the two rational relations are proportional over \(\mathbb Q\), proving the nullity bound.

The Galois action on coefficient blocks is the signed permutation action on the primitive indices modulo conjugation. The one-dimensional rational space of relations therefore has a character taking values in \(\{1,-1\}\), with conjugation acting by \(-1\). The group is cyclic of order \(\ell-1\). The only possible such character is quadratic, and it is odd precisely for \(\ell\equiv3\bmod4\). This proves the claim.

## 3. A quadratic angle relation cannot be followed by a first singular step

At an initial date \(t\) suppose a nonzero left relation on \(S_3\) occurs. We first present the case of participating labels with full exponent two and then handle the other exponents. Write
\[
           \theta(p)=\arg(2p+1+i\sqrt3),\qquad
           \sum_{i\in I} b_i\theta(p_i)=0.
\]
The equality near the positive samples follows from RETURN, and the nonzero integers \(b_i\) have both signs. There are at least three of them. Put \(y_{v,i}=\log U_{e_{vi}}(p_{vi})\) and \(M_v=(m_{vij})\). Suppose all transfers from \(t\) to \(s-1\) are square invertible and \(b^* M_s=0\) for some nonzero real row \(b^*\), chosen rational by elimination. This includes \(s=t\).

In the variable \(y_t\in\mathbb R^{w_t}\), define \(G(y_t)=b^*y_s\) by the analytic forward recursion
\[
          y_{v+1,j}=\log U_{e_{v+1,j}}\big(\exp((M_v^{-1}y_v)_j)\big).
\]
There is no restriction on the signs of \(y_t\). All the intermediate arguments of \(U\) are positive. The Jacobian \(J\) from \(y_t\) to \(y_s\) is invertible, and \(J^{-1}\) is entrywise nonnegative, since it is a product of the \(M_v\)'s and positive diagonal matrices. Consequently \(\nabla G=b^*J\), written as a row, cannot be supported on just one coordinate or vanish. In the former case \(b^*=\nabla G J^{-1}\) would have one sign. A nonzero row with one sign cannot annihilate the nonnegative \(M_s\) with every row nonempty.

On the actual joint samples \(G=0\). Near a sufficiently late smooth sample the initial tuple varies on a relatively open part of the angle hypersurface. To see this, the joint locus through \(s\) has dimension \(h=w_t-1\) and projects immersively to the first tuple by the invertible forward recursion and the positive derivatives of the initial \(U_e\)'s. The inverse function theorem gives the required open part. When \(s=t\), \(b^* y_t=0\) on the initial samples is itself an algebraic identity after clearing exponents. For general \(s\), this algebraic identity holds on the joint locus, so \(G\) vanishes on the open part.

For \(i\in I\) substitute
\[
             y_{t,i}=\log(3/4)-2\log\sin\theta_i,\qquad 0<\theta_i<\pi .
\]
This follows from \(p_i=(\sqrt3\cot\theta_i-1)/2\) at full exponent two. Use independent real \(y_{t,j}\) on the other labels. The resulting analytic function vanishes on the entire connected hyperplane patch \(\sum b_i\theta_i=0\) in that open box times the remaining real coordinates. This follows by analytic continuation from the open part just proved.

Choose a point of this patch with exactly one \(\theta_i=\pi/2\). Take a coefficient of smallest absolute value and another of opposite sign. Set the first angle to \(\pi/2\), choose the angles at all but these two positive and sufficiently small, and solve for the second. Its limiting value is in \((0,\pi/2]\), and the third available coefficient permits avoiding exact equality with \(\pi/2\). The gradient after substitution is proportional to the row of angle coefficients with zeros at unused labels. Its \(i\)-th entry vanishes because \(\cot(\pi/2)=0\). Thus the proportionality constant is zero. All other substitutions have nonzero derivative, so \(\nabla G\) is supported at most on \(i\), a contradiction.

For arbitrary full even exponents the angle equation is unchanged. Replace the substitution by
\[
          y_{t,i}=\log U_{e_{ti}}\big((\sqrt3\cot\theta_i-1)/2\big).
\]
For even \(e>0\) the polynomial \(U_e\) is positive on the real line since \(X^{e+1}-1\) and \(X-1\) have the same sign away from one. It tends to infinity at both ends and has a critical point. The substitution is analytic on \((0,\pi)\) and has a finite nonempty set of critical angles. At the smallest absolute coefficient choose any one of its critical angles. As before the balancing angle has a limiting value strictly between zero and \(\pi\), and varying a third angle avoids the finitely many forbidden values. All other substitutions can be kept regular. The same contradiction applies. In particular even a single angle relation at index three precludes a left kernel at its own date, whether or not the output width equals the input width.

## 4. Width and the remaining character

For \(\ell\ge5\) we have \(s_\ell\ge r_\ell\), since otherwise the left nullity would be at least \((\ell-1)/2\ge2\). Suppose \(w_{t+1}<w_t\). The **full** \(M_t\) would have a nonzero left kernel. Section 3 applied at \(s=t\) therefore rules out every left relation on \(S_3\). This implies \(s_3\ge r_3\) as well. But
\[
             w_{t+1}\ge\sum_\ell s_\ell
                         \ge\sum_\ell r_\ell\ge w_t
\]
by the disjointness assumption and the existence of a prime divisor of each \(e_i+1>1\). This contradiction proves nondecrease of width. Stationarity gives constant width almost surely, by testing integer thresholds.

Now any left relation on \(S_3\) requires \(w_t=h+1\) and gives an eligible date in Theorem 4. Two rows of a finite transfer product must agree, so some ordinary \(M_s\) at or after this date is singular. Take the first such \(s\). This contradicts Section 3. We have proved that all \(S_3\) have full row rank. The displayed count now gives equality throughout at every date. Thus each length is a prime power, all recipients occur in a prime-index packet, and each \(S_\ell\) is square. This does not assert that the length itself is prime.

If \(S_\ell\) is invertible we can isolate any conjugate pair over any of its recipients by (1) of CYCLOTOMIC_GROWTH, with finite coefficients fixed on the given step of the limiting path. In the remaining case \(\ell\ge7,\ \ell\equiv3\bmod4\), the left and right kernels both have dimension one. The right kernel is also a rational representation of the same cyclic group, on which conjugation acts by minus one. Indeed the decomposition of the split primes above each recipient is permuted by Galois with sign upon reversing a chosen pair. Equivariance follows by applying the automorphism to the ideal equality defining a row. Thus every square in the group acts trivially on the right kernel.

Take any prime ideal \(\mathfrak q\) above the recipient \(q\). Choose a nonidentity square \(g\) in the group. Since \(-1\) is not a square, the pairs over \(\mathfrak q\) and \(g\mathfrak q\) are different. In signed coordinates the difference of the two oriented basis vectors annihilates the right kernel. There is therefore an integral combination of rows with finite divisor
\[
     k\big([\mathfrak q]-[\bar{\mathfrak q}]
                     -[g\mathfrak q]+[\overline{g\mathfrak q}]\big),
                       \qquad k>0.                                  \tag{15}
\]
The proof of Theorem 1 applies with height cost \(2\log q/(\ell-1)+O_\ell(1)\). Explicitly choose \(\pi\) there and use \(z=(\pi/\bar\pi)/(g\pi/\overline{g\pi})\). Its denominator ideal has norm at most a fixed multiple of \(q^2\), its valuation at \(\mathfrak q\) is one for large \(q\), and the quotient of the row product by \(z^k\) still lies in a fixed finite list. All conjugates of the row product are within \(O(1/P)\) of one for \(P\) the least participating input prime, with a constant depending on the fixed relation. Consequently
\[
                \log P\le \frac{2(2+\epsilon)}{\ell-1}\log q+O(1).   \tag{16}
\]
No uniformity over all pathwise choices of \(k\) is needed.

## 5. Contradiction

Normalize by the component log size. For the weight \(b\) of CYCLOTOMIC_GROWTH let \(z_t=\min_i b(p_{ti})s_{ti}/e_{ti}\), recording residues modulo three. It is positive on the component. The input and output total logs have limiting ratio one on each fixed step. For every receiving label with invertible \(S_\ell\), inequality (4) in the first note gives limiting weighted log fraction at least \(\sqrt2 z_t\). At a label treated by (16) it is at least
\[
                      \frac{\ell-1}{4\sqrt2}z_t
                                 \ \ge\ \frac3{2\sqrt2}z_t .
\]
Here we used \(1\le b(p)\le\sqrt2\), and let \(\epsilon\) decrease to zero after taking the sample limits. These bounds hold for every step of almost every path. Thus \(z_{t+1}\ge 3z_t/(2\sqrt2)\) for all \(t\). This contradicts \(z_t\le\sqrt2\) since \(3/(2\sqrt2)>1\). Theorem 5 follows.

## 6. Boundaries

The proof uses the full positive mass assumption for convergence in RETURN and for the last contradiction. Matrix entries and indices need only be finite at each fixed date. The positive inverse in that note is used locally at arbitrarily large samples. In Section 3 here the forward analytic continuation allows intermediate primes to be arbitrary positive real numbers and permits negative real **initial** inputs through the positive polynomial \(U_e\). This is an identity argument using smooth samples. Integrality is used before continuation, including in the two-label exclusion in RETURN.

For more than one independent algebraic constraint, a joint sample need not project onto an open piece of a single angle hypersurface. Even if a linear combination of three angle coordinates is available, a second equation can block the variation through a critical point. With mixed prime orders, the recipient counts in Section 4 can overcount. For example a prime \(q=31\) admits both orders 3 and 5, realized by 5 and 2 respectively. This arithmetic example tests only disjointness, with no claim of an orbit.

The conclusion is structural and leaves the exponential target open. Compared with [cp255](../cp255/SPLIT_RANK.md) and its [correction](../cp256/COUNT_CORRECTION.md), this proof uses recurrence across arbitrarily long changing words and permits all prime indices subject to the displayed hypothesis. It gives no codimension fraction uniform in the width. No Lean work or independent acceptance is claimed.
