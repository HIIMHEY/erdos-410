# CP333 · Which large imports can have a rough odd predecessor?

Solo paper arguments with exact finite controls, pending independent review. We use the inclusive divisor sum, write \(U_d(z)=1+z+\cdots+z^{d-1}\), and put \(g(n)=\log(\sigma(n)/n)\). The [original draft](../cp333_draft/ONE_PRECEDING_STEP.md) has a large marked import on the second step of a true orbit segment. Its middle state is visibly nonsquare modulo 3. Here the middle state can pass all the small local square tests and still be nonsquare. A different choice of the large prime in [CP331](../cp331/POINTWISE_OBSTRUCTION.md) makes it impossible for that prime to occur at any odd successor with a preceding state of comparable log height.

## 1. A large import survives a preceding step and every small local square test

Fix \(0<\rho<1\). There are actual segments \(u\to a=\sigma(u)\to b=\sigma(a)\) at unbounded \(L=\log a\), with distinct odd primes \(p,q\), such that
\[
 \begin{gathered}
  p^2\parallel a,\quad \log p\asymp_\rho L,\quad q\asymp_\rho L^\rho,\quad
  q^F\parallel U_3(p),\quad F\log q\gg_\rho L,\\
  g(u)\longrightarrow0,\qquad g(a)\longrightarrow0 .
 \end{gathered}                                                     \tag{1}
\]
The middle state is an odd nonsquare. It can be chosen congruent to 1 modulo \(\operatorname{lcm}(1,\ldots,\lceil\log p\rceil)\) and a square in the \(p\)-adic integers at the very prime where its marked square factor lies. Consequently \(g(b)\ge\log(3/2)\). No assertion about all three gains tending to zero follows from these local square tests.

Start with \(p,q,F\) as in [CP331 §1](../cp331/POINTWISE_OBSTRUCTION.md). In its construction \(p\equiv1\bmod5\) as soon as the cutoff exceeds 5, since \(q\equiv1\bmod3\) never equals 5. There is an order-five class modulo \(p\). It is a simple root of \(U_5\): differentiating \((T-1)U_5(T)=T^5-1\) at the root gives a nonzero derivative after division by \(T-1\). Lift it to a root \(x\bmod p^2\). Among \(x+kp^2\bmod p^3\), the residues \(U_5(x+kp^2)/p^2\bmod p\) each occur once because \(U_5'(x)\) is a unit. Choose digit 1. This gives both exact valuation two and a square unit modulo \(p\).

With \(W'=\lceil\log p\rceil\) and \(M'=\operatorname{lcm}(1,\ldots,W')\), choose a prime \(r\equiv-1\bmod M'\) in that class modulo \(p^3\). The CRT class is reduced since \(p>W'\). Linnik in the uniform form used by CP331 gives \(\log r\ll\log p\), since \(\log M'=O(W')\) by Chebyshev's bound on the sum of logs of prime powers. The standard form of the least-prime theorem is stated on p. 65 of [Xylouris](https://www.impan.pl/shop/en/publication/transaction/download/product/83078#page=1).

Then \(u=r^4,\ a=U_5(r)\), \(p^2\parallel a\), and \(L\asymp\log p\), since \(a\ge p^2\) and \(\log r\ll\log p\). Also \(a\equiv U_5(-1)\equiv1\bmod M'\). Its prime reciprocal sum is at most \(L/(W'\log W')\) and \(g(u)\le2/r\), which proves (1). The exact \(p\)-adic unit digit at \(a/p^2\) makes it a square locally at \(p\) by Hensel. The congruence at \(M'\) gives a local square at every prime through \(W'\) for large \(p\), including at 2 because \(8\mid M'\). An additional coprime modulus of log size \(O(\log p)\) may be included by retaining \(r\equiv-1\) there.

For odd \(r>3\), put \(B_0=r^2+(r+1)/2\). Direct comparison gives
\[
 B_0^2-U_5(r)=(r-3)(r+1)/4>0,\qquad
 U_5(r)-(B_0-1)^2=(7r^2+6r+3)/4>0 .
\]
Thus the true middle state always fails the global square requirement. Its odd successor would require it to be a square, so \(b\) is even. The marked packet \(U_3(p)\) occurs with its full exponent because \(p^2\parallel a\); other packets may add at \(q\). This strengthens the draft's local obstruction while locating the next failed implication at actual squareness.

## 2. A different choice of the same type of large donor forbids rough odd predecessors

There is a family as in CP331 §1, still with \(a=p^2,\ b=U_3(p)\) and both \(g(a),g(b)\to0\), such that
\[
 \boxed{\displaystyle
   p\nmid \sigma(u)\quad\text{whenever }\sigma(u)\text{ is odd and }
          \log u\le c(\log p)^2 }                                  \tag{2}
\]
for a fixed absolute \(c>0\) and all sufficiently far members. In particular \(p^2\) has no predecessor for this subfamily. The assertion concerns the selected family. It does not give a general bound for large prime factors of an odd divisor sum.

Choose \(q,F,W=\lceil F\log q\rceil\) as in CP331, including the exact class of order three at \(q^F\) with valuation \(F\). Change the other prescriptions to \(p\equiv-1\bmod s\) at **every** prime \(s\le W\) except \(q\), retaining the high power of two in CP331. The output \(U_3(p)\) is still rough outside \(q\) because \(U_3(-1)=1\). There is no odd prime divisor of \(p-1\) at most \(W\): at \(q\) this follows from the order-three condition itself. Also \(v_2(p-1)=1\). The base modulus \(M\) still has \(\log M=O(W)\) and any positive representative \(p\) satisfies \(\log p\ge W-O(1)\) by the high binary congruence.

Let \(R\) be a prime between \(\lceil\exp(2W)\rceil\) and twice that number. It is coprime to \(M\). For each of the \(R-1\) nonzero residues modulo \(R\), Linnik gives one prime \(p\) in the resulting reduced class modulo \(MR\), with \(\log p\le C W\) for an absolute \(C\). They are distinct. It suffices to exclude \(O(\exp(W) W^5)\) of them.

Indeed if \(p\mid\sigma(u)\) under \(\log u\le W^2\) and \(\sigma(u)\) odd, some full packet \(U_d(r)\) with \(d=e_r+1\) contains \(p\). In particular \(r\ne p\) and \(d\le1+W^2/\log 2<p\) eventually. Its order \(h=\operatorname{ord}_p(r)\) divides both \(p-1\) and \(d\). Order one would give \(p\mid d\) by reducing the packet. Order two is excluded for odd \(r\) because the oddness of \(\sigma(u)\) forces its exponent even, so \(d\) is odd. For \(r=2\), order two would give \(p\mid 3\). Every remaining \(h>2\) has an odd prime factor, and the preceding congruences give \(h>W\). Thus \(e_r=d-1\ge W\) and \(r\le\exp(W)\).

All possible primes from such packets belong to the factor supports of \(U_d(r)\) for \(2\le r\le\exp(W)\), \(2\le d\le1+W^2/\log 2\). Summing \(\log U_d(r)/\log 2\le dW/\log2\) gives the exclusion count. For large \(W\) it is smaller than \(R-1\). Take any unexcluded prime, for which the CP331 estimates of the marked log size and both small gains still hold by \(\log p\asymp W\). Now choose \(c=C^{-2}\) to obtain (2). Since \(2\log p<c(\log p)^2\) for large \(p\), any predecessor of \(p^2\) would contradict (2).

## 3. Scope

Section 1 shows that the exact marked import can have a preceding small gain, and that local squares at a growing set of primes still do not give a square middle state. Section 2 shows that CP331 also has examples that could not appear after an actual update in the relevant height range. Neither result gives a family of genuine three-small-gain segments. An unconditional obstruction for nearly complete returns on actual segments requires a different estimate from either CRT construction.
