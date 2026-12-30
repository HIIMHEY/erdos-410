# cp232 — narrow runs of the inclusive divisor sum and the degree-sixteen lower bound

> **Provenance & verification status:** Original mathematical proof and finite computation authored by Codex and preserved verbatim at cp232_draft/WIDTH2_PROOF.md (local archive, `research/notes/cp232_draft/WIDTH2_PROOF.md`) (SHA-256 `25702ca1f4630611b4d4795036708df1bdcf94fdcecf94a063ec29f0c607dd8f`) and cp232_draft/check_width2.py (local archive, `research/notes/cp232_draft/check_width2.py`) (SHA-256 `a70ca4284b7fe5c1d2365f1931457196330772aaf16c706d4620c4acd09542ee`). Independently audited with zero fatal gaps in REVIEW_REPORT.md (local archive, `evidence/review-cp232-draft/verifier_output/REVIEW_REPORT.md`) (including a third from-scratch computational verifier confirming exact 3-way equality on all 3,137 canonical matrices and all stage counts `[3137, 1461, 843, 666, 643, 375, 353, 20, 12, 0]`). Canonical `cp232` edition prepared by Gemini applying only the two non-breaking editorial clarifications noted by the verifier (Lemma 4 odd-prime hypothesis; §12.5 explicit inner/outer margins) plus the verifier's tighter radius remark in §13.3. **Formal Lean / Comparator status of `cp232`: 0 new Lean modules or Comparator acceptances** (relying on previously Comparator-accepted `CP230.quadSquareRatio`; formal certification deferred to `cp233`).

Write \(a_{i+1}=\sigma(a_i)\), \(a_0>1\), \(U_d(p)=1+p+\cdots+p^{d-1}\), \(M_n=2^n-1\). Narrow means \(\omega\le2\). We count dates, including the starting integer. All transitions use the full factorization of the actual successor. A narrow tail would disprove #410, since its gain per step is at most \(2(3/2)=3\). The converse implication is not available.

### Result map

* **Open.** The unconditional exclusion of an eventual narrow tail and the existence of an unconditional absolute bound on narrow runs are unresolved. This checkpoint supplies an independently paper-verified Diophantine obstruction for the full arbitrary-parity question. The frozen positive statement and its fixed-seed negation both remain open.
* **Main unconditional paper results (independently paper-verified; formal Lean verification pending).** Theorem 9 forces even squares in the interior. Lemma 10 forbids 3 on odd dates. Theorem 19 excludes narrow tails whenever all odd-prime exponents stay bounded. Theorem 20 in §12 removes that cap and forces arbitrarily high quality in just two explicit families on a hypothetical narrow tail, extending the odd-tail obstruction of cp216.
* **Separate finite computation (independently paper-verified + 3-way computationally verified; formal Lean verification pending).** Section 13 gives an unconditional degree-sixteen polynomial bound \(\sigma^t(m)\gg(1+t)^{16}\) verified by two independent enumeration algorithms in `check_width2.py` and a third from-scratch verifier in `evidence/review-cp232-draft/`. The qualitative size threshold \(X_0\ge1000\) is not evaluated. Relies on previously Comparator-accepted `CP230.quadSquareRatio`.
* **Conditional (strictly separated; implications verified on paper).** A polynomial radical bound just on (3) in §12 excludes a narrow tail. The stronger classical abc hypothesis gives a uniform finite run bound by §§7–10 and cp205. No conditional input is used in §§1–6 or §§11–13.
* **Reproduction and formalization.** Section 14 and CHECKS.md (local archive, `research/notes/cp232/CHECKS.md`) list the commands, exceptions, dependencies, preserved draft hashes, and outstanding formalization obligations.

## 1. Even to even — complete elementary classification

**Lemma 1.** If \(2^a p^f\) and its even successor are narrow, with \(a\ge1\), \(p\) an odd prime and \(f\) odd, then \(f=1\), \(Q=M_{a+1}\) is prime, and
\[
 p+1=2^b Q^c,\qquad a_{\rm next}=2^b Q^{c+1}\qquad(b\ge1,\ c\ge0).
\]
Conversely these conditions suffice. In particular there is no transition from this state to a pure power of 2.

Indeed \(M_{a+1}\) must be a prime power \(Q^j\). It is 3 mod 4, so \(j\) is odd. For odd \(j>1\), \((Q^j+1)/(Q+1)>1\) is odd, impossible. Thus \(j=1\), \(Q\equiv3\bmod4\), and \(a+1\) is prime by geometric factorization. If the even length \(f+1\) has an odd prime divisor \(\ell\), then both \(U_\ell(p)\) and \((p^\ell+1)/(p+1)\) are odd divisors greater than one of \(U_{f+1}(p)\). They are coprime since they divide \(p^\ell-1\) and \(p^\ell+1\). If \(4\mid f+1\), the odd part of \(p^2+1\) is greater than one and has only primes 1 mod 4, by order four. Both cases are impossible. This leaves length two. In particular the proposed extra 2-adic lifting at longer lengths never arises here.

**Lemma 2.** Three consecutive narrow even dates must be
\[
 2^a\cdot3,\quad 4M_{a+1},\quad 2^{a+1}\cdot7
\]
with \(M_{a+1}\) prime. In fact apply Lemma 1 twice. The middle odd exponent is one, forcing \(c=0\), and both \(b\) and \(b+1\) are prime, so \(b=2\). The fourth date is \(8M_{a+2}\). Narrowness forces \(a+1,a+2\) both prime, hence \(a=1\). Exactly four narrow even dates are attained by \(6,12,28,56\), followed by \(120=2^3\cdot3\cdot5\). Even a triple forces the fourth date to be even, whether narrow or not.

## 2. Odd nonsquares returning to even

**Lemma 3.** In an odd-to-even narrow transition every odd input exponent is 1 or 3. In the latter case its base \(p\) is Mersenne prime and
\[
 U_4(p)=2^{h+1}R^j,\quad p+1=2^h,\quad (p^2+1)/2=R^j,\quad R\equiv1\bmod4 .
\]
In fact the odd-divisor argument of Lemma 1 still applies. Length divisible by eight gives incompatible odd divisors of \(p^2+1,p^4+1\) of orders four and eight. At length four an odd divisor of \(p+1\) would be coprime to the odd part of \(p^2+1\). Distinct odd exponent rows must share the same odd output prime whenever both contribute one. An even exponent row must give a pure power of that prime.

**Lemma 4.** For an odd prime \(p\) and an odd prime \(R=U_d(p)\), \(d\ge3\) odd, suppose \(R+1=2^b z^2\) with \(z\) odd. Then \(b\) is odd, since otherwise \(R>3\) would be a square minus one. For \(d=3\) the sole solution is \(p=5,\ R=31,\ b=5,\ z=1\). Indeed \(w=2^{(b-1)/2}z\) satisfies \(2w^2=p^2+p+2\), so \(1<w<p\), \(w^2\equiv1\bmod p\), and \(w=p-1\). Substitution gives \(p=5\). This covers a Mersenne prime \(Q=M_{a+1}\) and a distinct quadratic prime packet \(R=U_3(p)\) in \(2^a p^2\to QR\to 2^{a+1+b}z^2\). The merged case \(R=Q\) has a square middle date and is different.

## 3. Even dates in the interior are isolated

For odd primes \(x\) and odd \(d>1\) we use two classical facts. The only square \(U_d(x)\) is \(U_5(3)=121\), and \(U_3(x)\) is never a proper power. Both follow from [(NL) and Proposition 1, Bennett–Levin](https://arxiv.org/pdf/1312.4037#page=1), since the positive-base cubic-length exception has base 18. All uses are unconditional. For an odd prime \(\ell\mid d\), \(U_\ell(x)>\ell\) has a divisor of order \(\ell\) for \(x\). Indeed the only other possible divisor prime is \(\ell\) itself and it occurs at most once by expansion at 1. In particular a packet of odd length greater than one cannot be supported on \(\{3,5\}\). If supported on \(\{3,7\}\), it has length 3, since only the order 3 is possible and \(9\mid d\) would additionally require order 9 by applying the same argument to \(x^3\).

**Lemma 5.** If \(2^a P\) is narrow, \(P\) odd, \(a\) odd, and the successor is narrow, then \(a=1,3,5\). If \(a=3\) then \(P=1\). If \(a=5\) and the second successor is also narrow, then \(P=1\). Thus four consecutive narrow dates starting at an even date force \(a=1\) or \(a\) even.

Proof. For \(a+1=2h\) with \(h\ge2\), \(M_{2h}\) is the product of the coprime numbers \(2^h-1,2^h+1>1\). Both must be prime powers. The first is prime by Lemma 1's factorization, so \(h\) is prime. For odd \(h\), the second must be a power of 3, of even exponent by reduction mod 8. Factoring the difference of squares gives two powers of two differing by 2, necessarily 2 and 4, hence \(h=3\). For \(h=2,3\), the two odd prime slots are occupied. If \(P>1\), its exponent must be even. This is impossible for \(h=2\) by the support \(\{3,5\}\). For \(h=3\) it requires \(P=p^2\), \(U_3(p)=3^\epsilon7^j\), \(j\ge1,\ \epsilon=0,1\). With \(\epsilon=0\), the proper-power exclusion forces \(j=1\), too small. Otherwise the next term is \(3^3 7^{j+1}\). Since \(U_4(3)=40\), an even \(j+1\) would require an odd-length packet supported on 5. An odd \(j+1\ge3\) requires \(j=2\) by Lemma 3, but \(147\) lies strictly between \(U_3(11)\) and \(U_3(12)\). The pure cases give \(8,15,24,60\) and \(32,63,104,210\), ending wide.

**Lemma 6.** For \(Q=M_m>3\) prime, the state \(2Q^{d-1}\), \(d\ge3\) odd, cannot start four consecutive narrow dates.

Proof. Here \(m\ge3\) is odd, \(Q\equiv1\bmod3,\ Q\equiv-1\bmod8\). If \(3\mid d\), \(U_3(Q)=3S\) with \(3\nmid S\) and \(S\equiv3\bmod8\). At most two odd labels are available, so \(S=R^j\) for an odd prime \(R\ne3\), and \(j\) is odd. The length is exactly 3, since any further prime divisor of the length or a factor 9 would require a different nontrivial order. Thus the next term is \(3^2R^j\). By Lemma 3, \(j=1\) or \(3\), the latter impossible since \(R\equiv3\bmod8\) would be a Mersenne prime other than 3. Now \(U_3(3)=13\), so \(R+1=4\cdot13^k\). Substitution gives
\[
 2^{2m-2}-2^{m-2}+1=3\cdot 13^k .
\]
At \(m=3\) the left side is 15. At \(m\ge5\) it is 1 mod 8 while the right side is 3 or 7.

If \(3\nmid d\), \(U_d(Q)\) must be \(R^j\) with \(R\ne3\), and \(j\) is odd by the square theorem. Since \(U_d(Q)\equiv1\bmod8\), \(R\equiv1\bmod8\). Lemma 3 applied to \(3R^j\) forces \(j=1\). The following value \(4(R+1)\) has 2-adic valuation 3 and odd part greater than one. Its successor is wide by Lemma 5.

**Theorem 7.** In any narrow word containing the dates \(t-1,\ldots,t+4\), the two dates \(t,t+1\) cannot both be even.

Proof. Write \(a_t=2^a p\) and \(p+1=2^b Q^c\) by Lemma 1. For \(c=0\), Lemma 2 applies and \(a_t=6\) is necessary to reach the third successor. Its fourth successor is 120, which is wide. Even \(c>0\) contradicts Lemma 1 at \(t+1\). Suppose \(c\) is odd. For \(Q>3\), \(Q\equiv1\bmod3\), so even \(b\) makes \(p\) a multiple of 3 greater than 3. Thus \(b\) is odd and Lemma 5 forces \(b=1\). Apply Lemma 6 at \(t+1\) with \(d=c+2\).

For \(Q=3\) we have \(a_t=2p\), \(p=2^b 3^c-1\). Its predecessor cannot be even, since in Lemma 1 the output odd exponent one would imply that the predecessor’s odd prime plus one is 2. In an odd predecessor exactly one row has odd exponent, necessarily one by Lemma 3 and the 2-adic valuation. Its base \(x\) satisfies \(x+1\mid 2p\), hence \(x=2p-1\). This is divisible by 3 and exceeds 3. This closes the last case.

Consequently an eventual narrow tail has, beyond a finite prefix, only even dates \(2^a p^{2u}\) (including \(u=0\)), separated by odd dates. The exponent \(a\) is even or 1. The case \(a=1\) at an even return is more restricted below.

## 4. Eliminating valuation one

For a prime \(p\equiv1\bmod3\), if \(F(p)=p^2+p+1=3R^j\), \(R>1\), then \(j\le2\). Indeed
\[
 3((2p+1)/3)^2+1=4R^j .
\]
We use Ljunggren's theorem (1942), checked in [Terai–Takakuwa, Lemma 2(4), p. 431](https://projecteuclid.org/journals/tokyo-journal-of-mathematics/volume-24/issue-2/On-a-Diophantine-Equation-Concerning-Eisenstein-Numbers/10.3836/tjm/1255958185.pdf#page=3) and [the later Lemma 4](https://www.m-hikari.com/imf/imf-2013/17-20-2013/teraiIMF17-20-2013.pdf#page=3). These are explicit published statements of the classical result. We did not inspect the 1942 original. In particular **no** odd prime \(x\) satisfies \(F(x)=3\cdot13^j\), \(j>0\). For \(j=1\) the value 39 lies between \(F(5),F(6)\), and for \(j=2\) the unique positive root is 22.

**Lemma 8.** For a Mersenne prime \(R=2^h-1\), \((R^2+1)/2\) is a square only at \(R=7\). For \(h=2,3\) check 5 and 25. For \(h\ge5\), put \(B=2^{h-1}\). A square root \(z\) would satisfy \(z^2=2B^2-2B+1\), \(B<z<2B-1\). Since \(2^h\mid (z-1)(z+1)\) and one factor has 2-adic valuation one, \(B\mid z\pm1\), forcing \(z=B+1\). Substitution gives \(B=4\).

**Theorem 9.** For a narrow word on \(t-1,\ldots,t+8\), every even \(a_t\) is a square divisible by 4. In particular the word of length seven beginning at 2 does not extend to an infinite exception.

By Theorem 7 and Lemma 5 it suffices to eliminate \(a_t=2\) or \(2p^{d-1}\) of odd length \(d\ge3\). The first reaches 60 at offset 7. For the second, put \(V=U_d(p)\), so \(a_{t+1}=3V\).

* Suppose \(3\nmid V\). Then \(V=R^j\). For even \(j\) the only possibility is \(p=3,d=5\), giving \(162\to363\to532=4\cdot7\cdot19\). Otherwise \(j=1,3\) by Lemma 3. The even \(a_{t+2}\) has an even odd-prime exponent or no odd part by Theorem 7. If \(j=1\), this means \(R+1=2^b z^2\) with \(b\) odd by Lemma 4. Now \(v_2(a_{t+2})=b+2\) is odd and at least 3, contrary to Lemma 5. If \(j=3\), Lemmas 3 and 8 force \(R=7\). But \(U_d(p)=343\) is impossible by the length-three theorem and \(U_5(3)=121<343<U_5(5),U_7(3)\). This entire bullet uses only dates through \(t+6\).
* Suppose \(3\mid V\). Then \(p\equiv1\bmod3,\ 3\mid d\). As in Lemma 6, exactly \(d=3\) is possible, \(V=3R^j\) with \(R\equiv1\bmod3\), \(j=1,2\) by Ljunggren. For \(j=2\), \(a_{t+2}=13F(R)\) has factors 13 and 3. Narrowness would force \(F(R)=3\cdot13^i\) with \(i>0\), already excluded. For \(j=1\), \(a_{t+2}=13(R+1)\), so \(R+1=2^b13^k\). Reduction mod 3 gives odd \(b\), hence \(b=1\) by Lemma 5, and \(k+1\) is even by Theorem 7. Apply the first bullet to \(a_{t+2}=2\cdot13^{k+1}\) if its odd packet is 3-free. Otherwise \(k+2=3\) as just proved, giving \(R=25\), impossible.

Thus every sufficiently late even term of any eventual narrow orbit is an even square, and its immediate predecessor is an odd nonsquare. This is an unconditional finite-window conclusion.

## 5. A forbidden odd recipient and the unmerged return

**Lemma 10.** In a narrow tail no sufficiently late odd term is divisible by 3. More locally assume the square/isolated-even conclusion of Theorem 9 wherever used, including through two successors of the odd term. Write its predecessor as a square. Any power of 2 in that square has even exponent and emits \(M_n\), \(n\) odd, prime to 3. Every row emitting 3 therefore has odd base \(x\equiv1\bmod3\) and, as in Lemma 6, length 3. It contributes \(3R^j\) with \(R\equiv1\bmod3\), \(j=1,2\).

If both rows emit 3 then their bases differ, so the two \(j\)'s differ by strict increase of \(F\). The new state is \(3^2 R^3\). Its successor must be an even square. By Lemma 3, \(R=2^h-1>3\) and \((R^2+1)/2=13^k\) with \(k\) odd, since the other factor \(U_3(3)\) is 13. But the left side is 1 mod 8, the right side 5.

If only one row emits 3, the state is \(3R^i\) with \(i\ge1\). For even \(i\) a square next forces the impossible square packet at \(R\ne3\). For \(i=1\), \(4(R+1)\) square implies \(R+1\) square, impossible for a prime \(R>3\). For \(i=3\) Lemmas 3 and 8 force \(R=7\), and \(3\cdot7,3\cdot7^2\) are not \(F(x)\) at an odd prime. Lemma 3 exhausts odd \(i\). This proof excludes 3 on odd dates only.

**Lemma 11.** Consider a late even date \(A=2^{n-1}p^{d-1}\), \(p\) an odd prime, \(n,d\ge3\) odd. Assume \(\gcd(M_n,U_d(p))=1\). Then \(Q=M_n\) is prime and \(U_d(p)=R\) is a distinct prime. The next two terms must be
\[
 QR,\qquad 2^{n+b} S^{2v},\qquad R+1=2^b S^{2v},
\]
where \(b\) is odd, \(S\) is an odd prime if \(v>0\), and \(v=0\) denotes odd part one. The input length \(d\) is prime.

Proof. The disjoint nonempty supports must each be singletons. Write \(U_d(p)=R^j\). For even \(j\) the only possibility is \(11^2\), and \(U_3(11)=133\) has two odd primes in addition to the even factor \(Q+1\). If \(j=3\), Lemmas 3 and 8 applied to \(QR^3\) require \(R=7\), again impossible at \(U_d(p)=343\). The only remaining \(j\) is one. The asserted form follows from Theorem 9 and Lemma 4. A composite length is impossible by geometric factorization.

Each such return strictly increases \(n\) to \(n+b+1\). At the same time the odd part strictly decreases, since
\[
 S^{2v}\le (U_d(p)+1)/2<p^{d-1}.
\]
Here \(U_d(p)<(3/2)p^{d-1}\) and \(p^{d-1}\ge9\). Thus a sequence of these returns cannot continue forever from a fixed state. This descent alone gives no absolute bound on its length. At \(d=3\) Lemma 4 requires \(p=5\) and the return is to a pure power of 2. At \(p=3\), \(R=(3^d-1)/2\equiv1\bmod4\), so \(b=1\) and \(3^d+1=4(S^v)^2\). The two odd factors \(2S^v\pm1\) of \(3^d\) are coprime and differ by two, forcing \(d=1\), impossible.

## 6. Shared Mersenne prime and two further local exclusions

Here and below work in the interior of a narrow word, where Theorem 9 and Lemma 10 apply at the indicated dates. All statements about tails discard only finitely many initial dates. If \(n\) is odd then every prime dividing \(M_n\) is \(1\) or \(-1\bmod8\), since 2 has odd order and so is a quadratic residue. In particular a composite narrow \(M_n\) uses up both slots.

**Lemma 12.** At any late odd nonsquare, a cubic row has Mersenne base \(X=2^h-1>3\). Write \(H_X=(X^2+1)/2=2^{2h-1}-2^h+1\). Then either \(X=7,\ H_X=5^2\), or \(H_X\) is prime. Indeed Lemma 3 gives a single prime \(T\) with \(H_X=T^j\). Even \(j\) is covered by Lemma 8. For odd \(j\), \(T\equiv1\bmod2^h\) by odd-power injectivity in the group of units modulo \(2^h\). Hence \(j=1\) since \(H_X<2^{2h}\).

Two cubic rows are impossible, since they would have to use the same prime in \(H_X\) but \(H_X\) is strictly increasing and 5 cannot be the value at any eligible \(X\). A cubic and a linear row \(Y\) are also impossible. Indeed \(Y+1=2^b T^k\) with \(b\) even, since \(h+1\) is even. The combined exponent \(j+k\) is even. As \(T^j=H_X\equiv1\bmod3\), also \(T^k\equiv1\bmod3\), forcing \(Y=3\), excluded by Lemma 10.

**Lemma 13.** Let \(A=2^{n-1}p^{d-1}\) as in Lemma 11, now with \(Q=M_n\) prime and \(Q\mid V=U_d(p)\). Then \(V\) has one of the following exact forms.

1. \(Q^c R^{2u}\), where \(c\ge3\) odd and \(u\ge0\). The new term is an odd square. If \(d=3\) and \(u>0\), then \(2u\ge4\).
2. \(Q^c R^3\), where \(c\ge3\) odd and \(R\) is a Mersenne prime.
3. \(Q^c R\), where \(c\) is odd and divisible by 3. In this case
\[
 U_{c+2}(Q)=T^j,\qquad R+1=2^b T^k,\qquad
 \sigma^2(A)=2^b T^{j+k}.
\]
Here \(b\ge2\) is even, \(j,k\ge1\) are odd, \(T\equiv1\bmod 2^n,\ T\equiv2\bmod3\), \(R\equiv1\bmod3\), and \(j+k\ge6\) by Lemma 14 below.

The letters \(Q,R,T\) denote primes with \(R\ne Q\) whenever present. For the proof, even \(c>0\) requires \(c=2\) by Lemma 3. Any further exponent of \(R\) would have to be odd, since \(V\) is nonsquare (its only square exception has no Mersenne divisor). Lemma 12 excludes both possible odd exponents. For odd \(c\), \(c=1\) would make the next packet \(F(Q)\) emit 3 at an odd date if the new term is square. In case 1 the same argument applies to any receiving exponent two from \(F(p)\), since its receiving primes are 1 mod 3.

For a nonsquare with odd \(c\), \(U_{c+2}(Q)\) must be a pure prime power \(T^j\), with \(j\) odd. Since \(Q\equiv-1\bmod 2^n\), \(T\equiv1\bmod2^n\). In case 2 the other row is cubic, so \(H_R=T^i\) with \(i\) odd by parity. This forces \(T\equiv1\bmod3\), hence \(c+2\equiv1\bmod3\) and \(c\ge5\). In case 3 parity gives the asserted \(b,k\). Since \(R\ne3\), reduction of \(R+1\) modulo 3 gives \(T\equiv2\bmod3\) (the alternative \(T=3\) is excluded by \(T\equiv1\bmod 2^n\)). Hence \(c+2\equiv2\bmod3\). This argument also excludes \(c=1\) in both nonsquare cases.

**Lemma 14.** An even narrow date in the interior cannot have odd base \(p\equiv1\bmod8\) at full exponent 2 or 4.

Indeed \(V=U_3(p)\equiv3\bmod8\) or \(V=U_5(p)\equiv5\bmod16\). The second assertion follows by expansion at 1, since \(10(p-1)\) is divisible by 16. A composite \(M_n\) would force \(V\) to use only primes \(\pm1\bmod8\). In the disjoint case of Lemma 11, \(V=2^b S^{2v}-1\) is \(1\) or \(7\bmod8\). For shared \(Q\), case 1 gives \(7\bmod8\), case 2 gives \(1\bmod8\), and case 3 gives only \(1\) or \(5\bmod8\) since \(R\equiv3,7\bmod8\). Thus only \(d=5\) and case 3 remain. Then \(R\equiv3\bmod8\), so \(b=2\) and \(R\equiv3\bmod16\). Also \(Q\mid U_5(p)\) rules out \(Q=7\) (order 5 is unavailable modulo 7, and \(7\nmid5\)). Therefore \(Q\equiv-1\bmod16\), giving \(V\equiv-3\bmod16\), a contradiction. The proof uses no lower bound on \(j+k\), so applying it at the next even term of Lemma 13 is noncircular.

## 7. A quantitative Diophantine obstruction for even dates

The next reductions are **unconditional**. They produce explicit triples, with no assumption on how often these triples exist. They do not eliminate them. For any displayed positive sum (move a negative term across first), divide by the common gcd. Call the resulting primitive triple \(x+y=z\) exceptional if
\[
             \operatorname{rad}(xyz)^{1000}<z^{999}.                 \tag{E}
\]
Here \(\operatorname{rad}\) is the product of distinct prime divisors. Use the following convention in §§7–10. If there were a sequence of the indicated configurations of unbounded size on which every exceptional triple displayed in the argument had bounded \(z\), pass to a subsequence tending to infinity. For each displayed triple with \(z\to\infty\), necessarily
\[
             .999\log z\le\log\operatorname{rad}(xyz).              \tag{N}
\]
We will derive contradictions. Thus for each fixed cutoff on \(z\), all sufficiently large configurations force an exceptional triple above that cutoff. This is a proof by contradiction about finite configurations. It invokes no conjecture. When a parameter varies it is legitimate to pass to a subsequence on which it is bounded or tends to infinity.

Basic sums, including the case \(p=2\), are
\[
       1+(p-1)U_{e+1}(p)=p^{e+1},\qquad 1+M_n=2^n .                 \tag{B}
\]
If \(H=e\log p\to\infty\), \(e\ge2\), and the first sum satisfies (N), then
\[
 \log U_{e+1}(p)-\log\operatorname{rad}U_{e+1}(p)
       \le \log p+.0015H+O(1).                                     \tag{1}
\]
This follows by bounding the radical in (B) by \(p^2\operatorname{rad}U\). At \(p=2\) the second sum gives the sharper loss \(\log M_n-\log\operatorname{rad} M_n\le .001 n\log2+O(1)\). At an odd prime base and odd length, a single-prime packet of growing size must be prime under (N). For \(e=2\) use the classical result in §3. For \(e\ge4\) a proper prime power would lose at least half its log size, contradicting (1).

**Lemma 15 (square after even).** In the interior of a narrow word, \(A=2^{n-1}p^{d-1}\to\infty\) followed by an odd square forces unbounded exceptional triples from (B) or the cancellation below. A pure power of 2 cannot give an odd square since \(M_n\equiv7\bmod8\).

Put \(M=M_n,\ V=U_d(p),\ e=d-1,\ H=e\log p,\ D=\gcd(M,V),\ N=M/D,\ K=V/D\). As \(MV\) is square, **both \(N,K\) are squares**. If \(M\to\infty\), every exponent in \(N\) is at most twice the corresponding exponent in \(M/\operatorname{rad}M\). Hence \(\log N\le .002\log M+O(1)\), also valid when \(M\) stays bounded. From \(D\le V\) we obtain \(H\to\infty\), \(\log N\le .003H+O(1)\). Likewise (1) gives
\[
                      \log K\le 2\log p+.003 H+O(1).
\]

If \(e=2\), every prime dividing \(V=F(p)\) is 1 mod 3 by Lemma 10 and order. Its full receiving exponent is even and at least four, since two would emit 3 at an odd date. A prime occurring at least twice in \(M\) contributes in total to the log radical of \(V\) at most \(\log M-\log\operatorname{rad}M\) when summed over such primes. Every other prime of \(V\) occurs at least three times in \(V\). Thus
\[
      \log\operatorname{rad}V\le H/3+.002H+O(1),
\]
contrary to (1).

For \(e\ge4\) use the exact identity
\[
              Np^d+\big((p-1)K-N\big)=2^n(p-1)K .                  \tag{C}
\]
The bracket is odd and nonzero. The common gcd is at most \(N\) because \(p\nmid K\). The primitive height therefore satisfies \(\log z\ge d\log p\). The radical is bounded by
\[
    2p^2\sqrt{NK}\, |(p-1)K-N|
         \le 4p^3(NK)^{3/2}.
\]
For the sharper estimate use the support. In fact \(K\) is square, and after removal of \(D\) each of its primes having exponent \(k>0\) was present to exponent at least \(k+1\) in \(V\) if it divided \(M\). For a prime absent from \(M\), its full exponent in \(V\) is \(k\). In the composite \(M\) case every label is already in \(M\). Hence there \(\log K\le\log p+.0015H+O(1)\), and the log radical is at most \(4.5\log p+.007H+O(1)\), contradicting (N) for every \(e\ge4\). In the prime \(M\) case use Lemma 13 case 1 directly. All exponents in \(V\) are at least two and (1) already contradicts this for \(e\ge4\). This completes the proof with no estimate on the size of the cofactor of a prime absent from \(M\).

## 8. Even dates with an odd nonsquare successor

**Lemma 16 (shared prime \(M_n\)).** For \(A\to\infty\) in Lemma 13, unbounded exceptional triples are forced. Case 1 was proved in Lemma 15. In case 2 the radical of \(V\) is at most \(V^{1/3}\), impossible by (1). In case 3 put \(B=Q^c,\ e=d-1,\ H=e\log p\). We have \(H\to\infty\) since \(Q\mid V\).

If \(B\to\infty\), the single-prime observation following (1) applied at \(Q\) forces \(j=1\), so \(T=U_{c+2}(Q)>Q^{c+1}\) and \(k\ge5\) by Lemma 14. Therefore
\[
  \log(QBT)\le (8/23)H+O(1).
\]
Indeed \(H=\log(BR)+O(1)\ge \log B+5\log T+O(1)\), while \(\log T=(c+1)\log Q+O(1)\), and \(2(c+1)/(6c+5)\le8/23\) at \(c\ge3\). If \(B\) stays bounded, so does \(T\), and the same log estimate holds.

Use these two exact positive sums in their indicated cases:
\[
 \begin{array}{ll}
 (2p+1)^2+(4B+3)=2^{b+2}BT^k, & e=2,\\
 p^d+((p-1)B-1)=2^b(p-1)BT^k, & e\ge4 .
 \end{array}                                                        \tag{D}
\]
The common gcd is bounded. In the first sum only \(T\) can divide both sides' summands, and for growing \(B\) it exceeds \(4B+3\). In the second only \(p=T\) could cause a gcd, which would require \(T\mid B+1\). This is impossible for growing \(B\), and otherwise \(p=T\) makes the middle summand bounded. The log radicals are at most \(\log p+\log(QBT)+O(1)\) and \(3\log p+\log(QBT)+O(1)\) respectively. The corresponding ratios to log height are at most \(39/46+o(1)\) and \(101/115+o(1)\), contradicting (N).

**Lemma 17 (composite \(M_n\), one odd exponent).** Allow \(A=2^{n-1}\) as well, setting \(V=1\) then. Suppose \(M_n\) is composite and \(MV=X^i Y^g\) has exactly one odd exponent \(i\) with \(X,Y\) distinct odd primes. For \(A\to\infty\) unbounded exceptional triples are forced.

If \(i=3\), \(X\) is Mersenne, \(H_X=T^j\) by Lemma 12 and \(U_{g+1}(Y)=T^l\) with \(l\) odd since \(Y\ne3\). Hence \(j=1,\ T=H_X\). Write \(X=2^h-1\), so \(h\mid n\) and \(h<n\). In fact \(n=h^2\). For an odd prime divisor \(s\) of \(n\) the number \(M_s\) provides order \(s\), and \(s^2\mid n\) supplies also order \(s^2\) from \(U_s(2^s)\). If \(n\) has two different prime factors \(s,t\), orders \(s,t,st\) occur. For the last one use \(U_t(2^s)/U_t(2)>t\) for \(s<t\), which divides \(U_s(2^t)\). A prime divisor different from \(s,t\) has order \(st\), \(s\) cannot divide \(U_t(2^s)\) and \(t\) occurs at most once there. Likewise \(s^3\mid n\) would supply a third order. Thus \(M_n=X U_h(2^h)\), where the second factor is coprime to \(X\) since its residue is \(h\). It is prime: a pure proper power at base \(2^h\) is excluded by (NL) and Proposition 1 cited in §3, as its sole base prime 2 cannot be 1 modulo an odd exponent greater than one. Consequently \(Y=U_h(2^h)>X^2>T\). This is impossible for bounded \(Y^{g}\) as \(A\to\infty\), and for growing \(Y^g\) the single-prime observation after (1) would give \(T=U_{g+1}(Y)>Y^2\).

If \(i=1\), write
\[
 M_n=X Y^a,\quad a\ge1,\qquad V=Y^{g-a},\qquad
 X+1=2^b T^k,\quad U_{g+1}(Y)=T^j .
\]
Here \(b\) is even, and \(j,k\) are odd and positive by the square theorem at \(Y\ne3\) and the return to an even square. If \(T=3\), the packet at \(Y\) would be supported on 3 alone, impossible. If \(T\equiv1\bmod3\), then \(X=3\), also impossible. Thus \(T\equiv2\bmod3\), so \(Y\equiv1\bmod3\) and \(g+1\equiv2\bmod3\). In particular \(g\ge4\). This argument uses \(Y\ne3\) and the fact that an odd-length packet at a base 2 mod 3 is 1 mod 3.

If \(V\to\infty\), it must be prime by (1), so \(a=g-1\ge3\). If \(V\) is bounded, either \(a\ge2\) or \(Y^g\) is bounded. The latter follows at \(a=1\) from \(g\ge4\). Consequently either \(Y^g\) stays bounded or
\[
  a\log Y\le .002 n\log2+O(1),\quad
  g\log Y\le .004 n\log2+O(1)
\]
by the loss at \(M_n\) and \(g\log Y=a\log Y+\log V\). In all cases \(n\to\infty\). Now the sum
\[
           2^n+(Y^a-1)=2^b T^k Y^a                                  \tag{F}
\]
has log radical at most \(\log 2+\log T+(a+1)\log Y\le .008 n\log2+O(1)\), contradicting (N). The common gcd before reduction is at most \(Y^a-1\), so the primitive log height is at least \(.998 n\log2-O(1)\).

## 9. The remaining pure power of two

**Lemma 18.** An even square \(A=2^{n-1}\to\infty\) in the interior forces unbounded exceptional triples.

Its odd successor \(M_n\) is 7 mod 8. If prime it gives \(2^n\), violating Theorem 9. For a composite \(M_n\), the one-odd-exponent case was covered in Lemma 17. Both odd exponents must therefore be one by Lemma 12. Write \(M_n=RS\) with \(R\equiv7,\ S\equiv1\bmod8\). The return to an even square requires
\[
 R=2^h T^c-1,\qquad S=2 T^d-1,\qquad
 h\ge3\ \text{odd},\quad d\ge1,\quad c\ge0,\quad c+d\ \text{even}
\]
for an odd prime \(T\). The exponent on \(S+1\) is forced by \(S\bmod8\), and \(S>1\) forces an odd factor there. If \(c=0\), \(R\) is Mersenne, so \(n=h^2\) as in Lemma 17. Then
\[
              2^n+(2^h-2)=(2^h-1)2 T^d.                              \tag{G}
\]
The common gcd is 2. Here \(d\ge2\), so the log radical is at most \((2h+n/2)\log2+O(1)\), a contradiction to (N). If \(h\) stays bounded then so does \(n\), already impossible.

Now take \(c,d>0\), \(s=c+d,\ m=\min(c,d),\ t=\log T\). Expanding \(RS+1=2^n\) gives
\[
 \begin{split}
 2^{n-1}&=2^h T^{s}-2^{h-1}T^c-T^d+1,\\
 2^{n-1}+(T^d-1)&=2^{h-1} T^c S,\\
 2^{n-1}+(R-1)/2&=R T^d .                                           \tag{H}
 \end{split}
\]
In particular \(v_2(T^d-1)=h-1\), since \(n>h\). Put \(D=h\log2\). We have
\[
 n\log2=st+D+O(1),\qquad D\le dt+O(1),\qquad
 D\le 2t+\log d+O(1).
\]
For the last bound, odd \(d\) gives \(v_2(T^d-1)=v_2(T-1)\), and even \(d\) gives \(v_2(T^2-1)+v_2(d)-1\) by factoring successive squares.

* If \(m\ge2\), use \(T^m\mid 2^{n-1}-1\) in the second sum of (B) with index \(n-1\). This gives \((m-1)t\le .001 n\log2+O(1)\), so \(mt\le .004st+O(1)\). Since \(st\to\infty\), \(s\) cannot stay below 100 (indeed the displayed inequality would then fail with \(m\ge2\)). If \(d=m\), use the second line of (H). Its log radical is at most \((2d+1)t+O(1)\), while its reduced log height is at least \(st-O(1)\) after dividing by \(2^{h-1}\). If \(c=m\), use the third line, with gcd one, and log radical at most \(2D+(2c+1)t+O(1)\). Both contradict (N), using \(D\le2t+\log d+O(1)\), \(s\ge100\), and \(\log d=o(st)\).
* If \(m=1\), then \(c,d\) are odd. For \(d=1,\ c\ge3\) use the second line of (H) with log radical at most \(3t+O(1)\) and reduced log height at least \(4t-O(1)\), also at least \(st-O(1)\). For \(c=1,\ d\ge5\) the third line has log radical at most \(2D+3t+O(1)\) and log height \(D+st+O(1)\), with \(D\le t+O(1)\). If \(c=1,d=3\), set \(B=2^{h-1}\) and \(T=1+Bu\). Divide the first line of (H) by \(B\) and reduce modulo \(B\) to get \(3u\equiv1\bmod B\). Indeed \(2h-1\le n\) follows from \(T>B\) and \(RS+1=2^n\). Thus \(3u\ge B+1\), \(D\le t/2+O(1)\), and the third line has limiting upper ratio at most \(8/9\). These three cases contradict (N).

The last case \(c=d=1\) is impossible **elementarily**. Put \(B=2^{h-1},\ W=2^{(n-1)/2}\). Then \(T\ge B+1\) and
\[
 W^2=2B T^2-(B+1)T+1.
\]
Since \(T\) is prime, \(W=bT+\epsilon\), \(\epsilon=\pm1\), with positive odd \(b<\sqrt{2B}+1\). Hence
\[
 (b^2-2B)T=-(B+1)-2b\epsilon .
\]
If the left side is positive, \(2b\ge2(B+1)\), contrary to \(b<\sqrt{2B}+1\) at \(B\ge4\). If negative, \(b^2-2B\equiv1\bmod8\) forces magnitude at least \(7T\), greater than \(B+1+2b\). Equality to zero is impossible since \(h\) is odd. This exhausts pure inputs.

If the even square has an additional odd power, a composite \(M_n\) already uses both labels, so an odd nonsquare successor with both exponents one would leave no room for its nontrivial extra packet. This explains why the two-linear-row argument in this section only needed pure inputs.

## 10. Consequence of the exceptional-triple calculation

**Unconditional obstruction.** For every fixed height cutoff \(Z\), there are constants \(A_Z,J_Z\) such that a narrow word beginning at a sufficiently interior even date of value \(A>A_Z\) and continuing for \(J_Z\) dates must furnish an explicit triple (E) of height \(>Z\). One preceding narrow date and a fixed extra end margin (say 20 dates) suffice to use all local lemmas above. The families used are (B), (C), (D), (F), (G), (H) and (I) below, including the smaller index \(n-1\) in (B). The constants need not be effective here.

In fact once the even value is sufficiently large depending on \(Z\), Lemmas 15–18 eliminate every case except the disjoint return of Lemma 11 in the absence of such triples. The classification is exhaustive. For a composite \(M_n\) its two labels persist, and for a prime \(M_n\) either it is shared, or the two packets are disjoint, or the input is a pure power of two. Each remaining return takes exactly two steps. At two consecutive disjoint returns, if \(p^e\to\infty\), Lemma 4 forces \(e\ge4\). If \(v=1\) at the first return, applying Lemma 4 at the second forces \(S=5\). Otherwise \(v=0\) or \(2v\ge4\). In
\[
              p^{e+1}+(p-2)=(p-1)2^b S^{2v}                            \tag{I}
\]
the summands are coprime and the log radical is at most \(3\log p+(e/4)\log p+O(1)\). The ratio to the log height is at most \(4/5+o(1)\). Thus without (E) above \(Z\), the starting odd part at two successive disjoint returns is bounded by some \(C_Z\). It decreases strictly along the successive returns by Lemma 11. More than \(C_Z+2\) such returns are impossible. This proves the claim, for instance by taking \(J_Z=2\lceil C_Z\rceil+30\) and increasing \(A_Z\) if necessary.

In particular **infinitely many even dates in an eventual narrow tail would force unbounded heights of the explicit exceptional triples**. This consequence needs no hypothesis on odd runs between the even dates. It concerns a fixed quality threshold, in contrast to cp216 WIDTH (local archive, `research/notes/cp216/WIDTH.md`), which gives unbounded quality for the *eventually odd* alternative.

**Conditional only.** Finiteness of (E) in these families eliminates infinitely many even dates. Classical abc would supply it. To deduce an absolute bound on the whole narrow word under classical abc, use also cp205 HEIGHTS §1, assertion 1 (local archive, `research/notes/cp205/HEIGHTS.md`), excluding ten consecutive large narrow odd squares under that hypothesis. A string of eleven odd dates supplies ten odd squares. Thus, past the larger of the size thresholds, a long enough narrow word has an even date in its first eleven dates after the left margin and can be extended inside the word for \(J_Z\) dates, impossible. The finite initial range adds at most its size by strict increase. Disjoint blocks give the reciprocal block-length lower density in this conditional result. No unconditional bound on the length follows from the exceptional-triple calculation.

## 11. Unconditional count without a cap on the exponent at 2

This section uses only §§1–6, the elementary order count from §8, and classical unit equations. It **does not use** (N) or any form of abc.

**Uniform polynomial count.** Let \(G\) be a fixed monic integral polynomial with simple roots and fix an integer \(f\ge2\). Require all valuations of \(G(x)\ne0\) outside at most \(s\) specified rational primes to be multiples of \(f\). There are \(O_{G,f,s}(1)\) integer \(x\), uniformly in those primes, provided either \(f=2,\ \deg G\ge3\), or \(f\ge3,\ \deg G\ge2\). For values supported entirely on the specified primes, two simple roots suffice. This extends the square argument in cp202 §2 (local archive, `research/notes/cp202/ODD_TWO.md`) to the two-root case needed below.

To see this, work over a fixed splitting field containing the \(f\)-th roots of unity. Include the primes dividing the discriminant, those above the specified primes, and all infinite places in the set of places. Outside this set the factors \(x-\alpha_i\) have disjoint support, so each has valuations divisible by \(f\). Their classes modulo \(f\)-th powers have boundedly many possibilities. Indeed prescribing valuation residues at the included finite places costs at most \(f\) choices per place. The quotient of two elements with matching residues has principal ideal an \(f\)-th power. Its ideal root has class in the fixed finite class group, and after fixing that class the remaining choice modulo powers lies in the fixed unit group modulo \(f\)-th powers. Adjoin representative \(f\)-th roots, in boundedly many fields of bounded degree. In each such field put \(z_i^f=x-\alpha_i\). Every \(z_i-\zeta z_j\) for \(i\ne j,\ \zeta^f=1\) is a unit outside the indicated places, by integrality and the factorization of \(\alpha_j-\alpha_i\). All these unit groups have bounded rank. Apply [Beukers–Schlickewei, Theorem 1.1](https://webspace.science.uu.nl/~beuke106/s-units.pdf#page=1) to ratios in the two-variable unit equation. Fixed coefficients can be included as generators at bounded rank cost.

For \(f\ge3\) take three distinct values of \(\zeta\) in \(z_1-\zeta z_2\). These three linear forms have a dependence with all coefficients nonzero. Dividing through by one term fixes the ratio of two forms up to a bounded list, hence \(z_1/z_2\), hence \(x\) from the ratio of the two \(f\)-th powers. For \(f=2\), fix \((z_1-z_2)/(z_1-z_3)\) by adding the two successive differences. The corresponding ratio of sums is then fixed by the two differences of squares. These are independent linear conditions on the three \(z_i\), since dependence would force both ratios to be one. Their projective ratios determine \(x\). In the entirely supported case the two factors \(x-\alpha_i\) are themselves units outside the indicated places and their nonzero difference is fixed, which suffices directly.

For fixed odd \(d\ge3\), \(U_d(X)\) has simple roots. So does \(U_d(X)+C\) for fixed \(C>0\). Multiplication by \(X-1\) gives \(X^d+CX-(C+1)\). A repeated root would have to equal \(d(C+1)/((d-1)C)>0\) by the derivative equation, whose left side \(dX^{d-1}+C\) is positive there.

**Theorem 19.** Fix \(B\ge2\). On an eventual narrow orbit let \(L_T=\log a_T\) and call a date high if some **odd** prime has full exponent \(>B\). Then
\[
             \#\{t<T:\ t\text{ high}\}\gg_{B,n} L_T .
\]
In particular **every orbit with eventually bounded odd-prime exponents has \(\limsup\omega(a_t)\ge3\)**, regardless of parity, with no restriction at all on \(v_2\). The proof below in fact works on an arbitrary orbit if dates of width at least three are counted together with high dates (with the gain correction in §12).

**Even dates.** Work sufficiently deep inside the narrow tail. For the moment count even dates at which the odd exponents are at most \(B\) through the next three dates. Write \(n=1+v_2(a_t)\) locally. We first count all such dates other than the disjoint returns of Lemma 11. For a fixed \(n\) there are \(O_B(1)\) of them.

* Pure powers of 2 give a single integer. If \(M_n\) is composite, it supplies both labels of the next, odd term. Their full exponents have boundedly many choices. Every specified integer at a fixed delay occurs at most once by strict increase.
* Let \(Q=M_n\) be prime and shared, and use Lemma 13. For case 1, \(V=Q^cR^{2u}\). If \(e=d-1\ge4\), \(U_d(p)\) is a square outside \(Q\) and the uniform polynomial count applies. If \(e=2\) and \(u>0\), then \(2u\ge4\). Use the two-root case with \(f=2u\) and omitted prime \(Q\), not just the squareclass. For \(u=0\) use the entirely supported case. All the exponents just guessed are bounded by \(B\).
* In case 2, \(U_{c+2}(Q)\) determines \(T\), and \(H_R=T\) determines \(R\). This fixes the odd successor for each \(c\). In case 3, \(U_{c+2}(Q)\) again determines \(T\), and the next even term is \(2^b T^f\) with \(f=j+k\le B\). If its packets share a prime \(r\), choose \(r\) among the at most two prime divisors of the known \(U_{f+1}(T)\). Put \(o=\operatorname{ord}_r(2)>1\). Since \(b+1\) is an odd prime or prime square by the order count of Lemma 17, and \(o\mid b+1\), one has \(b+1\in\{o,o^2\}\). This determines the full next even term up to a bounded list.
* To handle the remaining disjoint possibility, there is a finite set of possible odd parts at **any** disjoint return with starting odd exponent at most \(B\). Indeed \(U_d(p)+1=2w^2\) by Lemma 11. At \(d=3\) use Lemma 4. At each fixed odd \(5\le d\le B+1\) the uniform count applies with \(G=U_d+1,\ f=2\), omitting 2. Thus \(T\) is bounded if \(2^b T^f\) is disjoint. Then \(Q\) is bounded as well, since \(U_{c+2}(Q)=T^j,\ j\le B\). Now \(U_d(p)+Q^c=2^b Q^c T^k\) is supported on the fixed primes \(2,Q,T\), with only finitely many polynomials depending on \(B\). The entirely supported case gives the required bound independently of \(b\).

There are \(O(L_T/\log L_T)\) possible \(n\) before \(T\) by the prime or prime-square restriction and \(2^{n-1}\le a_T\). A string of disjoint returns with bounded starting odd exponents has length bounded by a constant \(J_B\), by strict descent in the finite set just found. Thus there are \(O_B(1+L_T/\log L_T)\) even dates with no high date in a fixed forward interval of length \(2J_B+5\), allowing an end margin of that length. Each disjoint start is assigned to a subsequent nondisjoint even date at one of at most \(J_B\) two-step delays. This argument counts occurrences along a single orbit and does not multiply the number of possible inverse images.

**Odd dates.** For three consecutive odd squares with no high date, in the interior where 3 is absent from odd terms, a specified prime \(p\) of the first gives only \(O_B(1)\) possible starting dates. Guess its full exponent. A split specifies the entire next support. Otherwise its packet is a nonsquare prime power at a known prime \(r\). If there is no companion the first term is known. If the companion has exponent \(\ge4\), its packet is square outside \(r\) and the uniform polynomial count applies. At companion exponent 2 the next square must have an additional label \(s\), unless the next term is already known up to bounded exponent. This \(s\) is supplied by the quadratic packet and is 1 mod 3. Its exponent is at least four because the third term is odd and 3-free. Guess the exponent at \(r\) and apply the uniform count to \(s\) using the third square. The possible omitted primes are the at most two prime divisors of the known packet at \(r\).

Each occurrence earns at most \(2/p\) in log gain at that prime. Summing over \(p\le a_T\) gives \(O_B(1+\log L_T)\) by the prime harmonic bound. Every remaining date is within bounded distance of an even or high date or an endpoint. Indeed four consecutive odd dates ensure the first three are squares. Every narrow date earns at most \(\log3\). Combining the two counts and summing gains to \(L_T-L_0\) gives Theorem 19. The count is in units of log growth. It need not imply positive time density at zero slope.

## 12. Stronger unconditional theorem — only two families need have unbounded quality

**Theorem 20 (main draft result, independent audit pending).** No bound on any exponent. Fix \(E\ge4,\ 0<\kappa<1/4\). Use the following two types of marks only at **odd** prime bases \(p\), on a narrow date with narrow successor, and only for full even exponents \(e\ge E\). Write \(U=U_{e+1}(p)\).

* Type B. The largest prime divisor of \(U\) is less than \(p^{\kappa e}\).
* Type I. The actual three dates have the form
\[
 p^e q^f\ \longrightarrow\ UV\ \longrightarrow\
 (U+1)(V+1)=2^{2a}T^{2v},\quad V=U_{f+1}(q).
\]
Here \(q\ne p\) is prime (possibly 2), \(f\ge2\) is even, \(U,V\) are **distinct primes**, \(a\ge1\), and \(T\) is an odd prime when \(v>0\). The largest odd prime of \(U+1\), taken as 1 if absent, is less than \(p^{\kappa e}\).

Let \(M(T)\) count the union and \(W(T)\) count dates of width at least three before \(T\). Along each fixed orbit,
\[
 M(T)+(1+\log\log(3+L_T))W(T)\gg_{E,\kappa,n} L_T,\qquad L_T=\log a_T.   \tag{2}
\]
If the orbit has bounded late width the weight on \(W(T)\) can be omitted (constant also depending on that bound). In particular an eventual narrow tail, of **arbitrary parity**, forces \(\gg_{E,\kappa,n}L_T\) marked dates, and **unbounded quality** among the two primitive families
\[
 \begin{aligned}
  1+(p-1)U &= p^{e+1}, &&\omega(U)\le2,\\
  p^{e+1}+(p-2)&=(p-1)(U+1), &&U\ \text{prime},\quad U+1=2^b T^k
 \end{aligned}                                                         \tag{3}
\]
with \(T\) an odd prime or the odd part one. The ratios \(\log\operatorname{rad}(xyz)/\log z\) are at most \(2/E+2\kappa\) and \(4/E+\kappa\), respectively. The latter bound includes the factor 2. The second pair of summands is coprime since \(p\) is odd. Increasing \(E\) and decreasing \(\kappa\) gives the assertion. These are necessary conditions, not a claim that such triples exist. The second family uses the added 1 at a *prime* packet. More explicitly, a single pair \(E,\kappa\) ruling out both kinds of marks at every sufficiently large odd prime power in the stated families would suffice. It is enough to show that their occurrence count on a putative narrow tail is \(o(L_T)\). Neither requirement is established. No equivalence with the full abc conjecture is asserted.

### 12.1. Local counting conventions

Work in narrow intervals without either mark and away from both ends by a sufficiently large **fixed** margin depending only on \(E,\kappa\). Only boundedly many consecutive updates will be used. For Theorem 9, Lemma 10 and Lemmas 11–14 allow an extra 20 dates on either side of the calculation. All sufficiently small values may be discarded by strict increase. Constants in this section may depend on \(E,\kappa\). Facts we need are as follows.

1. **Lengths.** A full odd length \(d>1\) giving a packet with at most two labels is prime or prime square, by the order argument of cp213 §2 (local archive, `research/notes/cp213/ISOLATION.md`) (also §8 above for base 2). If both the base \(x\) and a prime \(r\mid U_d(x)\) are known, the length has at most two choices. A nontrivial order \(o\) gives \(d=o\) or \(o^2\). Order one requires \(r\mid d\), and \(d=r^2\) would give the extra two distinct primitive orders beside \(r\), so \(d=r\). At an odd nonsquare the odd exponents are only 1 or 3 by Lemma 3.
2. **Unary packets.** At an odd base with full positive even exponent \(e\), a packet \(U_{e+1}(p)=r^j\) has \(j\le C\) for a fixed \(C\). At \(e\ge E\) use absence of B and \(U<2p^e\). At each smaller \(e\), use the fixed-polynomial power bound below. Thus \(\log r\ge e\log p/C\). In the three-date configuration in type I only, at \(e\ge E\) write \(U+1=2^b T^k\), allowing \(k=0\). Absence of I gives a nontrivial \(T\) and \(k\le C\), after increasing \(C\).
3. **Fixed degree input.** For fixed odd \(d\ge3\) and fixed positive \(A\), solutions \(U_d(y)=A R^g\) with \(R\) prime have bounded \(g\). This is the fixed-multiplier use of [Bérczes et al., (2.3)–(2.7), Theorem 2.2](https://arxiv.org/pdf/2310.09704#page=4) as in cp213 §2 (local archive, `research/notes/cp213/ISOLATION.md`): take the rational field, only the infinite place, polynomial with \(d-1\) simple roots, and nonunit \(R>1\). Small exponents are harmless. For \(A=1\), at each fixed \(d\) only finitely many proper-power inputs occur, by the length-three theorem and §11 for fixed \(g\) at \(d\ge5\). For \(U_d(y)+1\) supported on 2 and a specified odd prime, §11 gives boundedly many \(y\) uniformly in that prime. The same holds for \(U_d(y)\) on two specified primes.
4. **Counting products.** With \(L=L_T\), a bounded list of odd lengths of product \(O(L)\) and with boundedly many prime factors per length costs \(o(L)\) choices, including their ordering. More generally a product \(O(L/\log p)\) costs \(o(L/\log p)\) for fixed \(p\), with uniform \(O(L/\log p)\) bound. Indeed integers of bounded total number of prime factors have density zero (or use the elementary finite-prime second-moment proof in cp215 ORBIT §3 (local archive, `research/notes/cp215/ORBIT.md`)). The number of ordered decompositions is bounded by distributing their prime factors. Each list will determine a bounded number of full integers at bounded specified offsets. Each integer occurs at most once. We never assign the same supplier different future histories.

A useful fact about **known two-prime support** at an odd nonsquare is that only boundedly many full terms can occur. Guess which exponent is odd and its value 1 or 3. If the other exponent is even, the odd-exponent row must emit some odd prime \(T\). Otherwise the row is a linear Mersenne with odd 2-adic output exponent (base 3 is excluded), impossible at the next even square. The other row must send to \(T\), so rule 1 fixes its length up to a bounded list. The same conclusion is immediate for a singleton odd nonsquare.

### 12.2. Disjoint returns form short strings

On a disjoint return (Lemma 11) with exponent \(e<E\), the starting odd part is in a fixed finite set by the polynomial count for \(U_{e+1}(p)+1=2w^2\) used in §11. For \(e\ge E\), absence of I forces the returning odd exponent \(2v\le C\). If another disjoint return follows, its starting odd part therefore belongs to a fixed finite set by the same polynomial count through \(C\). By strict descent, any consecutive string of disjoint returns has bounded length \(J\), even when its first input has arbitrarily large exponent. This assertion assumes the required local conditions throughout the string. A finite horizon of \(2J+O(1)\) suffices to force a nondisjoint even date.

There are \(O(L/\log L)\) pure powers of two on the interior even dates by rule 1 for \(n=1+v_2\). Any starts at bounded distance from these can be removed at the same cost.

**From the known odd part of an even square to a date.** Given \(P^g>1\), the odd part of an even date, its 2-adic exponent need not be guessed. At a shared return some prime of \(U_{g+1}(P)\) divides \(M_n\), giving at most two choices of \(n\) per label by rule 1. At a disjoint return the new odd part is exactly the odd part of \(U_{g+1}(P)+1\), independently of \(n\). Follow these known odd parts for at most \(J\) returns until a shared return determines the whole integer, or a pure power is reached, already counted. Guessing the stopping offset costs a bounded factor.

### 12.3. When both labels are known after a split

Start with a specified packet that provides both odd labels \(r>s\) of an odd date. This includes \(M_n\) at an even start. In the other application it is a tracked packet on an odd square, whose full supplying row is specified. If the companion row is absent the starting value is known. If its exponent is below \(E\), its packet is supported on the two specified primes, so §11 recovers that row up to a bounded list. Otherwise absence of B gives \(\log r\ge\kappa e\log y\) for that row \(y^e\). Thus it contributes at most \(2/\kappa\) copies at \(r\). Add this guess to the **entire known contribution**. We have both receiving labels and the full exponent at \(r\), even if the other packet did not use \(r\).

If this odd term is nonsquare, its support suffices by §12.1. If it and its successor are squares, fixing one exponent fixes the other by cp054 (local archive, `research/notes/cp054/clock-fibers.md`). Indeed two odd lengths at the same base giving the same squareclass have coprime quotients after dividing by their common geometric gcd. Each quotient is then a square packet at a power of that base, impossible for a nontrivial quotient since 3 is absent.

There remains a square \(r^a s^b\) with \(a\) fixed, followed by an odd nonsquare. If \(U_{a+1}(r)\) splits we have the support of that nonsquare. If it has one label \(X\) also supplied by \(s\), rule 1 at \(s,X\) leaves boundedly many \(b\). Otherwise there are two disjoint unary packets \(X^i,Y^j\). Both exponents are odd by the square theorem, hence both one by Lemma 12. In particular \(X=U_{a+1}(r)\). Use the following rule.

**Two linear labels, one specified.** Suppose an odd square has given \(XY\) with different prime packets, \(X\) known and \(Y=U_d(y)\) at the other actual row. If \(X+1\) has an odd divisor, its only odd prime \(T\) is determined. Write \(X+1=2^u T^v,\ Y+1=2^w T^k\), allowing \(k=0\). At \(d-1<E\) the uniform supported-polynomial bound at \(U_d+1\) gives boundedly many \(y\), and hence the whole \(XY\). Otherwise \(k\) is bounded by absence of I. The next even odd part \(T^{v+k}\) is now specified, so use §12.2.

If \(X\) is Mersenne, absence of I gives \(a<E\) and §11 at \(U_{a+1}+1\) supported on 2 alone makes \(r\) bounded. Here \(r\) was the **larger** known label, hence \(s\) is bounded too, and so is the preceding companion row by the large-exponent inequality used at the beginning of §12.3 (the small-exponent case was already recovered). This recovers a full term at the split. No new freely varying length is needed anywhere in §12.3.

### 12.4. A single known label at the first odd nonsquare

We explain the remaining case of a path from a shared Mersenne prime \(Q=M_n\) at an even date. Record \(n\). Its cost satisfies \(n\ll\log Q\). At the first odd date and along the following odd squares keep a known prime, recording its **full length** at each step that requires its packet. A split stops by §12.3. At a unary packet proceed to its label. By rule 2, on every such step \(d\log p\ll\log r\). Thus, for any fixed number of these steps, the product of all recorded lengths through arrival at a known prime \(X\) is \(O(\log X)\), before recording its own length. This includes \(n\) and has constants depending on the fixed horizon.

Suppose we reach an odd nonsquare in that horizon.

* If the tracked exponent \(i\) is even, record \(i+1\). Its packet is \(T^j\), \(j\le C\) by rule 2. The next even term has odd part \(T^g\) with its full exponent \(g\). Record \(g+1\) too. The product of lengths is now \(O(g\log T)=O(L)\). Use §12.2. The companion can be cubic or linear. This includes arrival directly from the initial even date at an even exponent of \(Q\).
* If the tracked exponent is odd, guess 1 or 3. If alone, this gives the term. If the companion exponent is even, the tracked packet has a nontrivial odd part \(T^v\) by the reasoning at the end of §12.1. The other packet is \(T^j\), with \(j\le C\). Thus the odd part \(T^{v+j}\) is known up to bounded choice and §12.2 applies.
* If both exponents are odd, they are one. This cannot be the first odd date after a shared \(Q\), since its multiplicity would be at least two. Hence we arrived from an odd square, with two disjoint prime packets. Apply the two-linear-label rule in §12.3 unless \(X\) is Mersenne.

**The last Mersenne case.** The preceding unary packet equals \(X\), so its supplying row is bounded by absence of I and §11, just as in §12.3. In this case we have no comparison between that row's base and its companion. Instead go backwards along the *specified path*: if a receiving power is bounded, its preceding unary supplier is bounded since the packet divides that power and exceeds its source power. This fixes bounded ranges for all tracked powers, including the first full power of \(Q\), and for \(n\).

Suppose such starts tend to infinity. Since the horizon is bounded, at every odd date on the path the other power must tend to infinity. Its **exponent** at the first odd date stays bounded. Indeed the odd-base packet from the initial even term has form \(Q^c Y^g\) with \(Q^c\) bounded. At bounded length apply rule 3. At length at least \(E+1\) its largest factor must tend to infinity by absence of B, so that factor is \(Y\) and \(g\le2/\kappa\). Consequently this first companion base tends to infinity. Continue forward. At every further square-to-odd transfer the previous companion has bounded exponent, and its packet is a bounded multiplier (a divisor of the bounded next tracked power) times the next companion power. Rule 3 again bounds that companion exponent. Thus at the last odd square the companion has bounded exponent and base tending to infinity. But its packet \(Y\) satisfies \(Y+1=2^w Z^2\) since \(X+1\) is a power of two and the return is a square. At each bounded odd length this is impossible for an unbounded base by Lemma 4 and the §11 count for \(U_d+1=2z^2\). This proves that the stated Mersenne case contributes at most a bounded initial range. It uses the actual continuation through the next even square.

**Scope check on type I.** The use in §12.2 is precisely Lemma 11 with \(q=2\) and \(V=M_n\). In §§12.3–12.4 the only uses are at two distinct linear labels coming from an odd square by disjoint prime packets. In both settings the next even term is a square by Theorem 9. Thus it suffices to monitor the restricted three-date pattern in the statement. Both input lengths must be prime, by geometric factorization. If \(U+1=2^b T^k\) and \(V+1=2^w T^l\), then \(b+w=2a,\ k+l=2v\) use all copies. When \(q=2\) one has \(l=0\) and \(k\) is even. A product \(U=V\) is outside this test and was handled as a merge. The two controls \(4\cdot5^2\to7\cdot31\to256\) and \(16\cdot5^2\to31^2\to993\) explain why this distinction matters. They illustrate the shape at small exponents, without meeting the high-exponent cutoff.

### 12.5. Long odd-square windows and the gain sum

For clarity, the only deep counting input beyond §12.1 is the independently audited cp216 GCD, (1) (local archive, `research/notes/cp216/GCD.md`), with the quantitative subspace theorem hypotheses and determinant clarification in the audit (local archive, `evidence/review-through-cp216/verifier_output/paper/AUDIT_CP213_TO_CP216.md`). The next paragraph explains why the local part of cp216 WIDTH §§2–4 (local archive, `research/notes/cp216/WIDTH.md`) is available even though the whole tail need not be odd.

There is a fixed \(D=D(E,\kappa)\) such that, inside \(D\) consecutive large narrow odd squares free of marks, a specified base \(p\) on the **second** date yields a bounded list of complete terms at bounded delays after recording lengths with product \(O(L/\log p)\). Use the first date as left margin. Choose \(C\) large enough in rule 2. On interior unary steps the next base strictly exceeds the current one. At \(e\ge C\) this follows from \(r^C\ge U_{e+1}(p)>p^e\). At smaller exponents the fixed-degree proper powers in rule 3 have bounded inputs, excluded by cp213 ISOLATION §1 (local archive, `research/notes/cp213/ISOLATION.md`) on four consecutive squares (the bounded-exponent base escapes). Exactly two labels occur, since 3 is absent and a singleton cannot give a square. A tracked split stops by §12.3. A companion exponent between 4 and a fixed \(M-1\), \(M>\max(E,4,2/\kappa)\), stops by §11, using its squareclass outside the known packet. Even if equalities in the chosen bounds occur, increase \(C,M\) by one.

For the remaining case write the tracked and companion powers at step \(i\) as \(p_i^{e_i},y_i^{f_i}\). The exact equations are
\[
 U_{e_i+1}(p_i)=p_{i+1}^{c_i},\quad
 U_{f_i+1}(y_i)=p_{i+1}^{b_i}y_{i+1}^{f_{i+1}},\quad
 b_i=e_{i+1}-c_i>0 .
\]
Both \(c_i,b_i\) are odd. Therefore tracked log size increases by a factor greater than \(1+1/C\). Taking sufficiently many fixed steps makes the first five tracked log sizes at most \(\theta L_0'\), where \(L_0'\) is the log of the first tracked term, and \(\theta<\min(\kappa/10,10^{-8})\). Indeed all log sizes differ by \(O_D(1)\), and one may take \(J>5\) with \(2(1+1/C)^{-(J-4)}<\theta\) and \(D=J+6\). Each early \(f_i\ge M\) forces \(f_{i+1}=2\) by absence of B at the companion and the lack of a middle-range stop. Each \(f_i=2\) forbids \(f_{i+1}=2\) by order three and absence of 3 two steps later. There is a pattern \(2,g,2\) starting at \(j=0\) or 1.

Put \(z=y_j,\ w=y_{j+1},\ Z=y_{j+2},\ R=p_{j+1},\ T'=p_{j+3},\ u=R^{b_j},\ v=p_{j+2}^{b_{j+1}}\). The recorded lengths through \(j+2\) determine \(u,v,R,T'\), with \(R\ne T'\) by strict base increase. We have
\[
 F(z)=u w^g\in R\mathbb Z^2,\qquad U_{g+1}(w)=v Z^2,\qquad
 F(Z)\in T'\mathbb Z^2 .
\]
The multipliers have logs at most \(\theta L_0'\), while \(\log z\ge(1-\theta)L_0'/2\). This meets the \(10^{-6}\) requirement of cp216 GCD. It gives boundedly many sets each fixing \(z\) or \(Z\). Either fixes a complete term at its own delay. Rule 2 gives the product bound up to any stop, charging the last recorded length against its full term size. This argument requires no information outside the fixed window except the stated margins.

**Counting the even dates.** Remove starts at bounded distance from a mark, a wide date, a pure power of two, an endpoint or the bounded small exceptions. Disjoint returns are assigned forward within \(2J\) steps to a nondisjoint even date by §12.2, where here \(J\) denotes the string bound of §12.2. This costs only a constant multiplicity. At composite \(M_n\) use §12.3. At shared prime \(Q\), start §12.4. If the next \(D\) dates are all odd squares, use the first tracked packet at \(Q\). A split stops, and a unary transfer gives the specified base on the second date for the preceding long-window rule. Multiplying its product bound by \(n\) and the first full length costs \(O(L)\) in all, by rule 2. Otherwise an odd nonsquare is encountered in those \(D\) dates (an even date needs an odd nonsquare immediately before it). Sections 12.3–12.4 finish the count. In every case a bounded sequence of lengths of product \(O(L)\) and with bounded total number of prime factors gives a bounded list. Thus we have \(o(L)\) such even dates, by rule 4. There is no circular use of the number of even dates. Pure powers were counted directly, and the only further search for an even value follows *known odd parts* to a shared return or pure power.

**Counting the remaining gains.** Explicitly distinguish the two fixed margins: set the inner even-date margin \(M_1=2D+2J+40\) (applied around marks, wide dates, pure powers of two, small exceptions, and endpoints when counting even dates above, followed by excising the \(D\)-neighborhood of the resulting \(o(L)\) surviving even dates) and set the outer window margin \(M_0=4D+8J+100>M_1+D+20\) on each side of the full interval, since the search in §12.2 is needed at most once before and once after an odd segment. At any general odd date outside the \(M_0\)-boundary margins and outside the \(D\)-neighborhood of the \(o(L)\) surviving even dates (and away from marks, wide dates, pure powers of two, and small exceptions), we may start the long-window rule there, with one previous square. The count at each fixed prime \(p\) is \(o(L/\log p)\) with uniform majorant \(O(L/\log p)\). Its per-visit gain is at most \(2/p\). Since \(\sum_p 1/(p\log p)<\infty\), summing by dominated convergence gives \(o(L)\). The removed narrow dates have total gain \(O(M(T)+W(T)+1)+o(L)\), since a fixed enlargement of a set of dates costs a fixed factor and each narrow gain is at most \(\log3\). For a wide date, primes through \(L^2\) contribute at most \(O(1+\log\log(3+L))\) in log gain by the prime harmonic bound, and at most \(L/\log 2\) larger primes contribute \(O(1/L)\). Bounded width makes the whole gain bounded. Summing to \(L-L_0\) proves (2).

**Scope.** Theorem 20 contains Theorem 19 by taking \(E>B\). It gives an unconditional alternative for arbitrary parity. Assuming only bounded abc quality on the two restricted families (3) excludes any eventual narrow tail. This additional hypothesis has not been proved here. The theorem does not imply a uniform length bound. The independent local argument in §§7–10 addresses that stronger question under a different hypothesis.

## 13. Separate fallback result — the degree-sixteen lower bound

**Unconditional paper argument with exact finite computation.** There are absolute constants \(X_0\ge1000\) and \(K=600\) such that no \(K\) consecutive iterates all lie below or at \(X^{16}\) with all prime factors greater than \(X\), for any \(X\ge X_0\). In particular for every initial integer \(m>1\)
\[
                   \sigma^t(m)\gg (1+t)^{16}
\]
with an absolute implied constant. This improves the degree of cp158 (local archive, `research/notes/cp158/FOURTEEN.md`), without its explicit small threshold. It uses neither the conditional parts above nor Theorem 20.

### 13.1. Arithmetic of the word

Suppose such a word exists. The first 599 terms are odd squares. Write a shape \(a\) for the sorted **half** exponents, \(\sum a_i\le7\), since the primes exceed \(X\). In the interior every shape has at least two slots, by the classical square-packet theorem. As in cp158 let \(m_{ij}\) be the full valuation at target prime \(q_j\) in \(U_{2a_i+1}(p_i)\). Every row has an odd entry, equal source exponents have different rows by strict monotonicity, and the column sums are \(2b_j\). We can sort equal-exponent rows and columns lexicographically at the same time, by minimizing the row-major string among all such permutations. No correspondence between these orderings on adjacent edges is assumed.

If \(m_{ij}>0\), the order of \(p_i\bmod q_j\) is nontrivial and divides \(2a_i+1\). These lengths are \(3,5,7,9,11,13\). Thus \(q_j\equiv1\bmod \ell\) for the unique prime \(\ell\mid 2a_i+1\). The following term is rough too, so \(\ell\nmid 2b_j+1\). In particular every recipient of length 9 has full exponent at least four.

**Length 9 disappears entirely at this height.** Its two factors \(F(p)\) and \(F(p^3)\) are coprime since 3 is absent. At most three recipient primes are available to them, so one factor is a pure prime power. By (NL) and Proposition 1 from §3, either pure factor is prime (neither base is 18). If the second is prime, its fourth power alone exceeds \(X^{24}\). If the first is prime and the second uses two primes, their three full powers together exceed \(X^{8+4+4}=X^{16}\). This is stronger here than the two configurations of CP230.u9Elimination (local archive, `research/Research410/Lemmas/CP230.lean`). No use of that lemma outside its stated hypotheses is needed.

All remaining lengths are prime. For a row supported at just one prime we may require multiplicity one for sufficiently large \(X\). Indeed the candidate exponent is at most 14 by the target shape. For each of the finitely many remaining lengths and each exponent from 2 to 14, §11 applied to \(U_d\) with no omitted primes gives finitely many inputs, except the quadratic polynomial and exponent two, excluded by the elementary consecutive-square inequalities. Increase \(X_0\) past these finite sets. This is why no numerical \(X_0\) is claimed.

### 13.2. Height inequalities checked by integer arithmetic

Set \(x_i=\log_X p_i,\ y_j=\log_X q_j\), all greater than one. The exact rows imply
\[
  \sum_j m_{ij}y_j=2a_i x_i+\epsilon_i,\qquad 0<\epsilon_i<1/1000 ,
  \qquad \sum_i2a_ix_i,\ \sum_j2b_jy_j\le16.                           \tag{4}
\]
The error bound follows from \(p_i/(p_i-1)\) for \(X\ge1000\). For any vector \(v\), including signed ones,
\[
  v\cdot y\le \sum v_j+(16-2\sum b_j)\max_j(v_j/(2b_j))              \tag{5}
\]
when the maximum is nonnegative. For an all-negative vector use \(v\cdot y<0\) directly. Equivalently pad the maximum by zero in (5).

* For any subset of rows sum their vectors into \(v\). The right side of (5) must strictly exceed the sum of their full source exponents. The full subset is automatic. Also \(\sum_j m_{ij}\le2a_i+16-2\sum a\) by (4) and integrality. When \(\sum a=7\), replace an individual lower bound \(y_j\ge1\) in this last test by \(y_j\ge2a_l\) if row \(l\) sends its sole copy to \(j\).
* If two quadratic rows are comparable entrywise, with difference even in every entry, their exact packets are in ratio \(M^2\) with \(M>X\) by distinctness. CP230.quadSquareRatio (local archive, `research/Research410/Lemmas/CP230.lean`) gives \(F(p_{\rm small})<M\), hence \((m_{\rm big}-3m_{\rm small})\cdot y>0\). Reject when (5) gives a strictly negative upper bound or every entry is negative.
* At two successive edges \(m:a\to b,\ n:b\to c\) try every permutation \(\pi\) matching equal middle exponents. At middle slot \(j\), \(2b_j y_j\) is at least \(2b_j\), at least \(2b_j(2a_i)\) for any unary input there, and at least \(\sum_k n_{\pi(j)k}-.01\) by (4). Sum the componentwise maxima and require at most 16.
* Write \(z\) for the final log bases and
\[
             v_{ik}=\sum_j m_{ij} n_{\pi(j)k}/(2b_j).
\]
Then \(2a_i<v_i\cdot z\le 2a_i+16-2\sum a+.02\). Indeed the two errors are positive and their sum with the indicated weights is smaller than \((1+7)/1000\), since \(m_{ij}\le2b_j\). Test the lower inequality via (5) at shape \(c\), and the upper via \(\sum_k v_{ik}\le v_i\cdot z\). Both must hold for the same permutation. The replay clears denominators with an integer lcm.

### 13.3. Finite elimination and the time bound

For each modulus \(u\) the states are exponent/residue multisets as in cp158. All residues and their individual packet values must be nonzero. Positive contributions from length \(u\) require target residue 1. Check every row product equality modulo \(u\). States can be reordered across neighboring edges. Different moduli may choose different witnesses, a relaxation.

The row replay in cp232_draft/check_width2.py (local archive, `research/notes/cp232_draft/check_width2.py`) starts with the row generator and modular relation from cp158 rough_words.py (local archive, `research/experiments/cp158/rough_words.py`) at height 16 and adds the tests above. For each modulus in \(3,5,7,3,5,7\) restart the relation on the surviving matrices and at most 30 times remove pairs for which either endpoint fails to occur on both sides of the surviving relations. Remove empty matrices. For the next 25 rounds start with all adjacent matrix pairs allowed by the height tests, and all fresh relations at \(3,5,7\). Drop adjacent pairs with no common middle state in some modulus, retain matrices having both a predecessor and a successor, and restrict each relation to states supported by the retained neighboring pairs in its modulus. Finally restart the 30-round single-modulus rule for 11 and then 13.

The matrix counts in order, including the initial count, are
\[
          3137,\ 1461,\ 843,\ 666,\ 643,\ 375,\ 353,\ 20,\ 12,\ 0 .
\]
Each single-modulus round costs at most one neighbor on each side, and each paired round costs at most two (in fact the independent audit in `evidence/review-cp232-draft/` proves that each paired `stitch` round consumes only **one** edge on each side, giving a worst-case cap radius of \(8\cdot30+25=265\), and logs exact convergence in **37 rounds** — 36 active pruning rounds plus one fixed-point check — so even 75 usable edges / 78 consecutive rough dates already suffice). Indeed a genuine middle edge and its neighbors give their actual relations and compatible permutations until the corresponding margins are consumed. Restarting the relations only relaxes the tests. Conservatively, a radius \(8\cdot30+2\cdot25=290\) suffices, and there are 597 usable edges (more than 581 even discarding the last four dates) in the 600-term word. This contradicts the empty final set.

For a large starting integer \(m\), set \(X=(2m)^{1/16}\). Either a term in the window exceeds \(2m\), or one has a prime factor \(p\le X\), giving \(\sigma(a)\ge a+a/p\) at that date. Thus \(\sigma^{600}(m)\ge m+m^{15/16}/2\). Each such block increases the sixteenth root by an absolute positive amount by the mean value theorem on \([m,2m]\) or by doubling. The entry time to this large range is bounded uniformly by strict integer increase. Monotonicity between blocks proves the asserted degree. This does not itself give a positive exponential growth rate.

## 14. Replay record, exceptions and handoff

From the problem directory, CPython 3.12.13 with SymPy 1.14.0, assertions enabled. Both commands below exited 0. The script is read-only. The file SHA-256 at replay was `a70ca4284b7fe5c1d2365f1931457196330772aaf16c706d4620c4acd09542ee`. The first enumeration imports the unchanged cp158 `rough_words.py` (SHA-256 `2c2fed3b5bccca34820defc3919b0ecaf82d7402801110da55b2e079ba506258`). The second implements its own matrix generation, modular joins, height arithmetic and pruning, without that import. Both are solo replays of the same mathematical constraints. They do not replace an independent paper audit or formal verification.

~~~powershell
computation\.venv\Scripts\python.exe -B research\notes\cp232_draft\check_width2.py
computation\.venv\Scripts\python.exe -B research\notes\cp232_draft\check_width2.py --columns
~~~

~~~text
exact controls OK
sieve 300000 {0: 180162, 1: 113379, 2: 6288, 3: 109, 4: 45, 5: 11, 6: 4, 7: 1} four even starts [6]
prime packets plus one [(5, 3, 31)]
orders, square cases, cancellations and pure-return controls OK
degree 16, row enumeration [3137, 1461, 843, 666, 643, 375, 353, 20, 12, 0]
column enumeration and forward residue joins [3137, 1461, 843, 666, 643, 375, 353]
degree 16, independent column replay [3137, 1461, 843, 666, 643, 375, 353, 20, 12, 0]
~~~

The column replay distributes each full target exponent over permitted source rows by multisets, maintaining lexicographic order only on still-tied row prefixes. It discards a prefix if there are too few remaining copies to give an odd entry to every row still missing one. It tests ordered columns only after completing the rows. It uses full exponents, forward Horner evaluation of the packet polynomials and exact fractions. The row replay uses inverse polynomial tables and cleared integer inequalities. Both test compatible consecutive matrices at all permitted identifications of equal-exponent labels. For each paired round, a genuine neighboring pair intersects in each modulus, and its genuine center endpoint remains supported after restriction. This is why the counts certify a finite exclusion even though different primes used as moduli do not have to choose a common witness.

### Exceptions and limits of the computations

* The divisor-sum and distinct-factor sieve is exhaustive for \(2\le n\le300000\) with runs truncated at the upper boundary. The sole seven-date start there is \(2,3,4,7,8,15,24\), followed by \(60\). Thus any universal maximum would be at least seven. The sole four-even word is \(6,12,28,56\), followed by 120. The pure exceptional even exponents 3 and 5 give the two paths in Lemma 5. These are exceptions to shorter proposed local exclusions.
* The odd-base square packet \(3^4\to11^2\) is retained, with \(81,121,133,160,378\). The proper-power length-three exception has base 18, outside the odd-prime domain. The exceptional Mersenne half-square is \(7\), giving \(343,400,961,993,1328,2604\). The quadratic shifted-square exception \(p=5\) gives 31, including the collision \(400\to961\). Testing odd primes \(3\le p\le200000\), prime lengths \(3\le d<60\), and \(U_d(p)<2^{64}\) found only \((p,d,U)=(5,3,31)\) for the prime-packet plus square-odd-part test. Uniqueness beyond this search is proved here only at \(d=3\).
* Other controls include \(22,36,91,112,248,480\), \(94,144,403,448,1016,1920\), and \(2\cdot313^2\to3^2\cdot181^2\to13\cdot F(181)\). The latter rules out dismissing a merged square solely because it contains 3. Two trial endpoints, 504 and 2040, were corrected to 480 and 1920 by recomputing the inclusive sums. The replay checks every transition and first wide endpoint in the saved words.
* The auxiliary loops check odd Mersenne indices below 64, odd primes below 2000 at odd lengths through 25 subject to the 64-bit bound, the cancellation (C) also at odd indices 3 through 23 for \(p<100\), and the two positive-exponent identities in (H) at odd primes \(T<500,\ 1\le c,d\le12\) satisfying the coded parity conditions. These are falsification checks only. The two matrix enumerations are exhaustive for their stated finite relaxations.

### Formalization priorities and remaining problem

1. **Elementary integer targets.** Lemmas 1–4, the odd-length order rule, Lemma 8, and the cancellations and height comparisons in §§7–9 can be translated directly into arithmetic statements. Lemmas 5–6, Theorems 7 and 9, and Lemmas 10–14 require the specified square and cubic-length inputs, including Ljunggren's \(3x^2+1=4y^n\) exclusion where used. Record those dependencies explicitly. No conjunction with a conditional estimate is required.
2. **Counting targets.** The assertions of §§7–10 before the conditional corollary are unconditional production of exceptional triples. Theorems 19 and 20 use classical Diophantine inputs. Theorem 20 also needs the uniform Pell result of cp216. Review especially the split immediately before an odd nonsquare, the exceptional unary Mersenne path, the shift from a known odd part to an entire even date, and the fixed margins in §12.5.
3. **Finite certificate.** For §13 the existing cp158 single-edge radius argument needs an additional adjacency relation. A verified certificate must check the initial matrix coverage, all arithmetic filters, the two-stage height test and every pruning step. The two scripts' modes already agree but do not establish a kernel verdict.
4. **Open.** The remaining task is to exclude the two high-quality alternatives of §12 on one actual narrow orbit, or find a mechanism not requiring pointwise radical estimates. A sequence of unrelated high-quality triples would not construct such an orbit. Theorem 20 supplies no numerical run length. The unconditional degree-sixteen estimate does not answer the arbitrary-parity width question, the exponential-growth question, or either polarity of #410. The verbatim original draft remains preserved in `research/notes/cp232_draft/`; canonical `cp232` seals the independently audited paper and computational results (replay wrapper `research/experiments/cp232/replay.py`, zero new Lean/Comparator acceptances in `cp232`), while formal Lean 4.33.1 and protected Comparator verification belong to `cp233`.
