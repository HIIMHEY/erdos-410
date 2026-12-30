# Cp287. Linear residence through the critical span

**Theorem.** There are absolute \(C,P_0\) such that for every actual interval \(a_0,\ldots,a_N\) of the inclusive divisor sum with \(a_0>1\), all exponents in \(\{2,4\}\), and all prime factors on all its dates in
\[
                 [P,X],\qquad X=16^{24/59}P^{96/59},\qquad P\ge P_0,
\]
we have \(N\le C(1+\log a_N)\). Neither width nor wiring is restricted. In particular the implied constant is uniform through the endpoint \(96/59\) of [Gemini's cp281 Theorem 2](../cp281/DUAL_SURPLUS_AND_THRESHOLD.md). The extra factor enlarges the interval by a constant in prime size, not by a fixed increment of the exponent.

Solo Codex paper proof. The count budget is from cp281 §§3.1–3.2, and the reciprocal increase on dates without deficits is from [cp276](../cp276_draft/RECIPROCAL.md), checked at cp279 and cp284. The new steps use simultaneous incoming congruences, strict integer separation, and one bound per entire interval of zero budget. No symbolic role assumption is used.

## 1. Dates and counts

Take a nonempty high to low to high chain on one parity as in [cp269 §2](../cp269/TWO_STEP.md). On interior dates, order three forces every factor of a low packet \(F(q)=1+q+q^2\) to have exponent four, since an exponent two would produce 3 on the following date. Order five forces factors of a high packet \(G(p)=1+p+\cdots+p^4\) to have exponent two by the analogous test with 5. In each case the order-one exceptions give the small prime itself and are excluded. Thus all receiving columns are full. Interior high primes are \(1\bmod3\) and not \(1\bmod5\). Low primes are \(2\bmod3\) and \(1\bmod5\).

Concretely, start with the high primes at date 1 if present, otherwise with those at date 2 fed by the nonempty low set at date 1. Tag the high dates \(t=t_0+2i\le N-3\), \(0\le i\le m\). Each has a full incoming quadratic step and two outgoing steps with the next high recipients still tested at their following date. All groups used are nonempty. Short intervals can be absorbed in the constant. This gives \(N\le 2m+6\).

Set \(\ell=\log P,\ \beta=(\log X)/\ell\). Increase \(P_0\) so \(\beta\le407/250<44/27\). All size comparisons with a fixed positive margin below are uniform. A low packet has two or three factors with multiplicity by \(P^2<F(q)<P^4\) and \(X<P^2\). Call these doubles and triples. In a double \(F(q)=rs\) we have \(r<q<s\) after ordering. Each larger endpoint is used this way at most once by [cp286 §1](../cp286/COMPETING_SUPPLIERS.md). A largest receiving high must therefore have a triple supplier, giving the high ceiling \((X^2+X+1)/P^2=P^{2\beta-2+o(1)}\). The same upper bound holds for double inputs. A quartic packet has odd count by reduction modulo 3, at least three factors and at most five, since \(8\beta-8<5.5\). Five factors must all be doubles, since a triple input has size at least \(P^{3/2-o(1)}\). Three factors cannot all be doubles, since \(3(2\beta-2)<4\).

The two-step count, obtained by replacing every low copy by its full list of high outputs, is therefore \(7,8,9\) or \(10\). Denote the respective populations by \(z_i,e_i,h_i,f_i\) and their sum by \(B_i\). Eight copies arrive per receiving high, so
\[
 8(B_{i+1}-B_i)=2f_i+h_i-z_i,\quad
 E_i=2f_{i+1}+h_{i+1}-z_i,\quad
 \sum_{i<m}E_i\le10\max_i B_i.                                      \tag{1}
\]
The last inequality telescopes \(8B_i+2f_i+h_i\).

Here is the needed nonnegativity check including the range of \(\beta\). Call a double rising to a nine or ten selected. A seven or eight is at most \(P^{\beta-1/2+o(1)}\) by one double and two other factors. For a seven write the two double factors \(q\le Q\). Their product exceeds \(P^4/X\), so \(Q>P^{2-\beta/2}\) is selected. If \(q\) is unselected then \(Q>P^{9/2-2\beta-o(1)}\). Both endpoints of \(Q\) exceed \(P^{11-6\beta-o(1)}>X^{3/4}\), using \(11-6\beta>3\beta/4\). Thus both are tens, since every three-factor high is strictly below \(X^{3/4}\).

Let \(v\) count sevens with \(q\) unselected and \(c\) count eights whose double is selected. The selected copies give \(2z_i-v+c\le 2(h_{i+1}+f_{i+1})\) since each double gets exactly two incoming copies. The exceptional \(Q\)'s have both endpoints tens, missing the smallest ten as a larger endpoint, so \(v\le 2(f_{i+1}-\mathbf1_{f_{i+1}>0})\). Adding shows
\[
                      E_i\ge\mathbf1_{f_{i+1}>0}+c/2.                \tag{2}
\]
In particular when \(E_i=0\), the next date has no tens, every double of a seven rises to a nine, and each nine receives a rising double of this type. Indeed \(v=0\), the \(2z_i\) marked copies require at least \(z_i=h_{i+1}\) distinct doubles, and the larger endpoints inject. No eight sends its double up to a nine.

## 2. A deficit inside a zero run

Write \(H=X^{3/4}\) and \(D=X^{2/3}\). Suppose \(E_i=E_{i+1}=0\), \(z_i>0\). A marked double is one fed by a seven at \(i\). All receiving highs at \(i+1,i+2\) are below \(H\). We claim **every marked double has input \(u\le(H-1)/16\)**.

If its smaller endpoint \(r\) is a nine, some other double \(v<r\) rises to \(r\). Modulo \(r\), either \(u-v\) or \(u+v+1\) vanishes. Both inputs are \(11\bmod30\). In the first case \(u-v\) is divisible by \(30r\). In the second \(u+v+1=kr\), with \(k\) odd and \(2\bmod3\). The possibilities below 17 are 5 and 11. Neither works modulo 5 because \(kr\equiv3\bmod5\) and \(r\equiv2,4\bmod5\) as an endpoint of a double. Hence \(u>16r\). Its larger endpoint exceeds \(u^2/r>16u\) and is an integer below \(H\), as required.

If \(r\) is a seven or eight, then \(r^4<H X^2\) by a double below \(H\) at the next step. Thus \(u^2<rH<X^{11/16+3/4}\), which gives \(u/H<X^{-1/32}\). This too suffices for large \(P\).

At least one marked double has smaller endpoint outside the nines, since the smallest nine receives a rising marked double. Choose such a double \(q\), let \(r_0\) be its smaller endpoint, and apply the bound just proved to the **other double copy** of one seven feeding \(q\). This includes repeated copies. We obtain
\[
 r_0>\frac{q^2}{H}>
 \frac{256P^8}{X^2 H^3}(1-1/H)^{-2}=D(1-1/H)^{-2}.                  \tag{3}
\]
The equality uses \(X^{59/12}=256P^8\). In particular \(\log(r_0/D)>2/H\).

While \(E_j=0\) at the current position \(j\), a non-nine above \(D\) reached this way is an eight. There are no tens there by the preceding zero, and a seven satisfies \(p^4<H^2X\), hence \(p<X^{5/8}\). The unique double of the eight has input \(u>p^4/X^2\). Its larger endpoint \(r'\) is below \(H\) and outside the nines by (2), and
\[
                  \log(r'/D)>4\log(p/D).                            \tag{4}
\]
Take \(K=\lceil\log_4(H^2)\rceil\). If \(E_i,\ldots,E_{i+K}\) were all zero, (4) for \(K\) steps starting at \(i+1\) would give a final log excess \(>2H\), impossible below \(H\). It follows that within **any** maximal run of zeros the only possible sevens are among its last \(K=O(\ell)\) steps.

## 3. Charging a run once

There are at most \(10 B_{\max}\) positive \(E_i\)'s by integrality and (1). Discard those steps and the last \(K\) steps of every zero run, or all of any shorter run. This costs \(O((1+B_{\max})\ell)\) steps. The remaining pieces number at most \(1+10B_{\max}\), and have no deficits. It is essential here to count a whole discarded suffix once. Paying for a fresh reciprocal reset on every date of such a suffix would lose an extra factor of \(\ell\).

On any remaining piece \([u,v]\) write \(Z_i=\sum_{p\ {\rm high}}1/p,\ M_i=\sum_{p\ {\rm high}}\log p\). The deficit-free case of [cp281 (2)](../cp281/DUAL_SURPLUS_AND_THRESHOLD.md) at \(\alpha=1\), or [cp276 (2)–(3)](../cp276_draft/RECIPROCAL.md), gives
\[
 v-u\ll\log Z_v-\log Z_u+O(M_v-M_u)
\]
in the precise sense \(c_1(v-u)\le\log Z_v-\log Z_u+c_2(M_v-M_u)\) with absolute positive constants. Indeed for small \(8(M_{i+1}-M_i)\) there is a uniform positive log increase. Otherwise the row AM–GM lower bound for counts at least eight gives \(\log(Z_{i+1}/Z_i)\ge-(M_{i+1}-M_i)\). Since \(X^{-1}\le Z_i\le X\) by nonemptiness and distinctness, each piece costs \(O(\ell+M_v-M_u)\). The \(M\)'s are increasing and \(4M_i\le\log a_N\). Finally \(4 B_{\max}\ell\le\log a_N\). Summation proves the theorem.

## 4. Scope

A uniform absolute constant also works for all smaller spans above the same \(P_0\). Bounded \(P\) could be covered separately by strict integer increase on a finite set. The proof does not require the width to be negligible compared with \(P\). For a fixed exponent larger than \(96/59\), the right side in (3) divided by \(D\) can go to zero. The amplification in (4) is useful only with positive initial excess. Neither the absence of sevens nor this common size range follows from zero slope in the general problem.
