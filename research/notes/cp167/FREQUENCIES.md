# Counting sixth-power dates by terminal frequencies

Solo Solver, 13 December 2026. Paper proof with a locally compiled Lean lemma and the cp166 finite certificate (local archive). No original-target acceptance.

## 1. Change in the mathematical conclusion

For a fixed \(n\ge2\) put \(a_0=n,\ a_{t+1}=\sigma(a_t),\ L_t=\log a_t,\ e_{t,p}=v_p(a_t)\). All logarithms are natural. Count dates once even when several primes have high exponents. Then for all sufficiently large \(T\)
\[
 \boxed{\quad \#\{0\le t\le T:\exists p,\ p^6\mid a_t\}
     \ \gg\ (\log L_T)^2\ \gg\ (\log\log T)^2 .\quad}           \tag{1}
\]
Also
\[
       \sum_{0\le t\le T}\sum_{p:e_{t,p}\ge6} e_{t,p}\gg L_T .      \tag{2}
\]
The constants can be absolute with the starting threshold depending on the seed. In each sufficiently high complete band \(U\le L_t<2U\) there are \(\gg\log U\) such dates, without any assumption on how long crossing the band takes. These estimates strengthen cp166 (local archive) and the conditional clean-band count in [cp063](../cp063/clean-bands.md). The earlier argument allowed a term proportional to elapsed time, and counted any failure of the rough \(\{2,4\}\) condition. Here every date counted really contains a sixth power.

The more informative estimate is (3) below. A huge power arriving from one supplier costs one incidence in the relevant column, regardless of its exponent. A recipient repeatedly hit by many suppliers can still incur a large cost. Thus neither (1) nor (2) controls the time average of logarithmic gain in the direction required by either polarity of #410.

### Window quantities

Fix dates \(0\le S<T\). Source dates are \(S,\ldots,T-1\), receipt dates \(S+1,\ldots,T\). Call an occupied prime low at exponent 1 through 5, high at exponent at least 6. All exponents are the actual merged ones. Let \(W_t=\omega(a_t)\). Put
\[
 I_{t,q}={\bf1}_{e_{t,q}\ge6}
    \#\{p:1\le e_{t-1,p}\le5,\ q\mid\sigma(p^{e_{t-1,p}})\},
\quad J=\max_q\sum_{S<t\le T}I_{t,q},
\quad K=\sum_{S<t\le T}\#\{q:I_{t,q}>0\}.
\]
Take the maximum as zero when there are no payments. \(J\) uses a **single** target label for the whole sum, and only distinct sources within an update. \(K\) counts dated high recipients having at least one low supplier. Let \(G_{\rm lo}\) and \(G_{\rm hi}\) be the sums of the actual gains \(g(p,e)=\log(\sigma(p^e)/p^e)\) over low and high source occurrences. We prove
\[
 G_{\rm lo}\ll 1+W_T+K+J,\qquad
 L_T-L_S=G_{\rm lo}+G_{\rm hi}.                                 \tag{3}
\]
The constant is absolute. The proof of the first inequality even allows external multipliers with \(\sigma(a_t)\mid a_{t+1}\). The second identity needs exact iteration.

## 2. A finite frequency inequality

Use a finite collection of active labels together with possible children. Choose integer reference exponents \(1\le b_p\le E\), and a nonnegative integer matrix \(A_{pq}\). Only finite rows are needed. Suppose every nonempty finite subset \(U\) closed under its positive edges has a \(q\in U\) with
\[
                         \sum_{p\in U} A_{pq}>b_q .
\]
For full packet valuations \(A_{pq}=v_q(\sigma(p^{b_p}))\) this follows immediately by multiplying the packets, since the product is strictly larger than \(\prod_{p\in U}p^{b_p}\). It remains true after clipping each entry at \(E+1\). Indeed, an overloaded column stays overloaded and closure is unchanged.

Let \(0\le R_p\le N_p\) be integer counts of finite support. Assume
\[
 \begin{split}
 A_{pq}>0&\ \Longrightarrow\ R_p\le N_q,\\
 \sum_p R_p A_{pq}&\le b_qN_q+F
 \end{split}                                                       \tag{4}
\]
for a common integer \(F\ge0\). With \(M=\max_p N_p\),
\[
              M\le (E+1)\sum_p(N_p-R_p)+F .                        \tag{5}
\]

**Proof.** For each integer \(k\ge0\) with \((E+1)k+F<M\), set \(j=M-k\). Some \(p\) must have \(R_p<j\le N_p\). Otherwise \(U=\{p:N_p\ge j\}\) is nonempty, finite and closed by (4), since every member has \(R_p\ge j\). An overloaded column gives
\[
                 (M-k)(b_q+1)\le b_q M+F ,
\]
contrary to \(M>(E+1)k+F\). The distinct levels \(j\) use at most \(\sum_p(N_p-R_p)\) integer places, proving (5). Only labels with \(N_p\ge M-k\) can pay for that level.

For example, on any finite sigma-divisibility word where every present prime has an assigned exponent at most \(E\) fixed by its label, take \(N_p\) all occurrences including the terminal date, \(R_p\) the occurrences excluding it, and \(F=0\). Then each prime occurs at most \((E+1)W_T\) times, regardless of width variation, cycles, imports, or length. In fact all the indicated top frequencies occur at the terminal date. The same proof works for labels augmented by phase modulo \(h\), with the next phase on each edge. One multiplies prime powers separately across phase-labelled vertices. This is a finite-window alternative to following a simple ray and separating finite reachable sets as in K63 (local archive) and [cp063's clean-band proof](../cp063/clean-bands.md). It avoids constants that depend on the reachable set of a prime. Distinct histories at a common date do not get separate copies of a merged block.

Lean (local archive) checks the strict-weight overload test, the existence of each level and (5) assuming the displayed hypotheses. The clipping observation and arithmetic application are separate.

## 3. Reducing the exception cost to \(J\) and \(K\)

**The finite test on low occurrences only.** Write \(V\) for the 291 primes of cp166 §2 (local archive). Let \(P\) count all low occurrences there over source dates. The same certificate gives
\[
         9998 P \le 1012787607 +832504210\, |V|J.                   \tag{6}
\]
Indeed, now choose rows only at low occurrences, all of which are permitted. At a low recipient, the same column proof covers every incoming payment by its actual cost, including when there are other donors. At a high recipient discard the entire cost and allow the maximum loss only if a chosen payment arrives. The source is low, so that loss implies \(I_{t,q}>0\), even for the special rows forcing 64. Summing (1) of cp166 with this change gives (6) since each fixed \(q\in V\) takes such losses on at most \(J\) dates. This use of a subset of the sources is why (6) does not charge high primes merely for being present.

**Static exponents on part of the flow.** Use labels \(2,3,5\) and primes congruent to 1 modulo 3 or 5. Call this set \(D\). Every factor of \(\sigma(p^2)\) or \(\sigma(p^4)\) lies in \(D\) by the multiplicative order test, for **every** prime \(p\). On \(D\) outside \(2,3,5\), assign
\[
 b_p=4\text{ if } p\equiv1\bmod 3\text{ only},\qquad
 b_p=2\text{ if } p\equiv1\bmod 5\text{ only}.
\]
At the remaining labels of \(D\) assign \(b_p=4\) as a reference but select no source occurrences. At a label subject to one of the two displayed rules select exactly the source occurrences of full exponent \(b_p\). Let \(R_p\) count the selected occurrences and \(N_p\) count all low occurrences on \([S,T]\) at this label plus all receipt dates with \(I_{t,p}>0\). The two kinds are disjoint. Use the static valuations clipped at 5 and \(E=4\).

Let \(B_0\) count unselected **low** source occurrences in \(D\). Each is at 2, 3, 5, or sends at least one copy to one of those three. Indeed an odd exponent at an odd prime sends 2. Exponent 2 or 4 at a wrong congruence type sends respectively 3 or 5, including the double congruence. Thus
\[
       B_0\le P+5(P+3)+3J,\qquad
       \sum_{p\in D}(N_p-R_p)\le W_T+K+B_0 .
\]
The extra 3 allows final low recipients. At high recipients the count is by suppliers and each costs at most one in this first test. The same argument bounds **all** odd low source occurrences, including outside \(D\), by \(P+5(P+1)+J\).

Each selected occurrence at \(p\) forces every indicated \(q\) at the next date, counted in \(N_q\) whether low or high. This gives the first part of (4). At a low recipient with assigned exponent actually selected, the sum of incoming marked copies is at most \(b_q\). Unselected low occurrences and the terminal date can use at most five each. At a high \(q\) each distinct contributing supplier costs at most five by clipping. Consequently (4) holds with \(F=5(B_0+W_T+J)\), a bound on excess for **one** fixed column. By (5) and (6),
\[
                   M\ll 1+W_T+K+J .                               \tag{7}
\]

One cannot simply set \(F=0\). The control (local archive) uses \(a_0=(191\cdot1451\cdot2381\cdot3911\cdot4241\cdot5171)^2\). All six selected primes send one copy each to 31. This label is absent initially and has actual exponent six on the next date, so its one counted occurrence cannot cover all copies at reference cost four.

## 4. Recovering total log gain

For \(d=3,5\) let \(r_{p,d}\) count source occurrences of exponent \(d-1\) at **any** prime. Since the packet \(\Phi_d(p)\) is fixed and has at least one child, \(r_{p,d}\le M\). Every child belongs to \(D\). For each such \(q\),
\[
                  \sum_{p:q\mid\Phi_d(p)} r_{p,d}\le 5M+J,         \tag{8}
\]
using all low copies at low recipients and distinct suppliers at high ones.

Here is the normalized version of the restricted collision sieve (local archive) needed here. For finitely supported \(0\le f_p\le1\) with \(\sum_{p:q\mid\Phi_d(p)} f_p\le1\) for every prime \(q\), one has
\[
                           \sum_p f_p/p=O_d(1).                    \tag{9}
\]
The summation is over primes. On \(X<p\le2X\), put \(z=X^{1/320}\). The total weight of sources with a divisor \(q\le z,\ q\equiv1\bmod d\) of their packet is at most \(z\), by summing the column bounds. The rest avoid the zero class at all primes up to \(z\), as well as the \(d-1\) nonidentity \(d\)-th roots at each such progression prime. The count of these integers is \(O_d(X/(\log X)^2)\).

For completeness, the last sieve step follows as below. It uses the standard upper bound sieve principle, also available in [Ford, Theorem 2.4](https://ford126.web.illinois.edu/sieve2023.pdf#page=18). Write \(g(q)=\rho(q)/q\) with \(\rho(q)\) the number of excluded classes at \(q\), \(h(q)=g(q)/(1-g(q))\), extended multiplicatively on squarefree numbers. Here \(0<g(q)<1\) since the extra classes occur only at \(q>d\). Use divisors of the product of the primes up to \(z\), put \(D_0=X^{1/8}\), \(G=\sum_{m\le D_0} h(m)\) on those divisors. Define
\[
   \lambda_a=\frac{\mu(a)h(a)}{g(a)G}
        \sum_{\substack{l\le D_0/a\\(l,a)=1}}h(l)
\]
on the same divisor set with \(a\le D_0\), zero otherwise. Then \(\lambda_1=1\) and \(|\lambda_a|\le1\) by multiplying the inner sum by \(\prod_{q\mid a}(1+h(q))\), which still gives only terms of \(G\). Square the sum of \(\lambda_a\) over \(a\) whose primes all find an excluded class at the integer. This majorizes the survival indicator. By the Chinese remainder theorem its sum over the interval is bounded by
\[
 X\sum_{a,b}\lambda_a\lambda_b g([a,b])+O(D_0^4)= X/G+O(D_0^4).
\]
The error uses \(\rho([a,b])\le ab\). For the main term expand \(1/g((a,b))=\sum_{m\mid(a,b)}1/h(m)\). Then \(\sum_{m\mid a}\lambda_a g(a)=\mu(m)h(m)/G\) for each \(m\le D_0\) in the divisor set, where the sum is over multiples \(a\) of \(m\). This is Möbius cancellation after grouping \(a l\). Hence the quadratic sum equals \(1/G\).

Under the unrestricted probability proportional to \(h(m)\), a prime is included with probability \(g(q)\). The expected \(\log m\) is at most \(5\sum_{q\le z}\log q/q\le10\log z\), using \(\lfloor z/q\rfloor\ge z/(2q)\) in \(\log(\lfloor z\rfloor!)\). Thus \(G\) is at least half the unrestricted product by Markov. By [Williams, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf#page=4) in the fixed reduced progression 1 modulo \(d\), together with ordinary Mertens,
\[
        G^{-1}\ll\prod_{q\le z}(1-g(q))\ll_d (\log z)^{-2}.
\]
Indeed the ordinary excluded class gives exponent one, and the \(d-1\) additional roots on the progression of reciprocal density \(1/(d-1)\) give another one. The errors \(O_d(1/q^2)\) in the logs are summable. Dividing the bounds for both classes of sources by \(X\) and summing dyadically proves (9).

Apply (9) with \(f_p=r_{p,d}/(1+5M+J)\). Since \(g(p,e)\le1/(p-1)\le2/p\) for the logarithmic gain, the two even exponents together cost \(O(1+M+J)\). The odd low occurrences already cost \(O(1+J)\) by §3. This proves (3).

## 5. Consequences for the actual iterates

Let \(H=\sum_{S\le t\le T,p:e_{t,p}\ge6}e_{t,p}\), and \(D_6\) the number of dates in this closed interval with at least one high exponent. Then \(K\le H/6,\ J\le H,\ G_{\rm hi}\le H(\log2)/6\). Alternatively \(K,J\) and the number of high source occurrences are each at most \(D_6\max_{S\le t\le T}W_t\). For \(J\) count distinct donors at the immediately preceding date. Thus
\[
 L_T-L_S\ll 1+W_T+\min\{H,\ D_6\max_{S\le t\le T}W_t\}.            \tag{10}
\]
Always \(\log(W_t!)\le L_t\), so the maximum width through \(T\) is \(O(L_T/\log L_T)\) for large \(L_T\). Taking \(S=0\) proves (2), since \(L_T\to\infty\).

In a complete band take the first and last dates in \([U,2U)\) for log height. Each crossing costs \(O(\log(2+U))=o(U)\), directly from \(\sigma(m)\le m(1+\log m)\) at its source. Thus \(L_T-L_S=U+o(U)\), and (10) gives \(D_6\gg\log U\). Summing over disjoint complete dyadic bands proves (1), since \(a_T\ge n+T\). No temporal density assertion follows.

For another formulation, a block with all exponents at most five starting at a large \(m\) ends at height at most \(\log m(1+O(1/\log\log m))\), by (10) with \(H=0\) and absorption. The cp158 bound (local archive) restarted at \(m\) then forces a sixth power within \(m^{1/14+o(1)}\) updates, uniformly as \(m\to\infty\). This last statement additionally depends on that paper and its finite enumeration. No fixed absolute waiting time from an arbitrary input has been proved.

### Relation to the original polarities

For a fixed seed the endpoint width term is \(o(L_T)\). In (3) a bound \(K+J+G_{\rm hi}=O(T)\) on unbounded endpoints from \(S=0\) would therefore disprove #410. This is only sufficient. In the actual saved prefix \(J\) is already 5810 through 293 updates, concentrated at 2, so bounding it by a universal constant per date is unjustified. The next useful problem is to estimate gain when one column absorbs many low suppliers, rather than charging a full unit to every such supplier. The count of sixth-power dates in (1) permits growth far below what a positive proof needs.

## 6. Replays and limitations

* Finite lemma (local archive) and local record (local archive), Lean 4.33.1. First compilation failed on unused section variables with warnings as errors. Both the unused-slot version and the stronger excess version compiled. No protected submission. Full arithmetic incidence, the sieve and band argument remain paper deductions.
* Interval controls (local archive) and results (local archive). The checker uses the given prime factorizations from the 294-state corpus (local archive) and recomputes every packet and merged column. For the original primality audit see [cp160](../cp160/TWO_STEPS.md). All prefixes, suffixes and windows of lengths 1, 2, 5, 13, 29, 70, 146, 293 updates give 2363 distinct windows. The checker tests the incidence inequalities and all levels using the smallest empirical nonnegative excess. It need not be positive on this sample. The separate 31 example shows why one cannot omit it. At the first diagnostic run an overly broad assertion that every child of every low packet belonged to \(D\) failed. For instance \(67^1\) sends 17 as well as 2. The proof handles odd exponents by their mandatory 2 at odd bases, and uses the all-children assertion only for exponents 2,4. Retain this control when extending the exponent range.
* The finite computation is diagnostic for §§2–5. Only the previous cp166 certificate is needed for (6). The prime progression and upper-bound sieve sources were checked against their original statements. No publication novelty claim.

From the problem directory, final exits zero. Python 3.12.13, standard library.

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp167/intervals.py
wsl.exe -d Ubuntu --exec bash research/scripts/run.sh lake env lean -DwarningAsError=true Research410/Lemmas/CP167Frequency.lean
~~~
