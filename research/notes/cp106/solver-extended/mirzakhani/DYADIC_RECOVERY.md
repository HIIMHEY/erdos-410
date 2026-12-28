# Two-step recovery of an actual binary block

7 December 2026, Singapore. Solver Mirzakhani. Elementary paper proof, with a separate finite replay. The first dated sketch (local archive) preceded the comparison with other lanes.

## Result and scope

Write \(M_k=2^k-1\), \(o(N)=N/2^{v_2(N)}\), and use base-two logarithms throughout sections 1–5. For every \(k\ge2\) and every integer \(\gamma\ge1\), if \(M_k\) is composite, then
\[
             \log o(\sigma(M_k\gamma))\ge\frac{\sqrt{k}}8.                 \tag{1}
\]
The same bound holds when \(M_k\) is prime and divides \(\gamma\). Thus an actual segment whose initial state is \(a_u=2^{k-1}b\) with \(b\) odd and whose terminal state satisfies \(\log o(a_{u+2})<\sqrt{k}/8\) necessarily has
\[
 M_k\text{ prime},\quad M_k\nmid\sigma(b),\quad
 a_{u+2}=2^k\sigma^2(b).
 \tag{2}
\]
In particular the full intermediate exponent at \(M_k\) is one.

There is also a tagged form. In the conserving forward law, start at the occupied block \(2^{k-1}\) at time \(u\). Each edge \(q\to r\) from a full source \(q^E\) has probability \(v_r(\sigma(q^E))\log r/\log\sigma(q^E)\). Let \(P_2\) be the probability of occupying label 2 after two edges. With an arbitrary starting odd cofactor,
\[
          1-P_2\ge\frac1{16\sqrt{k}}
          \quad\text{if }M_k\text{ is composite}.                          \tag{3}
\]
If \(M_k\) is prime, then \(P_2=1\) if its middle exponent is one and \(P_2\le3/4\) otherwise. This accounts for arbitrary mergers from other suppliers. It treats exact lag two. Delayed recovery is a separate question.

## 1. Odd residue from a complete prime-power source

For an odd prime \(q\) write \(q+1=2^a m\) with \(a\ge1\) and \(m\) odd. Set \(\ell(q,E)=\log o(\sigma(q^E))\). At \(E=1\) this is \(\log m\). At an even \(E\) the entire sum is odd and at least \(q^E\). For \(E\ge3\) odd, put \(j=(E+1)/2\) and use
\[
 \sigma(q^E)=(q+1)R,\qquad R=1+q^2+\cdots+q^{2(j-1)}.
\]
Writing \(j=2^v j_0\) with \(j_0\) odd factors \(R\) into an odd geometric sum and \(v\) factors of the form \(q^{2i}+1\), each with exactly one factor of 2. Thus \(2^{v_2(R)}\le j\), while \(R\ge q^{E-1}\). Using \(j\le2^{j-1}\), we obtain
\[
       \ell(q,E)\ge(E-1)\log q-\log j
                   \ge ((E-1)/2)\log q \ge (E/3)\log q.
\]
Consequently for every \(E\ge2\),
\[
              \ell(q,E)\ge(E/3)\log q,\qquad
              \frac{\ell(q,E)}{\log\sigma(q^E)}\ge\frac14.                \tag{4}
\]
For the fraction, \(\sigma(q^E)/q^E<q/(q-1)\le3/2\) and \(\log(3/2)\le E\log q/3\).

## 2. A residue inequality for divisors of \(M_k\)

Suppose \(q\mid M_k\) and \(m>1\). Choose a closest integer \(r\) to \(k/a\), and put \(d=k-ra\). Then \(r\ge1\), \(r-1\le k/a\) and \(|d|\le a/2\), because \(a\le k\). The identity \(2^a m\equiv1\pmod q\), together with \(2^k\equiv1\pmod q\), gives
\[
  m^r\equiv 2^d\pmod q\quad(d\ge0),\qquad
  m^r2^{-d}\equiv 1\pmod q\quad(d<0).
\]
In the first case \(m^r-2^d\ne0\) because \(m>1\) is odd. Its negative magnitude would be less than \(q\), since \(2^d\le 2^{a/2}<q\), so it is at least \(q\). In the second case the product is strictly greater than one. Both imply \(m^r2^{|d|}\ge q+1=2^a m\). Hence
\[
             (r-1)\log m\ge a-|d|\ge a/2,\qquad
             a^2\le 2k\log m.                                           \tag{5}
\]
Since \(\log m\ge1\), it follows that
\[
 \log q<\log(q+1)\le (1+\sqrt{2k})\log m.                                 \tag{6}
\]
This uses neither a bound on the number of factors nor squarefreeness of \(M_k\).

## 3. Summing the escaping mass and accounting for mergers

Let \(u_q=v_q(M_k)\) and \(E_q=v_q(M_k\gamma)\ge u_q\) for \(q\mid M_k\). Apart from primes that are Mersenne with \(E_q=1\), each weight \(u_q\log q\) is bounded by \((1+\sqrt{2k})\ell(q,E_q)\). For \(E_q=1\) this follows from (6). For \(E_q\ge2\) it follows from (4), since \(1+\sqrt{2k}\ge3\).

The exceptional distinct weights together are at most the sum of the prime divisors of \(k\). Indeed, a Mersenne prime has the form \(q=2^d-1\) with \(d\) prime and \(\operatorname{ord}_q(2)=d\). If it divides \(M_k\), then \(d\mid k\) and \(\log q<d\). When \(k\) is prime and \(M_k\) is composite, there are no such factors. When \(k\) is composite, the sum of distinct prime divisors of \(k\) is at most \(k/2+2\). For one prime this follows from divisibility by its square. For two distinct primes \(c,d\), \(c+d\le cd/2+2\) follows from \((c-2)(d-2)\ge0\). Adjoining another prime increases half the product by at least that prime, since the old product is at least 6. For \(k\ge12\) and \(M_k\) composite the remaining weight is therefore at least \(k/2-3\ge k/4\), using \(\log M_k\ge k-1\). At least one defective factor exists for smaller \(k\) as well. Otherwise \(M_k\) is a squarefree product of Mersenne primes. This is impossible for a composite \(k\), as the sum of its distinct prime divisors is at most \(k-1\) (including \(k=4\) directly), making such a product less than \(2^{k-1}\). For prime \(k\), its only possible Mersenne divisor would be \(M_k\) itself.

The sum of all the complete-source odd-mass contributions is \(\log o(\sigma(M_k\gamma))\). Each contribution is nonnegative, and prime factors of \(\gamma\) outside \(M_k\) only add to the sum. For \(k\ge12\) the lower bound is at least \((k/4)/(1+\sqrt{2k})\ge\sqrt{k}/8\). For \(2\le k<12\) a defective factor contributes a positive odd factor and hence at least \(\log3>\sqrt{k}/8\). This proves (1). A merged prime \(M_k\) itself contributes at least \((2/3)\log M_k\ge\sqrt{k}/8\) by (4). Taking \(\gamma=\sigma(b)\) gives (2) by multiplicativity with the now unmerged prime.

For the tagged claim, write the exact probability
\[
    1-P_2=\sum_{q\mid M_k}
         \frac{u_q\log q}{\log M_k}
         \frac{\ell(q,E_q)}{\log\sigma(q^{E_q})}.
\]
When \(E_q=1\) at a non-Mersenne label the right factor is \(\log m/(a+\log m)\ge 1/(1+\sqrt{2k})\) by (5). When \(E_q\ge2\) it is at least \(1/4\). For \(k\ge12\) sum over the remaining weight at least \(k/4\) to get \(1/(8\sqrt{k})\). For \(k<12\) a defective prime gives a right factor at least \(1/6\) and an initial normalized weight larger than \(3/(2k)\) since \(q\ge3\). The resulting \(1/(4k)\) is at least \(1/(16\sqrt{k})\). If \(M_k\) is prime, the first edge is deterministic and (4) controls its merged case. The lag-two estimate is rigorous for the actual complete exponent, even when \(E_q\) is much larger than \(u_q\).

Two restricted variants clarify the arithmetic.

- If every downward recipient in the middle state is 2, then a non-Mersenne odd prime \(q\) has even full exponent. Otherwise its complete sum contains \(q+1\), which has an odd prime divisor smaller than \(q\). Thus every defective contribution is at least a third of its initial logarithmic weight in (1), and at least a quarter of that normalized weight in (3). For \(k\ge12\) and composite \(M_k\), the respective bounds improve to \(k/12\) and \(1/16\). No occurrence of this premise is asserted.
- For even \(k=2j\) the factor \(2^j+1\) gives a direct stronger whole-state estimate \(\log o(\sigma(M_k\gamma))\ge k/2-O(k/\log k)\), uniformly in \(\gamma\). Any odd \(q\mid 2^j+1\) has even order of 2 modulo \(q\), so \(q\not\equiv7\bmod8\) by the supplementary law for 2. Thus \(v_2(q+1)\le2\) and \(\ell(q,E)\ge E(\log q-2)\). For \(f=v_q(2^j+1)\), lifting along the order of 2 gives \(f\log q\le q-1+\log k\). To see this, bound \(v_q(2^{\operatorname{ord}_q(2)}-1)\) by the size of this power and add \(v_q(k)\). Summing \(f\log q\) over \(q\le Q=k^{1/3}\) costs \(O(Q^2+Q\log k)\). Over \(q>Q\), \(\ell(q,E_q)\ge(1-2/\log Q)f\log q\). The product of all these prime powers before splitting off \(q\le Q\) is \(2^j+1\). This proves the estimate. Cp032 had already used the same residue and lifting mechanism for the even-clock tagged export \(1/2-o(1)\).

## 4. Consequence on a single orbit

Fix an integer \(B\ge1\). Write \(R=\lceil B/2\rceil\) for the number of odd integers up to \(B\), \(D_B=1+\lfloor4\log B\rfloor\), and \(J=R(RD_B+1)+2\). No \(J\) states at consecutive two-spaced dates can all have odd parts at most \(B\) if the starting state is \(2^{k_0-1}b_0\) with
\[
              k_0>\max(64(\log B)^2,RD_B+1).
\]
Inductively each pair of adjacent sampled states forces (2), since the clock is increasing and the terminal odd part is at most \(B\). Write \(k_i=1+v_2(a_{u+2i})\), \(b_i=o(a_{u+2i})\). Then \(M_{k_i}\) is prime for \(i\le J-2\), so \(k_i\) is prime, and
\[
 b_{i+1}=o(\sigma^2(b_i)),\qquad
 k_{i+1}=k_i+1+v_2(\sigma^2(b_i)).
\]
Each increment lies in \([1,D_B]\) because \(\sigma^2(b_i)\le b_i^4\). Among the first \(R+1\) values of \(b_i\), two repeat at \(s<s+h\le R\). Iterating the deterministic map through the rest of the window shows \(k_{s+jh}=k_s+jD\), with \(1\le D\le hD_B\). Among \(j=0,\ldots,D\) one clock is divisible by \(D+1\), because \(D\equiv-1\bmod(D+1)\). Its index is at most \(R+R^2D_B=J-2\). Its value exceeds \(D+1\), so it is composite. This proves the claim, including the arithmetic-progression small-prime exception by the strict lower bound on \(k_0\).

A strictly increasing fixed-seed orbit eventually exceeds all the finitely many \(2^{k-1}b\) with both \(k\) below this threshold and \(b\le B\). Thus on either parity every sufficiently late block of \(J\) sampled states contains an odd part greater than \(B\). The intermediate terms between sampled dates were unrestricted. This eventual bounded-gap statement is compatible with large odd parts supplied by a small number of large primes.

## 5. Why this does not decide the fixed-seed growth target

Take changing starts \(a_0=2^{2p-1}\) where \(p>3\) ranges through primes. Now \(k=2p\) and \(M_{2p}\) is composite. Its only prime factor with order less than \(p\) is 3, from order 2. It occurs exactly once, since \(4^p-1\equiv3p\bmod9\). All other factors \(q\) have order \(p\) or \(2p\), so \(q\ge 2p+1\). Their count is at most \(2p/\log(2p+1)\) by their product bound. Put \(I(n)=\sigma(n)/n\). The first ratio tends to 2, while \(I(M_{2p})\to4/3\), because the total log gains from \(q\ne3\) are \(O(1/\log p)\) by \(I(q^e)\le1+1/(q-1)\). Thus the linear odd-mass export at even \(k\) can occur in uniformly bounded-gain two-step words. These are genuine words from changing seeds. The reciprocal-factor estimate is the same elementary mechanism as the prime-index estimate of Erdős, Kiss and Pomerance, §1. [On prime divisors of Mersenne numbers](https://math.dartmouth.edu/~carlp/PDF/paper80.pdf#page=1)

The new bound classifies one way the full binary block is recovered and quantifies leakage if that relay fails. It does not rule out later recovery by the odd descendants, force near-pure binary endpoints, or turn odd mass into unbounded recurring Euler gain. No fixed seed with bounded growth at arbitrarily late dates was produced. There is no complete proof candidate or formal acceptance.

## 6. Comparison and verification

- The cp032 renewal analysis (local archive) already gives an even-clock tagged escape approaching one half, using the same residue law and full merged valuations. It records actual seed-2 values \(8\to15\to24\to60\) where two-step tag escape fully returns by lag three. That fixture rules out declaring the lag-two leakage permanent.
- Cp092 (local archive) links an eventual binary-only downward restriction to unbounded binary valuations and infinitely many distinct Mersenne feeders. It does not force a large binary block to return after two steps. Cp093's independent cap review (local archive) already proves that a binary packet supported on distinct Mersenne primes must be prime. That is the zero-leakage case, used with odd exponent caps. The general quantitative bound above allows arbitrary exponents and arbitrary complete co-suppliers. Cp095 (local archive) develops a different Mersenne product obstruction for odd-source packets of controlled even degree. Cp100 (local archive) counts higher-exponent reset or failure dates without pricing fresh gain.
- Euler's cofactor theorem (local archive) already has the prime-carrier update and cycle obstruction, adapted from cp026. Its windows require a small cofactor outside the chosen carrier at every date but allow changes of carrier base and comparably short excursions. Here the bounds are local to binary starts and two-spaced endpoints, with an exponential-in-square-root threshold and no intermediate cap. Euler's merger fixtures (local archive) explain why a chosen recipient factor cannot be treated as unmerged. The argument above uses the merged exponent first, and proves noncollision only under the stated terminal bound.
- Ramanujan's rough-clock analysis (local archive) estimates prime spacing and full valuations under a hypothesized floor for the least prime factor of every clock. It rules out some rough scales by a different mechanism. No such floor or uniform geometric-growth hypothesis enters (1)–(3).
- The valuation formulas and qualitative equality case also have published antecedents. The general comparison \(v_2(\sigma(N))\le\lceil\log_2 N\rceil\), with equality precisely for squarefree products of Mersenne primes, appears in Theorem 1.3 below. The local novelty assessment is limited to the consulted sources. [Arithmetic properties of the sum of divisors](https://arxiv.org/abs/2007.03088)

The small \(k\) cases and merger examples have a separate exact replay. The argument, including the finite-state cycle, is paper-level. No Lean compiler or independent verifier was invoked for this auxiliary result.

## Exact finite replay

Run this command from the directory containing the proof and script.

~~~powershell
& '<checkout>/computation/.venv/Scripts/python.exe' -I ./check_dyadic_recovery.py 64
~~~

Python 3.12.13 with SymPy 1.14.0 exited zero. For each \(k=2,\ldots,64\), the replay factors \(M_k\), checks (5) by integer exponentiation at its non-Mersenne factors, and evaluates (1) and (3) on prescribed \(\gamma\) values. The sweep includes small fixed values, each known packet prime raised to powers one through three as a forced co-supplier, and \(\gamma=\sigma(b)\) for all odd \(b\le31\). The tagged probability test uses rational enclosing bounds derived from integer bit lengths of 16th powers. It has 1,768 composite-packet cases, 37 prime-packet mergers and 176 unmerged prime-packet cases. The fixture \(52\to98\to171\) actually merges the binary packet 7 with another copy at the middle state, so the correct middle exponent is two. The source and output may be replayed separately. Script (local archive) · Exact output (local archive)

## Other first-sketch tests

For any fixed finite prime set \(S\) define \(H_S(N)=\sum_{q\in S}v_q(N)\log q\), using natural logs. Split \(N=U V\) into the \(S\)-part and its coprime complement. For every \(p,q\in S\), \(v_q(\sigma(p^e))=O_{p,q}(\log(e+2))\). For \(p=q\) the valuation is zero. For distinct primes the geometric-sum valuation follows by lifting along the multiplicative order of \(p\) modulo \(q\), or from the binary formula in section 1. Summing gives \(H_S(\sigma(U))=O_S(\log(2+\log N))\). Therefore the log mass outside \(S\) in \(\sigma(N)\) is at least \(H_S(N)-O_S(\log(2+\log N))\). This restricts two consecutive almost-\(S\)-smooth values. It does not locate mass among the primes outside \(S\), so it does not give the needed reciprocal occupation.

A different exact conditional statement is that an eventual fixed lag \(a_t\mid a_{t+k}\) for all late \(t\) would prove superexponential growth on that seed. Indeed \(I(M)=\sum_{d\mid M}1/d\) strictly increases under proper divisibility. Thus the integer ratios \(Q_t=a_{t+k}/a_t=\prod_{i=0}^{k-1} I(a_{t+i})\) satisfy \(Q_{t+k}>Q_t\) at all sufficiently late dates. Along one residue class their integer increments give a factorial lower bound, which extends to all dates by monotonicity. The actual dynamics did not supply this divisibility hypothesis.
