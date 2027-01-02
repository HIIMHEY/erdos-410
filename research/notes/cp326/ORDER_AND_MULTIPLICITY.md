# CP326 · Where a large exponent sends its copies

Solo Codex solver work on the inclusive divisor sum. Unconditional paper argument, awaiting independent review. The [application](QUADRATIC_ALTERNATIVE.md) concerns a small prime receiving many copies from quadratic rows. The point here is to retain the multiplicity contributed by **one** donor even when the recipient has many other donors.

## 1. Statement

Let \(p\) be prime, \(d\ge2\), \(U=(p^d-1)/(p-1)\), \(m_q=v_q(U)\), and \(h_q=\operatorname{ord}_q(p)\) for \(q\mid U\). Give \(q\) probability \(m_q\log q/\log U\). This is a probability on distinct prime labels. It weights each by its entire contribution in this packet. All logs are natural, and \(\log^+x=\max(0,\log x)\).

Uniformly in both inputs,
\[
 \mathbb E\left[2\log(d/h_q)+\log^+\frac{h_q^2}{q m_q}\right]
          \le 5\log\log(3d)+O(1).                                      \tag{1}
\]
In particular the expression inside the expectation dominates
\(\log^+(d^2/(q m_q))\). For every fixed \(\epsilon>0\), the log share with \(q m_q<d^{2-\epsilon}\) is \(O(\log\log(3d)/(\epsilon\log d))\). For all sufficiently large \(d\), at least half the packet log size goes simultaneously to
\[
     h_q\ge d/(\log d)^6,\qquad q m_q\ge d^2/(\log d)^{12}.              \tag{2}
\]
Indeed Markov's inequality at \(12\log\log d\) loses at most \(5/12+o(1)\). In an actual divisor sum the full next exponent \(f_q\) is at least \(m_q\), so both lower bounds survive a merger.

The distinction between \(q\) and \(qm_q\) is essential in the proof. For example the packet at \(p=3,d=5\) is \(11^2\). The result allows a single prime to carry a large valuation. It gives no unconditional lower bound \(q\ge d^{2-o(1)}\) for most of the weight.

## 2. Logarithmic loss in passing to the order

Every \(h_q\) divides \(d\). For an odd prime \(q\) with \(h_q\mid k\mid d\), lifting the exponent gives
\[
 m_q\le v_q(p^k-1)+v_q(d/k).
\]
This includes order one since the packet discards the denominator \(p-1\). Fix a prime power \(\ell^j\mid d\) and put \(k=d/\ell^j\). Thus
\[
 \sum_{\substack{q\mid U,\ q\text{ odd}\\ h_q\mid k}}m_q\log q
          \le \log(p^k-1)+j\log\ell\le k\log p+j\log\ell .
\]
Weight by \(\log\ell\) and sum over **all** such prime powers. The weight at each odd \(q\) is exactly \(\log(d/h_q)\). The sum of \(j(\log\ell)^2\) is at most \((\log d)^2\), by summing first at each \(\ell\). At \(q=2\) there is no contribution unless \(p\) is odd and \(d\) even. In that case \(h_2=1\) and \(m_2=v_2(p+1)+v_2(d)-1\), so the numerator cost there is at most \((\log(p+1)+\log d)\log d\). Since \(\log U\ge(d-1)\log p\), these errors are bounded absolutely after normalization. We obtain
\[
             \mathbb E\log(d/h_q)\le
       \frac d{d-1}\sum_{\ell\mid d,\ \ell\ {\rm prime}}\frac{\log\ell}{\ell-1}
              +O(1)\le \log\log(3d)+O(1).                            \tag{3}
\]

For the last inequality, the primes above \(x=\max(2,\log d)\) cost at most \(\log d/(x-1)\). Below \(x\), replacing \(\ell-1\) by \(\ell\) costs an absolutely convergent series. For \(n=\lfloor x\rfloor\), the lower bound \(\log(n!)\ge\sum_{\ell\le n}\lfloor n/\ell\rfloor\log\ell\) gives \(\sum_{\ell\le n}\log\ell/\ell\le\log n+O(1)\). Here \(\sum_{\ell\le n}\log\ell=O(n)\) follows by summing over dyadic intervals, using the primes in \((m,2m]\) dividing \(\binom{2m}m\) for powers of two \(m\). This proof also gives \(\pi(y)\ll y/\log y\) on splitting at \(\sqrt y\).

## 3. The cost of fitting many copies at small primes

Put \(Z=h_q^2/(q m_q)\). On \(Z>1\), \(q<h_q^2\). The multiplicity cancels in the following expectation, while the same multiplicity has already paid for the log size.
\[
 \begin{aligned}
 \mathbb E[Z\,{\bf1}_{Z>1}]
 &\le \frac1{\log U}\sum_{h\mid d}h^2
       \sum_{\substack{q<h^2\\q\equiv1\bmod h}}\frac{\log q}{q}\\
 &\le \frac{2\log d\,(1+\log d)}{(d-1)\log p}\sum_{h\mid d}h
   \ll (1+\log d)^3 .
 \end{aligned}                                                       \tag{4}
\]
For \(h=1\) the sum is empty. Otherwise \(q=1+ih\) with distinct positive \(i<h\). The last estimate uses \(\sum_{h\mid d}h=d\sum_{j\mid d}1/j\le d(1+\log d)\). Jensen applied to \(\log(1+Z{\bf1}_{Z>1})\) gives the remaining \(3\log\log(3d)+O(1)\) in (1). Equations (3) and (4) treat prime and composite \(d\) together.

## 4. Very large bases and the earlier scale description

There is an additional factor when the source base is very large. Write \(s=\max(1,\log p)\). In (4) use \(Z=h_q^2s/(q m_q)\), and restrict to \(q<h^2 s\). The numerator acquires a factor \(s\), with \(s/\log p\le1/\log 2\). At order \(h\) one now sums over \(1\le i<hs\), including \(h=1\) if needed. Thus the right side of (4) becomes
\[
            O\big((1+\log d)(1+\log(d^2 s))^2\big).
\]
The same Jensen argument gives
\[
  \mathbb E\log^+\frac{d^2s}{q m_q}
       \le 3\log\log(3d)+2\log\log(3d^2s)+O(1).
\]
This estimate holds even for \(d\) bounded with \(p\) growing.

On the actual path sampled by log size in [CP210 §§1–2](../cp210/LOG_PROFILE.md), write \(L=\log a_t,\ u=\log p/\log L,\ v=\log(e_p+1)/\log L,\ w=\log s/\log L\). In the stationary limit on a subsequence of zero slope the next coordinates satisfy
\[
                              u'+v'\ge 2v+w\quad\text{almost surely}.   \tag{5}
\]
Indeed \(d,s\ll L\) everywhere, so after division by \(\log L\) the last expectation is uniformly \(o(1)\). On genuine transfers use \(f_q+1\ge m_q\). The reset probability is \(o(1)\), and \(\log L_{t+1}/\log L_t\to1\) by the harmonic sum bound on \(\sigma(a_t)/a_t\). Every strict violation has a positive margin with \(u'\) bounded. Testing such open sets and then taking a countable union proves (5). This also applies with a uniform date on any long band at diverging height.

For example, the two alternating pairs \((u,v)=(1/5,4/5),(4/5,1/5)\), both with \(w=0\), satisfy the unconditional inequalities (1)–(2) of CP210 in both directions. They violate (5) on the first transfer. This is a comparison with those inequalities alone. For a limit satisfying \(u+v=1\) almost surely, stationarity and (5) give \(v\le1/2\) and \(u\ge1/2\) almost surely.

## 5. Copy bound for a later date

Let \(H\le L_t,L_{t+1}<2H,\ J=\log H\), with \(H\) large. Fix \(0<\theta<1/2\) and set
\[
 X=H^\theta,\qquad B=H^{2-2\theta}/J^{18},\qquad
 E_t=\frac1{L_t}\sum_{p e_p\ge B}e_p\log p .
\]
For \(p\le X\) keep the full exponent \(e_p\). If \(p e_p< H/J^3\), their combined count of copies is \(O(H/J^2)\), by summing \(H/(pJ^3)\) over integers through \(X\). Their log size is \(O(H/J)\). Otherwise \(d=e_p+1\ge H^{1-\theta}/J^3\), and \(d\le4H\). Applying (2) with \(J\) as the common logarithm is valid for large \(H\) by (1) at \(12\log J\), since \(5\log\log(3d)\le5\log J+o(1)\). Hence at least half the log size of every such packet reaches
\[
                       q f_q\ge d^2/J^{12}\ge B .
\]
On summing, a target uses at most its actual full column, even when several sources select it. Consequently
\[
 \begin{aligned}
 \sum_{p\le X}e_p\log p &\le O(H/J)+2L_{t+1} E_{t+1},\\
 \sum_{p\le X}e_p &\le O(H/J^2)+2L_{t+1} E_{t+1}/\log R
                    \quad\text{if every occupied }p\le X\text{ is at least }R>1 .
 \end{aligned}                                                       \tag{6}
\]
Empty sums are allowed. The bound on the **number** of copies will matter when non-rising quadratics send one small factor each.

The order calculation is related to [CP135 §1](../cp135/SATURATED_LOW_ESCAPE.md) and the progression sum to [CP137 §1](../cp137/HIGH_ORDER_OUTPUT_GAIN.md). [CP186](../cp186/solver-medium/MEDIUM.md) uses a product of the receiving prime and the full exponent in a filtered estimate on fresh gains. Here (1) concerns the whole log size at a single source and its own valuation. It needs neither a typical-prime assumption nor a restriction on the relative sizes of \(p\) and \(d\).
