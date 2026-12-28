# Positive-direction checks and the next chronological question

Solo Solver work, 9 December 2026. The operator asked whether recent work favored disproof and which direction looked more promising. The response acknowledged that the recent estimates had mainly pursued upper bounds, while neither polarity has a demonstrated lead. This pass began testing positive-growth mechanisms. It produces controls and a precise remaining question, not a new lower-growth theorem.

## 1. What would suffice for a proof

For a fixed seed, let \(N_p(T)=\#\{0\le t<T:p\mid a_t\}\). The actual gain of an occupied \(p^e\) satisfies

\[
 \log(1+1/p)\le \log(\sigma(p^e)/p^e)
                  \le\log(p/(p-1)).
\]

For every finite prime cutoff \(Y\),

\[
 \frac{\log a_T-\log a_0}{T}
       \ge\sum_{p\le Y}\log(1+1/p)\frac{N_p(T)}T.
 \tag{1}
\]

One sufficient positive route would establish, on every fixed seed, lower occupation densities \(\delta_p\) with
\(\liminf_T N_p(T)/T\ge\delta_p\) and
\(\sum_p\delta_p\log(1+1/p)=\infty\). Apply (1) at a fixed finite cutoff before passing to the time limit, then enlarge the cutoff. This is only a sufficient condition. No such density sequence has been proved here, and recurrence of each prime by itself gives no positive density.

The older cp057 theorem (local archive) gives positive lower density of dates with at least two primes outside each fixed finite set. Its conclusion counts labels without bounding their sizes. It cannot be substituted into (1) as a weighted occupation bound.

## 2. A saturated small-prime core can disappear in one update

Fix \(Y\ge2\) and a prime \(\ell>Y\), and take the actual starting integer

\[
                    n_\ell=\prod_{p\le Y}p^{\ell-1}.
\]

Every prime factor \(q\) of \(\sigma(n_\ell)\) divides some \(\Phi_\ell(p)\). The ramified factor \(q=\ell\) is impossible because \(2\le p<\ell\), while \(\Phi_\ell(p)\equiv(p-1)^{\ell-1}\equiv1\pmod\ell\). Every other factor has order \(\ell\) for base \(p\). Thus \(q\equiv1\pmod\ell\), and, since \(\ell\) is odd, \(q\ge2\ell+1\).

Consequently every prime at most \(Y\) disappears at once, even though all were present initially at arbitrarily high full exponents. This is a specialization of the prime-clock order mechanism already used in cp102 (local archive).

Write \(G(m)=\log(\sigma(m)/m)\) and \(\vartheta(Y)=\sum_{p\le Y}\log p\). For fixed \(Y\),

\[
 G(n_\ell)\longrightarrow\sum_{p\le Y}\log\frac p{p-1},\qquad
 G(\sigma(n_\ell))\le\frac{\vartheta(Y)}{2\log(2\ell+1)}\longrightarrow0.
 \tag{2}
\]

Indeed \(\log\sigma(n_\ell)\le\ell\vartheta(Y)\), and its number of distinct prime factors is at most this height divided by \(\log(2\ell+1)\). Each contributes at most \(1/(2\ell)\) to the next log gain. Since the prime Euler product diverges, an arbitrarily large gain can be followed by an arbitrarily small gain, with a different starting integer chosen for each test. This rules out uniform one-step preservation of a small-prime core or of a large gain. It does not establish a slow orbit from one fixed seed.

The exact replay includes \(Y=11,\ell=13\). Its consecutive gains are approximately 1.571093993795 and 0.001037830675. All merged exponents in the intermediate integer are retained. Certificate (local archive)

## 3. Support count alone cannot force two-step growth

For every fixed integer \(N\ge1\) and every \(\epsilon>0\), there is an odd square
\(n=p_1^2\cdots p_N^2\), with distinct primes \(p_i\), such that

\[
                    \log\frac{\sigma^2(n)}n<\epsilon.
 \tag{3}
\]

Here \(\sigma^2\) denotes composition. This is a paper consequence of the classical least-prime-in-progression bound, used as a control against an occupation argument based only on the number of distinct source primes. No novelty claim is made.

Choose \(Y>\max(N,5)\), and a prime \(Y<r\le2Y\). Put
\(Q=12r\prod_{5\le q\le Y}q\), the product being over primes. For each \(i=1,\ldots,N\), CRT defines a reduced residue class by

\[
 p_i\equiv5\pmod {12},\qquad
 p_i\equiv1\pmod q\ (5\le q\le Y),\qquad
 p_i\equiv i\pmod r.
\]

Linnik's theorem supplies a prime in each class with \(p_i\le C Q^L\), for absolute constants. The different nonzero residues modulo \(r\) make the primes distinct. The congruences exclude every prime at most \(Y\), so \(p_i>Y\). Chebyshev's bound \(\vartheta(Y)=O(Y)\) gives \(\log p_i=O(Y)\), uniformly in \(i,N\le Y\). [Linnik's theorem, as stated in Xylouris's primary paper, p. 65](https://www.impan.pl/shop/publication/transaction/download/product/83078#page=1)

For every \(q\le Y\), the polynomial \(p_i^2+p_i+1\) is nonzero modulo \(q\). At 2 it is odd, at 3 the residue \(p_i=2\) gives 1, and at every larger such prime \(p_i=1\) gives 3. Therefore all prime factors of \(\sigma(n)\) exceed \(Y\), and

\[
 G(n)\le\frac{N}{Y-1},\qquad
 \log\sigma(n)=O(NY),\qquad
 G(\sigma(n))\ll\frac{N}{\log Y}.
\]

Let \(Y\) grow with \(N,\epsilon\) fixed to prove (3). The polynomial height bound in Linnik's theorem matters. Dirichlet's existence statement alone would not justify the displayed bound for \(\log\sigma(n)\).

Thus even arbitrarily large prescribed finite support cannot supply a positive lower bound for the first two-step log gain over all starting states. The fixed starting integer changes with the requested accuracy, so (3) has neither of the original asymptotic polarity conclusions.

## 4. An odd square can keep the same support count

The proposed shortcut that every square-to-square update must increase the number of distinct prime factors is false. Orges Leka's public example has

\[
 3^2 5^2 25073^2=141447449025
       \quad\longmapsto\quad
 13^2 31^2 1249^2=253358202409.
\]

The independent replay checks the complete source packets
\(\sigma(3^2)=13\), \(\sigma(5^2)=31\), and
\(\sigma(25073^2)=13\cdot31\cdot1249^2\). The first two suppliers provide exactly the extra copies that make the whole successor a square. Both states have three distinct prime factors and every full exponent is two. [Original example and attribution](https://mathoverflow.net/questions/375261/does-there-exist-a-natural-number-m-such-that-sigmak2m12-is-an-o) · Exact replay (local archive)

This is a finite control, not an indefinitely repeating square orbit. The public discussion offers no proof excluding an infinite odd-square orbit. Such an exclusion must not be treated as an established preliminary to #410.

## 5. The next positive question

A useful next test is a chronological recovery bound after small-prime occupation drops. It must either show sufficiently frequent return of reciprocal-prime weight, or show that persistent failures already force the desired log-height growth. A recovery window may depend on current height, provided its boundary loss can be controlled in the fixed-seed Cesaro mean. No such estimate is proved here.

Before pursuing it, retrieve the exact cp057 short-interval forcing statement and the cp102 common-clock and clock-pattern obstructions. Their support, clock and uniformity hypotheses must be retained. The controls above show why one-step monotonicity and raw support cardinality cannot replace that chronological argument.

Verification scope is solo paper checking of (1)–(3), exact integer/primality replay for the finite examples, and 512-bit Arb enclosures for their gains. The construction in §3 uses Linnik's theorem and is not separately formalized. No new positive asymptotic lower bound, complete candidate, or protected acceptance was obtained during this pass.
