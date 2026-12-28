# Aperiodic changes of the actual matrices. Excluding every fixed linearly recurrent language

**Unconditional paper result, independent audit pending.** This argument uses a different scale of the [shared-label tensor](SHARED.md). It does not require integer weights, fixed parity, or any externally claimed Diophantine estimates.

A letter consists of the ordered full input and output exponents and the complete matrix \(m\) of valuations of the input packets at the output primes. Neighboring letters agree on the middle ordering, so any actual occurrence must use a single numbering of the primes at each date. Fix an infinite word on a **finite** alphabet of such letters, respecting full column sums and having every row nonzero. Assume that every factor (contiguous string) of length k occurs in every factor of length \(\lceil Ck\rceil\), for one fixed C and every k. This is the form of linear recurrence used here, including periodic words. Work with its language and the compact space \(\mathcal X\) of infinite right sequences all of whose factors belong to that language. The same recurrence holds throughout that space.

**Theorem.** For fixed \(B,\delta>0\) and all sufficiently large X, no interval of \(\lfloor X^\delta\rfloor\) consecutive actual transitions belongs to this language with every prime \(>X\) and every date \(\le X^B\), including its endpoint. The threshold can depend on the language. Consequently no actual inclusive-sigma orbit from any \(n>1\) can have an eventually linearly recurrent word of these letters. This includes every coherent relabelling that would make the word linearly recurrent. No claim about the exponent list alone is intended.

## 1. The two-branch tensor and mixing

Write \(h_{ti}=e_{ti}\log p_{ti}\), \(g_{ti}=\log(U_{e+1}(p)/p^e)>0\) at the corresponding row. Let
\[
 F_{t,ij}=m_{tij}/e_{t+1,j},\qquad h_t=F_t h_{t+1}-g_t .
\]
These matrices are column stochastic. Use \(F[t,u)=F_t\cdots F_{u-1}\). For any two columns v and z of a product F, clear denominators by N. At the three sites of SHARED take the label 0 or 1 at all sites, with coefficients \(\prod_i p_{ti}^{Nv_i}\) and \(\prod_i p_{ti}^{Nz_i}\) respectively, using distinct source primes. At each prime \(p_{ti}\) divide the local loss by \(\lambda N\log p_{ti}\) and let \(\lambda\to\infty\). The direct sum formula gives \(\min(v_i,z_i)\), including disjoint supports. The residual after summing, \(1-\sum_i\min(v_i,z_i)=\|v-z\|_1/2\), detects any difference of terminal histories visible at the source. Label primes can be replaced by arbitrary distinct primes when evaluating a symbolic product.

The maximum residual \(\tau(F)\) bounds the contraction in 1-norm for vectors of sum zero. Normalize their positive and negative parts to probability vectors and average the pairwise column differences. Thus \(\tau(FG)\le\tau(F)\tau(G)\). These formulas are a direct computation on an arithmetic tensor. They are also the elementary total variation coefficient of a stochastic matrix. No claim of a new tensor inequality, or reliance on a general tensor existence theorem, is needed.

## 2. Decomposing changing supports

For a matrix use its support relation as a map on subsets, sending a set of columns to the union of their row supports. Nonempty sets have nonempty images. Multiplication composes these maps. Take a nonempty word U for which the **cardinality of the image of the power set** is minimal in the language. Composing on either side cannot increase this cardinality. For a fixed r every length-r factor contains U by linear recurrence. Thus all products of length at least r have the same minimum image cardinality.

At date t of any right sequence take \(\mathcal L_t\) to be the family of subsets in the image of \(F[t,t+r)\). It does not change under longer right extension, by inclusion and equal size. The support map of \(F_t\) takes \(\mathcal L_{t+1}\) bijectively onto \(\mathcal L_t\), preserving unions, and its inverse preserves unions too. Hence it matches the minimal nonempty sets, called atoms. For \(t\ge r\) two different atoms at t are disjoint: a singleton in their intersection would map under the preceding r steps to a nonempty member of \(\mathcal L_{t-r}\) contained in two different atoms. This argument works anywhere after discarding r initial steps. Every letter with its next r steps can also be placed arbitrarily far from the start by recurrence.

A vertex outside the atoms is called transient here. Atom columns map entirely into the matching atom. In r steps the support from any vertex contains an atom, since it is nonempty and belongs to the earlier family. Every positive entry over r steps is bounded below by a fixed \(\beta>0\) (finite alphabet). Hence at least \(\beta\) of the mass from a transient column goes to atoms, and none comes back in backward time. Transient mass at t is bounded above by
\[
 (1-\beta)^j \sum_i h_{t+jr,i}
\]
over jr available steps since all subtractions are nonnegative. In a rough window, for fixed j sufficiently large this is less than \(\log X\), impossible if a transient vertex occurs there. Transience is determined by a fixed length-r word. If any such word exists in the language it occurs with bounded gaps, ruling out all long rough windows. Likewise on an infinite actual tail the terminal total grows at most linearly in j by bounded width, so no transient vertex can occur beyond the initial margin. We may therefore assume all vertices belong to atoms everywhere, using recurrence.

Within each matched sequence of atoms all column sums are one, and every r-step product is strictly positive on that component. Indeed a single vertex in an atom has r-step image contained in the matched atom and belonging to the earlier family, hence equal to that atom. Thus on each component
\[
 \tau(F[t,t+k))\le C_1\theta^k,\qquad 0<\theta<1 .                 \tag{1}
\]
There are boundedly many components. Their numbering need not be periodic. The component of an index at a date and the relevant matches over k steps are determined by the next \(k+r\) letters.

## 3. A slope fixed by the future

At a position in \(\omega\in\mathcal X\), propagate any probability vector on the matched component back from k steps ahead. By (1) the possible vectors lie in nested compact sets with exponentially decreasing diameter. Call the limiting probability vector \(v_t\) on that component. It has entries at least \(\beta\), and \(F_t v_{t+1}=v_t\). For row i put
\(\alpha_i(\omega)=v_{0i}/e_{0i}\), using the component containing i. This is continuous on the clopen domain where i exists. Its oscillation on any length-\((k+r)\) cylinder (sequences sharing this prefix) is at most \(C_2\theta^k\). Let m be the positive minimum over all indices and sequences.

Use any one extension of an actual factor to an infinite right sequence in \(\mathcal X\) for all these definitions. Write \(L_t=\sum_i h_{ti}\) and \(g_t=\sum_i g_{ti}\) **within one component**. Thus \(L_{t+1}=L_t+g_t\). The zero-sum vector \(h_t-v_t L_t\) satisfies the recursion with subtraction \(g_{\rm vector,t}-v_t g_t\) of norm at most \(2g_t\). For k available steps this gives, with \(\omega_t\) the right sequence at t,
\[
 \big|\log p_{ti}-\alpha_i(\omega_t)L_t\big|
 \le C_3\left(\theta^k L_{t+k}+\sum_{j=0}^{k-1}\theta^j g_{t+j}\right)=:E_t.    \tag{2}
\]
All comparisons below use the same component on both sides of time steps. A component is a product of actual prime powers with no external contributions in either direction.

## 4. Only sublinearly many distinguishable slopes near the minimum

We need a statement about a **fixed language**. It has a shift-invariant probability measure \(\nu\) on \(\mathcal X\): take any subsequential limit of empirical shifts, equivalently diagonalize the frequencies of finite prefixes. Every length-l cylinder in the language has measure at least \(1/\lceil Cl\rceil\) by the covering property of the shifts at offsets less than \(\lceil Cl\rceil\).

Let \(h=\log X,\ k=\lceil Ah\rceil,\ l=k+r\), choosing fixed A so large that \(h\theta^k\le X^{-B-3}\). For each l-cylinder and row choose a representative slope \(\lambda\). If the cylinder contains a sequence attaining m at that row, choose \(\lambda=m\). For any fixed \(C_4\), the number of **distinct** representative slopes
\[
              \lambda\le m+C_4(\log h)/h
\]
is \(o(h)\). Indeed there is one common value m. For each fixed index i the other cylinders in this range are disjoint and lie entirely in
\(m<\alpha_i\le m+C_4(\log h)/h+C_2\theta^k\).
The measure of this set tends to zero by continuity of a finite measure from above, even when m has a positive atom. Divide by the cylinder measure lower bound, then sum over the bounded index set. This step cannot simply be applied with a different language for every X.

## 5. The arithmetic cost of a slope

Shorten the window if needed so \(0<\delta<1\). Work with \(N=\lfloor X^\delta\rfloor\) source steps. In **every** component the total gain over the window is \(O(N/X)=o(1)\). Call dates \(0\le t\le N-l\) interior. On them (2) gives \(E_t=O(1/X)\). Replacing \(\alpha_i\) by its representative changes the product with \(L_t\) by \(O(X^{-B-3})\).

Choose one l-cylinder and row attaining the absolute minimum m. There are \(\gg N/h\) disjoint occurrences within the window by recurrence. Some single component contains that row on \(\gg N/h\) such occurrences. From now on work on this component. Set
\[
 P=\exp(m L_0),\qquad G=\sum_{\rm interior} g_t .
\]
At these occurrences \(p_{ti}=(1+o(1))P\); elsewhere on the interior all primes in the component are at least \((1-o(1))P\). Thus \(P\ge X/2\), \(P\le X^B\), and \(G\gg N/(hP)\).

The last \(O(h)\) dates need some care. Their prime sizes are not controlled by (2) at full length k, and their gain need not be \(O(h/P)\). To handle this use (2) with a **longer comparison margin inside the same N steps** as follows. Use the interior above for the error sum, but use its shorter initial part \(0\le t\le N-2l\) for charging. The omitted l interior dates cost \(O(h/P)=o(G)\). Summing \(E_t\) on the shorter part gives \(O(G)\) by the geometric series, since the sampled gains there all lie in the interior and \(N X^{-B-3}=o(G)\).

Retain a set of dates carrying at least half of G on which \(E_t\le C_5 g_t\) by taking \(C_5\) large enough. At each retained date take its smallest component prime p. Then \(1/(2p)\le g_t\le C_6/p\). Dates with \(p>Ph^2\) contribute at most \(O(N/(Ph^2))=o(G)\). On the rest
\[
             |\log p-\lambda L_t|\le C_7/p .
\]
In particular \(\lambda\le m+O((\log h)/h)\), since \(L_t\ge L_0\ge h\). Fix one such representative and write \(P_\lambda=\exp(\lambda L_0)\). All charged primes for it are comparable to \(P_\lambda\), and lie in an interval of length \(O(1+P_\lambda G)\) by \(0\le L_t-L_0\le G=o(1)\). A fixed prime can be charged only \(O(1)\) times for this representative: the possible \(L_t\)'s have diameter \(O(1/p)\), and each visit increases \(L\) by at least \(1/(2p)\).

Here \(P_\lambda G\ge PG\gg N/h\). Apply [Montgomery–Vaughan, The large sieve, Theorem 2, (1.12)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3) to an interval of positive start and length a sufficiently large constant times \(P_\lambda G\). Its log length is \(\gg_\delta h\), so it contains \(O(P_\lambda G/h)\) primes. All visits at this slope contribute \(O(G/h)\). By §4 there are only \(o(h)\) slopes. This contradicts the retained positive fraction of G. The proof only needs the ordinary uniform interval upper bound for primes.

## 6. From an actual infinite tail to such windows

Transient vertices were excluded in §2. Within each component the initial integer is above one and grows strictly by inclusive sigma at every step, by the disjoint support decomposition. Consequently \(L_t\ge\log(t+2)\) from the start of this tail. In (2) the gain at each step is bounded by the width times \(\log 2\) and \(L_{t+k}=O_t(1+k)\). Let k grow. Every component prime satisfies \(\log p\ge m L_t-O(1)\). Hence \(g_t\ll\exp(-mL_t)\) and \(\exp(mL_{t+1})-\exp(mL_t)=O(1)\), giving \(L_t=O(\log(t+2))\). The full log size also has this bound since the number of components is bounded.

On dates from T to \(2T\) take \(X=T^{m/2}\). For large T all primes exceed X and all sizes are at most \(X^B\) for some fixed B. This gives the prohibited windows, for instance with \(\delta=1/2\). Thus no linearly recurrent tail exists. For every fixed finite alphabet a putative infinite orbit over it must have unbounded recurrence ratios, counting a missing factor as infinite. This imposes a constraint on the sequence of actual transfers; it does not imply unbounded width or either polarity of Erdős #410.
