# Dispersion after identifying two-step deficit rows

Solo paper work. Independent review pending. This note continues [cp269](../cp269/TWO_STEP.md) on actual inclusive divisor-sum intervals with full exponents in \(\{2,4\}\). Write \(F(q)=q^2+q+1\) and \(G(p)=p^4+p^3+p^2+p+1\). All copies below carry their true valuations. The symbolic controls in [CONTROL](CONTROL.md) have a different status.

## 1. Two statements

Fix \(8/5<\beta<29/18\). Consider an interval \(a_0,\ldots,a_N\) in which all primes are in \([P,P^\beta]\), with \(P\ge P_0(\beta)\). Put \(L_t=\log a_t\). For a high date \(t\) (the exponent-four part of that date), call the total number of endpoints in an individual two-step row its count. For each copy of \(q\) in \(G(p)\), include the whole list of prime factors of \(F(q)\). A tagged date has \(1\le t\le N-3\). The counts at any tagged date are 7, 8 or 9. We use steps between successive tagged dates of the same parity. Every such step ends at a tagged date, so counts at its receiving high date are defined from the actual next two steps. Let

\[
 R_t=\#\{\text{two-step endpoint copies from count 8 at }t\text{ to count 9 at }t+2\}.
\]

**Residence inequality.** With constants uniform in \(P\), width, and seed,

\[
                   N\ll 1+L_N+(\log P)\sum_t R_t.                       \tag{1}
\]

In particular there is an exponential residence estimate when no count-eight row sends to count nine, even if the count-seven and count-nine rows occur and the width varies. The same conclusion holds if the sum of the marked copies in (1) is \(O((1+L_N)/\log P)\). This controls the deficits by a different configuration. It does not bound that new sum for general intervals.

**Count of exceptional dates.** On either parity chain of tagged dates the number of steps whose starting date has any count-seven row is \(O(B_{\max})\), with \(B_{\max}\) the maximum number of quartic primes on that chain. The stronger signed budget (3) below also bounds unmatched receiving vertices. A date count alone does not control the total number of deficit rows.

## 2. Location of the endpoints and the matching budget

Use \(\ell=\log P\) and \(\rho=2\beta-2\). For \(p\) of exponent four at an interior date, all suppliers on the previous date have exponent two, and \(p\equiv1\pmod 3\). Factors of \(G(p)\) have order five and hence are 1 modulo 5. At the next date they have exponent two, since exponent four would produce 5 one date later. Factors of their \(F(q)\) have order three and hence full exponent four at the next date, since an exponent two there would produce 3 on the following date. The same reasoning separates the two flows and shows that these supply all copies at the indicated recipients. In particular \(q\equiv2\pmod 3\) at a quadratic date with its successor present. The number of factors of \(G(p)\) is odd by reducing modulo 3, and at least three since \(G(p)>P^4\). Each \(F(q)\) has two or three factors since \(P^2<F(q)\le P^{2\beta}+P^\beta+1<P^4\) for large \(P\), and a single factor would exceed \(P^\beta\).

If \(F(q)=rs\) has two prime factors then \(r<q<s\) after ordering, by \(q^2<F(q)<(q+1)^2\). If \(s>q\) then its multiplicity is one. At most one \(q<s\) can supply a given larger factor \(s\), by [cp239 Q1](../cp239_draft/QUADRATIC.md). Indeed two distinct such roots modulo \(s\) have sum \(s-1\equiv0\pmod 3\), whereas both inputs are 2 modulo 3. At the largest quartic recipient there must consequently be a three-factor supplier. Thus at every tagged high date and the receiving dates used in its count, the maximum high prime, if present, is at most

\[
 M_P=(P^{2\beta}+P^\beta+1)/P^2=P^{\rho}(1+o(1)).
\]

A two-factor quadratic prime is strictly smaller than the maximum high recipient of its row block. It follows that \(G(p)\) has exactly three factors at any tagged date, since \(M_P^4(1+O(1/P))<P^5\). Its three quadratic copies cannot all be two-factor because \(M_P^3<P^4\). Thus its count is 7, 8 or 9. Counts seven and eight have \(\log p\le(\beta-1/2)\ell+o(1)\), using \(G(p)\le M_P P^{2\beta}\) (also valid for count seven).

Mark a two-factor quadratic row if it receives at least one copy from a count-seven source. There are two such copies per count-seven source. For each marked \(q\), using the corresponding \(G(p)\) row, we have \(q\ge P^4/(M_P P^\beta)\). Both of its recipients \(r\) satisfy \(r\ge q^2/M_P\). In particular

\[
   \log r\ge (14-8\beta)\ell-o(1)>(\beta-1/2)\ell+o(1).                \tag{2}
\]

Here and below the numerical gap is strict for the fixed \(\beta<29/18\), and the errors are uniform. Both receiving vertices are count nine. A three-factor quadratic row cannot supply two such large endpoints, counting multiplicities, since \(2(14-8\beta)+1>2\beta\) and its third prime is at least \(P\).

Index a single parity chain by \(i\). Let \(B_i\) be the width of the high part and \(h_i,z_i\) the counts of its nine-copy and seven-copy rows. There are at least \(z_i\) distinct marked rows at the intervening date, since the receiving exponent of each quadratic prime is two. The larger endpoint of each marked row gives a distinct count-nine vertex at \(i+1\). Write \(E_i=h_{i+1}-z_i\). The number of count-nine vertices outside this assignment is at most \(E_i\), which is nonnegative. If any row is marked, the smallest count-nine vertex is not a larger endpoint of a marked row because the smaller endpoint is also count nine. Thus \(E_i\ge1\) whenever \(z_i>0\). If the parity chain has tagged dates \(0,\ldots,m\) in this indexing, then exact columns give

\[
 8(B_{i+1}-B_i)=h_i-z_i,\qquad
 \sum_{i<m}E_i=(8B_m+h_m)-(8B_0+h_0)\le 9B_{\max}.                   \tag{3}
\]

This uses the full columns: each high recipient occurs eight times in the two-step lists because each intermediate exponent is two and each high exponent is four. The budget applies even when a single defective date has an arbitrarily large number of deficit rows.

On steps with \(z_i=0\), we have \(h_{i+1}=E_i\), and hence \(R_i\le8E_i\). Across the whole chain such steps contribute only \(O(B_{\max})\) to the new charge. Thus a slow family of single height bands needs many neutral-to-nine copies concentrated on the rare dates containing deficits. More precisely, once the length divided by the band's final height tends to infinity, the chain carrying a positive fraction of the log mass needs \(\sum_{i:z_i>0}R_i\gg N/\ell\), whereas the number of those steps is \(O(B_{\max})\).

Call the count-nine vertices hit as larger endpoints of marked rows *assigned*. At most \(5E_i\) unmarked two-factor rows touch a count-nine vertex. Those touching an unassigned vertex number at most \(4E_i\) by full exponent four. For any remaining row that touches an assigned vertex, the latter must be its smaller endpoint by rising uniqueness. Its larger endpoint has still larger prime and is therefore count nine by (2), and must be unassigned by the same uniqueness. At most \(E_i\) rows can do this by the injection (in fact this last case is already covered by the first bound). Likewise at most \(4E_i\) three-factor rows supply at least two copies to count nine, since at most one copy can be assigned by the size bound following (2).

## 3. Weighted dispersion

At every tagged high date give each count-nine vertex weight 6 and all other vertices weight 5. Write \(w_p\) for these weights. At high date \(i\) put \(S_i=\sum_p w_p\), \(M_i=\sum_p\log p\), and make the list \(X_i\) with \(w_p\) copies of \((\log p)/w_p\) for each \(p\). In a two-step row replicate each endpoint \(r\) by \(w_r\) copies of \((\log r)/w_r\). The row has length \(b_p=5c_p+d_p\), where \(c_p\) is its original count and \(d_p\) counts its original endpoints tagged nine. Its sum is \(8\log p+\eta_p\), with \(\eta_p>0\) and \(\sum_p\eta_p=8(M_{i+1}-M_i)\), by [cp269 §2](../cp269/TWO_STEP.md). Put \(a_p=8w_p\).

For count seven the two marked quadratic branches supply four count-nine endpoints, so \(b_p-a_p=d_p-5\) is positive only if the triple branch supplies at least two count-nine endpoints. For count nine it is \(d_p-3\), with positive part at most the sum, over the triple branches, of positive excess over one. Each triple appears twice across the two-step rows. The exceptional triple bound after (3) therefore gives

\[
 \sum_p(b_p-a_p)_+\le R_i+16E_i,\qquad
 \sum_{i,p}|b_p-a_p|\le 2\sum_i(R_i+16E_i)+8S_0.                       \tag{4}
\]

For count eight the positive part is exactly \(d_p\), contributing \(R_i\). The second bound uses \(\sum_p(b_p-a_p)=8(S_{i+1}-S_i)\), keeping the signed term until the end.

For a list \(Z\) let \(\mathcal G(Z)=|Z|^{-1}\sum_{u,v}|Z_u-Z_v|\), with ordered pairs. Let \(D_i\) be the sum of within-row ordered-pair gaps in the replicated endpoint rows. Their concatenation is eight copies of \(X_{i+1}\), so its \(\mathcal G\) is \(8\mathcal G(X_{i+1})\). Replacing every row by its average loses at least \(D_i/(8S_{i+1})\) from \(\mathcal G\) by the triangle inequality across each pair of rows. Dropping the \(\eta_p\)'s from the row sums costs at most \(2\sum\eta_p\), since \(\mathcal G\) is 2-Lipschitz in the 1-norm for lists of equal length. Replacing the adjusted mean in row \(p\) by \(\log p/w_p\) costs at most \(2(\log p/w_p)|a_p-b_p|\). Finally changing its multiplicity from \(b_p\) to \(a_p\) costs \(O(\ell|a_p-b_p|)\) in this normalization. For that last bound insert or delete one entry at a time, keeping the common sublist, and use the formula for the change of the sum and denominator. Every entry is in \([0,C\ell]\), so each insertion or deletion costs at most \(3C\ell\). We arrive at

\[
 \frac{D_i}{8S_{i+1}}\le 8\bigl(\mathcal G(X_{i+1})-\mathcal G(X_i)\bigr)
                         +2\sum_p\eta_p+O\!\left(\ell\sum_p|b_p-a_p|\right).
\]

Summing on a chain and using (3) and (4) gives

\[
                    \sum_i D_i/S_{i+1}\ll L_{\rm end}+\ell\sum_i R_i.   \tag{5}
\]

Here \(S_i\le6 B_i\), \(\ell B_{\max}\le L_{\rm end}/4\), and \(\mathcal G(X_i)\le 2M_i\).

## 4. Paying for the original quadratic failures

In the quadratic step inside a two-step update let \(A,U\) be the numbers of quadratic primes and two-factor quadratic rows. Let \(J_i\) count copies in these two-factor rows with \(|\log(r/q)|\ge1/200\). Apart from at most \(5E_i\) mixed-weight two-factor rows, both endpoints have the same weight. A failure in such a row gives scaled endpoint separation at least \(1/1200\), since \(q\) lies between the two endpoints. Some high source row contains this whole pair. Counting all pairs by their row and their quadratic copy thus gives \(J_i\ll D_i+E_i\), regardless of the relative sizes of receivers of different weights.

For completeness, a fixed target has at most one near copy from two-factor rows. Two distinct near quadratic inputs would be the two primitive cubic roots modulo the target \(r\), and their sum plus 1 would be an odd multiple of \(r\) very close to \(2r\), impossible. The near inputs lie in an interval of length less than \(r\), so they cannot be two lifts of one root. A two-factor row has two distinct outputs by the consecutive-squares bound. By [cp243 MOD5](../cp243/MOD5.md) the count \(D=B_{i+1}-2U+J_i\) of targets without a near double copy is nonnegative. Every two-factor row supplies residues 2 and 4 modulo 5, since the input is 1 and \(F(q)\equiv3\pmod 5\). The allowed high residues are 2, 3 and 4. A triple supplying residue 4 must also supply 3 and can supply at most two copies of 4. Only the \(D\) targets can have residue 3. Thus \(4(U-J_i)\le U+8D\), whence \(19U\le8B_{i+1}+12J_i\). Since \(U=3A-4B_{i+1}\) and \(2A=3B_i\),

\[
                 \tfrac32 B_i\le84(B_{i+1}-B_i)+12J_i.
\]

Summation, (3), and (5) give \(\sum_{i<m} B_i\ll B_{\max}(1+L_{\rm end}+\ell\sum_i R_i)\).

For an interval with last height at most twice its first, one parity chain starts with high-part log mass at least \(L_1/2\), either directly at date 1 or from the quadratic mass there feeding the high group at date 2. On that chain the high log mass is nondecreasing. All its widths are therefore comparable to \(B_{\max}\), since every high log prime is between \(\ell\) and \(\beta\ell\). The short intervals where one of these dates is not tagged have bounded length. The chain bounds the entire interval length up to an absolute factor and endpoint constant. For an arbitrary interval partition by its nonempty dyadic log height bands. Their final heights sum to at most \(4 L_N\), and the extra endpoint charges are bounded by \(O(1+\log(1+L_N))\). Local retained steps are a subset of the original tagged steps. This gives (1).

## 5. Localization at the full span \(\beta=5/3\)

At \(\beta=5/3\) and \(P\) large the same tag convention gives counts 7, 8, 9 or 10. Quartic factor counts are 3 or 5. If five factors include a triple quadratic, their product exceeds the quartic bound, since the triple prime is at least \(P^{3/2}(1-o(1))\) and the other four factors at least \(P\), whereas \(M_P^4(1+O(1/P))=P^{16/3}(1+o(1))\). A three-factor quartic of two-step count six is impossible by the exact size check in [cp269 §2](../cp269/TWO_STEP.md). This also follows from each two-factor quadratic prime being at least two below the high maximum, which is at most \(P^{4/3}+o(1)\).

Each deficit still has **at least one** double branch whose larger endpoint is a surplus (count 9 or 10). Indeed one of its double primes is strictly greater than \(P^{7/6}\), since the product of the two exceeds \(P^{4-5/3}\). Its larger recipient exceeds it by at least two. A count-seven or count-eight prime is at most \((M_P P^{10/3})^{1/4}=P^{7/6}+O(P^{-1/2})\), which is too small. Choosing such a branch at every deficit gives at least \(z_i/2\) distinct rising endpoints in the surplus at the next date. The argument no longer puts the smaller endpoint in the surplus. The full-span control exhibits this failure with a strict gap and a recurring positive proportion of deficits.
