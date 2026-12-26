# The shared-slot count in the Weil norm

This continues [JETS §3](JETS.md). Use the slots of [cp235 SHARED](../cp235/SHARED.md) with weights the actual pole orders. Their number \(s=\sum_i e_iw_i\le bD\) is constant. Each i gets \(e_iw_i\) slots, of which \(m_{ij}w'_j\) go to j. Choose the correspondences successively to keep a fixed set of slot names throughout the word. Put \(x_{tu}=[\lambda_{ti}]/w_{ti}\) on all slots u of i. Then (1) of JETS gives **exactly**
\[
                          x_t=B_t x_{t+1}
\]
in the normed rational vector space G, with \(B_t\) the averaging operator on that date's partition of the s slots. The entries have norm \(O(H)\). Distinct entries at any one date have distance at least a fixed \(c>0\) because their ratio after taking roots has bounded algebraic degree, by JETS §2. Neither a bound on the degree of the compositum of all fields nor a uniform lower bound at growing degree is assumed.

## 1. Only a power of log H many effective changes

Call a step effective if \(x_t\ne x_{t+1}\) as vectors with the fixed slot names. Their number is \(O_s((1+\log H)^s)\), with constants also depending on the degree and height bounds.

For a segment whose averaging cliques connect the s slots, its real averaging matrix contracts the standard deviation of real vectors by a fixed factor below one. This is the shared tensor variance calculation in cp235 SHARED (3)–(4). For \(s\ge2\), split a real vector at a largest gap, at least the range divided by \(s-1\). Until the first block averages across the gap in backward order the gap persists. That block decreases variance by at least the squared gap divided by \(2s\), and all other block averages are nonexpansive. Initial variance is at most squared range. Constant vectors are fixed. Apply this argument to each real unit coordinate vector. A product containing M disjoint connected segments has rows differing in 1-norm by at most \(C_s\theta_s^M,\ 0<\theta_s<1\), since each product column is close to its mean. It therefore sends any vector over G with entries of height \(O(H)\) to one of diameter at most \(C'_s H\theta_s^M\), by the triangle inequality and rational homogeneity.

For \(M=\lceil C''_s(1+\log H)\rceil\) sufficiently large, the diameter at the start of such a product is below c, so all entries there are identical and earlier steps are ineffective. Peel shortest connected segments from the right until M have been peeled or the remainder is disconnected. Each segment, on removing its leftmost step, is disconnected or empty by minimality. A disconnected piece splits into at most s independent sets of fewer slots with the same recurrence and gap. Induction on s, counting one extra step per peeled segment, gives the asserted bound. For a singleton there are no effective steps. This argument counts changes in the quotient by roots of unity only.

## 2. Counting the first correction

Fix the terminal list and its ordering of slots once for all candidates. Its slot vector is known. In backward order it suffices to record the dates and partitions of the effective steps to recover the entire sequence of **vectors of classes**. Other steps leave each entry where it is. The number of records is at most
\[
          \exp\big(O((1+\log H)^s\log(2+l))\big)=X^{o(1)}
\]
since \(l\le H^A+1\). For one such record there are \(O((1+\log H)^s)\) distinct entries in the whole sequence. For a simple pole \(w_{ti}=1\), each class permits only a bounded number of actual \(\lambda_{ti}\), because the ratio of two choices is a root of unity of bounded degree. Thus there are only \(X^{o(1)}\) possible sums
\[
                     J=\sum_{0\le t<l}\ \sum_{i:w_{ti}=1}\lambda_{ti}^{-1}.
\]
Indeed for each possible value record its multiplicity from 0 through \(bl\), with no restriction imposed on order or the choices for higher poles. This is a count over the entire candidate family with a fixed terminal curve, place, parameter and final list. A different ordering of an intermediate list requires no extra information for J.
