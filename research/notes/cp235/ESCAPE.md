# All parities. Bounded weights must fail, even without a roughness hypothesis

**Status.** Unconditional paper deduction from [SHARED](SHARED.md) and [SPACING](SPACING.md). Independent review pending. No Lean or Comparator verdict on these results.

**Theorem.** Fix S. An actual interval of N consecutive transitions with integer weights of total at most S as in (1) of SHARED satisfies
\[
 N\ll_S(1+\log a_{\rm end})^{D(S,S)}.
\]
In fact, for sufficiently large terminal height the entire interval has
\(\log a_{\rm end}-\log a_{\rm start}=o_S(\log a_{\rm end})\).
Thus the displayed bound holds using the starting height too. No fixed seed above one can have arbitrarily long prefixes satisfying (1) at this fixed S, even with weights rechosen at each cutoff. Nor can an infinite tail do so.

### 1. One terminal prime forces a large subsystem

Use the same slots on the whole interval, with terminal maximum \(H=\max_u x_{Nu}\), so \(H\le\log a_N\le SH\). The vector component of a single terminal prime in the local tensor calculation has nonnegative coefficients, and the support of its backward propagation can only grow. We may even pick just **one slot** attaining H and propagate its unit vector by the block averages. Start with that slot and trace predecessors. At a backward step add every slot of any averaging block meeting the current set. After j strict enlargements, all positive coefficients are at least \(S^{-j}\). An enlargement costs at most a factor S, and an average entirely inside the old set preserves the minimum. There are at most \(S-1\) strict enlargements.

Take \(c=S^{-S}/2\). For the last \(\min(N,\lfloor H^{D(S,S)+2}\rfloor)\) steps, every slot reached has \(x\ge cH\) for large H. Indeed at a backward step (2) subtracts at most \(\log 2\). More precisely, after k steps a reached slot has value at least its propagated coefficient times H minus \(2k\exp(-cH)\). To prove this inductively, the average before subtraction is at least the new coefficient times H minus the previous error (unreached slots have nonnegative value). Subtracting even \(\log 2\) still leaves \(x\ge cH\), hence \(p\ge\exp(cH)\) and the actual subtraction is at most \(2\exp(-cH)\). This proves the induction at polynomial horizons.

Discard strict enlargements. On any remaining piece the reached slots are fixed and form a union of entire averaging blocks at every source date. On them apply the abstract version of SPACING §2 with \(X=\exp(cH/2)\), \(B=2S/c\). Indeed \(\log p\le SH\) throughout by monotonicity of the full orbit. The terminal slot values are within the required bound even if the next partition cuts across the set. The piece has length \(O_S(H^{D(S,S)})\). There are at most S pieces. This excludes the cap \(H^{D(S,S)+2}\) for large H and gives the first estimate. Bounded H permits just boundedly many steps by strict increase of the positive integer orbit.

### 2. Starting height

Along any sequence with \(H\to\infty\), pass to fixed s and a subsequence on which each of the at most s terminal coordinates divided by H converges. Take all terminal slots with positive limit and propagate their union as in §1. The same argument with a smaller constant c depending on the least positive limit applies over the entire interval by the first bound. At every backward step the sum on reached slots before subtraction includes the sum on the previously reached slots, since averaging preserves the sum on the expanded set. Thus the initial total log size is at least the terminal total minus \(o(H)\) from the omitted terminal slots and \(o(H)\) from all reached subtractions combined. This subsequence argument rules out any fixed positive relative loss, uniformly at fixed S. A fixed starting value rules out unbounded N.

### 3. Consequences

* **Every orbit has infinitely many dates with a row changing its copy count**. If \(\Omega(\sigma(p^e))=e\) for every full source row on a tail, summing shows \(\Omega(a_t)=\sum_i e_{ti}\) would be constant there. The all-ones weights would therefore have fixed total, a contradiction. This is a rowwise conclusion. It leaves open whether the total must change.
* **No eventual periodicity of the full exponent and contribution matrices**, even after coherent label renumbering. Fix the period, including the row and column identifications, and form a finite Markov chain on all phase-slot pairs (here the slots mean prime *indices*, one per distinct prime at a phase). From j in the next phase move backwards to i with probability \(m_{ij}/e'_j\), with the preceding phase taken cyclically. Full column sums are needed. If a state is transient, its incoming mass after k backward steps from any probability distribution is \(O(\rho^k)\), \(\rho<1\). Indeed from each transient state some bounded path enters a closed class with uniformly positive probability. The actual earlier vector of log masses \(e_i\log p_i\) is componentwise at most the backward transport of the later one by (2) before scaling, since all gains are positive. Over k steps from a fixed phase the later total is \(O(1+k)\) by bounded width. A transient index would have zero mass by letting k grow, impossible. If every state is recurrent, a strictly positive rational stationary distribution exists (solve the rational equations separately in each closed class with positive mass). Dividing its entries by the corresponding e and clearing denominators gives (1) on every period, contradicting §2.
* For the rough windows with \(a_t\le X^B\), even a fixed finite word repeated consecutively can last only \((\log X)^{O(1)}\) steps, allowing arbitrary prime labels. If there is a transient state the same backward estimate bounds the repeats by a constant depending on the word and B since every prime log exceeds \(\log X\), while total log is at most \(B\log X\). Otherwise use §1. A fixed repeating exponent list with different allowed matrices is a separate issue.

These results use no abc, GRH or height conjecture. A bounded width does not imply (1), even in combination with bounded exponents. This argument gives no uniform numerical run bound independent of height. It leaves the two original polarities open.
