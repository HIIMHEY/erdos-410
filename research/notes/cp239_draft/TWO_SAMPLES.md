# Two realizations suffice for a long weighted word

W6. New unconditional solo paper lemma. There is no prime-counting input. The only separation used at the end is integrality of the bases and their disjointness across the two realizations. This changes the dependence on the slot bound significantly compared with W4. The normalized variables, damping argument and growth of the comparison gap below are new here. Compare the single-scale logarithmic comparison in [cp236](../cp236/LINKED.md) and [the weighted argument of cp238](../../../paper/cp238/weights.tex).

Let $b\ge2$, $S\ge b$ be integers, $h=\log X\ge (2S)^{20}$, and take a realized ordered word as in §2 of the paper with two prime-disjoint realizations. Suppose it admits positive integer weights of total $\le S$. Then its length is at most
\[
                              h^{O(S)}
\]
with an absolute implied constant. This estimate holds for all sufficiently large $h$ uniformly in the displayed range. In applications $S=O(b^3)$.

## 1. Statement for repeated averaging

As in §7 put both realizations on the **same** set of $s\le S$ slots with the same source partitions and with a common exponent $2\le e\le S$ and weight $\omega\le S$ on each source block. Between realizations only the primes vary. It suffices that at corresponding source slots the two integer bases are different. They lie in $(X,X^b]$. We need only the recurrence in §7, so we may restrict to a component of the source partitions and truncate, allowing arbitrary terminal vectors in $[0,bh]$ for the normalized logarithms. On actual word segments every source exponent is positive even, by parity, so the hypothesis $e\ge2$ holds.

Let $k$ count allowed weights. Set $J=\lceil h^4\rceil$. We show that for any least allowed weight $m$, fewer than $4J$ disjoint consecutive-internally positive-length strings can be both connected on the slots and contain a source of weight $m$. The strings may be separated by other steps. For this assertion assume provisionally that the whole length is
\[
                 N\le(10J)^{2S+2}.
\]
Thus $\log N=O(S\log h)$, $S\log N=o(h)$ uniformly. We use only bounds of this form.

In fact suppose $4J$ such strings occur. Split into four pieces in order, each containing at least $J$ of them, placing cuts at step boundaries. Write $B_t$ for the block averages. The unshifted product on any of these pieces maps a vector with entries in $[0,bh]$ to diameter $\le X^{-10b}$ by Lemma 6.1, since $2s^2 bh\exp(-J/(4s^3))\le X^{-10b}$. The same holds with a constant factor for vectors of norm at most $2X^b$ in sup norm if the target diameter is relaxed to $X^{-5b}$. For one slot any diameter is zero.

## 2. All minimum-weight differences synchronize exactly

For one realization put $x_{tu}=(\log p_{tu})/\omega_{tu}$ and $P=\exp(m\bar x_0)$; terminal entries of $x$ may be arbitrary as above. Use the fourth piece for the first contraction as in W1, noting that the shifts in normalized logs are between zero and $2/X$. Up to and including the end of the third piece
\[
          |x_{tu}-\bar x_0|\le(4N+1)/X,\qquad X/2\le P\le X^b .
\]
The lower bound uses a marked slot. With $z_{tu}=\exp(m x_{tu})$, all these values are within a factor $1+O(SN/X)$ of $P$. Now the normalized log shifts are at most $4/P$, since every source prime there is $z_{tu}^{\omega_{tu}/m}\ge z_{tu}\ge P/2$. Use the third piece for a second contraction from its end. This gives, up to and including the end of the second piece,
\[
                     |z_{tu}-P|\le 30 S N.                         \tag{9}
\]
Indeed the contracted diameter in log coordinates is $\le X^{-10b}$ plus $8N/P$ for the shifts and the mean moves by $\le4N/P$. Exponentiate using $SN=o(P)$. Make the same argument for the second realization, with its own centre and values $\widetilde z$.

On a source block set $r=\omega/m\ge1$ and
\[
 F_{e,r}(z)=(1+z^r+\cdots+z^{er})^{1/(er)}.
\]
The recurrence is exactly $F_{e,r}(z_t)=G(z_{t+1})$, with $G$ the geometric mean over this block. Uniformly for $z\ge X/3$, $F_{e,1}(z)=z+1/e+O(1/z)$ by the binomial expansion at 1 (the second derivative of $(1+v)^{1/e}$ is bounded on $v\ge0$). Also $F_{e,r}(z)\in[z,z+2z^{1-r}]$ by summing the geometric series for the reciprocal terms and concavity. At larger weights $r\ge1+1/S$. On the entries in (9), the geometric mean differs from the arithmetic mean by $O((SN)^2/X)$ by Taylor expansion of the logarithm around the mean, uniformly over block size.

Consequently the shift $1/e$ at the minimum weight cancels on subtraction. With $D_t=\widetilde z_t-z_t$, during the first two pieces
\[
            \|D_t-B_tD_{t+1}\|_\infty
                   \ll (SN)^2/X + X^{-1/S}.
\]
The sum of all these errors is $o(1)$ by the preliminary length bound. Use the second piece for a third unshifted contraction of the difference from its end. Up to the first piece's last boundary every $D_{tu}$ differs by $o(1)$ from the same number, the mean of $D$ at the end of the second piece. Here (9) bounds terminal sup norm by $2X^b$. In particular all minimum-weight source slots in the first piece have **exactly the same** difference, because there $z=p$ is integral. It is nonzero by disjointness. Exchange the two samples if necessary and call this common positive integer $\delta$.

## 3. Strict inequality in the opposite direction

For $z\ge X/3$ we have
\[
   1-O(1/X)\le F'_{e,r}(z)\le1,\qquad
             F'_{e,1}(z)\le1-\frac{1}{8e z^2}.
\]
To check it put $a=1/z$, $u=\sum_{j=1}^e a^j$. The derivative for $r=1$ has numerator $\sum_{j=0}^e(1-j/e)a^j$ and denominator $(1+u)^{1-1/e}$. The denominator minus the numerator is at least
\[
        \frac1e\sum_{j=1}^e(j-1)a^j-\frac{u^2}{2e}
        \ge a^2/(4e)
\]
for $a\le1/8$ since $e\ge2$. Divide by the denominator, which is at most 2. The lower bound follows from the same formula. For general $r$ use $F_{e,r}(z)=F_{e,1}(z^r)^{1/r}$ and the additional derivative factor $(z^r/F_{e,1}(z^r))^{1-1/r}\in[1-O(1/X),1]$.

Define the nonnegative deficit vector $v_t=(\delta\mathbf1-D_t)_+$ during the first piece including its endpoint. In each block compare $G(\widetilde z_{t+1})$ with $G(z_{t+1}+\delta\mathbf1)$. For a positive vector $y$, $G(y+\delta\mathbf1)\ge G(y)+\delta$ since the derivative along the all-ones direction is the geometric mean divided by the harmonic mean, at least one. On the line between the two compared vectors each partial derivative of $G$ is at most $(1+O(SN/X))/(\#\text{block})$. Indeed each endpoint has spread $O(SN)$ by (9), and all entries are at least $X/3$. Thus
\[
 F_{e,r}(z_t+\delta)-F_{e,r}(\widetilde z_t)
    \le G(z_{t+1})+\delta-G(\widetilde z_{t+1})
    \le (1+O(SN/X))(B_tv_{t+1}).
\]
Use the lower derivative bound when $v_t>0$. At every marked slot $v_t=0$ identically. With $Q_t$ zeroing all marked slots and keeping the others, this yields
\[
            0\le v_t\le (1+C_0 SN/X)\,Q_t B_t v_{t+1}.             \tag{10}
\]
At a marked slot we also have a strict **lower** bound. In fact there $\widetilde z_t=z_t+\delta\le X^b$ and $r=1$. Hence
\[
 (1+C_0 SN/X)(B_tv_{t+1})_u
 \ \ge\ G(z_{t+1})+\delta-G(\widetilde z_{t+1})
 \ \ge\ \delta/(8 S X^{2b}).                                      \tag{11}
\]
The strict lower bound is the derivative deficit of $F_{e,1}$ integrated over $[z_t,z_t+\delta]$. Using just the error estimate of §2 to infer this positivity would lose the required precision.

## 4. Loss at the marked slots

Attach a fixed extra slot of value zero. In reverse order every $B_t$ averages a partition and fixes that slot. Every $Q_t$ then replaces certain slots by zero. On a connected string containing a mark the squared norm contracts by a factor at most $1-1/(2s^3)$. Indeed sort the input values including the extra zero and take a largest gap at least the range divided by $s$. Until a block mixes the two classes or a reset joins opposite classes to zero, each value stays on its own side. A crossing is guaranteed by connectivity and the mark. A mixing block costs at least half the squared gap by two entries, a crossing reset at least the squared gap. The input squared norm is at most $s$ times the squared range. This proves the assertion also for a singleton with a mark.

Apply (10) from the end of the first piece backwards to **just after** a mark in its first designated string, using the other $J-1$ strings. Initial sup norm for this backward propagation is at most $4X^b$, and the product of the scalar error factors is at most $\exp(C_0 SN^2/X)=1+o(1)$. Hence $\|v_{t+1}\|_\infty\le 8\sqrt S X^b\exp(-(J-1)/(4S^3))< X^{-4b}$. This contradicts (11) at that mark. The argument keeps every incoming weight, including the smallest positive entries.

## 5. Total length

Induct on $s+k$. There is no string with positive length for $k=0$. For positive indices truncate a proposed counterexample to $(10J)^{s+k}$ steps, within the preliminary size limit. Repeatedly remove the shortest positive prefix that is both connected and marked. Its last step deleted leaves either a disconnected string, a string avoiding the minimum, or an empty string. In the disconnected case restrict to a smaller component of the **source** partitions, with its own arbitrary terminal vector for each sample. In the unmarked case delete $m$ from the allowed list. Both preserve the two-sample hypotheses at every source. The remainder when no further such prefix exists has the same alternatives. There are fewer than $4J$ removed pieces by §§2–4. Therefore the length is at most $4J(1+(10J)^{s+k-1})<(10J)^{s+k}$, a contradiction. This proves W6.

**Checks and limits.** The argument cannot be used with a single sample repeated twice, since then $\delta=0$. Exponent 1 gives $F_{1,1}(z)=z+1$, with zero strict gain. A word with small width need not have the integer weights used in the first place, as cautioned in [cp235](../cp235/ESCAPE.md). This proof controls multiplicity even for integer bases with no sieve input. It does not control the number of different words or force any one choice of weights on an arbitrary long orbit.
