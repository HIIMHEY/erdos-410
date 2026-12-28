# Stopping at the largest role weight

Unconditional solo paper argument. This rules out actual long realizations of the [full-span symbolic control](CONTROL.md) without a lower bound on mixing, and without choosing a fixed factorization graph. Independent review pending. It uses the weighted row averaging in [cp246](../cp246/ADAPTIVE_SPREAD.md) with a stopping boundary.

## 1. A bound for bounded weights

Consider a block of \(N\) updates in an actual inclusive divisor-sum orbit with prime labels in \([P,P^\beta]\) for \(P>1\) and \(\beta>1\), exponents at most \(e_*\), and positive weights \(w_{t,p}\ge m>0\). It is enough to work in a closed forward collection of rows with their actual exponents. Write \(m_{pq}=v_q(\sigma(p^{e_p}))\) on a step, and assume the row weights obey

\[
                    \sum_q m_{pq}w_{t+1,q}\le e_p w_{t,p}.               \tag{1}
\]

Assume there is a prime of weight \(m\) at the initial date. Stop when a vertex of weight at least \(\beta m\) is reached. Take transitions with probability proportional to \(m_{pq}w_{t+1,q}\). Suppose that at any reachable vertex before stopping with at least \(k\) steps available, the probability of reaching the boundary in the next \(k\) steps is at least a fixed \(\epsilon\in(0,1)\). Then \(N\ll_{e_*,\beta,k,\epsilon}1+\log P\).

Let \(x_{t,p}=\log p/w_{t,p}\) and \(b=(\log P)/m\). By the row equation and (1),

\[
   \mathbb E[x_{t+1,q}\mid(t,p)]\ge x_{t,p}+
      \frac{\log(\sigma(p^{e_p})/p^{e_p})}{e_p w_{t,p}}.
\]

At a boundary vertex \(x-b\le0\), and everywhere \(x-b\le\beta b\). Start at the prime of weight \(m\), where \(x-b\ge0\). Iterate the inequality until the boundary or \(k\lfloor N/k\rfloor\) steps, whichever comes first. The first drift is at least \(1/(2e_*m P^\beta)\) since \(\sigma(p^e)/p^e\ge1+1/p\). All later drifts before stopping have the same sign. On paths that reach a boundary the terminal excess contributes at most zero. On the remaining paths it contributes at most \(\beta b\), and their probability is at most \((1-\epsilon)^{\lfloor N/k\rfloor}\) by iterating the hitting hypothesis. Thus

\[
                  \frac{1}{2e_* P^\beta}\le
                   \beta\log P\,(1-\epsilon)^{\lfloor N/k\rfloor}.
\]

If \(N<k\) the stated conclusion is immediate. Otherwise taking logarithms yields the claimed bound, increasing the constant for bounded \(P\). There is no width, spectral gap, or assumption about column sums in this estimate. Condition (1) is exact and has a direction. Approximate conservation with per-row error fixed as \(P\to\infty\) can overwhelm the drift in this proof.

## 2. Application at span \(5/3\)

In an actual interval admitting the seven roles A, B, C, L, D, H, T from [CONTROL §1](CONTROL.md), allow any number of vertices per role and arbitrary time-dependent incidence. Require the actual outgoing role multiset of each row to be the one in the table and the exponents to be 4 or 2 as specified. Assume all its primes lie in \([P,P^{5/3}]\). Then its length is \(O(1+\log P)\), uniformly in the role counts and incidence.

Use the table's exact integer weights with \(m=42\). Every quartic row goes to H with probability at least \(70/(4\cdot52)>1/3\), and every quadratic row goes to a quartic. This gives \(k=2\) and \(\epsilon=1/3\), with the boundary H of weight 70. From any nonempty high phase an A occurs two steps later via H. From a quadratic starting phase an A occurs within three steps, provided those dates are available. Starting there loses only a bounded number of steps. The same proof treats a closed forward subsystem of an interval satisfying the table.

The symbolic graph has zero row gains, so it can attain equality at the stopping boundary. The proof excludes its exact arithmetic realization for longer intervals by using the strict positive gain. An arbitrary actual deficit row need not be part of these roles. In particular the ordinary counts 7, 8 and 9 alone do not identify exact weights or a boundary with the required hitting probability.
