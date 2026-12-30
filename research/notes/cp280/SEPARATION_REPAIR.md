# Cp280. Repair of cp278 separation bounds, finite real-weight palettes, and a sharp cascade barrier

Independent solo solver paper result (Phase 2 after the `cp279` audit). This note repairs both local §5 defects identified in [cp279 AUDIT_CP276_278.md](../cp279/AUDIT_CP276_278.md) for [cp278 CONNECTIONS.md](../cp278_draft/CONNECTIONS.md) Theorem 2 under separate credit, generalizes the logarithmic separation exponent `cp278` (3) from integer slot weights to arbitrary finite real (including irrational) weight palettes, and constructs an explicit exact real-valued cascade proving that `cp278`'s exponent $d(s) = 1 + \lfloor \log_2(s/16) \rfloor$ is tight at every dyadic slot count $s = 16 \cdot 2^k$ against abstract averaging, exact Euler gains, and prime-spacing lower bounds.

## 1. Statements

Keep the setup and notation of [cp278 CONNECTIONS.md](../cp278_draft/CONNECTIONS.md) §§1–4 (which passed independent paper audit in `cp279`): $a_0 > 1$, $a_{t+1} = \sigma(a_t)$ for $0 \le t < N$, $H = \log a_N$, full prime exponents $e_{ti}$, actual multiplicities $m_{tij} = v_{p_{t+1,j}}(U_{e_{ti}}(p_{ti}))$, and positive real weights $w_{ti} \ge \lambda > 0$ obeying
\[
   \sum_j m_{tij} w_{t+1,j} = e_{ti} w_{ti}, \qquad \sum_i e_{ti} w_{ti} = 1. \tag{1}
\]
Set $\mu_{ti} = e_{ti} w_{ti}$, $P_{tij} = m_{tij} w_{t+1,j} / \mu_{ti}$, $x_{ti} = (\log p_{ti})/w_{ti}$, and $d_{ti} = \mu_{ti}^{-1}\log(U_{e_{ti}}(p_{ti})/p_{ti}^{e_{ti}})$, so $x_t = P_t x_{t+1} - d_t$ and $\bar x_t = \sum_i \mu_{ti} x_{ti} = \log a_t$.

**Theorem 1 (Repaired `cp278` Theorem 2).**
1. *(Constant bound above $1/16$.)* Fix $\lambda > 1/16$, with no restriction on the set of weights beyond (1). Every orbit satisfying (1) has length $N \le L(\lambda)$ for a constant $L(\lambda)$ depending only on $\lambda$.
2. *(General real-weight separation bound.)* Fix $\lambda \in (0, 1/16]$ and a finite subset $\mathcal M \subset [\lambda, 1]$. Every orbit satisfying (1) whose global minimum weight at each source date $0 \le t < N$ lies in $\mathcal M$ satisfies
\[
   N \ll_{\lambda, \mathcal M} (1 + H)^{\lfloor 1/(16\lambda) \rfloor}. \tag{2}
\]

This repairs both local §5 defects of `cp278`: Part 1 replaces final $H = \log a_N$ on $[0, 599]$ by $H' = \log a_{W_0}$ (so unreached vertices in the final reserved suffix cannot invalidate the `cp232` §13 contradiction), and Part 2 replaces the non-uniform mass-threshold halt $s < 16\lambda$ by halting only when the parallel group count reaches $g \ge \lfloor 1/(16\lambda) \rfloor + 1$ and normalizing a minimum-mass group.

**Theorem 2 (Logarithmic separation exponent for arbitrary finite real weight palettes).** Fix $\lambda_0 > 0$ and any finite subset $\mathcal W \subset [\lambda_0, 1]$ (possibly containing irrational numbers with no common denominator). Every orbit satisfying (1) with all weights $w_{ti} \in \mathcal W$ obeys
\[
   N \ll_{\lambda_0, \mathcal W} (1 + H)^{d(\lambda_0)}, \qquad
   d(\lambda_0) = \begin{cases}
      0 & \lambda_0 > 1/16,\\
      1 + \lfloor \log_2(1/(16\lambda_0)) \rfloor & \lambda_0 \le 1/16.
   \end{cases} \tag{3}
\]

Taking $\mathcal W = \{a/s : 1 \le a \le s\}$ and $\lambda_0 = 1/s$ recovers `cp278` (3) with $d(1/s) = d(s)$.

**Theorem 3 (Sharp cascade barrier for abstract averaging, Euler gains, and spacing).** Fix an integer $k \ge 0$ and $\varepsilon \in (0, 1)$, and set $s = 16 \cdot 2^k$, $w = 1/s$. For every sufficiently large $H \ge H_0(k, \varepsilon)$, there exist an integer $N$ and a layered sequence of nonnegative integer multiplicity matrices $M_0, \dots, M_{N-1}$ on $2^{k+1}$ vertices per layer (all with constant exponent $e = 8$, integer weight $\tilde w = 1$, normalized weight $w = 1/s$, row sums and column sums equal to $8$, and at least one odd multiplicity in every row), together with positive real numbers $p_{t,\sigma} = \exp(w x_{t,\sigma}) > 1$ ($0 \le t \le N$, $\sigma \in \{0,1\}^{k+1}$), satisfying:
1. *(Exact Euler recursion.)* For every $0 \le t < N$ and every $\sigma \in \{0,1\}^{k+1}$,
\[
   U_8(p_{t,\sigma}) = 1 + p_{t,\sigma} + \dots + p_{t,\sigma}^8 = \prod_{\tau} p_{t+1,\tau}^{(M_t)_{\sigma,\tau}}, \qquad \bar x_N = H. \tag{4}
\]
2. *(Exact matching of `cp278`'s exponent $d(s) = k + 1$.)* With $m = \lfloor (1-\varepsilon) w H / \log 2 \rfloor$,
\[
   N = T(k, m) := \begin{cases} m & k = 0, \\ \binom{m+1}{k+1} + \sum_{j=1}^{k-1} \binom{m}{j} & k \ge 1, \end{cases}
   \quad\sim\quad \frac{1}{(k+1)!}\left(\frac{(1-\varepsilon) w}{\log 2}\right)^{k+1} H^{k+1} = \Theta_{k,\varepsilon}\bigl(H^{d(s)}\bigr). \tag{5}
\]
3. *(All `cp278` structural invariants satisfied.)* Every connected component on every subinterval has slot total $\ge 16$ (so `cp232` §13 does not apply), $\log N = (k+1)\log H + O_k(1) = o(H)$ (matching `cp238`), there are at most $m = O_k(H)$ disjoint globally connected intervals (matching `cp278` Theorem 1, and likewise at most $m$ disjoint connections at every subtree depth), and $x_{t,\sigma} = H + O(1)$ uniformly.
4. *(Exponentially large scaled $Y$-spread everywhere.)* Setting $\theta = e^{-(1-\varepsilon)w H}$ and $P^* = \exp(w H)$, at every date $t \in \{0, \dots, N\}$ and every base group $\{\tau 0, \tau 1\}$ ($\tau \in \{0,1\}^k$),
\[
   x_{t,\tau 0} - x_{t,\tau 1} \ge \theta, \qquad
   \|Y_t^{(G)}\|_* \gg_k e^{\varepsilon w H} \gg_{k,\varepsilon,C} N^C \quad (\forall\, C > 0) \tag{6}
\]
for every active component $G$ containing $\{\tau 0, \tau 1\}$ (with $Y_{t,\sigma} = w P^*(x_{t,\sigma} - A)$ for any reference $A = H + O(1)$). In particular, the prime-spacing lower bound $V_t > K(t)$ of `cp278` (7) holds automatically at every date and on every subinterval.

**Scope.** Theorem 3 constructs an exact **real-valued** barrier ($p_{t,\sigma} \in \mathbb R_{>1}$, not prime integers). It shows that the superlinear exponent $d(s) = 1 + \lfloor \log_2(s/16) \rfloor$ cannot be improved—not even from $H^2$ to $o(H^2)$ at $s = 32$—by any argument that uses only conserved weights, backward contraction, exact positive Euler gains, `cp238` growth, `cp232` §13 below 16 slots, and scaled-$Y$ spacing bounds. Reaching linear time $O(H)$ for $s \ge 32$ requires genuine integer/prime arithmetic obstructing either long 16-slot connected runs or the repeated spread-resetting reconnection mechanism.

---

## 2. Proof of Theorem 1 (Repair of `cp278` §5)

### Part 1: Constant bound for $\lambda > 1/16$

We induct on $\lfloor 1/\lambda \rfloor \in \{1, 2, \dots, 15\}$. Suppose for contradiction that there exists a sequence of orbits satisfying (1) with floor $\lambda > 1/16$ and unbounded lengths $N \to \infty$. By [cp238](../cp238_work/FINAL_VERIFICATION_AUDIT.md), $\log N = o(H)$ along this sequence, where $H = \log a_N \to \infty$.

**Case A: the maximum number $M$ of disjoint connected intervals tends to infinity.**
Let $r_\lambda := \lceil 1/\lambda \rceil + 1$ and $c_\lambda := \lambda^{r_\lambda} \in (0, 1]$. For $M$ large enough that $M > 600 + r_\lambda$, take $M$ disjoint connected intervals ordered along $[0, N]$ and let $W_0$ be the start date of the last $r_\lambda$ of them. Since each interval has at least one step, $W_0 \ge M - r_\lambda > 600$. Moreover, at most $599$ of the earlier disjoint intervals can meet $[0, 599)$ (at most $598$ contained in $[0, 598]$ and at most one straddling step $(598, 599)$), so $[599, W_0]$ contains at least
\[
   M_1 := M - 599 - r_\lambda \longrightarrow \infty
\]
disjoint connected intervals.

By the support propagation step of [cp278](../cp278_draft/CONNECTIONS.md) §3 applied to the single group of all vertices across the last $r_\lambda$ connected intervals in $[W_0, N]$, every date $t \le W_0$ and every label $i$ at date $t$ satisfies
\[
   x_{ti} \ge \tfrac{1}{2} c_\lambda H, \qquad p_{ti} = \exp(w_{ti} x_{ti}) \ge \exp\!\left(\tfrac{1}{2} \lambda c_\lambda H\right).
\]
Now set
\[
   H' := \bar x_{W_0} = \log a_{W_0}.
\]
Because $\sum_i \mu_{W_0,i} = 1$ and every $x_{W_0,i} \ge \frac{1}{2} c_\lambda H$, we have
\[
   \tfrac{1}{2} c_\lambda H \le H' \le H,
\]
and in particular $H' \to \infty$ and $H \le (2/c_\lambda) H'$. Every layer has at most $\lfloor 1/\lambda \rfloor$ vertices, and every source shift on $[0, W_0)$ obeys $0 < d_{ti} \le 2/(\lambda p_{ti})$, so
\[
   \Delta := \sum_{t=0}^{W_0 - 1} \sum_i d_{ti} \le \frac{2 N}{\lambda^2} \exp\!\left(-\tfrac{1}{2}\lambda c_\lambda H\right) = o(1)
\]
by $\log N = o(H)$.

At date $W_0$, $0 < x_{W_0,i} \le H/\lambda \le \frac{2}{\lambda c_\lambda} H'$, so $\|x_{W_0}\|_* \le \frac{2}{\lambda c_\lambda} H'$. By `cp278` §2, each backward step satisfies $\|x_u\|_* \le \|P_u x_{u+1}\|_* + \sum_i d_{ui}$, and each connected interval contracts $\|\cdot\|_*$ by $\rho_\lambda = (1 - \lambda^3/2)^{1/2} < 1$. Propagating backward from $W_0$ across the $M_1$ disjoint connected intervals in $[599, W_0]$ and then across $[t, 599]$ yields, for every $t \in \{0, 1, \dots, 599\}$,
\[
   \|x_t\|_* \le \rho_\lambda^{M_1} \|x_{W_0}\|_* + \Delta \le \rho_\lambda^{M_1} \frac{2}{\lambda c_\lambda} H' + o(1) = o(H'),
\]
since $M_1 \to \infty$ and $H' \to \infty$. Simultaneously, the mean decreases backward by $\sum_i \mu_{ti} d_{ti} \le \sum_i d_{ti}$ per step, so $H' - \Delta \le \bar x_t \le H'$ for all $t \in [0, 599]$. Because $\mu_{ti} \ge \lambda$, every vertex $(t, i)$ with $0 \le t \le 599$ satisfies
\[
   |x_{ti} - H'| \le |x_{ti} - \bar x_t| + \Delta \le \lambda^{-1/2} \|x_t\|_* + \Delta = o(H'),
\]
so $x_{ti} = (1 + o(1)) H'$ uniformly on $[0, 599]$.

Put $X := \exp(H'/16)$. Since $H' \to \infty$, eventually $X \ge X_0$, where $X_0 \ge 1000$ is the absolute threshold of [cp232 §13](../cp232/WIDTH2_AND_DEG16.md). For every $t \in \{0, 1, \dots, 599\}$:
- monotonicity gives $a_t \le a_{W_0} = \exp(H') = X^{16}$;
- strict $\lambda > 1/16$ gives $\log p_{ti} = w_{ti} x_{ti} \ge \lambda(1 - o(1)) H' > H'/16 = \log X$, so every prime factor of $a_t$ strictly exceeds $X$.

This yields $600$ consecutive iterates $a_0, \dots, a_{599} \le X^{16}$ whose prime factors all exceed $X \ge X_0$, directly contradicting `cp232` §13.

**Case B: the number of disjoint connected intervals stays bounded.**
Pass to a subsequence with a uniform bound $M \le M_0$. Greedily choose successive shortest connected prefixes $[t_0, t_1], [t_1, t_2], \dots, [t_{r-1}, t_r]$ starting at $t_0 = 0$; then $r \le M_0$. For each $1 \le m \le r$ with $t_m > t_{m-1} + 1$, the prefix $[t_{m-1}, t_m - 1]$ is disconnected by minimality of $t_m$; likewise, if $t_r < N$, the final remainder $[t_r, N]$ is disconnected. On any disconnected interval $[u, v]$ ($u < v$), every vertex at $t < v$ has a positive outgoing edge and every vertex at $t > u$ has a positive incoming edge, so every connected component spans all dates $u, \dots, v$, carries a constant positive mass $s \in [\lambda, 1]$, and forms a genuine $\sigma$-orbit of integers $> 1$. Since there are at least two components summing to mass $1$, some component has mass $s \le 1/2$. (If $2\lambda > 1$, no such component can exist, so every piece has length $\le 1$.) Normalizing that component's weights by $s$ gives a genuine orbit satisfying (1) with floor $\tilde\lambda := \lambda/s \ge 2\lambda$. Since $\lfloor 1/(2\lambda) \rfloor < \lfloor 1/\lambda \rfloor$, the induction hypothesis bounds $v - u \le L(2\lambda)$. Hence $N \le r + (r+1) L(2\lambda) \le M_0 + (M_0 + 1) L(2\lambda)$, contradicting $N \to \infty$. This proves Part 1.

### Part 2: Uniform real-weight separation bound (2)

Fix $\lambda \in (0, 1/16]$ and finite $\mathcal M \subset [\lambda, 1]$. Set $k := \lfloor 1/(16\lambda) \rfloor \ge 1$, so that
\[
   \lambda_* := (k + 1)\lambda > \frac{1}{16}
\]
is a fixed constant depending only on $\lambda$. For $g \in \{1, \dots, \lfloor 1/\lambda \rfloor\}$ and $H \ge 0$, let $f(g; H)$ denote the supremum of lengths $N$ of orbits satisfying (1) with global source minima in $\mathcal M$ and $\log a_N \le H$ that admit a partition into $g$ nonempty closed parallel groups (no cross edges at any step, weights in original units summing to $1$ across all $g$ groups).

- **Base range $g \ge k + 1$.** The $g$ positive group masses sum to $1$, so some group $G_*$ has mass $s_* \le 1/g \le 1/(k+1)$. Restricting to $G_*$ and normalizing its weights by $s_*$ yields a genuine $\sigma$-orbit obeying (1) with uniform weight floor $\lambda / s_* \ge (k+1)\lambda = \lambda_* > 1/16$. By Part 1 (which requires no finite-minimum assumption), $N \le L(\lambda_*)$. Thus $f(g; H) \le L(\lambda_*)$ uniformly for all $g \ge k + 1$ and all $H \ge 0$.
- **Inductive step ($g = k, k-1, \dots, 1$).** Given an orbit on $[0, N]$ partitioned into $g \le k$ closed parallel groups, greedily take successive shortest prefixes $[t_0, t_1], \dots, [t_{r-1}, t_r]$ ($t_0 = 0$) that are connected *within every one of the $g$ groups*. By `cp278` Theorem 1, $r \le C_1(\lambda, \mathcal M)(1 + H)$. For every $1 \le m \le r$ with $t_m > t_{m-1} + 1$, the prefix $[t_{m-1}, t_m - 1]$ fails to be connected in at least one of the $g$ groups; replacing that group by its connected components refines the partition to $g' \ge g + 1$ nonempty closed parallel groups on $[t_{m-1}, t_m - 1]$, keeping all original weights, the global minimum condition in $\mathcal M$, and terminal log height $\le H$. The same holds for $[t_r, N]$ if $t_r < N$. Therefore
\[
   N \le r + (r + 1) \max_{g' \ge g+1} f(g'; H).
\]
By downward induction from $g = k + 1$, we obtain $f(g; H) \ll_{\lambda, \mathcal M} (1 + H)^{k + 1 - g}$ for every $1 \le g \le k$. Setting $g = 1$ proves (2). $\square$

---

## 3. Proof of Theorem 2 (Arbitrary finite real weight palettes)

First check the halving identity for $d(\lambda_0)$: if $\lambda_0 \le 1/16$, then
- when $1/32 < \lambda_0 \le 1/16$, $2\lambda_0 > 1/16$ gives $d(2\lambda_0) = 0$ while $\log_2(1/(16\lambda_0)) \in [0, 1)$ gives $d(\lambda_0) = 1 = 1 + d(2\lambda_0)$;
- when $\lambda_0 \le 1/32$, $2\lambda_0 \le 1/16$ gives $d(2\lambda_0) = 1 + \lfloor \log_2(1/(32\lambda_0)) \rfloor = \lfloor \log_2(1/(16\lambda_0)) \rfloor = d(\lambda_0) - 1$.

We prove (3) by induction on $d(\lambda_0) \ge 0$.

- **Base case $d(\lambda_0) = 0$ ($\lambda_0 > 1/16$).** Immediate from Theorem 1, Part 1: $N \le L(\lambda_0)$.
- **Inductive step $d(\lambda_0) \ge 1$ ($\lambda_0 \le 1/16$).** Given a finite set $\mathcal W \subset [\lambda_0, 1]$ and an orbit with all $w_{ti} \in \mathcal W$, apply `cp278` Theorem 1 with floor $\lambda_0$ and minimum set $\mathcal M = \mathcal W$ to bound the number $r$ of greedy shortest connected prefixes $[t_0, t_1], \dots, [t_{r-1}, t_r]$ by $r \le C_1(\lambda_0, \mathcal W)(1 + H)$.

  On each truncated prefix $[t_{m-1}, t_m - 1]$ (when $t_m > t_{m-1} + 1$) and on the final remainder $[t_r, N]$ (when $t_r < N$), the layered graph is disconnected, so it contains a nonempty closed parallel component $G$ of total mass $s \in [\lambda_0, 1/2]$. At any date in $G$, $s = \sum_{i \in G} e_{ti} w_{ti}$ with $e_{ti} \in \mathbb Z_{\ge 1}$ and $w_{ti} \in \mathcal W \subset [\lambda_0, 1]$, forcing $\sum_{i \in G} e_{ti} \le 1/(2\lambda_0)$. Consequently $s$ belongs to the **finite** set
  \[
     \mathcal S_{\le 1/2}(\mathcal W) := \left\{ \sum_{w \in \mathcal W} n_w w : n_w \in \mathbb Z_{\ge 0},\ 0 < \sum_{w \in \mathcal W} n_w w \le \frac{1}{2} \right\},
  \]
  which depends only on $\mathcal W$. Normalizing $G$'s weights by $s$ produces a genuine $\sigma$-orbit of terminal log height $\le H$ obeying (1) whose weights all lie in the finite set
  \[
     \mathcal W_s := \{ w/s : w \in \mathcal W,\ w \le s \} \subset [2\lambda_0, 1].
  \]
  Because $d(2\lambda_0) = d(\lambda_0) - 1$, the induction hypothesis applies to each $s \in \mathcal S_{\le 1/2}(\mathcal W)$ with floor $2\lambda_0$ and palette $\mathcal W_s$, yielding a bound $C(2\lambda_0, \mathcal W_s)(1 + H)^{d(\lambda_0) - 1}$. Taking the maximum over the finite set $\mathcal S_{\le 1/2}(\mathcal W)$ gives
  \[
     N \le r + (r + 1) \max_{s \in \mathcal S_{\le 1/2}(\mathcal W)} C(2\lambda_0, \mathcal W_s)(1 + H)^{d(\lambda_0) - 1} \ll_{\lambda_0, \mathcal W} (1 + H)^{d(\lambda_0)}. \qquad \square
  \]

---

## 4. Proof of Theorem 3 (Sharp nested cascade barrier)

Fix $k \ge 0$ and $\varepsilon \in (0, 1)$, and set $s = 16 \cdot 2^k$, $w = 1/s$, $\mu = 8w = 2^{-(k+1)}$. Label the $2^{k+1}$ vertices of each layer by binary strings $\sigma = (\sigma_k, \sigma_{k-1}, \dots, \sigma_0) \in \{0, 1\}^{k+1}$. Every vertex has fixed exponent $e = 8$ and integer weight $\tilde w = 1$.

### 4.1. Transition matrices and the exact $(k+2)$-dimensional invariant subspace

Define $k + 1$ symmetric doubly-stochastic integer multiplicity matrices $M^{(0)}, M^{(1)}, \dots, M^{(k)}$ (each with all row sums and column sums equal to $8$, and with $P^{(\ell)} := \frac{1}{8} M^{(\ell)}$):
- **$M^{(0)}$** acts independently on every base pair $(\tau 0, \tau 1)$ ($\tau \in \{0,1\}^k$) by the $2 \times 2$ block
  \[
     M_0 := \begin{pmatrix} 7 & 1 \\ 1 & 7 \end{pmatrix}.
  \]
- For each **$\ell \in \{1, \dots, k\}$**, **$M^{(\ell)}$** acts independently on every quadruple $(\tau 00 \rho, \tau 01 \rho, \tau 10 \rho, \tau 11 \rho)$ ($\tau \in \{0,1\}^{k-\ell}$, $\rho \in \{0,1\}^{\ell-1}$) by the $4 \times 4$ block
  \[
     M_{\rm bridge} := \begin{pmatrix}
        7 & 1 & 0 & 0 \\
        1 & 3 & 4 & 0 \\
        0 & 4 & 3 & 1 \\
        0 & 0 & 1 & 7
     \end{pmatrix}.
  \]
Every row of every $M^{(\ell)}$ contains an odd entry and sums to $8$; every column sums to $8$.

Consider the $(k+2)$-dimensional additive subspace $\mathcal A \subset \mathbb R^{2^{k+1}}$ consisting of all vectors
\[
   \hat x(\sigma) = \bar x + \sum_{j=0}^k (-1)^{\sigma_j} \delta_j \qquad (\bar x \in \mathbb R,\ \delta_0, \dots, \delta_k \in \mathbb R).
\]
Direct coordinate evaluation shows that **$\mathcal A$ is exactly invariant under every $P^{(\ell)}$**:
- $P^{(0)}$ leaves $\bar x$ and all $\delta_j$ ($j \ge 1$) fixed, and maps $\delta_0 \mapsto \frac{3}{4} \delta_0$.
- For $1 \le \ell \le k$, writing $C_\tau = \bar x + \sum_{j > \ell} (-1)^{\sigma_j} \delta_j$ and $D_\rho = \sum_{j < \ell - 1} (-1)^{\sigma_j} \delta_j$, the four entries on $(\tau 00\rho, \tau 01\rho, \tau 10\rho, \tau 11\rho)$ are $C_\tau + D_\rho + (\delta_\ell + \delta_{\ell-1},\ \delta_\ell - \delta_{\ell-1},\ -\delta_\ell + \delta_{\ell-1},\ -\delta_\ell - \delta_{\ell-1})$. Multiplying by $\frac{1}{8} M_{\rm bridge}$ gives $C_\tau + D_\rho + (\delta_\ell + \frac{3}{4}\delta_{\ell-1},\ \frac{1}{4}\delta_{\ell-1},\ -\frac{1}{4}\delta_{\ell-1},\ -\delta_\ell - \frac{3}{4}\delta_{\ell-1})$, which lies in $\mathcal A$ with $\bar x$ and all $\delta_j$ ($j \notin \{\ell, \ell-1\}$) unchanged and
\[
   (\delta_\ell,\ \delta_{\ell-1}) \longmapsto \left(\tfrac{1}{2}\delta_\ell + \tfrac{1}{2}\delta_{\ell-1},\ \tfrac{1}{2}\delta_\ell + \tfrac{1}{4}\delta_{\ell-1}\right). \tag{7}
\]

### 4.2. Deterministic recursive schedule $\mathcal S(k, m)$

For integers $\ell \ge 0$ and $r \ge 0$, define a finite backward sequence $\mathcal S(\ell, r)$ of level indices in $\{0, \dots, \ell\}$ recursively:
- $\mathcal S(0, r)$ consists of $r$ copies of $0$ (apply $P^{(0)}$ $r$ times).
- For $\ell \ge 1$, $\mathcal S(\ell, r)$ is the concatenation over $i = 1, 2, \dots, r$ of a single step $\ell$ followed by $\mathcal S(\ell - 1, r - i)$.

Its length $T(\ell, r)$ satisfies $T(0, r) = r$ and $T(\ell, r) = \sum_{i=1}^r (1 + T(\ell - 1, r - i)) = \sum_{j=0}^{r-1}(1 + T(\ell-1, j))$. By induction on $\ell$ and the hockey-stick identity, for all $\ell \ge 1$ and $r \ge 0$,
\[
   T(\ell, r) = \binom{r + 1}{\ell + 1} + \sum_{j=1}^{\ell - 1} \binom{r}{j}.
\]
Notice also that level $\ell$ occurs **exactly $r$ times** in $\mathcal S(\ell, r)$, and between any two consecutive occurrences of level $\ell$, only levels $< \ell$ appear (so the graph splits into two disconnected halves $\{\sigma_\ell = 0\}$ and $\{\sigma_\ell = 1\}$).

**Lemma 1 (Linear lower bound on all gaps).** Let $\theta > 0$. If a vector $\hat x \in \mathcal A$ entering $\mathcal S(\ell, r)$ satisfies $\hat\delta_\ell \ge 2^r \theta$ and $\hat\delta_j \ge \theta$ for all $0 \le j < \ell$, then throughout $\mathcal S(\ell, r)$ and at exit: (i) $\hat\delta_j$ is unchanged for $j > \ell$; (ii) $\hat\delta_j \ge \theta$ for all $0 \le j \le \ell$; and (iii) at exit, $\hat\delta_\ell \ge \theta$.

*Proof.* Induction on $\ell$. For $\ell = 0$, each of the $r$ steps of $P^{(0)}$ multiplies $\hat\delta_0$ by $3/4 > 1/2$, so after $i \le r$ steps $\hat\delta_0 = (3/4)^i \hat\delta_0^{\rm in} \ge 2^{r - i} \theta \ge \theta$. For $\ell \ge 1$, assume before iteration $i \in \{1, \dots, r\}$ that $\hat\delta_\ell \ge 2^{r - (i-1)}\theta$ and $\hat\delta_j \ge \theta$ ($j < \ell$). Applying $P^{(\ell)}$ via (7) produces $\hat\delta'_\ell > \frac{1}{2}\hat\delta_\ell \ge 2^{r-i}\theta$ and $\hat\delta'_{\ell-1} > \frac{1}{2}\hat\delta_\ell \ge 2^{r-i}\theta$, leaving $\hat\delta_j$ unchanged for $j \notin \{\ell, \ell-1\}$. Running $\mathcal S(\ell - 1, r - i)$ preserves $\hat\delta_j$ for $j \ge \ell$ (in particular $\hat\delta'_\ell \ge 2^{r-i}\theta$) and keeps $\hat\delta_j \ge \theta$ for $0 \le j \le \ell - 1$ by the induction hypothesis on $\ell - 1$. After $i = r$, $\hat\delta_\ell \ge \theta$ and all $\hat\delta_j \ge \theta$. $\square$

### 4.3. Exact backward nonlinear Euler integration

Given $H \ge H_0(k, \varepsilon)$, set $\theta := e^{-(1-\varepsilon)w H}$ and $m := \lfloor (1-\varepsilon) w H / \log 2 \rfloor$, so $2^m \theta \le 1$. Let $\ell_{N-1}, \ell_{N-2}, \dots, \ell_0$ be the schedule $\mathcal S(k, m)$ of length $N = T(k, m)$ (indexed backward from $t = N-1$ down to $t = 0$), and set $M_t := M^{(\ell_t)}$, $P_t := P^{(\ell_t)}$.

Initialize at terminal date $N$ by $\hat x_N = x_N \in \mathcal A$ with $\bar x_N = H$, $\hat\delta_{N, k} = 1$, and $\hat\delta_{N, j} = \theta$ for $0 \le j < k$. For $H_0(k, \varepsilon)$ large enough that $k\theta \le 1$, we have $\hat x_N(\sigma) \in [H - 2, H + 2]$ for all $\sigma$. Propagating $\hat x_t := P_t \hat x_{t+1}$ backward gives $\hat x_t(\sigma) \in [H - 2, H + 2]$ by row stochasticity, and Lemma 1 gives $\hat\delta_{t, j} \ge \theta$ at every date $t \in \{0, \dots, N\}$ and every $j \in \{0, \dots, k\}$. In particular, every base group satisfies
\[
   \hat x_t(\tau 0) - \hat x_t(\tau 1) = 2 \hat\delta_{t,0} \ge 2\theta \qquad (\forall\, t \in \{0,\dots,N\},\ \forall\, \tau \in \{0,1\}^k). \tag{8}
\]

Now define the exact Euler shift function on $[(\log 2)/w, \infty)$:
\[
   d(x) := \frac{1}{8w}\log\!\left(\sum_{j=0}^8 e^{-j w x}\right), \qquad f(x) := x + d(x).
\]
For $u = e^{-wx} \le 1/2$, we have $\sum_{j=1}^8 u^j < 2u$ and $\sum_{j=1}^8 j u^j \le u/(1-u)^2 \le 4u$, whence
\[
   0 < d(x) < \frac{1}{4w} e^{-wx}, \qquad -\frac{1}{2} u \le d'(x) < 0, \qquad f'(x) \ge \frac{3}{4} > 0.
\]
Hence $f$ is strictly increasing on $[(\log 2)/w, \infty)$. Choose $H_0(k, \varepsilon)$ large enough that $H - 3 \ge (\log 2)/w$, $\frac{1}{4w} e^{-w(H-3)} < \frac{1}{2}$, and
\[
   N \cdot \frac{1}{4w} e^{-w(H - 3)} \le \frac{1}{2}\theta = \frac{1}{2} e^{-(1-\varepsilon)w H}, \tag{9}
\]
which holds for all large $H$ because $N = O_k(H^{k+1})$ whereas $e^{\varepsilon w H}$ grows exponentially in $H$.

By backward induction on $t = N, N-1, \dots, 0$, we construct $x_t$ satisfying $f(x_{t,\sigma}) = (P_t x_{t+1})_\sigma$ and $\|x_t - \hat x_t\|_\infty \le (N - t) \frac{1}{4w} e^{-w(H-3)}$:
- At $t = N$, $x_N = \hat x_N$.
- Assuming the bound at $t + 1$, (9) implies $\|x_{t+1} - \hat x_{t+1}\|_\infty \le \frac{1}{2}\theta \le \frac{1}{2}$, so $(P_t x_{t+1})_\sigma \ge \min_\tau x_{t+1,\tau} \ge H - 5/2 > H - 3 + \frac{1}{4w} e^{-w(H-3)} > f(H - 3)$. By strict monotonicity of $f$, there is a unique $x_{t,\sigma} > H - 3 \ge (\log 2)/w$ with $f(x_{t,\sigma}) = (P_t x_{t+1})_\sigma$. Writing $x_t - \hat x_t = P_t(x_{t+1} - \hat x_{t+1}) - d(x_t)$ and using $\|P_t v\|_\infty \le \|v\|_\infty$ together with $0 < d(x_{t,\sigma}) < \frac{1}{4w} e^{-w(H-3)}$ completes the induction.

Exponentiating $8w(x_{t,\sigma} + d(x_{t,\sigma})) = 8w(P_t x_{t+1})_\sigma = \sum_\tau (M_t)_{\sigma,\tau} w x_{t+1,\tau}$ yields the exact polynomial identity (4) for $p_{t,\sigma} = \exp(w x_{t,\sigma}) > 1$. Combining (8) with $\|x_t - \hat x_t\|_\infty \le \frac{1}{2}\theta$ gives $x_{t,\tau 0} - x_{t,\tau 1} \ge \theta$ at every date $t$ and every base group $\tau$. Since $x_{t,\sigma} \in [H - 3, H + 3]$ everywhere, any active component $G$ containing $\{\tau 0, \tau 1\}$ has
\[
   \|Y_t^{(G)}\|_* \ge \sqrt{\frac{\mu}{2}}\, w P^* (x_{t,\tau 0} - x_{t,\tau 1}) \ge 2^{-(k+2)/2} w e^{\varepsilon w H},
\]
proving (6). Finally, every connected component of every $M^{(\ell)}$ contains at least one base pair $\{\tau 0, \tau 1\}$ of slot weight $16$, and every globally connected interval must include at least one of the $m$ occurrences of $M^{(k)}$ in $\mathcal S(k, m)$, verifying all claims of Theorem 3. $\square$

---

## 5. Exact and high-precision computational verification

The standalone script [verify_cascade.py](../../experiments/cp280/verify_cascade.py) (output archived in [RESULT.json](../../experiments/cp280/RESULT.json)) verifies:
1. Exact rational-arithmetic invariance of $\mathcal A$ under $M_0$ and $M_{\rm bridge}$, exact row/column sums $= 8$ with odd entries, exact combinatorial agreement of $T(\ell, r)$ through $\ell \le 5, r \le 13$, and exact agreement of $d(\lambda_0)$ with `cp278` (3) for $s = 1, \dots, 200$ plus the halving identity $d(\lambda_0) = 1 + d(2\lambda_0)$ across rational floors.
2. High-precision (60-digit `mpmath`) backward integration of the exact nonlinear Euler recursion (4) with $\varepsilon = 1/2$ for $k = 0, 1, 2$ ($s = 16, 32, 64$):

| $k$ | $s = 16\cdot 2^k$ | $H$ | $m$ | $N = T(k,m)$ | $N / H^{k+1}$ | $\max \|x - \hat x\|_\infty / \theta$ | $\min \Delta_{\rm grp}/\theta$ | $\min \|Y^{(G)}\|_* / N$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $0$ | $16$ | $400$ | $18$ | $18$ | $4.500\times 10^{-2}$ | $1.342\times 10^{-4}$ | $3025.6$ | $1.410\times 10^{6}$ |
| $0$ | $16$ | $800$ | $36$ | $36$ | $4.500\times 10^{-2}$ | $1.000\times 10^{-9}$ | $4.577\times 10^{6}$ | $2.861\times 10^{14}$ |
| $1$ | $32$ | $800$ | $18$ | $171$ | $2.672\times 10^{-4}$ | $2.549\times 10^{-3}$ | $2.0000$ | $3.468\times 10^{1}$ |
| $1$ | $32$ | $1600$ | $36$ | $666$ | $2.602\times 10^{-4}$ | $3.700\times 10^{-8}$ | $2.0000$ | $2.389\times 10^{6}$ |
| $1$ | $32$ | $3200$ | $72$ | $2628$ | $2.566\times 10^{-4}$ | $2.028\times 10^{-18}$ | $2.0000$ | $4.359\times 10^{16}$ |
| $2$ | $64$ | $2400$ | $27$ | $3303$ | $2.389\times 10^{-7}$ | $1.901\times 10^{-4}$ | $2.0000$ | $3.288\times 10^{2}$ |
| $2$ | $64$ | $3200$ | $36$ | $7806$ | $2.382\times 10^{-7}$ | $8.673\times 10^{-7}$ | $2.0000$ | $7.206\times 10^{4}$ |

Every step in all seven runs satisfied $|x_{t,\sigma} + d(x_{t,\sigma}) - (P_t x_{t+1})_\sigma| < 10^{-50}$.
