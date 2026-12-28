# Unbounded-Width Atomic Mass Conservation and Torus-Free Cyclotomic Scale Collapse (`cp265`)

**Status.** Solo paper mathematics with symbolic/numerical verification receipt ([verify_cp265.py](../../experiments/cp265/verify_cp265.py), [RESULT.json](../../experiments/cp265/RESULT.json)); independent review pending. Does **not** yet prove unconditional exponential growth or full Erdős #410; eliminates the finite-shape / bounded-width hypothesis ($\omega(a_t) = O(1)$) for the entire atomic spectrum of slow orbits under the absence of Type-II (huge-exponent) atoms, isolating the completely diffuse unbounded-width regime ($\mu_t = 0$ a.s.) and Type-II atoms as the remaining unbounded-width walls.

---

## 1. Compact ordered-mass weak limit for arbitrary unbounded-width slow intervals

Let $(a_0^{(n)}, \dots, a_{N_n}^{(n)})$ be any sequence of finite $\sigma$-orbit segments ($a_{t+1}^{(n)} = \sigma(a_t^{(n)})$, $a_0^{(n)} \ge 2$) with $N_n \to \infty$ and slow growth
\[
  \frac{L_{N_n}^{(n)} - L_0^{(n)}}{N_n} \longrightarrow 0, \qquad L_t^{(n)} := \log a_t^{(n)}.
\]
We impose **no bound** on the number of distinct prime factors $\omega(a_t^{(n)})$ (which may diverge arbitrarily fast) and **no global exponent bound** on the diffuse primes.

Pick $T_n \in \{0, 1, \dots, N_n - 1\}$ uniformly at random and shift indices by $T_n$. Since $a_{t+1} = \sigma(a_t) \ge a_t + 1$, we have $L_{T_n + t}^{(n)} \ge \log(2 + T_n + t) \xrightarrow{P} \infty$ for every fixed $t \in \mathbb{Z}$. Moreover, $\mathbb{E}[\Delta L_{T_n}^{(n)}] = (L_{N_n}^{(n)} - L_0^{(n)})/N_n \to 0$ (where $\Delta L_r := L_{r+1} - L_r > 0$), so for every fixed $t \in \mathbb{Z}$:
1. $\Delta L_{T_n + t}^{(n)} \xrightarrow{P} 0$, and hence $L_{T_n + t + 1}^{(n)} / L_{T_n + t}^{(n)} \xrightarrow{P} 1$;
2. since $\frac{\sigma(m)}{m} = \prod_{p^e \parallel m}(1 + p^{-1} + \cdots + p^{-e}) \ge 1 + \sum_{p \mid m} p^{-1}$, whenever $\Delta L < \log 2$ we have $\sum_{p \mid m} p^{-1} \le e^{\Delta L} - 1 \le 2\Delta L$, so
   \[
     p_{\min}\!\left(a_{T_n + t}^{(n)}\right) \xrightarrow{P} \infty \qquad \text{and} \qquad \sum_{p \mid a_{T_n + t}^{(n)}} \frac{1}{p} \xrightarrow{P} 0.
   \]

At each date $t$, write the prime-power factorization of $a_{T_n+t}^{(n)}$ as
\[
  a_{T_n + t}^{(n)} = \prod_{i=1}^{\omega(a_{T_n+t}^{(n)})} \left(p_{t,i}^{(n)}\right)^{e_{t,i}^{(n)}},
\]
ordered canonically by weakly decreasing normalized log-mass
\[
  s_{t,i}^{(n)} := \frac{e_{t,i}^{(n)} \log p_{t,i}^{(n)}}{L_{T_n + t}^{(n)}} \in (0, 1], \qquad s_{t,1}^{(n)} \ge s_{t,2}^{(n)} \ge \cdots \ge s_{t,\omega}^{(n)} > 0,
\]
breaking ties by decreasing $p_{t,i}^{(n)}$; pad with $s_{t,i}^{(n)} = 0$, $u_{t,i}^{(n)} = 0$, $e_{t,i}^{(n)} = 0$ for $i > \omega(a_{T_n+t}^{(n)})$. Set $u_{t,i}^{(n)} := (\log p_{t,i}^{(n)})/L_{T_n+t}^{(n)} \in [0, 1]$, so $s_{t,i}^{(n)} = e_{t,i}^{(n)} u_{t,i}^{(n)}$. For each $i, j \in \mathbb{N}$, record:
- the transfer multiplicity $m_{t,i,j}^{(n)} := v_{p_{t+1,j}^{(n)}}\!\big(\sigma((p_{t,i}^{(n)})^{e_{t,i}^{(n)}})\big) \in \overline{\mathbb{N}} := \mathbb{Z}_{\ge 0} \cup \{\infty\}$ and column-normalized mass fraction $F_{t,i,j}^{(n)} := m_{t,i,j}^{(n)} / e_{t+1,j}^{(n)} \in [0, 1]$ (set to $0$ if $e_{t+1,j}^{(n)} = 0$);
- for each squarefree odd $d \ge 3$, the cyclotomic valuation $\nu_{t,i,j,d}^{(n)} := v_{p_{t+1,j}^{(n)}}(\Phi_d(p_{t,i}^{(n)})) \in \overline{\mathbb{N}}$ (when $d \mid e_{t,i}^{(n)} + 1$, else $0$) and orientation $c_{t,i,j,d}^{(n)} \in (\mathbb{Z}/d\mathbb{Z})^\times \cup \{0\}$ defined as follows: for $q = p_{t+1,j}^{(n)} > d$ with $q \equiv 1 \pmod d$, fix canonically the prime ideal $\mathfrak{q}_j \subset \mathcal{O}_d = \mathbb{Z}[\zeta_d]$ above $q$ with smallest residue $r \in \{1, \dots, q-1\}$ satisfying $\zeta_d \equiv r \pmod{\mathfrak{q}_j}$; when $q \mid \Phi_d(p_{t,i}^{(n)})$, let $c_{t,i,j,d}^{(n)} \in (\mathbb{Z}/d\mathbb{Z})^\times$ be the unique residue with $p_{t,i}^{(n)} \equiv r^c \pmod q$ (else $0$);
- the residue class $p_{t,i}^{(n)} \bmod 3 \in \{0, 1, 2\}$ (padded with $0$) and pairwise prime ratios $\rho_{t,i,j}^{(n)} := p_{t,i}^{(n)} / p_{t,j}^{(n)} \in [0, \infty]$;
- the decay gauges $1/L_{T_n+t}^{(n)}$, $1/p_{\min}(a_{T_n+t}^{(n)}) \in [0, 1]$, and $\Delta L_{T_n+t}^{(n)} \in [0, \infty]$.

All coordinates at date $t$ live in a countable product $\mathcal{X}$ of compact metrizable spaces, hence $\Omega := \mathcal{X}^{\mathbb{Z}}$ is compact metrizable (Polish). By Prokhorov's theorem, the shifted empirical laws admit a weakly convergent subsequence $\mathbb{P}_{n_k} \Rightarrow \mathbb{P}$ where $\mathbb{P}$ is a **shift-invariant** probability measure on $\Omega$, and by Skorokhod's representation theorem we may realize $\omega^{(k)} \sim \mathbb{P}_{n_k}$ and $\omega \sim \mathbb{P}$ on a common probability space with $\omega^{(k)} \to \omega$ almost surely. Almost surely in the limit, $1/L_{T_{n_k}+t}^{(n_k)} \to 0$, $p_{\min}(a_{T_{n_k}+t}^{(n_k)}) \to \infty$, and $\Delta L_{T_{n_k}+t}^{(n_k)} \to 0$ for every $t \in \mathbb{Z}$ (in particular every $e_{t,i} \in \{0, 2, 4, \dots, \infty\}$ is even whenever finite and positive, since odd $e$ forces $2 \mid \sigma(p^e)$ and hence $p_{\min}(a_{t+1}) = 2$).

### Atomic vs. diffuse decomposition

At each date $t \in \mathbb{Z}$, partition the limiting prime spectrum into three disjoint pieces:
- **Type-I (large-prime) atoms:** $\mathcal{A}_t^{\mathrm{I}} := \{i \in \mathbb{N} : u_{t,i} > 0\}$.
- **Type-II (huge-exponent) atoms:** $\mathcal{A}_t^{\mathrm{II}} := \{i \in \mathbb{N} : s_{t,i} > 0,\ u_{t,i} = 0\}$.
- **Total atoms:** $\mathcal{A}_t := \mathcal{A}_t^{\mathrm{I}} \cup \mathcal{A}_t^{\mathrm{II}} = \{i \in \mathbb{N} : s_{t,i} > 0\}$, which is always an initial segment of $\mathbb{N}$ (finite or all of $\mathbb{N}$) since $s_{t,1} \ge s_{t,2} \ge \cdots$.
- **Total atomic mass** $\mu_t := \sum_{i \in \mathcal{A}_t} s_{t,i} = \mu_t^{\mathrm{I}} + \mu_t^{\mathrm{II}} \in [0, 1]$; the remaining mass $1 - \mu_t \in [0, 1]$ resides in the **diffuse cloud** $\mathcal{D}_t$.

Note that almost surely, $i \in \mathcal{A}_t^{\mathrm{I}} \iff (s_{t,i} > 0 \text{ and } e_{t,i} < \infty)$: if $u_{t,i} > 0$, then for large $k$, $e_{t,i}^{(k)} = s_{t,i}^{(k)} / u_{t,i}^{(k)} \le 2 / u_{t,i}$ stabilizes to a finite integer $e_{t,i} \ge 1$ with $s_{t,i} = e_{t,i} u_{t,i} > 0$; conversely, if $s_{t,i} > 0$ and $e_{t,i} < \infty$, then $e_{t,i}^{(k)} = e_{t,i} \ge 1$ for large $k$ and $u_{t,i} = s_{t,i} / e_{t,i} > 0$. Thus $\mathcal{A}_t^{\mathrm{II}} = \{i \in \mathbb{N} : s_{t,i} > 0,\ e_{t,i} = \infty\}$.

---

## 2. Exact atomic mass conservation and vanishing diffuse leak

**Theorem 1 (Zero Diffuse-to-Type-I Edges and Exact Atomic Mass Conservation).**
Let $\mathbb{P}$ be any shift-invariant weak limit of slow $\sigma$-orbit segments as in Section 1.
1. *(Zero diffuse-to-Type-I edges, unconditional.)* Almost surely, for every $t \in \mathbb{Z}$ and every Type-I atom $j \in \mathcal{A}_{t+1}^{\mathrm{I}}$, every index $i$ with $m_{t,i,j}^{(k)} \ge 1$ for infinitely many $k$ satisfies
   \[
     s_{t,i} \ge u_{t+1,j} > 0 \qquad \text{and} \qquad i \le \left\lfloor \frac{1}{u_{t+1,j}} \right\rfloor.
   \]
   In particular, $j$ has finite in-degree $\le e_{t+1,j}$, receives all of its mass exclusively from atoms $\mathcal{A}_t$, and satisfies the exact finite column sum
   \[
     \sum_{i \in \mathcal{A}_t} F_{t,i,j} = 1, \qquad \sum_{i \in \mathcal{A}_t} m_{t,i,j} = e_{t+1,j}.
   \]
   Consequently, almost surely $\mu_{t+1}^{\mathrm{I}} \le \mu_t^{\mathrm{I}} + \mu_t^{\mathrm{II}} = \mu_t$.

2. *(Exact atomic mass conservation under absence of Type-II atoms.)* Assume **no Type-II atoms**: $\mathcal{A}_t^{\mathrm{II}} = \emptyset$ a.s. (equivalently $\mu_t^{\mathrm{II}} = 0$ a.s., which holds automatically if exponents on macroscopic prime powers are bounded, with **no exponent bound on the diffuse cloud**). Then almost surely for every $t \in \mathbb{Z}$:
   - *(Dichotomy)* $\mu_{t+1} = \mu_t$ a.s., so on every ergodic component either $\mu_t \equiv 0$ (**completely diffuse regime**) or $\mu_t \equiv \mu \in (0, 1]$ (**partially atomic regime**, with arbitrary diffuse mass $1 - \mu \in [0, 1)$ and possibly infinite $\mathcal{A}_t$ and $\omega(a_t) \to \infty$);
   - *(Exact row-mass conservation)* for **every** atom $i \in \mathcal{A}_t$,
     \[
       \sum_{j \in \mathcal{A}_{t+1}} F_{t,i,j} s_{t+1,j} = s_{t,i};
     \]
   - *(Vanishing finite-cutoff tail/diffuse leak)* setting $K_0 := \min(K, |\mathcal{A}_{t+1}|)$ for any integer $K \ge 1$, the total log-mass transferred from atom $i \in \mathcal{A}_t$ to all indices $j > K_0$ (tiny atoms $j > K$ plus the entire unbounded diffuse cloud $\mathcal{D}_{t+1}$) satisfies
     \[
       \lim_{k \to \infty} \frac{1}{L_{T_{n_k}+t+1}^{(n_k)}} \sum_{j > K_0} m_{t,i,j}^{(k)} \log p_{t+1,j}^{(k)} = \tau_i(K_0) := s_{t,i} - \sum_{j=1}^{K_0} F_{t,i,j} s_{t+1,j} \xrightarrow{K \to \infty} 0.
     \]
     In particular, if $|\mathcal{A}_{t+1}| < \infty$, then $\tau_i(|\mathcal{A}_{t+1}|) = 0$ identically: the entire unbounded diffuse cloud $\mathcal{D}_{t+1}$ receives $o(L_t)$ log-mass from every atom $i \in \mathcal{A}_t$.

*Proof.*
For (1), fix a typical $\omega$ along the Skorokhod realization $\omega^{(k)} \to \omega$, and let $j \in \mathcal{A}_{t+1}^{\mathrm{I}}(\omega)$ so $u_{t+1,j} > 0$. Fix any rational $\eta \in (0, u_{t+1,j})$. For all sufficiently large $k$, we have $u_{t+1,j}^{(k)} > \eta$ and $L_{T_{n_k}+t}^{(n_k)} \ge 2/\eta$. Whenever $m_{t,i,j}^{(k)} \ge 1$, we have $p_{t+1,j}^{(k)} \mid \sigma((p_{t,i}^{(k)})^{e_{t,i}^{(k)}})$ and therefore
\[
  \log p_{t+1,j}^{(k)} \le \log \sigma\!\left((p_{t,i}^{(k)})^{e_{t,i}^{(k)}}\right) < e_{t,i}^{(k)} \log p_{t,i}^{(k)} + \log 2 < e_{t,i}^{(k)} \log p_{t,i}^{(k)} + 1.
\]
Since $a_{T_{n_k}+t+1}^{(n_k)} = \sigma(a_{T_{n_k}+t}^{(n_k)}) > a_{T_{n_k}+t}^{(n_k)}$, we have $L_{T_{n_k}+t+1}^{(n_k)} > L_{T_{n_k}+t}^{(n_k)}$ deterministically. Dividing by $L_{T_{n_k}+t}^{(n_k)}$ yields
\[
  u_{t+1,j}^{(k)} = \frac{\log p_{t+1,j}^{(k)}}{L_{T_{n_k}+t+1}^{(n_k)}} < \frac{\log p_{t+1,j}^{(k)}}{L_{T_{n_k}+t}^{(n_k)}} < s_{t,i}^{(k)} + \frac{1}{L_{T_{n_k}+t}^{(n_k)}}. \tag{1}
\]
Because $s_{t,1}^{(k)} \ge s_{t,2}^{(k)} \ge \cdots \ge s_{t,i}^{(k)}$ and $\sum_{r=1}^i s_{t,r}^{(k)} \le 1$, we have $s_{t,i}^{(k)} \le 1/i$. Hence $1/i \ge s_{t,i}^{(k)} > \eta - \eta/2 = \eta/2$, forcing $i \le I(\eta) := \lfloor 2/\eta \rfloor$. Thus for all large $k$, $m_{t,i,j}^{(k)} = 0$ and $F_{t,i,j}^{(k)} = 0$ for all $i > I(\eta)$, giving the exact finite identities $\sum_{i=1}^{I(\eta)} m_{t,i,j}^{(k)} = e_{t+1,j}^{(k)}$ and $\sum_{i=1}^{I(\eta)} F_{t,i,j}^{(k)} = 1$. Letting $k \to \infty$ (with $I(\eta)$ fixed) preserves both finite sums; passing to the limit in (1) gives $s_{t,i} \ge u_{t+1,j} > 0$ for every $i$ with $m_{t,i,j} > 0$, hence $i \in \mathcal{A}_t$ and $i \le 1/s_{t,i} \le \lfloor 1/u_{t+1,j} \rfloor$.

Next, for every $i \in \mathbb{N}$ and every finite $K \ge 1$, since $e \log p < \log \sigma(p^e) < e \log p + 2/p$,
\[
  \sum_{j=1}^K F_{t,i,j}^{(k)} s_{t+1,j}^{(k)} \le \sum_{j \ge 1} F_{t,i,j}^{(k)} s_{t+1,j}^{(k)} = \frac{\log \sigma((p_{t,i}^{(k)})^{e_{t,i}^{(k)}})}{L_{T_{n_k}+t+1}^{(n_k)}} = \frac{L_{T_{n_k}+t}^{(n_k)}}{L_{T_{n_k}+t+1}^{(n_k)}} s_{t,i}^{(k)} + O\!\left(\frac{1}{p_{\min}(a_{T_{n_k}+t}^{(n_k)}) L_{T_{n_k}+t+1}^{(n_k)}}\right). \tag{2}
\]
Letting $k \to \infty$ gives $\sum_{j=1}^K F_{t,i,j} s_{t+1,j} \le s_{t,i}$ for every $K \ge 1$, and taking $K \to \infty$ gives
\[
  \sum_{j \in \mathcal{A}_{t+1}} F_{t,i,j} s_{t+1,j} \le s_{t,i} \qquad (\forall i \in \mathbb{N}). \tag{3}
\]
Summing over $j \in \mathcal{A}_{t+1}^{\mathrm{I}}$ and applying Tonelli's theorem to the nonnegative terms $F_{t,i,j} s_{t+1,j}$ yields
\[
  \mu_{t+1}^{\mathrm{I}} = \sum_{j \in \mathcal{A}_{t+1}^{\mathrm{I}}} s_{t+1,j} = \sum_{j \in \mathcal{A}_{t+1}^{\mathrm{I}}} \sum_{i \in \mathcal{A}_t} F_{t,i,j} s_{t+1,j} = \sum_{i \in \mathcal{A}_t} \sum_{j \in \mathcal{A}_{t+1}^{\mathrm{I}}} F_{t,i,j} s_{t+1,j} \le \sum_{i \in \mathcal{A}_t} s_{t,i} = \mu_t. \tag{4}
\]

For (2), when $\mathcal{A}_t^{\mathrm{II}} = \emptyset$ a.s., we have $\mathcal{A}_t = \mathcal{A}_t^{\mathrm{I}}$ and $\mu_t = \mu_t^{\mathrm{I}}$, so (4) reads $\mu_{t+1} \le \mu_t$ a.s. Since $\mu_t \in [0, 1]$ is bounded and stationary, $\mathbb{E}[\mu_t - \mu_{t+1}] = 0$ with $\mu_t - \mu_{t+1} \ge 0$ a.s., forcing $\mu_{t+1} = \mu_t$ a.s. Equality must therefore hold in (4), and hence in every term of (3) for $i \in \mathcal{A}_t$:
\[
  \sum_{j \in \mathcal{A}_{t+1}} F_{t,i,j} s_{t+1,j} = s_{t,i} \qquad (\forall i \in \mathcal{A}_t).
\]
Finally, subtracting $\sum_{j=1}^{K_0} F_{t,i,j}^{(k)} s_{t+1,j}^{(k)}$ from the identity in (2) and letting $k \to \infty$ (with $K_0 = \min(K, |\mathcal{A}_{t+1}|)$ fixed!) gives
\[
  \frac{1}{L_{T_{n_k}+t+1}^{(n_k)}} \sum_{j > K_0} m_{t,i,j}^{(k)} \log p_{t+1,j}^{(k)} = \sum_{j \ge 1} F_{t,i,j}^{(k)} s_{t+1,j}^{(k)} - \sum_{j=1}^{K_0} F_{t,i,j}^{(k)} s_{t+1,j}^{(k)} \xrightarrow{k \to \infty} s_{t,i} - \sum_{j=1}^{K_0} F_{t,i,j} s_{t+1,j} = \tau_i(K_0),
\]
which tends to $0$ as $K \to \infty$ by exact row-mass conservation (and equals $0$ once $K \ge |\mathcal{A}_{t+1}|$ if $|\mathcal{A}_{t+1}| < \infty$). $\square$

---

## 3. Exact $W = 1$ lifting and Torus-Free Galois Scale Collapse

Assume throughout Sections 3–4 that $\mathcal{A}_t^{\mathrm{II}} = \emptyset$ a.s. (no Type-II atoms). Fix a squarefree odd integer $d \ge 3$, set $\mathcal{U}_d^+ := \{a \in \mathbb{Z} : 1 \le a < d/2,\ \gcd(a, d) = 1\}$ of size $n_d := \varphi(d)/2$, and define the (possibly countably infinite) set of $d$-active atoms
\[
  P_{t,d}^{\mathcal{A}} := \{i \in \mathcal{A}_t : d \mid e_{t,i} + 1\}.
\]
Define the signed atomic cyclotomic transfer matrix $S_{t,d}^{\mathcal{A}}$ with rows indexed by $(i, a) \in P_{t,d}^{\mathcal{A}} \times \mathcal{U}_d^+$ and columns indexed by $(j, u) \in \mathcal{A}_{t+1} \times \mathcal{U}_d^+$ via
\[
  (S_{t,d}^{\mathcal{A}})_{(i,a),\,(j,u)} := \begin{cases}
    +\nu_{t,i,j,d} & \text{if } c_{t,i,j,d} \ne 0 \text{ and } u \equiv a \, c_{t,i,j,d}^{-1} \pmod d, \\
    -\nu_{t,i,j,d} & \text{if } c_{t,i,j,d} \ne 0 \text{ and } u \equiv -a \, c_{t,i,j,d}^{-1} \pmod d, \\
    0 & \text{otherwise.}
  \end{cases}
\]
By construction, on the $k$-th realization (for all large $k$ so that $p_{\min}(a_{T_{n_k}+t+1}^{(n_k)}) > d$, making every $q = p_{t+1,j}^{(k)}$ unramified and split completely in $\mathcal{O}_d = \mathbb{Z}[\zeta_d]$ when $q \mid \Phi_d(p_{t,i}^{(k)})$), the entry $(S_{t,d}^{\mathcal{A}})_{(i,a),(j,u)}$ is the stabilized exact valuation $v_{\sigma_u(\mathfrak{q}_j)}\!\big((p_{t,i}^{(k)} - \zeta_d^a)/(p_{t,i}^{(k)} - \zeta_d^{-a})\big)$ for every $i \in P_{t,d}^{\mathcal{A}}$ and $j \in \mathcal{A}_{t+1}$.

For any **finite** subset $\mathcal{S} \subseteq P_{t,d}^{\mathcal{A}}$, let $S_{t,d}^{\mathcal{A}}|_{\mathcal{S}}$ denote the restriction of $S_{t,d}^{\mathcal{A}}$ to the $|\mathcal{S}| n_d$ rows $\mathcal{S} \times \mathcal{U}_d^+$ (keeping all atomic columns $\mathcal{A}_{t+1} \times \mathcal{U}_d^+$), and let
\[
  K_{\mathcal{S}} := \ker_{\mathbb{Q}}\!\left((S_{t,d}^{\mathcal{A}}|_{\mathcal{S}})^T\right) = \left\{b \in \mathbb{Q}^{\mathcal{S} \times \mathcal{U}_d^+} : \sum_{i \in \mathcal{S}} \sum_{a \in \mathcal{U}_d^+} b_{i,a} (S_{t,d}^{\mathcal{A}})_{(i,a),(j,u)} = 0 \ \ \forall (j, u) \in \mathcal{A}_{t+1} \times \mathcal{U}_d^+\right\}.
\]
Partition $\mathcal{S}$ into **asymptotic scale equivalence classes** $\mathcal{E}_1 \prec \mathcal{E}_2 \prec \cdots \prec \mathcal{E}_m$ ($m =: m_d^{\mathrm{size}}(\mathcal{S})$), where $i \sim_{\mathrm{size}} i' \iff \rho_{t,i,i'} = \lim_{k\to\infty} p_{t,i}^{(k)} / p_{t,i'}^{(k)} \in (0, \infty)$, ordered so that $p_{t,i}^{(k)} / p_{t,i'}^{(k)} \to 0$ whenever $i \in \mathcal{E}_\alpha$, $i' \in \mathcal{E}_\beta$ with $\alpha < \beta$. Inside each class $\mathcal{E}_\alpha$, pick a base representative $i_\alpha \in \mathcal{E}_\alpha$ and write $\lambda_i := \rho_{t,i,i_\alpha} \in (0, \infty)$.

**Lemma 2 (Two-Prime Non-Cancellation in $K_d$).**
Let $d \ge 3$ be squarefree odd and let $b_1, b_2 \in \mathbb{Z}^{\mathcal{U}_d^+} \setminus \{0\}$. Then there is no sequence of pairs of distinct integers $p_1^{(k)} \ne p_2^{(k)}$ with $\min(p_1^{(k)}, p_2^{(k)}) \to \infty$ satisfying
\[
  W\!\left(p_1^{(k)}, p_2^{(k)}\right) := \prod_{a \in \mathcal{U}_d^+} \left(\frac{p_1^{(k)} - \zeta_d^a}{p_1^{(k)} - \zeta_d^{-a}}\right)^{b_{1,a}} \left(\frac{p_2^{(k)} - \zeta_d^a}{p_2^{(k)} - \zeta_d^{-a}}\right)^{b_{2,a}} = 1 \qquad (\forall k).
\]

*Proof.* Passing to a subsequence, $p_2^{(k)} / p_1^{(k)} \to \lambda \in [0, \infty]$. For every $u \in \mathcal{U}_d^+$, taking $\frac{1}{-2i}\log \sigma_u(W(p_1^{(k)}, p_2^{(k)})) = 0$ (principal branch, valid for large $k$ since $|\sigma_u(W) - 1| \to 0$) yields
\[
  \sum_{a \in \mathcal{U}_d^+} \sum_{r=1}^\infty \frac{\sin(2\pi r u a / d)}{r} \left(\frac{b_{1,a}}{(p_1^{(k)})^r} + \frac{b_{2,a}}{(p_2^{(k)})^r}\right) = 0 \qquad (\forall u \in \mathcal{U}_d^+). \tag{5}
\]
By Galois sine-matrix invertibility ([cp264/OMITTED_FACTOR_TORUS_COLLAPSE.md](../cp264/OMITTED_FACTOR_TORUS_COLLAPSE.md), Lemma 3), the $n_d \times n_d$ real matrix $M_d = (\sin(2\pi u a / d))_{u,a \in \mathcal{U}_d^+}$ is invertible because $d$ is squarefree odd. If $\lambda = 0$ or $\lambda = \infty$, multiplying (5) by $\min(p_1^{(k)}, p_2^{(k)})$ and letting $k \to \infty$ gives $M_d b_i = 0$ for the smaller prime, contradicting $b_i \ne 0$. Hence $\lambda \in (0, \infty)$, and multiplying (5) by $p_1^{(k)}$ gives $M_d(b_1 + b_2/\lambda) = 0$, hence $b_{1,a} + b_{2,a}/\lambda = 0$ for all $a \in \mathcal{U}_d^+$. Since $b_1 \ne 0$, $\lambda \in \mathbb{Q}_{>0}$; write $\lambda = r_2 / r_1$ in lowest terms ($r_1, r_2 \in \mathbb{Z}_{\ge 1}$, $\gcd(r_1, r_2) = 1$), so $b_{1,a} = r_1 c_a$, $b_{2,a} = -r_2 c_a$ for some $c \in \mathbb{Z}^{\mathcal{U}_d^+} \setminus \{0\}$. Set $\theta_u(x) := -\sum_{r=1}^\infty \frac{1}{r x^r} \sum_{a \in \mathcal{U}_d^+} c_a \sin(2\pi r u a / d)$, so $r_1 \theta_u(p_1^{(k)}) = r_2 \theta_u(p_2^{(k)})$. Because $M_d c \ne 0$, pick $u \in \mathcal{U}_d^+$ with $A_u := \sum_a c_a \sin(2\pi u a / d) \ne 0$.
- If $r_1 = r_2 = 1$, then $\theta_u'(x) = A_u x^{-2} + O(x^{-3})$ is strictly nonzero on $[X_0, \infty)$, so $\theta_u(p_1^{(k)}) = \theta_u(p_2^{(k)})$ forces $p_1^{(k)} = p_2^{(k)}$ for large $k$, contradiction.
- If $r_1 \ne r_2$, setting $B_u := \frac{1}{2}\sum_a c_a \sin(4\pi u a / d)$ and multiplying $r_1 \theta_u(p_1^{(k)}) = r_2 \theta_u(p_2^{(k)})$ by $p_1^{(k)} p_2^{(k)}$ yields
  \[
    A_u\!\left(r_1 p_2^{(k)} - r_2 p_1^{(k)}\right) = -B_u\!\left(r_1 \frac{p_2^{(k)}}{p_1^{(k)}} - r_2 \frac{p_1^{(k)}}{p_2^{(k)}}\right) + O\!\left(\frac{1}{p_1^{(k)}}\right) \longrightarrow -B_u (r_2 - r_1).
  \]
  Since $A_u \ne 0$ and $r_1 p_2^{(k)} - r_2 p_1^{(k)} \in \mathbb{Z}$, there is a constant integer $C \in \mathbb{Z}$ such that $r_1 p_2^{(k)} - r_2 p_1^{(k)} = C$ for all large $k$. Substituting $p_2^{(k)} = (r_2 p_1^{(k)} + C)/r_1$ into $W = 1$, the rational function
  \[
    R(X) := \prod_{a \in \mathcal{U}_d^+} \left(\frac{X - \zeta_d^a}{X - \zeta_d^{-a}}\right)^{r_1 c_a} \left(\frac{r_2 X + C - r_1 \zeta_d^a}{r_2 X + C - r_1 \zeta_d^{-a}}\right)^{-r_2 c_a} \in K_d(X)
  \]
  equals $1$ at infinitely many $X = p_1^{(k)}$, hence $R(X) \equiv 1$ in $\mathbb{C}(X)$. However, the zeros and poles of the first product are distinct primitive $d$-th roots $\zeta_d^{\pm a}$ ($c_a \ne 0$) with maximum absolute imaginary part $M_{\mathrm{im}} := \max_{c_a \ne 0} \sin(2\pi a / d) > 0$, whereas those of the second product lie at $(-C + r_1 \zeta_d^{\pm a})/r_2$ with maximum absolute imaginary part $(r_1/r_2) M_{\mathrm{im}} \ne M_{\mathrm{im}}$. Thus any zero or pole of maximal absolute imaginary part $\max(M_{\mathrm{im}}, (r_1/r_2) M_{\mathrm{im}})$ cannot cancel, contradicting $R(X) \equiv 1$. $\square$

**Theorem 3 (Exact $W = 1$ Lifting and Torus-Free Galois Scale Collapse in Unbounded Width).**
Assume $\mathcal{A}_t^{\mathrm{II}} = \emptyset$ a.s. Almost surely, for every date $t \in \mathbb{Z}$, every squarefree odd $d \ge 3$, and every **finite** subset $\mathcal{S} \subseteq P_{t,d}^{\mathcal{A}}$:
1. *(Exact $W = 1$ lifting across arbitrary diffuse clouds and infinite atomic tails.)* For every integral vector $b \in K_{\mathcal{S}} \cap \mathbb{Z}^{\mathcal{S} \times \mathcal{U}_d^+}$, the cyclotomic ratio
   \[
     W^{(k)} := \prod_{i \in \mathcal{S}} \prod_{a \in \mathcal{U}_d^+} \left(\frac{p_{t,i}^{(k)} - \zeta_d^a}{p_{t,i}^{(k)} - \zeta_d^{-a}}\right)^{b_{i,a}} \in K_d^\times
   \]
   satisfies $W^{(k)} = 1$ identically for all sufficiently large $k$ along the Skorokhod realization.
2. *(Minimal-scale vanishing and support lower bound.)* For every nonzero $b \in K_{\mathcal{S}} \cap \mathbb{Z}^{\mathcal{S} \times \mathcal{U}_d^+}$, letting $\alpha_0 := \min\{\alpha : b|_{\mathcal{E}_\alpha} \ne 0\}$ and $S_{\min}(b) := \{i \in \mathcal{E}_{\alpha_0} : b_{i,\cdot} \ne 0\}$:
   \[
     \sum_{i \in \mathcal{E}_{\alpha_0}} \frac{b_{i,a}}{\lambda_i} = 0 \qquad (\forall a \in \mathcal{U}_d^+), \tag{6}
   \]
   forcing $|S_{\min}(b)| \ge 2$ and $|\operatorname{supp}_{\mathrm{prime}}(b)| := |\{i \in \mathcal{S} : b_{i,\cdot} \ne 0\}| \ge 3$. Moreover, if $|S_{\min}(b)| = 2$, say $S_{\min}(b) = \{i_1, i_2\}$, then $\lambda := \lim_{k\to\infty} p_{t,i_2}^{(k)} / p_{t,i_1}^{(k)} = r_2 / r_1 \in \mathbb{Q}_{>0}$ is **rational** (with $b_{i_1,a} = r_1 c_a$, $b_{i_2,a} = -r_2 c_a$), and setting $p_{\mathrm{next}}^{(k)} := \min \{p_{t,i}^{(k)} : i \in \operatorname{supp}_{\mathrm{prime}}(b) \setminus \{i_1, i_2\}\}$,
   \[
     \left|r_1 p_{t,i_2}^{(k)} - r_2 p_{t,i_1}^{(k)}\right| = O(1) + O\!\left(\frac{(p_{t,i_1}^{(k)})^2}{p_{\mathrm{next}}^{(k)}}\right),
   \]
   with $p_{\mathrm{next}}^{(k)} \ll (p_{t,i_1}^{(k)})^2$ (hence $u_{\mathrm{next}} \le 2 u_{t,i_1}$) whenever $\lambda = 1$.
3. *(Torus-Free Galois Scale-Collapse Rank Bound.)*
   \[
     |\mathcal{S}| - m_d^{\mathrm{size}}(\mathcal{S}) \;\ge\; \frac{\dim_{\mathbb{Q}} \ker_{\mathbb{Q}}\!\left((S_{t,d}^{\mathcal{A}}|_{\mathcal{S}})^T\right)}{\varphi(d)/2}. \tag{7}
   \]

*Proof.*
For (1), fix $b \in K_{\mathcal{S}} \cap \mathbb{Z}^{\mathcal{S} \times \mathcal{U}_d^+}$. Set $B_i := \sum_{a \in \mathcal{U}_d^+} |b_{i,a}|$, $B := \sum_{i \in \mathcal{S}} B_i$, and $u_{\min}(\mathcal{S}) := \min_{i \in \mathcal{S}} u_{t,i} > 0$ (strictly positive since $\mathcal{S} \subseteq \mathcal{A}_t^{\mathrm{I}}$ is finite). By Theorem 1(2), pick a finite cutoff $K \ge 1$ large enough that (with $K_0 := \min(K, |\mathcal{A}_{t+1}|)$)
\[
  \sum_{i \in \mathcal{S}} B_i \, \tau_i(K_0) < \frac{1}{2} \varphi(d) \, u_{\min}(\mathcal{S}).
\]
For all sufficiently large $k$:
- $p_{\min}(a_{T_{n_k}+t+1}^{(n_k)}) > d$, so no ramified primes divide any $\Phi_d(p_{t,i}^{(k)})$ and the factors $p_{t,i}^{(k)} - \zeta_d^a$ ($a \in (\mathbb{Z}/d\mathbb{Z})^\times$) are pairwise coprime at every $q \mid a_{T_{n_k}+t+1}^{(n_k)}$;
- for every $i \in \mathcal{S}$ and every $j \in \{1, \dots, K_0\} \subseteq \mathcal{A}_{t+1}$, the discrete data $(e_{t,i}^{(k)}, \nu_{t,i,j,d}^{(k)}, c_{t,i,j,d}^{(k)})$ have stabilized to their limiting values, so $v_{\sigma_u(\mathfrak{q}_j)}(W^{(k)}) = \sum_{i,a} b_{i,a} (S_{t,d}^{\mathcal{A}})_{(i,a),(j,u)} = 0$ for every $j \le K_0$ and every $u \in (\mathbb{Z}/d\mathbb{Z})^\times$.

Write the fractional ideal $(W^{(k)}) = \mathfrak{A}^{(k)} (\mathfrak{B}^{(k)})^{-1}$ in the Dedekind domain $\mathcal{O}_d$ with coprime integral ideals $\mathfrak{A}^{(k)}, \mathfrak{B}^{(k)}$. Every prime ideal $\mathfrak{q} \mid \mathfrak{B}^{(k)}$ lies above a rational prime $q = p_{t+1,j}^{(k)}$ with $j > K_0$. For each $i \in \mathcal{S}$, $a \in \mathcal{U}_d^+$, and $q = p_{t+1,j}^{(k)} > d$, only a single prime ideal above $q$ divides $p_{t,i}^{(k)} - \zeta_d^{\pm a}$, with valuation $\nu_{t,i,j,d}^{(k)} \le m_{t,i,j}^{(k)}$ and norm $q$. Hence
\[
  N_{K_d/\mathbb{Q}}(\mathfrak{B}^{(k)}) \le \prod_{i \in \mathcal{S}} \prod_{j > K_0} \left(p_{t+1,j}^{(k)}\right)^{B_i m_{t,i,j}^{(k)}},
\]
and by Theorem 1(2),
\[
  \limsup_{k \to \infty} \frac{\log N_{K_d/\mathbb{Q}}(\mathfrak{B}^{(k)})}{L_{T_{n_k}+t+1}^{(n_k)}} \le \sum_{i \in \mathcal{S}} B_i \, \tau_i(K_0) < \frac{1}{2} \varphi(d) \, u_{\min}(\mathcal{S}).
\]
On the other hand, for every embedding $\sigma_u : K_d \hookrightarrow \mathbb{C}$ ($u \in (\mathbb{Z}/d\mathbb{Z})^\times$), $|\sigma_u(W^{(k)}) - 1| \le 3B / \min_{i \in \mathcal{S}} p_{t,i}^{(k)}$ for large $k$, so
\[
  \limsup_{k \to \infty} \frac{\log |N_{K_d/\mathbb{Q}}(W^{(k)} - 1)|}{L_{T_{n_k}+t+1}^{(n_k)}} \le -\varphi(d) \, u_{\min}(\mathcal{S}).
\]
If $W^{(k)} \ne 1$, then $(W^{(k)} - 1)\mathfrak{B}^{(k)}$ is a nonzero integral ideal of $\mathcal{O}_d$, forcing the norm lower bound $1 \le |N_{K_d/\mathbb{Q}}(W^{(k)} - 1)| \cdot N_{K_d/\mathbb{Q}}(\mathfrak{B}^{(k)})$; taking $\frac{1}{L_{T_{n_k}+t+1}^{(n_k)}}\log$ yields $0 \le -\frac{1}{2}\varphi(d) u_{\min}(\mathcal{S}) < 0$ for all large $k$, a contradiction. Thus $W^{(k)} = 1$ for all sufficiently large $k$.

For (2), take $\frac{1}{-2i}\log \sigma_u(W^{(k)}) = 0$ for all $u \in \mathcal{U}_d^+$, multiply by $p_{t,i_{\alpha_0}}^{(k)}$, and let $k \to \infty$. All classes $\mathcal{E}_\alpha$ with $\alpha > \alpha_0$ and all higher powers $r \ge 2$ vanish in the limit, leaving
\[
  \sum_{a \in \mathcal{U}_d^+} \left(\sum_{i \in \mathcal{E}_{\alpha_0}} \frac{b_{i,a}}{\lambda_i}\right) \sin\!\left(\frac{2\pi u a}{d}\right) = 0 \qquad (\forall u \in \mathcal{U}_d^+).
\]
By invertibility of $M_d$ ([cp264/OMITTED_FACTOR_TORUS_COLLAPSE.md](../cp264/OMITTED_FACTOR_TORUS_COLLAPSE.md), Lemma 3), (6) follows immediately. Hence $|S_{\min}(b)| \ge 2$. Since distinct indices in $\mathcal{S}$ correspond to distinct primes $p_{t,i}^{(k)}$, Lemma 2 rules out $|\operatorname{supp}_{\mathrm{prime}}(b)| = 2$, forcing $|\operatorname{supp}_{\mathrm{prime}}(b)| \ge 3$. When $S_{\min}(b) = \{i_1, i_2\}$, (6) forces $b_{i_1,a}/\lambda_{i_1} + b_{i_2,a}/\lambda_{i_2} = 0$ for all $a$, so $\lambda = \lambda_{i_2}/\lambda_{i_1} = r_2/r_1 \in \mathbb{Q}_{>0}$ and $b_{i_1,a} = r_1 c_a$, $b_{i_2,a} = -r_2 c_a$ ($c \ne 0$). Choosing $u \in \mathcal{U}_d^+$ with $A_u = \sum_a c_a \sin(2\pi u a / d) \ne 0$, the exact series gives
\[
  A_u\!\left(\frac{r_1}{p_{t,i_1}^{(k)}} - \frac{r_2}{p_{t,i_2}^{(k)}}\right) = O\!\left(\frac{1}{(p_{t,i_1}^{(k)})^2}\right) + O\!\left(\frac{1}{p_{\mathrm{next}}^{(k)}}\right).
\]
Multiplying by $p_{t,i_1}^{(k)} p_{t,i_2}^{(k)} \asymp (p_{t,i_1}^{(k)})^2$ gives $|r_1 p_{t,i_2}^{(k)} - r_2 p_{t,i_1}^{(k)}| = O(1) + O((p_{t,i_1}^{(k)})^2 / p_{\mathrm{next}}^{(k)})$. When $\lambda = 1$ ($r_1 = r_2 = 1$), $|p_{t,i_2}^{(k)} - p_{t,i_1}^{(k)}| \ge 2$ (distinct odd primes) while the $r = 2$ term is $O(|p_{t,i_2}^{(k)} - p_{t,i_1}^{(k)}| / (p_{t,i_1}^{(k)})^3) = o(|p_{t,i_2}^{(k)} - p_{t,i_1}^{(k)}| / (p_{t,i_1}^{(k)})^2)$, forcing $2|A_u| / (p_{t,i_1}^{(k)} p_{t,i_2}^{(k)}) \ll 1/p_{\mathrm{next}}^{(k)}$ and hence $p_{\mathrm{next}}^{(k)} \ll (p_{t,i_1}^{(k)})^2$.

For (3), filter $K_{\mathcal{S}}$ by minimal scale class: for $\alpha = 1, \dots, m + 1$, define
\[
  F_\alpha := \left\{b \in K_{\mathcal{S}} : b_{i,a} = 0 \ \ \forall i \in \mathcal{E}_1 \cup \cdots \cup \mathcal{E}_{\alpha - 1},\ \forall a \in \mathcal{U}_d^+\right\},
\]
so $K_{\mathcal{S}} = F_1 \supseteq F_2 \supseteq \cdots \supseteq F_{m+1} = \{0\}$. Let $\pi_\alpha : F_\alpha \to \mathbb{Q}^{\mathcal{E}_\alpha \times \mathcal{U}_d^+}$ be restriction to $\mathcal{E}_\alpha \times \mathcal{U}_d^+$, with $\ker(\pi_\alpha) = F_{\alpha + 1}$. Because $F_\alpha$ is a $\mathbb{Q}$-subspace of $\mathbb{Q}^{\mathcal{S} \times \mathcal{U}_d^+}$, it is spanned over $\mathbb{Q}$ by integral vectors $b \in F_\alpha \cap \mathbb{Z}^{\mathcal{S} \times \mathcal{U}_d^+}$, each of which satisfies the $n_d$ linearly independent $\mathbb{R}$-linear equations (6) on $\mathcal{E}_\alpha \times \mathcal{U}_d^+$. Hence the $\mathbb{R}$-subspace $\pi_\alpha(F_\alpha) \otimes_{\mathbb{Q}} \mathbb{R} \subseteq \mathbb{R}^{\mathcal{E}_\alpha \times \mathcal{U}_d^+}$ has dimension at most $|\mathcal{E}_\alpha| n_d - n_d = (|\mathcal{E}_\alpha| - 1) n_d$. Since $\dim_{\mathbb{Q}} \pi_\alpha(F_\alpha) = \dim_{\mathbb{R}}(\pi_\alpha(F_\alpha) \otimes_{\mathbb{Q}} \mathbb{R})$, summing over $\alpha = 1, \dots, m$ yields
\[
  \dim_{\mathbb{Q}} K_{\mathcal{S}} = \sum_{\alpha = 1}^m \dim_{\mathbb{Q}}(F_\alpha / F_{\alpha + 1}) = \sum_{\alpha = 1}^m \dim_{\mathbb{Q}} \pi_\alpha(F_\alpha) \le \sum_{\alpha = 1}^m (|\mathcal{E}_\alpha| - 1) n_d = \big(|\mathcal{S}| - m_d^{\mathrm{size}}(\mathcal{S})\big) n_d.
\]
Dividing by $n_d = \varphi(d)/2$ yields (7). $\square$

---

## 4. Finite atomic core inside unbounded-width orbits

When the atomic core $\mathcal{A}_t$ is finite (even while $\omega(a_t) \to \infty$ arbitrarily fast and the diffuse cloud carries arbitrary mass $1 - \mu_t \in [0, 1)$!), Theorem 1(2) and Theorem 3 recover the full force of [cp264/OMITTED_FACTOR_TORUS_COLLAPSE.md](../cp264/OMITTED_FACTOR_TORUS_COLLAPSE.md) Corollary 5 without any finite-shape assumption and without invoking [cp260/TORUS.md](../cp260/TORUS.md).

**Corollary 4 (Unbounded-Width Finite-Atomic-Core Small-Multiplier Tie Theorem).**
Let $\mathbb{P}$ be a shift-invariant weak limit of slow $\sigma$-orbit segments with $\mathcal{A}_t^{\mathrm{II}} = \emptyset$ and $0 < |\mathcal{A}_t| < \infty$ a.s. (allowing $\omega(a_t) \to \infty$ and arbitrary diffuse mass $1 - \mu_t \in [0, 1)$). Assume almost surely at every date $t$:
1. for every $i \in \mathcal{A}_t$, $e_{t,i} + 1 = \ell_i^{\nu_i}$ is an odd prime power, and the atomic $\Phi_\ell$-recipient sets $Q_{t+1,\ell}^{\mathcal{A}} := \{j \in \mathcal{A}_{t+1} : \exists i \in P_{t,\ell}^{\mathcal{A}},\ \nu_{t,i,j,\ell} > 0\}$ are pairwise disjoint across distinct odd primes $\ell$ (automatic for any two-prime-power atomic exponent palette, including all $\{2, 4\}$ atomic cores);
2. whenever every $S_{t,\ell}^{\mathcal{A}}$ is square invertible at date $t$, the minimizer $j \in \mathcal{A}_{t+1}$ of $b(t+1, j) u_{t+1,j}$ (where $b(t, i) := \sqrt{2}$ if $p_{t,i} \equiv 1 \pmod 3$, and $1$ otherwise) lies in some $Q_{t+1,\ell}^{\mathcal{A}}$ and admits an integer row combination $c^T S_{t,\ell}^{\mathcal{A}} = k \mathbf{e}_{(j, u_0)}^T$ with $1 \le k \le 2$ for $\ell = 3$, or $1 \le k < \varphi(\ell)/\sqrt{2}$ for $\ell \ge 5$ (automatic whenever $|\det S_{t,\ell}^{\mathcal{A}}| \le 2$).

Then almost surely, on a **positive-density bi-infinite set of dates $t$**, there exist an odd prime $\ell$ and distinct atoms $i \ne i' \in P_{t,\ell}^{\mathcal{A}}$ with the same asymptotic prime scale: $\rho_{t,i,i'} = \lim_{k\to\infty} p_{t,i}^{(k)} / p_{t,i'}^{(k)} \in (0, \infty)$.

*Proof.* Define the measurable event $E_t := \{\exists \text{ odd prime } \ell,\ \exists i \ne i' \in P_{t,\ell}^{\mathcal{A}} : \rho_{t,i,i'} \in (0, \infty)\}$, and consider the shift-invariant event $\mathcal{N} := \bigcap_{t \in \mathbb{Z}} E_t^c$. Suppose $\mathbb{P}(\mathcal{N}) > 0$; restrict $\mathbb{P}$ to $\mathcal{N}$ (preserving shift invariance).
- On $\mathcal{N}$, at every date $t$ and every odd prime $\ell$, $m_\ell^{\mathrm{size}}(P_{t,\ell}^{\mathcal{A}}) = |P_{t,\ell}^{\mathcal{A}}| =: r_{t,\ell}^{\mathcal{A}}$, so Theorem 3(3) with $\mathcal{S} = P_{t,\ell}^{\mathcal{A}}$ forces $\ker_{\mathbb{Q}}((S_{t,\ell}^{\mathcal{A}})^T) = \{0\}$, hence $r_{t,\ell}^{\mathcal{A}} \le |Q_{t+1,\ell}^{\mathcal{A}}| =: s_{t,\ell}^{\mathcal{A}}$.
- Summing over $\ell$ using hypothesis (1) gives $|\mathcal{A}_t| = \sum_\ell r_{t,\ell}^{\mathcal{A}} \le \sum_\ell s_{t,\ell}^{\mathcal{A}} \le |\mathcal{A}_{t+1}|$ a.s. For every integer $M \ge 1$, $\{|\mathcal{A}_{t+1}| \le M\} \subseteq \{|\mathcal{A}_t| \le M\}$ with equal probability by stationarity, so $\mathbb{P}(|\mathcal{A}_t| \le M < |\mathcal{A}_{t+1}|) = 0$; taking the union over $M \in \mathbb{N}$ gives $|\mathcal{A}_t| = |\mathcal{A}_{t+1}|$ a.s. Hence $r_{t,\ell}^{\mathcal{A}} = s_{t,\ell}^{\mathcal{A}}$, every $S_{t,\ell}^{\mathcal{A}}$ is square invertible, and $\mathcal{A}_{t+1} = \bigsqcup_\ell Q_{t+1,\ell}^{\mathcal{A}}$ a.s.
- Put $z_t^* := \min_{i \in \mathcal{A}_t} b(t, i) u_{t,i} \in (0, \sqrt{2}]$, attained at $j \in Q_{t+1,\ell}^{\mathcal{A}}$ for $z_{t+1}^*$. Let $c \in \mathbb{Z}^{P_{t,\ell}^{\mathcal{A}} \times \mathcal{U}_\ell^+}$ satisfy $c^T S_{t,\ell}^{\mathcal{A}} = k \mathbf{e}_{(j, u_0)}^T$, and form $W^{(k)} := \prod_{i,a} ((p_{t,i}^{(k)} - \zeta_\ell^a)/(p_{t,i}^{(k)} - \zeta_\ell^{-a}))^{c_{i,a}}$. For large $k$, $v_{\sigma_{u_0}(\mathfrak{q}_j)}(W^{(k)}) = k > 0$ so $W^{(k)} \ne 1$, while every atomic prime ideal outside $p_{t+1,j}^{(k)}$ cancels and the denominator ideal satisfies $N_{K_\ell/\mathbb{Q}}(\mathfrak{B}^{(k)}) = (p_{t+1,j}^{(k)})^k N_{K_\ell/\mathbb{Q}}(\mathfrak{B}_{\mathrm{omit}}^{(k)})$ with $\log N(\mathfrak{B}_{\mathrm{omit}}^{(k)}) = o(L_{T_{n_k}+t+1}^{(n_k)})$ by Theorem 1(2) (since $|\mathcal{A}_{t+1}| < \infty \implies \tau_i(|\mathcal{A}_{t+1}|) = 0$). Taking $\frac{1}{L_{T_{n_k}+t+1}^{(n_k)}} \log$ of $1 \le |N_{K_\ell/\mathbb{Q}}(W^{(k)} - 1)| \cdot N_{K_\ell/\mathbb{Q}}(\mathfrak{B}^{(k)})$ yields
  \[
    u_{t+1,j} \ge \frac{\varphi(\ell)}{k} \min_{i \in P_{t,\ell}^{\mathcal{A}}} u_{t,i}.
  \]
- For $\ell = 3$, since $p_{\min}(a_{T_{n_k}+t+1}^{(n_k)}) \to \infty > 3$, no source $i \in P_{t,3}^{\mathcal{A}}$ can satisfy $p_{t,i} \equiv 1 \pmod 3$ (else $3 \mid \Phi_3(p_{t,i}) \mid a_{T_{n_k}+t+1}^{(n_k)}$), so $b(t, i) = 1$, while $q = p_{t+1,j} \mid \Phi_3(p_{t,i})$ with $q > 3$ forces $q \equiv 1 \pmod 3$, hence $b(t+1, j) = \sqrt{2}$; with $k \le 2$ this gives $z_{t+1}^* \ge \frac{2\sqrt{2}}{k} z_t^* \ge \sqrt{2} z_t^* > z_t^*$. For $\ell \ge 5$, $b(t+1, j) \ge 1$ and $b(t, i) \le \sqrt{2}$, so $k < \varphi(\ell)/\sqrt{2}$ gives $z_{t+1}^* \ge \frac{\varphi(\ell)}{k\sqrt{2}} z_t^* > z_t^*$.
- Thus $z_{t+1}^* > z_t^*$ a.s. on $\mathcal{N}$. However, for every rational $c > 0$, $\{z_{t+1}^* \le c\} \subseteq \{z_t^* \le c\}$ with equal probability by stationarity, forcing $\mathbb{P}_{\mathcal{N}}(z_t^* < z_{t+1}^*) = 0$, a contradiction. Therefore $\mathbb{P}(\mathcal{N}) = 0$.
- Finally, by Birkhoff's ergodic theorem, $\lim_{N\to\infty} \frac{1}{N} \sum_{t=0}^{N-1} \mathbf{1}_{E_t} = \mathbb{P}(E_0 \mid \mathcal{I})$ a.s. (and similarly for $t \le -1$), where $\mathcal{I}$ is the shift-invariant $\sigma$-algebra. On $\{\mathbb{P}(E_0 \mid \mathcal{I}) = 0\}$ we have $\mathbf{1}_{E_t} = 0$ for all $t \in \mathbb{Z}$ a.s., i.e., $\{\mathbb{P}(E_0 \mid \mathcal{I}) = 0\} \subseteq \mathcal{N}$ modulo null sets; hence $\mathbb{P}(E_0 \mid \mathcal{I}) > 0$ a.s. $\square$

*(Remark: The same proof applies verbatim to any shift-invariant finite-width atomic sub-core $\mathcal{A}_t^* \subseteq \mathcal{A}_t$ closed under positive atomic transfer edges, even when $|\mathcal{A}_t| = \infty$.)*

---

## 5. Verification receipt and remaining grand walls

The script [verify_cp265.py](../../experiments/cp265/verify_cp265.py) ([RESULT.json](../../experiments/cp265/RESULT.json)) verifies:
1. a concrete countably-infinite atomic spectrum ($s_i = \mu \cdot 2^{-i}$, $\mu = 1/3$, diffuse mass $2/3$, finite in-degree $\le 2$, infinite atomic out-degree on row $1$) exhibiting exact row-mass conservation and explicit tail-leak decay $\tau_1(K) = \mu \cdot 2^{-(K+1)} \to 0$ at $K = 5, 10, 20, 40$;
2. the Torus-Free Galois Scale-Collapse constraint rank $n_d = \varphi(d)/2$ per scale class $\mathcal{E}_\alpha$ directly over $\mathbb{R}$ for $d = 5, 7$ with irrational positive scaling constants $\lambda_i \in \{1, \sqrt{2}, \pi, e\}$, together with irrational 2-label blocking and rational 2-label cancellation.

**Exact remaining walls to unconditional exponential growth.** Theorem 1 and Theorem 3 cleanly separate the remaining open landscape into two sharp, non-overlapping barriers:
1. **Unbounded-width completely diffuse regime ($\mu_t = 0$ a.s., i.e., $\max_{p^e \parallel a_t} e \log p = o(L_t)$) and Type-II atoms ($\mu_t^{\mathrm{II}} > 0$, i.e., $e \to \infty$ with $e \log p \asymp L_t$ and $\log p = o(L_t)$):** Here atoms either vanish completely or carry divergent exponents where diffuse-to-Type-II condensation $p_r \equiv -1 \pmod q$ is not blocked by single-prime size alone.
2. **Multi-weight / higher-rank / $k \ge 3$ atomic dynamics** (finite or infinite $\mathcal{A}_t$ with $\mu_t^{\mathrm{I}} > 0$): closing multi-weight ($\ge 3$ weights), singular $\rho \ge 3$, $r > 1$, and $k \ge 3$ omitted-factor isolating multipliers.
