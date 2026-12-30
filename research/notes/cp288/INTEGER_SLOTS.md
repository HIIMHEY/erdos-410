# Cp288. The 16-slot calculation and the separated 32-slot case

Solo Codex solver record at the operator's stop. These are **provisional paper deductions with a finite computational dependency**. The script has a single implementation and needs an independent enumeration. No formal check was run. The separate [cp284 audit](../cp284/AUDIT_CP280_283.md) predates this work.

## 1. Claim and scope

On a genuine inclusive divisor-sum interval from \(a_0>1\) of length \(N\), let \(H=\log a_N\). As in [cp278](../cp278_draft/CONNECTIONS.md), use full exponents \(e_{ti}\), distinct prime labels \(p_{ti}\) and actual packet multiplicities \(m_{tij}\). Suppose there are positive **integer** weights \(w_{ti}\) satisfying
\[
  \sum_j m_{tij} w_{t+1,j}= e_{ti} w_{ti},\qquad
  \sum_i e_{ti}w_{ti}=s .
\]
The second quantity is constant by full columns. The proposed bounds are
\[
 \begin{array}{ll}
 s<16 & N=O(1),\\
 s=16,17 & N=O(\log(2+H)),\\
 18\le s\le35 & N=O(1+H).
 \end{array}
\]
All constants are absolute in these ranges. The first bound is [cp280 Theorem 1 part 1](../cp280/SEPARATION_REPAIR.md), with weights normalized by \(s\) and floor \(1/15\). The new application includes the minimal 32-slot separation from the cp280 real example. It concerns arbitrary exponents with these integer weights. It does not extend to arbitrary real weights by clearing denominators, since the bound on \(s\) matters.

## 2. A finite obstruction when scaled logarithms are close

Put \(x_{ti}=\log p_{ti}/w_{ti}\). For \(s\le17\), suppose throughout an interval that
\[
                           |x_{ti}-A|\le10^{-5}                        \tag{1}
\]
for some common sufficiently large \(A\). Then the interval has fewer than 100 steps. For \(s<16\) we will only need a constant bound, already given above. For \(s=17\) two successive large-prime layers force the earlier one to be an odd square, impossible for odd \(s\). The remainder of this section treats \(s=16\). Work with edges having at least two more steps available after the target. Oddness forces each layer used as a shape to have only even exponents. Each such layer has at least two vertices by the power test below, since a single source packet would have to be a square.

**Power test.** If \(k>1\) divides \(e\), the packet \(U_e(p)=1+\cdots+p^e\) cannot be a \(k\)-th power for large \(p\), uniformly here since \(e\le16\). Put \(d=e/k\). Its positive \(k\)-th root is a fixed rational polynomial in \(p\) of degree \(d\), plus \(c/p+O(p^{-2})\) with \(c>0\). Indeed expand \(p^d((1-p^{-(e+1)})/(1-p^{-1}))^{1/k}\) through degree \(d+1\) in \(p^{-1}\). The numerator does not affect these terms. The remaining nonzero correction is smaller than the reciprocal of a common denominator. Hence \(\gcd(e,m_{i1},\ldots,m_{in})=1\).

**Enumeration.** [weight_graph.py](../../experiments/cp288/weight_graph.py), default mode, uses all sorted shapes \((e_i,w_i)\) of total 16, with positive even \(e_i\) and positive integer \(w_i\), and at least two vertices. For each pair of shapes it enumerates rows satisfying the weighted row equality and power test and fills the target capacities \(b_j\), the full target exponents. Zero remaining weighted mass and nonnegative residual capacities force full columns. Equal source types have distinct rows by strict monotonicity. The simultaneous row and column lexicographic restrictions are valid by taking a lexicographically least row-major matrix among permutations of identical types. A column inversion would decrease that string by interchanging the two equal-type columns at the first differing row. No ordering is imposed across successive matrices.

If a source exponent is \(e\), every receiving prime \(r\) has a nontrivial order of \(p\bmod r\) dividing \(e+1\). Order one would imply \(r\mid e+1\). Thus \(r\equiv1\bmod l\) for some prime \(l\mid e+1\). If every such \(l\) divides \(b+1\), the next packet at \(r\) would produce a small prime. Such entries are forbidden.

For each receiving prime of weight \(v\), the column tests are as follows. All apply already to partial sets of distinct suppliers.

1. At most one quadratic supplier can have \(w\le v\), since these inputs are below \(2r\) by (1), and [cp286 §1](../cp286/COMPETING_SUPPLIERS.md) applies. Their input primes are \(2\bmod3\) by avoidance of 3 and \(r\equiv1\bmod3\) by the order condition.
2. For each \(e\), fewer than \(e\) distinct suppliers can have \(w=v\). They lie within \(r/100\) of \(r\), so are distinct roots of \(U_e\bmod r\). With \(e\) of them their sum is \(-1\bmod r\), but \(\sum (p-r)\) is even and has absolute value \(<16r/100\). See [cp243 capacity](../cp243/CAPACITY.md).
3. For suppliers of one exponent \(e\) with multiplicities at least \(k\) and \(w_i\le kv\), the number of nonnegative integer vectors \(u\) with \(\sum u_iw_i\le kv\) is at most \(e+1\). Indeed \(kv\le16\). By (1) every product \(\prod p_i^{u_i}<2r^k\), since the possible excess in its log over \(k\log r\) is at most \(32\cdot10^{-5}\). Distinct products by unique factorization give distinct residues by oddness. Each is killed by \(e+1\) modulo \(r^k\), and there are at most \(e+1\) such roots by reduction modulo \(r>17\) and unique lifting. This is [cp243 POWERS](../cp243/POWERS.md). The script counts vectors by an unbounded coin sum for each variable, using the actual multiplicities as thresholds and skipping single-supplier cases.

**Modular propagation.** First remove edges with no possible predecessor or successor at the shape level until stable. At each modulus in \(3,5,3,7,5,3\) start anew with the surviving matrices. States are multisets of (type, nonzero residue) with packet nonzero at the modulus. If \(e+1\) is a power of the modulus, recipients have residue one. Enumerate all target assignments and solve every source row product for its input residue. For each matrix retain the resulting relation of sorted source and target states. Simultaneously remove pairs when either endpoint is absent as an incoming or outgoing state over all current relations. Drop empty matrices. Repeat until the pair count stabilizes, then forget the residues. This is a relaxation of actual paths. Each pruning round loses at most one edge at either end, while initially imposing a modular relation costs no additional neighbor among the eligible edges. A nonempty true path trimmed by those radii must still be present.

At 16 the successive shape-only matrix counts were \(2471,1364,987,954\). The following entries are (matrix count, number of state pairs summed over matrices), including the initial fresh relation before each pruning loop.

| Modulus | Successive counts |
|---|---|
| 3 | (954,1491), (405,690), (302,543) |
| 5 | (302,9260), (148,1681), (88,742), (75,495), (69,359), (69,352) |
| 3 | (69,147), (58,85), (58,84) |
| 7 | (58,11356), (8,22), (1,1), (0,0) |

There are fewer than 30 rounds even allowing for the stable checks, so 100 steps more than suffice with all margins. This uses exact balance in integer weights and arithmetic at close scaled logarithms. It does not rerun the height-17 rough-word search.

## 3. Using the obstruction only where mixing has already occurred

Use the [cp278 §§2–4](../cp278_draft/CONNECTIONS.md) estimates checked by cp279 and cp284. For clarity, the following weaker version of its first contraction argument suffices. For \(s\le35\) partition the interval into greedy shortest connected prefixes, restarting at the common boundary layer, followed by a disconnected or empty remainder. A connected interval has at least one step. Removing the last step of a greedy piece leaves a disconnected or empty interval. Every component on a disconnected interval is itself a genuine integer orbit with the inherited weights and its own constant smaller total. Indeed all incoming multiplicities and all outgoing factors lie in the component. Each component meets every layer, so some component has total at most \(s/2\).

Reserve the last \(R=C\lceil\log(2+H)\rceil\) greedy pieces together with the remainder, or the whole interval if there are fewer. On the prefix before this suffix all \(x_{ti}\) satisfy (1) for large \(H\), with a common \(A\gg H\), provided \(C\) is a sufficiently large absolute constant. Here is the justification for any family of unbounded lengths. Normalize weights by \(s\) so the floor is \(1/35\) and normalized log coordinates are \(s x_{ti}\). The support argument of cp278 §3, applied backwards from a vertex at the terminal mean or above, reaches every vertex after a fixed number of disjoint connected intervals. At each support enlargement the least positive coefficient loses at most a factor \(1/35\), and mass increases by at least \(1/35\). The crude bounded Euler subtraction first gives a positive multiple of \(H\) at reached vertices and then an \(O(e^{-cH})\) subtraction at each. This induction is uniform because \(\log N=o(H)\) from the protected [cp238 theorem](../cp238_work/FINAL_VERIFICATION_AUDIT.md). Before that fixed suffix all primes are therefore exponentially large in \(H\). The mean there varies by \(O(N e^{-cH})=o(1)\).

The centered norm is initially \(O(H)\) at the end of this earlier part. Each remaining reserved connected interval contracts it backwards by a fixed \(\rho<1\) by cp278 §2. All Euler errors together contribute \(o(1)\). Thus \(C\log(2+H)\) reserved intervals reduce the norm to \(o(1)\), which gives (1) throughout the prefix by the fixed mass floor, taking \(A\) to be the mean divided by \(s\) at the prefix end. No assertion that the mean there is \(H+o(1)\) is needed. Bounded-length families already satisfy the requested bounds.

For \(s=16,17\), the prefix is bounded by §2 and every disconnected suffix piece after deleting its last connecting step has a component of total \(<16\), hence bounded length by cp280. The same holds for the final remainder. The suffix costs \(O(\log(2+H))\).

For \(18\le s\le35\), each such disconnected suffix piece has a component of total at most 17, hence costs \(O(\log(2+H))\) by the preceding case with its own terminal height at most \(H\). The whole suffix costs \(O(\log^2(2+H))\). On the prefix the same small components **inherit (1) in the original integer units**, so they have bounded length by §2 or cp280. Thus each whole greedy piece there has bounded length. The number of pieces is \(O(1+H)\) by cp278 Theorem 1 applied to the original interval with normalized weights in the fixed finite set \(\{j/s:1\le j\le s\}\). This gives the stated linear estimate. The two distinct costs for suffix and prefix avoid multiplying a logarithmic bound by the whole linear count.

## 4. Computation record and limits

PowerShell in erdos-410, pinned CPython 3.12.13, integer arithmetic, no seed. Commands for the finite check and exploratory variants are below. After the first runs the script was given explicit flags for the variant checks and a redundant full-column assertion. The final saved version at 16 reproduced the entire table above with exit 0. An independent reviewer should reconstruct the enumeration.

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp288/weight_graph.py 4 6 8 10 12 14 16
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp288/weight_graph.py 18
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp288/weight_graph.py 16 --strict
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp288/weight_graph.py 16 --bare
~~~

Default runs below 16 also emptied. The exploratory 18 run left 232 matrices after the six modular passes. The two variants at 16 left 88 matrices each. The strict variant drops the equal-weight capacity test and uses strict weight inequalities in the quadratic and monomial tests. The bare variant omits all three column tests. The [bare 16 list](../../experiments/cp288/experimental_core.json) was saved using the following body passed to the same Python executable with `-I -B -c` and argument `--bare` after the code, from the same directory. The original output path was opened exclusively. To replay without writing use the comparison below.

~~~python
import sys, json
sys.path.insert(0, 'research/experiments/cp288')
import weight_graph as w
sh=[A for A in w.shapes(16) if len(A)>1]
edges=[(A,B,M) for A in sh for B in sh for M in w.matrices(A,B)]
edges,_=w.prune(edges)
for mod in [3,5,3,7,5,3]:
    edges,_=w.modular(edges,mod)
with open('research/experiments/cp288/experimental_core.json') as f:
    assert json.loads(json.dumps(edges))==json.load(f)
~~~

Surviving local relations provide neither an orbit nor proof of an infinite symbolic path with simultaneous residues. The stopped investigation did not resolve the bare case, 18, general varying real minima, or either growth target. All new claims here await independent audit.
