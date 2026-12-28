# Common bounds on polynomial lemniscates from integer counts of roots

Z1. Unpublished solo proof. This is a length-dependent bound independent of coefficient height. It will be used at all places in Z2. The transfer relation, including the column sums, is the one in [cp238 §2](../../../paper/cp238/transfers.tex). Here the entries $P_{ti}$ are monic polynomials of degrees $d_{ti}>0$ over an algebraically closed absolute valued field, either the complex numbers or the completed algebraic closure at a finite place of a number field. Thus
\[
       U_{e_i}(P_i)=\prod_j(P'_j)^{m_{ij}},\qquad
       e'_j=\sum_i m_{ij},\qquad
       e_i d_i=\sum_j m_{ij}d'_j,\qquad \sum_i e_i d_i=s\le S .
\]
Take $S\ge2$, $N$ steps. Use connected word intervals disjoint in steps, allowing common endpoint dates. Put $J=\lceil 100 S^3\log(2S)\rceil$.

**Claim.** Discard a suffix containing $SJ$ disjoint connected intervals, when available. On the remaining prefix, for **any** two coordinate polynomials $f,g$ (at any two retained dates), one has
\[
         |f(y)|\le1\quad\Longrightarrow\quad |g(y)|\le B ,
\]
where $B=1$ at every finite place and $\log B\le C S^2\log(2S(N+1))$ at infinity with an absolute $C$. This also applies to any shorter retained prefix. The polynomials are compared at the same point $y$ in the chosen field.

## 1. Conservation inside separated groups

Use $e_i d_i$ slots for each polynomial, with consecutive intersections $m_{ij}d'_j$ as in [cp238 §7](../../../paper/cp238/weights.tex). Suppose a fixed group of root locations contains $c_i$ roots of $P_i$ counted with multiplicity and exactly $e_i c_i$ roots of $U_{e_i}(P_i)$ for all sources throughout an interval. Then
\[
                 e_i c_i=\sum_j m_{ij} c'_j .
\]
Consequently $c_i/d_i$ on those slots is obtained by averaging backwards on the source partitions with no shift. Its mean is the constant $w=\sum_i e_i c_i/s$. After deleting a suffix of $J$ disjoint connected intervals the ratios are **exactly** $w$ throughout the retained part. Indeed a connected word interval gives connected slot partitions when its terminal partition is included. This extra average fixes the terminal vector, and overlapping endpoint averages are idempotent. Lemma 6.1 of the paper gives diameter at most $2S^2\exp(-J/(4S^3))<1/S^2$. Distinct fractions with denominators at most $S$ differ by at least $1/S^2$. Equality persists further back. All groups in a split use the same discarded suffix.

## 2. A nested partition of the roots

We describe a single chain of groups. At each stage the working dates form a prefix of the original word. Initially take all roots, with $w=1$ and $A=1$. At subsequent stages the current group contains the fraction $w>0$ of the roots of **each** polynomial on the working dates. Along the chain keep the sibling groups omitted at earlier splits. Their fractions $w_j$ sum to $1-w$. There are fixed distances $D_j>0$ from the current group to those siblings in the following sense. Distances from any point assigned to the current group to any root of sibling $j$ are between $D_j/2$ and $2D_j$ at infinity, and equal $D_j$ at a finite place. Put
\[
                    A=\prod_j D_j^{w_j},\quad
                    \rho=(c/A)^{1/w},
\]
where $c=2$ at infinity and $c=1$ at a finite place. A point assigned to the current group at which $|P_i|\le1$ lies within $\rho$ of a root of $P_i$ in this group. Otherwise the lower bound for the product in the linear factorization exceeds one, since the outside distances cost at most a factor $2^{(1-w)d_i}$ at infinity. In particular this applies to roots of $U_{e_i}(P_i)$, where $|P_i|=1$. Thus every successor root in the group can be followed back within the group to an initial root, moving by at most $\rho$ at each step. Initially there is no restriction on the assigned points. In the induction the assignments will be explicit neighborhoods of the initial roots.

At infinity set $R_0=10(N+1)\rho$, $M=100S$. On the initial roots of the current group join points at distance at most $r$. Choose
\[
           r=R_0 M^k,\quad 0\le k<S,
\]
such that the components at thresholds $r$ and $Mr$ agree. Such a choice exists since there are at most $S-1$ strict decreases. Distinct components are separated by more than $Mr$ and each has diameter at most $Sr$. Assign to each component its closed $(N+1)\rho$ neighborhood of the initial roots, intersected with the previous group neighborhood. These are disjoint and contain all current-group roots throughout the working dates, by tracing back. They also contain any current-group point satisfying $|P_i|\le1$ on a working date. At a finite place use the equivalence classes of initial roots at distance at most $\rho$, with their closed $\rho$ discs intersected with the previous neighborhood. The ultrametric inequality gives the corresponding tracing and coverage statements without the factor $N+1$.

If there is only one component stop. Otherwise these are the new groups. Every root of $U_{e_i}(P_i)$ in a new group must lie within $\rho$ of a $P_i$ root in that same group by separation. The counts of §1 are exact, as follows.

* At infinity, for every complex $a$ with $|a|\le1$ the roots of $P_i-a$ cannot be on the boundary of any of these neighborhoods when $P_i$ is a **source** polynomial. At every ancestral neighborhood, including the last, such a point is within the corresponding $\rho$ of a root of that source in the relevant parent, hence within $(t+1)\rho\le N\rho$ of an initial root there. The separation excludes the other neighborhoods and leaves strict room at all boundary radii. Start this argument with the outermost neighborhood and pass inwards. The number of roots counted with multiplicity in any new group is constant on the connected disc of values of $a$ by continuity of roots. Take each nontrivial $(e_i+1)$st root of unity as $a$.
* At a finite place the new discs are contained in their ancestral discs because the radii do not increase, as checked below. A disc containing no $P_i$ root cannot acquire a root of $P_i-a$ by the distance bound. On a disc containing at least one root the Gauss norm of $P_i$ is at least one, by the product formula for the norm with the internal distances raised to at least $\rho$ and the fixed outside distances. The number of roots in the closed disc is the highest index attaining the Gauss norm in the centered expansion, by rescaling and factoring into linear factors. That index is positive and is unchanged by subtracting $a$ with $|a|\le1$.

Apply §1 to the new groups, removing a suffix with $J$ connected intervals. Each group has positive global fraction because it contains an initial root. Fix one child for the next stage. Distances to the new siblings have the asserted comparison by taking the initial representative distances and using separation. For each new sibling the representative distance exceeds $\rho$. Thus $A_{\rm new}\ge A\rho^{w-w_{\rm new}}$ and the new radius is at most $\rho$. Older distance comparisons persist by containment. This proves the induction.

## 3. Bounding the value

Follow the child containing $y$ with $|f(y)|\le1$ at its specified retained date. Such a child exists at every split by the distance test. Each split strictly decreases the number of initial roots in the group counted with the initial exponents. Hence at most $S-1$ splits occur and the required dates always remain. At termination every root in the final group at any working date is at distance at most $\rho$ from $y$ at a finite place and at most
\[
             100 S(N+1)(100S)^S\rho
\]
at infinity by the diameter and tracing bounds. In the product for $g(y)$ the outside contribution is at most $A^{\deg g}$ times $2^{\deg g}$ at infinity and exactly $A^{\deg g}$ at finite places. Now $A\rho^w=c$ gives the claim.

**Status at interruption.** New solo argument. Check the root-count step, the strict boundary room for sources and the shared suffix allowance before relying on it. The proof requires actual monic identities with common degree weights. A general array curve need not be parametrized by polynomials, and an arbitrary rational polynomial list need not already be monic after a single change of parameter.
