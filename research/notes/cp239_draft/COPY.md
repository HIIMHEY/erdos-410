# One copy at a time

C2. This strengthens C1. Let $X,b,L$ be nonnegative integers with $X\ge2$, and let $P$ be a finite set of natural numbers. Suppose every inclusive divisor-sum segment of $L$ steps starting above one, with last term $\le X^b$ and all prime factors at all dates $>X$, has a prime from $P$ at some date including the endpoints. Then the set of possible terminal terms of **all** such segments of $bL$ steps (with the same cap and roughness) has size at most
\[
               M=(1+(L+1)(|P|+b))^b .
\]
Any such single segment of $T$ steps satisfies $T+1\le bL+M$. There is no condition on the primality of unused elements of $P$.

**Proof.** At an intermediate date write the term as $dr$, with $d$ known, initially 1. Suppose $k$ further transfers of one copy are allowed, $N\ge kL$ steps remain, and $X^b\le dX^k$. If $r=1$, output $\sigma^{[N]}(d)$. This is compulsory at $k=0$ by the cap. Otherwise let $d_i=\sigma^{[i]}(d)$, $r_i=\sigma^{[i]}(r)$. Until the first $i$ with $\gcd(d_i,r_i)>1$ the actual term is $d_ir_i$, including that date. If this occurs by $L$, select any prime $p$ of the gcd. Otherwise $r_i$ gives a genuine rough segment through date $L$ and we can select $i\le L$ and a prime $p$ of $r_i$ in $P$. In either case the known factor $d_i$ has at most $b$ distinct prime divisors by the common cap and roughness. There are at most $(L+1)(|P|+b)$ possibilities for the pair if primes of $d_i$ are indexed in order. The new state at the selected date is
\[
           (d_i p,\ r_i/p,\ k-1,\ N-i).
\]
It satisfies the same conditions since $p>X$, $d_i\ge d$, and $i\le L$. An immediate next selection at delay zero is permitted. This accounts for all repeated copies before relying again on multiplicativity. Stopping or branching at most $k$ times gives at most $(1+(L+1)(|P|+b))^k$ outputs for fixed $N,d$. Put $d=1,k=b,N=bL$. Finally the $T+1-bL$ terminal dates if positive in the single-orbit assertion have distinct terms by strict growth.

The cap is automatic at each earlier date by monotonicity. The coding does not need a supply of coprime fragments at the outset and applies unchanged to even dates if the threshold is lowered to one and a separate support bound used. Its growth application still needs the transversal from the packing bound. With $q\le b(L+1)X^{3\xi}$ the same estimate as in G4 follows directly.

**Negative tests.** For $L=0$, hits are required for every allowable single integer. The procedure only makes delay-zero selections. At $b=0$ there are no admissible starts. For a nonvacuous input take $X=2,b=8,L=1$ and all primes in $(2,256]$ for $P$. For example $9\to13$ is eligible. The conclusion spans all seeds and the antecedent itself is a substantial condition when $P$ is small. Choosing $P$ to contain every eligible prime gives no improvement by itself. The abstract models of cp150, cp200 §5 and cp231 do not meet the full multiplicative identities on disjoint factors. A shared prime may have arbitrarily many copies within the cap, and the proof spends one unit of the budget each time it moves one.

**Lean scope.** The frozen auxiliary declaration is [Audit239.transversalBound](Transversal.lean.in), independently stated with Mathlib sigma, powers and iteration. The separate [proof](Transversal.lean) uses an inductively enumerated finite set of possible endings, with an empty choice for an overlarge hypothetical prime list. The terminal-set and orbit inequalities are both in the declaration. This is the reconstruction step of the growth argument, not the packing estimate or the moving-exponent theorem.
