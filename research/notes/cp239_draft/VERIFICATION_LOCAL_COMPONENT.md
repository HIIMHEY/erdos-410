# Restricted-Family Local-Component Transversal Theorem, Independent Check

**Protected acceptance** for [Audit239.localComponentTransversalBound](LocalComponentTransversal.lean.in), positive auxiliary target formalizing the missing restricted-family reconstruction theorem of [COMPONENTS.md](COMPONENTS.md) §5 directly on `ArithmeticFunction.sigma 1` iterates and the full `cp238 §2` prime-transfer graph, using [the standalone proof](LocalComponentTransversal.lean). [Full protected receipt](LOCAL_COMPONENT_TRANSVERSAL_COMPARATOR.log) and [strict workbench check including axioms](LOCAL_COMPONENT_TRANSVERSAL_STRICT_3.log). Neither G4a nor the original Erdős #410 problem was submitted.

## Semantic and Integrity Audit

- The frozen challenge [LocalComponentTransversal.lean.in](LocalComponentTransversal.lean.in) was created and typechecked prior to writing [LocalComponentTransversal.lean](LocalComponentTransversal.lean), with its sole `sorry` in the target theorem slot.
- **Zero custom definitions in the frozen challenge.** The local $K$-component condition is stated directly using standard Mathlib primitives (`ArithmeticFunction.sigma`, `Function.iterate`, `Nat.Prime`, `Nat.factorization`, `Finset`, and `Relation.ReflTransGen`).
- For each $R$-step subwindow $[j, j+R]$, a vertex is a pair $(t, p)$ with $t \le R$, $p$ prime, and $p \mid \sigma^{[t]}(\sigma^{[j]}(m))$, and an undirected edge joins $(t, p)$ and $(t+1, q)$ iff $q \mid \sigma(p^{v_p(\sigma^{[t]}(\sigma^{[j]}(m)))})$ — verbatim the undirected prime-transfer graph of [cp238 §2](../../../paper/cp238/transfers.tex). Requiring a `Reps : Finset (ℕ × ℕ)` of cardinality $\le K$ reaching every valid vertex via `Relation.ReflTransGen` is logically equivalent to the graph having at most $K$ connected components (since every edge connects valid vertices only).
- **Non-vacuity:** For any rough segment with $a_t \le X^b$ and all prime factors $> X$, date $0$ of any $R$-step window has at most $b$ prime factors and every vertex at date $t \ge 1$ has a predecessor at date $t - 1$, so the local condition holds automatically at $K = b$ (strictly generalizing `Audit239.transversalBound`), and holds at $K = 1$ on any connected rough orbit (e.g. $m = 2, R = 1, K = 1$).
- **Key formalized mechanism:** When the known cofactor $d$ and residual cofactor $r$ evolve without sharing a prime across $[0, L]$, $\sigma^{[i]}(d \cdot r) = \sigma^{[i]}(d) \cdot \sigma^{[i]}(r)$ with $\gcd(\sigma^{[i]}(d), \sigma^{[i]}(r)) = 1$ for every $i \le L$. The transfer graph of $d \cdot r$ decomposes into two edge-disjoint subgraphs on $d$ and $r$ (`transferStep_split`, `transferAdj_split`, `transferConn_split`), so restricting the representative set `Reps` to vertices dividing $r$'s orbit preserves both reachability and cardinality $\le K$ (`LocalComp.split`).
- No prior `cp238` or `cp239` proof module was imported or rebuilt.

## Environment and Receipts

- **Lean / Mathlib / Comparator:** Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Comparator commit `19e111e2141cf333c7daff0f64c5f24acc91dd2e`.
- **Strict check (`LOCAL_COMPONENT_TRANSVERSAL_STRICT_3.log`):** `lake env lean -DautoImplicit=false -DwarningAsError=true --stdin`, exit code `0`, transitive axioms strictly `[propext, Classical.choice, Quot.sound]`. (Two earlier attempts `LOCAL_COMPONENT_TRANSVERSAL_STRICT.log` and `LOCAL_COMPONENT_TRANSVERSAL_STRICT_2.log` failed with shell exit code `2` due to PowerShell quoting of spaces in `"Math Proofs"` before invoking Lean.)
- **Protected judge (`LOCAL_COMPONENT_TRANSVERSAL_COMPARATOR.log`):** `wsl.exe -d Ubuntu -u erdos410-judge --exec /usr/bin/python3 -I -B erdos-410/research/notes/cp239_draft/verify_local_component_transversal.py`, SEAL exit `0` (`checked_paths: 170384`, inventory `748eb522893e61aa5e89d9323873ba5b3055c746c7fdd2f1089d769ce6dd9552`), `accepted: true`, `comparator_exit: 0`, `source_check: null`, `elapsed_s: 21.24`, host exit code `0`.

## SHA-256 Hashes (Windows)

~~~text
863F32E98BCE0A7C21D7F9B848C4E453B99694D924AA0C22D1A5DBD10D9D6A52  LocalComponentTransversal.lean.in
A0DF47AEF300FD58DA51EE876C0BCBB9480B78F40BB51FEE0B9C1908EA264E8C  LocalComponentTransversal.lean
37D62ED9669436C7D6A4186C751423648CCEA6F6116C8376D4C319198E764347  verify_local_component_transversal.py
FE655CEB1EB54C3A3A3243AED9C2B5881A0C578A19DAEDD26EF11639199B95B2  LOCAL_COMPONENT_TRANSVERSAL_COMPARATOR.log
0578DDB2FBD86597FB48A1E8FF22B01D0942AAF161716EA8A290CE017FDE524F  LOCAL_COMPONENT_TRANSVERSAL_STRICT_3.log
~~~
