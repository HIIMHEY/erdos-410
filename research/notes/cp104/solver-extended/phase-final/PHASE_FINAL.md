# Full clocks in a common orbit phase

This is the public record of the cp104 Solver6 auxiliary theorem. Write $a_t=\sigma^{[t]}(n)$, where $\sigma$ is the inclusive divisor sum. For every seed $n\ge2$, cutoff $s\ge0$, and positive integer $h$, there are a prime $p$ and dates $t,u\ge s$ with $t\equiv u\pmod h$ such that $p$ divides both $a_t$ and $a_u$. Neither of the full clocks $1+\nu_p(a_t)$ and $1+\nu_p(a_u)$ divides the other. The valuations are the full exponents in the actual iterates.

## Proof structure

1. Rebase the orbit at its actual cutoff value $a_s$. Iteration preserves the shift of dates and their congruences.
2. If every pair of clocks at the same prime and phase were comparable, exact divisor-sum packet divisibility would give a mandatory successor for each pair of prime and phase that occurs. Repetition along this walk would give persistent primes in the phases of a period divisible by $h$.
3. The proof excludes that repetition by refining the calendar to the repeated period and using synchronized rounding, exact packet transport, and a height bound for the fixed seed. [Persistence argument](protected/solver6-sigma_orbit_incomparable_full_clocks_same_phase/submission/RejectPersistentPhase.lean)
4. The remaining walks visit distinct pairs of prime and phase. The endpoint count applied to the rebased orbit excludes the required visibility. [Counting argument](protected/solver6-sigma_orbit_incomparable_full_clocks_same_phase/submission/OrbitVisibility.lean) · [Composed proof](protected/solver6-sigma_orbit_incomparable_full_clocks_same_phase/submission/Spec.lean)

## Verification

The protected Comparator accepted `Solver6.SamePhaseIncomparability.sigma_orbit_incomparable_full_clocks_same_phase`, with both process and Comparator exit code zero and a seal check of 170,384 paths. The recorded local axiom audit lists `propext`, `Classical.choice` and `Quot.sound`. This is a statement about the occurrence of incomparable exponents plus one. It supplies no frequency bound on those occurrences.

- [Frozen auxiliary challenge](protected/solver6-sigma_orbit_incomparable_full_clocks_same_phase/Challenge.lean). It leaves the proof slot open. The submitted `Spec.lean` fills it.
- [Exact submitted Lean sources](protected/solver6-sigma_orbit_incomparable_full_clocks_same_phase/submission) · [Protected judge log](protected/judge.stdout.jsonl) · [Local axiom query](final-v2/lean.stdout)
- [Staging manifest](protected/solver6-sigma_orbit_incomparable_full_clocks_same_phase/input.json). The public copy substitutes `<archived-run>` for the workstation path prefix. The original and staged source digests are preserved. The judge exposes the staged sources under the `Submission` module namespace.
