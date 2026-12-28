# Full-span stationary control for count-seven rows

This is an exact symbolic graph with leading-log conservation. Its labels are roles and its residue assignments are congruences. No prime packet identity over the integers is asserted. It tests the local counts and dispersion used in [cp269](../cp269/TWO_STEP.md) and the new localization in [DISPERSION](DISPERSION.md). Compare the earlier wider-span [cp246 five-role control](../cp246/MODEL_M5_BARRIER.md), whose weights range from 3 to 8 and whose lowest high row has count six.

## 1. The model

For arbitrary log unit \(u>0\), use log sizes given by the weights times \(u\). The weights lie between 42 and 70, a span of \(5/3\). Use only quartic roles on the first phase and only quadratic roles on the second. The other temporal parity may be empty.

| Role | Exponent | Number | Weight | Output roles, counting copies |
| --- | ---: | ---: | ---: | --- |
| A | 4 | 8 | 42 | D, D, H |
| B | 4 | 8 | 46 | L, H, H |
| C | 4 | 8 | 52 | T, H, H |
| L | 2 | 4 | 44 | A, B |
| D | 2 | 8 | 49 | B, C |
| H | 2 | 20 | 70 | A, B, C |
| T | 2 | 4 | 68 | A, A, C |

Each row has sum of weights equal to its own weight times its exponent. The total exponent times weight is 4480 on both phases. On the quadratic phase the four column totals L, D, H, T are 8, 16, 40, 8. On the high phase the three column totals A, B, C are 32 each. In the two-step comparison at the high dates there are eight rows each of counts 7, 8 and 9, with eight incoming copies per vertex. Each B row sends two endpoint copies to C. The total log mass is constant under these symbolic transfers.

## 2. Rising capacity and residues

Give all quadratic vertices residue 1 modulo 5 and 2 modulo 3, and all quartic vertices residue 1 modulo 3. For residue 5 split A into one vertex of residue 4 and seven of residue 2, split B into two of residue 4 and six of residue 2, and give C residue 2. Route all L smaller endpoints to A of residue 4 and inject their larger endpoints into B of residue 2. Route all D smaller endpoints to B of residue 4 and their larger endpoints bijectively onto C. All H and T outputs go to residue-2 vertices. Their copies fill the remaining slots, with distinct endpoints in every row. This gives all modulo 3 and modulo 5 packet congruences. In particular the two-factor rows have residues \((4,2)\) and the triples \((2,2,2)\) modulo 5. Each high vertex has at most one rising copy. There is strictly more than one log unit of separation across *both* edges of each two-factor row, and each high vertex receives at least one copy from a strictly larger quadratic role. For large \(u\), the latter ratio exceeds 2. No quartic supplier is smaller than the square root of a quadratic recipient, since \(42>70/2\).

If residues modulo 4 are also desired, a finite lift gives them. At each row take clones indexed by the input residue bit and by output bits whose sum is 0 for G, or 1 plus the input bit for F. Bits 0 and 1 denote 1 and 3 modulo 4. For a given input bit there are \(2^{n-1}\) tuples of output bits for a row of length \(n\ge2\), each with uniform marginal at each edge. Repeat the two-factor choices to give eight clones per vertex, the same as the three-factor choices. At each original edge match the clones with its output bit to clones of the target with that input bit, using bijections for both bits. Full columns, rising capacity and weights are preserved. The modulo 3 and 5 assignments survive this lift as well.

An explicit graph with distinct factors in each row is constructed in [verify_control.py](../../experiments/cp270/verify_control.py). In the base graph, D endpoints are the marked double branches of A, and their smaller endpoints are B of count eight. Thus the two-endpoint assignment in [DISPERSION §2](DISPERSION.md) fails in this model. The exact control also shows why the full-span one-sided rising result in §5 there cannot force a strict width increase.

## 3. What the control separates

The constant-width, stationary leading-log equations and the local rising and residue tests can sustain both a fixed positive deficit fraction and a fixed positive fraction of far two-factor rows. In particular those constraints alone do not bound the sum of deficits by either net width change or log gain. An argument charging repeated deficits at the full span must use further arithmetic or coupling across rows. A simple weighted Jensen argument with the displayed weights also leaves every two-factor row between unequal weights, outside the same-weight size test that works in the narrower estimate. The construction is not evidence for an actual slow orbit. For example on abstract segments of length \(\lfloor u^2\rfloor\) the log mass 4480u can be larger than every fixed multiple of \(\log N\) while being \(o(N)\), so the qualitative cp238 scale by itself gives no contradiction to these formal numbers.

The boundary \(29/18\) for the matching argument comes from \(14-8\beta>\beta-1/2\). The crude bounds coincide there even locally. In units of \((\log P)/18\), a count-seven source of weight 18 can have quadratic copies of weights 21, 22, 29. Its weight-21 double can have endpoints 20 and 22. Weight 20 is compatible with a count-eight source using factors of weights 22, 29, 29. This local equality check is not a complete graph at \(29/18\). The full-span graph above has a strict difference in the two high endpoint weights.

## 4. Computation record

Commands ran from the problem folder using `.\computation\.venv\Scripts\python.exe -I -B`, CPython 3.12.13. The explicit graph replay and search outputs are in [RESULTS.txt](../../experiments/cp270/RESULTS.txt).

- `search_three_roles.py` considered three high weights with one outgoing pattern per high role, counts 7, 8 and 9 in order, and also imposed a rising cap with strict leading size on the double rows. The finite search for a control strictly inside span \(5/3\) returned no entries in that family. The search omits singular linear cases in which the first two equations do not uniquely determine the middle and upper log weights from the lower weight. This is not an exclusion of all models below \(5/3\).
- `search_stationary_rows.py` is a rational linear relaxation at a specified grid. It permits arbitrary row patterns allowed on the grid and enforces stationarity by each size and high residue. The checked no-solution outputs for denominators 24 and 30 with the stated cutoffs apply only to those grids, with strictly different endpoint sizes on doubles and a deficit fraction at least 1/24. They carry no continuum implication. No positive theorem here uses either search.
