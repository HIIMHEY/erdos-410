# Research toward exponential growth for Erdős Problem #410

Let $a_0=n>1$, $a_{t+1}=\sigma(a_t)$, and $L_t=\log a_t$, where $\sigma$ includes all positive divisors. The next goal is $\liminf_{T\to\infty}L_T/T>0$ for every fixed seed. The full problem asks for $L_T/T\to\infty$. Both remain open in this project. [Problem statement](https://www.erdosproblems.com/410)

Cp238 proves that $a_T>T^d$ eventually for every fixed $d$, with a cutoff that works for all seeds. Its paper and protected Lean Comparator receipt are available from the [repository README](../../README.md). The later research starts at [cp239's reduction to logarithmic height bands](cp239_draft/RESIDENCE.md). A hypothetical zero lower growth rate gives bands $[H,2H)$ occupied for $N$ dates with $N/H\to\infty$. Ruling out those long stays would prove exponential growth.

## Research frontier through CP348

The most general route currently available starts from [CP239's slow bands](cp239_draft/RESIDENCE.md) and uses [CP326 §2](cp326/QUADRATIC_ALTERNATIVE.md#2-the-size-of-the-missing-factor). For fixed $\theta\in(0,1/2)$, that estimate leaves large quadratic rows whose packets have no prime factor greater than the base, higher exponent mass on bases above $H^\theta$, and a tail measured by the product of the prime and its full exponent. The last share comes with a coefficient of order $1+\log N/\log(N/H)$. A mere vanishing tail share may be insufficient at arbitrarily slow slowdown.

| Route | What the later work proves and what remains |
| --- | --- |
| Transfer and escape | CP328 excludes appreciable transfer from $p\le CL$ through its moving output cutoff when the successor's reciprocal prime sum tends to zero. CP329 handles selected sparse recipients outside the static graph. CP330 forces an upper mass share of order $(\log H)^{-3}$ in the mean on long bands above a cutoff of order $H^{2/3}/(\log H)^2$. None of these shares gives a uniform positive Euler gain. [CP328](cp328/ALL_ORDERS.md) · [CP329](cp329/SPARSE_AND_ORDER.md) · [CP330](cp330/ESCAPE.md) |
| Replenishment | CP331 gives actual transitions with substantial outside supply and two small gains across varying starts. CP337 budgets outside supply once per descendant family. Helpers cannot simply be assumed to consume new growth every time they participate. [Counterexample](cp331/POINTWISE_OBSTRUCTION.md) · [Descendant budget](cp337/REBUILD_WITH_WIDE_INTERMEDIATES.md) |
| Concentration and recurrence | CP342 rules out two small residual concentrations two updates apart when the endpoint prime sets are sparse and the final value is odd. CP343–CP345 constrain occurrence, suppliers and distinct starts under further profile conditions. The frequency of those profiles, long delays, and repeated use of identical supply remain open. [Two updates](cp342/TWO_UPDATES.md) · [Supply reuse](cp345/DISTINCT_STARTS.md) |
| Independent reviews | CP346 covers CP323–CP330. CP347 covers CP331–CP345 and reviews two unsealed notes separately. CP348 closes the remaining older audit coverage and records the CP255 defect and CP256 correction. [Audit inventory](GITHUB_CHECKPOINT_INDEX.md#cp346cp348--independent-audits) |

The direction assessment recommends testing an orbit wide bound on one of the surviving CP326 populations at a time, with CP330, CP337 and CP342 available as inputs. A restricted reconstruction result needs a frequency estimate or a shared gain budget before it can close an unrestricted step.

## Earlier frontier through CP323

Read the [GitHub checkpoint index](GITHUB_CHECKPOINT_INDEX.md) for the files available in this repository and the [public handover](../../HANDOVER.md) for reproduction. For recent claims, read [CP322's independent audit](cp322/AUDIT_CP310_321.md) before [CP323's completion](cp323/PREFIX_BANDS.md).

| Route | Reviewed frontier and remaining obligation |
| --- | --- |
| Unrestricted transfer | CP293, CP297, CP300, and CP303–CP318 develop successive cutoff and transfer bounds. The scales and gain hypotheses differ. CP322 gives an exact counterexample to CP318 (9), qualifies its mean deduction, and records strict parameter margins for the other transfer bounds. CP328 subsequently improves the cutoff at zero rate. [Cutoff](cp293/OUTPUT_CUTOFF.md) · [Higher moments](cp300/MOMENT_TEICHMULLER_SMOOTHNESS_REPULSION.md) · [CP309 review](cp309/AUDIT_CP301_308.md) · [CP322 review](cp322/AUDIT_CP310_321.md#claim-dispositions) |
| Static locking and high valuations | CP310 proves the static graph bound. CP321 proves exact locking under the small upper mass and window hypotheses. Its finite band lower bound uses polynomial abc. CP323 supplies the prefix proof with that premise intact. High valuation cycles and unbounded exponent mass still require unconditional control. [Static graph](cp310/STATIC_GRAPH_TWO_THIRDS.md) · [Locking](cp321/ZERO_SLOWDOWN_LOCKING_AND_410.md) · [Prefix proof](cp323/PREFIX_BANDS.md) |
| Local deficit and mass estimates | CP312's reciprocal drift has a gap. CP320 repairs the prime endpoint accounting and proves the stated arbitrary band estimate. At CP320's global cutoff the fixed bounded exponent mass vanishes pointwise by the direct CP323 count. [CP322 findings](cp322/AUDIT_CP310_321.md#deficit-accounting-and-the-latest-prefixes) · [CP320](cp320/UNRESTRICTED_BOUNDED_EXPONENT_ESCAPE.md) · [CP323](cp323/PREFIX_BANDS.md) |
| Restricted weight, size and slot ranges | CP287 extends the bounded size dispersion result. CP294 and CP308 are unsealed submissions reviewed in CP295 and CP309. Use CP309 for the strict height 17 bound and integer slot limits. The boundary probes at equality are inconclusive. [CP287](cp287/ENDPOINT.md) · [CP295](cp295/AUDIT_CP293_294.md) · [CP309](cp309/AUDIT_CP301_308.md) |

## Earlier research directions through CP275

| Route | What is established and what remains |
| --- | --- |
| Joint cyclotomic constraints across dates | The first route to investigate combines cp255's split relations with cp274's conjugate ratio laws in clean $\{2,4\}$ segments. The open step is to show that useful constraints survive the maps that transport them to a common date. Single date rank can disappear or align across dates. [Split relations](cp255/SPLIT_RANK.md) · [Joint pullback](cp271/JOINT.md) · [Exact ratio laws](cp274/TEMPLATE_FREE_MECHANISMS.md) · [Audit and scope](cp275/AUDIT_CP273_274.md) |
| Entropy and backward weights | Cp274's paper bounds allow weights with no positive lower bound and apply without a bound on width. An arithmetic argument is still needed to turn consistency of the edge distributions into a cost on an actual orbit. [Entropy estimate](cp274/TEMPLATE_FREE_MECHANISMS.md) |
| Dispersion in a bounded prime range | Cp269 gives $N\ll 1+L_N$, with an absolute implied constant, for actual $\{2,4\}$ segments with primes in $[P,P^{8/5}]$ for sufficiently large $P$. For primes in $[P,P^\beta]$ with $8/5<\beta<29/18$, cp270 leaves a charge for endpoint copies sent from rows with eight endpoint copies to rows with nine. Bounding that charge and proving a residence bound across scales remain open. [Cp269 dispersion](cp269/TWO_STEP.md) · [Cp270 wider range and remaining charge](cp270/DISPERSION.md) · [Stopping](cp270/EXTREME_WEIGHTS.md) · [Control model](cp270/CONTROL.md) |
| Unbounded exponents and diffuse mass | A large exponent can account for much of the logarithmic height even when its base prime is on a small scale. The atomic argument has hypotheses on such terms, and the completely diffuse case remains open. [Atomic analysis](cp265/UNBOUNDED_WIDTH_ATOMIC_COLLAPSE.md) · [Audit](cp268/AUDIT_264_265.md) |
| Fixed sign tables and covers | These supply tests and counterexamples for the other approaches. Cp273's mod 5 example gives three inactive returns in four where its claim allows one. Rank in a tested two sheet case also drops when only the active returns are used. Extending a table census has low priority for unrestricted orbits. [Theorem and census](cp273/CP256_EXHAUSTION.md) · [Audit](cp275/AUDIT_CP273_274.md) |

## An odd square counterexample on an actual orbit

Cp104 gives an odd square whose divisor sum is also an odd square, with both terms coprime to 3. The following term is nonsquare. The replay verifies the full transitions and primality certificates with integer arithmetic. [Construction](cp104/solver-extended/slow-power/ODD_SQUARE_CONSTRUCTIONS.md) · [Replay script](cp104/solver-extended/slow-power/check_square_pairs.py) · [Recorded output](cp104/solver-extended/slow-power/square_pairs.json)

## Paper audits and computation

The research ideas and proof drafts were generated with AI assistance. Separate runs using different models, including Gemini and OpenAI models, independently reviewed selected paper arguments. These audits and finite computations can miss errors. The original notes retain their status descriptions from the time of writing. Later audits give corrected scopes and record failures. Computations on a symbolic transfer system test that system's assumptions. Realization by an integer orbit requires a separate argument.

- [cp239 audit and limits](cp239_draft/AUDIT_239_GEMINI.md)
- [cp240–cp244 audit](cp245/AUDIT_CP240_244.md) and [cp246–cp250 audit](cp251/AUDIT_CP246_250.md)
- [cp259–cp260 audit](cp261/AUDIT_CP259_260.md), [cp262–cp267 verdict](cp268/VERDICT.md), and [cp269–cp271 audit](cp272/AUDIT_CP269_271.md)
- [cp273–cp274 audit](cp275/AUDIT_CP273_274.md), [independent replay](../experiments/cp275_audit/REPLAY.json), and [exact checks](../experiments/cp275_audit/CHECKS.json)

- [CP276–CP278 audit](cp279/AUDIT_CP276_278.md) and [CP280–CP283 audit](cp284/AUDIT_CP280_283.md)
- [CP285–CP288 audit](cp289/AUDIT_CP285_288.md), [CP289–CP291 audit](cp292/AUDIT_CP289_291.md), and [CP293–CP294 audit](cp295/AUDIT_CP293_294.md)
- [CP296–CP300 audit](cp301/AUDIT_CP296_300.md), [CP301–CP308 audit](cp309/AUDIT_CP301_308.md), and [CP310–CP321 audit](cp322/AUDIT_CP310_321.md)

The notes and experiment folders follow checkpoint numbering. Cp239's historical folder is `cp239_draft`. Some earlier notes are included to supply mathematical dependencies. References to material retained locally are marked in the public copies. The public replay receipts replace workstation home paths with a checkout placeholder while retaining the recorded computational results and source digests. Scripts that call the original workbench or protected judge require that environment.

## Formal record

Cp104 has protected Comparator acceptance for a theorem on every fixed orbit. For any cutoff and any positive modulus, it finds a common prime at two later dates in the same residue class. Adding one to each of the two full exponents gives two integers, neither of which divides the other. [Statement and proof](cp104/solver-extended/phase-final/PHASE_FINAL.md) · [Protected receipt](cp104/solver-extended/phase-final/protected/judge.stdout.jsonl)

The six cp239 auxiliary statements below also have protected Comparator acceptance. The `.lean.in` files are the challenge templates. The proof and receipt alongside each template identify what was accepted.

| Accepted declaration | Lean proof | Frozen template | Comparator log |
| --- | --- | --- | --- |
| `Audit239.largerReceiverAndQ5` | [Proof](cp239_draft/LargerReceiverQ5.lean) | [Challenge](cp239_draft/LargerReceiverQ5.lean.in) | [Receipt](cp239_draft/LARGER_RECEIVER_Q5_COMPARATOR.log) |
| `Audit239.localComponentTransversalBound` | [Proof](cp239_draft/LocalComponentTransversal.lean) | [Challenge](cp239_draft/LocalComponentTransversal.lean.in) | [Receipt](cp239_draft/LOCAL_COMPONENT_TRANSVERSAL_COMPARATOR.log) |
| `Audit239.resetContraction` | [Proof](cp239_draft/ResetContraction.lean) | [Challenge](cp239_draft/ResetContraction.lean.in) | [Receipt](cp239_draft/RESET_CONTRACTION_COMPARATOR.log) |
| `Audit239.subsetCollisionBound` | [Proof](cp239_draft/SubsetCollision.lean) | [Challenge](cp239_draft/SubsetCollision.lean.in) | [Receipt](cp239_draft/SUBSET_COLLISION_COMPARATOR.log) |
| `Audit239.tensorSquareContraction` | [Proof](cp239_draft/TensorSquare.lean) | [Challenge](cp239_draft/TensorSquare.lean.in) | [Receipt](cp239_draft/TENSOR_SQUARE_COMPARATOR.log) |
| `Audit239.transversalBound` | [Proof](cp239_draft/Transversal.lean) | [Challenge](cp239_draft/Transversal.lean.in) | [Receipt](cp239_draft/TRANSVERSAL_COMPARATOR.log) |

The separate [Q6 log](cp239_draft/MOD3_PARITY_Q6_STRICT_2.log) records local Lean exit 0. The [Z2 Part C log](cp239_draft/Z2_PART_C_STOPPING_STRICT_2.log) records local Lean exit 1. These two have local outcomes only in the available receipts. The full [formal inventory](../experiments/cp275_audit/INVENTORY.json) lists the source and receipt hashes.
