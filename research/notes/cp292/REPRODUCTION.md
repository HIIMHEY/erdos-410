# Cp292 reproduction and provenance

Work directory `<checkout-root>`. PowerShell 7.7.0. The pinned interpreter `computation/.venv/Scripts/python.exe` reported CPython 3.12.13, MSC v.1944, AMD64. The installed versions were SymPy 1.14.0, python-flint 0.7.1, gmpy2 2.2.1, and mpmath 1.3.0. Assertions were enabled. The review is of paper results and finite experiments. It contains no new formal submission or receipt.

## Input versions

| File | SHA-256 |
|---|---|
| `research/notes/checkpoints/cp288.json` | `0ac2815ae6c3060d0c044864284ff7869317e00744c9178186fd967476f538f4` |
| `research/notes/checkpoints/cp289.json` | `35195da67ac5cc400fc646d01b3200c9bc03352b5967ff9177201f0ed5c31d1f` |
| `research/notes/checkpoints/cp290.json` | `c4550081a88c2132fdeb1e4ccd6ea7de08cde51ca52dc4692e146b6bbeabcf9f` |
| `research/notes/checkpoints/cp291.json` | `ad7de80c211a769d23ac241bfdfb944b6811557dca6b5e309440b5d5c67097b3` |
| `research/notes/cp289/AUDIT_CP285_288.md` | `0d0092f8a1396946159612fb95d4067eb9e484c12f63278cc1f2498de7cbd728` |
| `research/notes/cp290/REAL_BOUNDARY_AND_RESULTANTS.md` | `45703f7c122de6512b7f043a0f15ed2d4f04d167b8d924b07828e7494227d507` |
| `research/notes/cp291/SELBERG_SIEVE_AND_MESOSCOPIC_FUSION.md` | `f56834b5eed4b2464f469b3375e10c43acc7040fd5d0e13854a6ea64755ca6ec` |
| `reference/410.lean` | `da1fccaf21a342355937acdc1a6123de46811b99fb1ab0b93f8450142c1e656d` |
| `research/Research410/Targets.lean` | `5f5f77fdb610d161dfe6070abec16ac8d64c03d7f451ad1b405b1e185599c9e4` |
| `docs/FORMALISATION.md` | `ca0268d08b7c714d4629035b83f2f1ea3ee61c7b6c376e4b9014d514c2876ec5` |

The replay logs bind each executed Gemini script and its supplied receipt by SHA-256. The wrapper runs the original bytes at the original script location and redirects the one receipt write to the audit directory. The pre/post digests of the submission script and original receipt must agree. Comparison allows the listed duration fields to vary. The direct cp286/cp288 output comparisons allow line terminator differences. The earlier cp289 audit includes its own submitter inventory. [Cp289 original hashes](../cp289/AUDIT_CP285_288.md#sha-256-file-inventory-lowercase)

## Commands and results

All commands in this block exited 0 with the audit wrapper after correcting its duration comparison. Results are recorded in `research/experiments/cp292_audit/`.

```powershell
$py = '.\computation\.venv\Scripts\python.exe'
$out = 'research/experiments/cp292_audit'
$replay = "$out/replay_submission.py"
& $py -I -u -B $replay research/experiments/cp289_audit/audit_cp285_288.py *> "$out/cp289_calculus.log"
& $py -I -u -B $replay research/experiments/cp289_audit/independent_cp288.py *> "$out/cp289_graph.log"
& $py -I -u -B $replay research/experiments/cp290/verify_ultra_tight.py *> "$out/cp290_ultra_mathematical.log"
& $py -I -u -B $replay research/experiments/cp290/verify_real_lambda16.py *> "$out/cp290_real.log"
& $py -I -u -B $replay research/experiments/cp290/verify_integer_s18_s20.py *> "$out/cp290_integer.log"
& $py -I -u -B $replay research/experiments/cp291/verify_cp291.py *> "$out/cp291.log"

& $py -I -B research/experiments/cp286/check_roles.py > "$out/REPLAY_CP286.json"
& $py -I -B research/experiments/cp288/weight_graph.py 4 6 8 10 12 14 16 > "$out/REPLAY_CP288_DEFAULT.txt"
& $py -I -B research/experiments/cp288/weight_graph.py 16 --strict > "$out/REPLAY_CP288_STRICT.txt"
& $py -I -B research/experiments/cp288/weight_graph.py 16 --bare > "$out/REPLAY_CP288_BARE.txt"
& $py -I -B research/experiments/cp288/weight_graph.py 18 > "$out/REPLAY_CP288_18.txt"

& $py -I -u -B "$out/crosscheck_cp290.py" real *> "$out/cross_real.log"
& $py -I -u -B "$out/crosscheck_cp290.py" integer *> "$out/cross_integer.log"
& $py -I -u -B "$out/crosscheck_cp289.py" *> "$out/cross_cp289.log"
& $py -I -B "$out/check_analytic_controls.py"
```

The cp290 ultra-tight replay first produced all the same mathematical results but returned comparison exit 1. The wrapper had omitted the top-level `total_elapsed_sec` field from its duration exclusions. The [first comparison](../../experiments/cp292_audit/cp290_ultra.log) records that sole difference. After accounting for the field the rerun exited 0. No submitted script was changed.

| Run | Result | Primary receipt |
|---|---|---|
| Cp286 roles, cp288 raw default/strict/bare plus default 18 | All five outputs matched the cp289 saved replays. | [Default 16 replay, with smaller stages](../../experiments/cp292_audit/REPLAY_CP288_DEFAULT.txt) |
| Cp289 audit controls | Receipt hash matches the submitted one byte for byte. | [Audit controls log](../../experiments/cp292_audit/cp289_calculus.log) |
| Cp289 independent cp288 graph | Receipt agrees after duration normalization. All asserted orbit comparisons passed. | [Graph replay log](../../experiments/cp292_audit/cp289_graph.log) |
| Cp289 terminal orbit cross-check | Exact initial and final orbit equality for strict and bare \(s=16\) and default \(s=18\). The two 16 variants have the same final set. | [Exact-set receipt](../../experiments/cp292_audit/CROSSCHECK_CP289.json) |
| Cp290 ultra-tight | 792 Taylor checks, 200 resultant checks, zero survivors in every recorded integer case. | [Corrected comparison log](../../experiments/cp292_audit/cp290_ultra_mathematical.log) |
| Cp290 real boundary | 58 shapes, 11,334 initial orbits, zero survivors, 72 counted rounds. | [Real replay log](../../experiments/cp292_audit/cp290_real.log) |
| Cp290 integer boundary | Initial counts 1,909, 7,986, and 46,201 at \(s=16,18,20\). Zero survivors at each. | [Integer replay log](../../experiments/cp292_audit/cp290_integer.log) |
| Real cross-check | Exact orbit equality. A new row traversal and orbit minimization with the submitted completed-matrix predicate. | [Exact-set receipt](../../experiments/cp292_audit/CROSSCHECK_REAL.json) |
| Integer cross-check | At \(s=20\), exact orbit equality with both traversal orders provided by Gemini. | [Exact-set receipt](../../experiments/cp292_audit/CROSSCHECK_INTEGER.json) |
| Cp291 original | Receipt agrees after duration normalization. The logarithm, synthetic split, and integral controls in the submitted script use floating point. | [Cp291 replay log](../../experiments/cp292_audit/cp291.log) |
| Analytical controls | Five small exact sieve instances, 360 rational gain checks on six seeds, exact cyclotomic and parameter witnesses. | [Analytical controls](../../experiments/cp292_audit/ANALYTIC_CONTROLS.json) |

The agreement of the finite computations is separate from the paper checks, particularly the weight and parameter quantifiers in [the audit](AUDIT_CP289_291.md). The residue pruning code was audited by tracing its necessary conditions and retention margins, and replayed. The added real matrix enumeration independently checks the initial orbit set. It does not implement a second modular pruning pipeline.
