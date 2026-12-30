# cp284 reproduction record

Run from <checkout-root>. The environment was PowerShell 7.7.0, CPython 3.12.13 x64, python-flint 0.7.1, SymPy 1.14.0 and mpmath 1.3.0, with Python assertions enabled. Commands below use the pinned interpreter. Notes and replays from this audit live in cp284 and cp284_audit respectively. The original directory contents are addressed by the submitted checkpoint hashes and the ledger verifies sources and watched input fingerprints.

## Receipt

| Checkpoint | Record SHA-256 | Principal note SHA-256 |
|---|---|---|
| [cp279](../checkpoints/cp279.json) | cc73906f2783910e0786727598f1999c2f4d5668066143288133b3e73132f101 | 5ceab83d83840909cabbdc8721b9bf2ac32565ff4017aef8a85627f7f6b3e6ea |
| [cp280](../checkpoints/cp280.json) | 364dd4fc8ffbd4923096b3307eb254522589678bd4a0f45a098fa7401b4ee156 | 7a7d062ce96f3d82af1a43cd4943cfb68d393ea63452382b1922e9541191af9a |
| [cp281](../checkpoints/cp281.json) | a68aa055e4d056d15db4a2024d48e5cc8b61dc048315332d38cc374079d8b5b9 | c8d039bdc723ef9866044a49d23ef22aa6d3473e7ac8ce8c335705ad0da2be38 |
| [cp282](../checkpoints/cp282.json) | 6321291905ed99c1073ac0b06e2a65483f12d188d2e0e4468c28fa70cadbb779 | 5d15b2b6a65fda09e1012e43f5187dabeaf0ea4445d943fdad5a6623f503aa35 |
| [cp283](../checkpoints/cp283.json) | 0cef367d5d5cc47c6f5aecd8c809744b2ec2f7d4981b4f15e8a5bebbf7c711b6 | dca4dcfe83e9907e491456e251255d3b8b4f16d99d9d3d63d82f2bad638306ca |

The checkpoint head on receipt was cp283. The frozen source hashes are da1fccaf21a342355937acdc1a6123de46811b99fb1ab0b93f8450142c1e656d for reference/410.lean and 5f5f77fdb610d161dfe6070abec16ac8d64c03d7f451ad1b405b1e185599c9e4 for Targets.lean. The retained cp238 Comparator log hash is 26787a325169b12fa1e46badcc0cefe2db1ad13bbb89b5d4a71578599e4013ff, matching the accepted receipt. This audit ran paper and Python checks only.

| Replayed input | SHA-256 |
|---|---|
| cp280/verify_cascade.py | f58fe96898915ea5403bc5e021c030b2a5f8aee2ebf68b7f3d7078adaf1e686d |
| cp281/verify_cp281.py | d19460a7a0ede0f6f74503c9779f21d2554b87974d72c087467b4d2bcb82bdda |
| cp281/exact_lp_and_controls.py | 67f7b00cb0006d9929ea71fc4d511cb57333a4da9f798beba964d8f2f232f4ed |
| cp281/farkas_and_threshold.py | 1a1e6bcd121c6200f55799d65f85c37da51c86434887b4a37a4c85bb07a0ea9f |
| cp282/verify_cp282.py | 1ff8f014f8cd6a558409268e1809fab8b386bdfea2a6aee6320368ceba82ec41 |
| cp283/verify_cp283.py and its replay copy | 663c1ce02e1aa10a6011ddbfcb1339d13fb3a5e7e13f4c912eb109a900d80606 |

## Replays

For another replay, choose an output directory with fresh filenames. Some original scripts write directly to their output path. In particular, cp283 always writes beside the script, so I ran a byte-identical copy in the separate replay directory.

~~~powershell
$py = '.\computation\.venv\Scripts\python.exe'
$auditDir = 'research/experiments/cp284_audit'
& $py -I -B research/experiments/cp276_draft/tied.py "$auditDir/CP276_TIED_REPLAY.json"
& $py -I -B research/experiments/cp279_audit/audit_cp276_278.py "$auditDir/CP279_REPLAY.json"
& $py -I -B evidence/review-cp232-draft/verifier_output/computation/independent_deg16_audit.py "$auditDir/CP232_REPLAY.json"
& $py -I -B research/experiments/cp280/verify_cascade.py "$auditDir/CP280_REPLAY.json"
& $py -I -B -c 'from pathlib import Path; import runpy, sys; p = Path(sys.argv[1]).resolve(); sys.path.insert(0, str(p.parent)); sys.argv = sys.argv[1:]; runpy.run_path(str(p), run_name="__main__")' research/experiments/cp281/verify_cp281.py "$auditDir/CP281_REPLAY.json"
& $py -I -B research/experiments/cp281/exact_lp_and_controls.py "$auditDir/CP281_EXACT_REPLAY.json"
& $py -I -B research/experiments/cp281/farkas_and_threshold.py | Set-Content -Encoding utf8NoBOM -LiteralPath "$auditDir/CP281_FARKAS_REPLAY.txt"
& $py -I -B research/experiments/cp282/verify_cp282.py "$auditDir/CP282_REPLAY.json"
& $py -I -B "$auditDir/replay_cp283/verify_cp283.py"
~~~

All recorded commands above exited 0. The original handoff command for verify_cp281.py initially exited 1 at line 23 with ModuleNotFoundError for exact_lp_and_controls, since -I drops the script directory. The successful command adds only the submitted module directory for the actual run, without editing the source. The six archived JSON comparisons for cp276, cp279, cp280, cp281, cp282 and cp283 are equal as data. The original cp280 replay uses 60-digit arithmetic and checks the \(10^{-50}\) residual bound over the seven submitted runs. This is a high-precision check. The independent cp232 enumeration recovered all stage counts \([3137,1461,843,666,643,375,353,20,12,0]\) and checked equality of the initial matrix set between its three implementations.

## Independent checks

~~~powershell
& $py -I -B "$auditDir/extract_cp281_witnesses.py" "$auditDir/CP281_WITNESSES.json"
& $py -I -B "$auditDir/check_cp281.py" "$auditDir/CP281_WITNESSES.json" | Tee-Object -FilePath "$auditDir/CP281_INDEPENDENT.json"
& $py -I -B "$auditDir/check_audit_controls.py" | Tee-Object -FilePath "$auditDir/INDEPENDENT_CONTROLS.json"
~~~

The extractor treats the submitted LP and incidence outputs as witness data. The checker does not import the original code. It enumerates the row types differently, reconstructs the constraints by variable contributions and checks the exact Farkas or primal–dual witnesses directly. Its graph verifier reads the raw submitted incidences, checks general packet equations at all three moduli and verifies the canonical DP in exact rational arithmetic on the full graphs. It reports duplicate outgoing rows separately. [Extractor](../../experiments/cp284_audit/extract_cp281_witnesses.py) · [Witnesses](../../experiments/cp284_audit/CP281_WITNESSES.json) · [Independent LP and graph verifier](../../experiments/cp284_audit/check_cp281.py) · [Output](../../experiments/cp284_audit/CP281_INDEPENDENT.json)

The separate arithmetic verifier checked the matrix actions on 91 single-bit Walsh vectors, schedules over \(0\le k\le5,\ 0\le m\le12\), the two cascade counterexamples, and valuation identities for every triple \(p,q<60\) both prime, \(2\le d\le33\), using explicit integer packets. It also checks the small exact inequalities, mod-3 recurrence, mod-5 triple list and replay matches. These finite checks test identities and witnesses; the quantified results use the paper arguments. [Arithmetic verifier](../../experiments/cp284_audit/check_audit_controls.py) · [Output](../../experiments/cp284_audit/INDEPENDENT_CONTROLS.json)
