# Reconstruction theorem, independent check

**Protected acceptance** for [Audit239.transversalBound](Transversal.lean.in), positive auxiliary target, using [the standalone proof](Transversal.lean). [Full protected receipt](TRANSVERSAL_COMPARATOR.log) and [strict workbench check including axioms](TRANSVERSAL_STRICT_2.log). This is the C2 result of [COPY](COPY.md). Neither G nor the original problem was submitted.

The challenge was saved before proof construction, with SHA-256 as below. Its sole open slot is the challenge slot. The submission is a separate file containing no admission, custom axiom or native decision mechanism. The target contains no custom definitions. The seed and every test seed are naturals greater than 1. The hit hypothesis tests the entire orbit through step $L$ with a terminal cap, including both endpoints for roughness and for the hit. Natural iterates, exponents, multiplying and adding cardinalities have their usual meanings. The finite set $E$ is independent of the test seed. Its bound counts endpoints at $bL$ steps, and the second conjunct counts all $T+1$ dates of one trajectory. Strictness follows from the two distinct divisors 1 and the input. Nonvacuity and degenerate cases are in COPY. The first two elementary arithmetic estimates adapt the techniques of CP238Transfers.lt_sigma_one and RoughOrbit.sum_factorization_le. No cp238 module was imported or rebuilt for this submission.

Working directory for PowerShell was `<checkout>`. The workbench printed Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The project pins Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Comparator commit 19e111e2141cf333c7daff0f64c5f24acc91dd2e is in the receipt. The local exploratory Query.lean file tested signatures, including one absent candidate name, and is outside both inputs. The direct file invocation below succeeded. An initial additional stdin check via PowerShell failed on its encoding marker before the import [log](TRANSVERSAL_STRICT.log). The repeat within WSL used the proof bytes followed by two inspection commands. Strict check exit 0, transitive axioms exactly propext, Classical.choice and Quot.sound. The protected judge checked 170384 paths, SEAL 0, inventory 748eb522893e61aa5e89d9323873ba5b3055c746c7fdd2f1089d769ce6dd9552. Its isolated Comparator accepted with status 0, no source markers, and host process exit 0.

~~~powershell
wsl.exe -d Ubuntu --exec bash research/scripts/run.sh lake env lean -DautoImplicit=false -DwarningAsError=true "<checkout>/research/notes/cp239_draft/Transversal.lean"
$file='research/notes/cp239_draft/TRANSVERSAL_STRICT_2.log'
if (Test-Path -LiteralPath $file) {throw 'Choose another log file'}
wsl.exe -d Ubuntu --exec bash research/scripts/run.sh bash -c 'set -o pipefail; { cat "<checkout>/research/notes/cp239_draft/Transversal.lean"; echo; echo "#print axioms Audit239.transversalBound"; echo "#check Audit239.transversalBound"; } | lake env lean -DautoImplicit=false -DwarningAsError=true --stdin' > $file 2>&1
$code=$LASTEXITCODE
"exit_code=$code" | Add-Content -Encoding utf8 -LiteralPath $file
Get-Content -Encoding utf8 -LiteralPath $file
exit $code
~~~

The separate protected invocation was as follows. Each logging command refuses to replace an existing log, so choose a fresh output name on any later replay.

~~~powershell
$file='research/notes/cp239_draft/TRANSVERSAL_COMPARATOR.log'
if (Test-Path -LiteralPath $file) {throw 'Choose another log file'}
wsl.exe -d Ubuntu -u erdos410-judge --exec /usr/bin/python3 -I -B research/notes/cp239_draft/verify_transversal.py > $file 2>&1
$code=$LASTEXITCODE
"exit_code=$code" | Add-Content -Encoding utf8 -LiteralPath $file
Get-Content -Encoding utf8 -LiteralPath $file
exit $code
~~~

SHA-256 on Windows, including captured log line endings.

~~~text
269B772A608AC8CE941F7E16251E247ADD21D61A96CAC190BFE2B0A65907DBA3  Transversal.lean.in
9A2D73A3E15C8B2CB3FE84504A15A1689739AF6D8027A4BFE627CBCE6CB92DD4  Transversal.lean
64DF6207FC4CD8D179EFE2B50A167F92FB489BB80FB050BCC190CC03B969C715  verify_transversal.py
D25A05277E3963F0DEF0FFAC53E1160614B4F9EEF6F96E8F13EE8E396B86CB43  TRANSVERSAL_COMPARATOR.log
61FFC47986A6EE193D837FD11112B018655B197581E8BCD8A9040F7A0437D933  TRANSVERSAL_STRICT_2.log
~~~
