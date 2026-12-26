# Unpublished cp238 Lean work through the final induction

Solver mode. The published head is cp237. The manuscript at `../cp238/SUPERPOLYNOMIAL.md` still has SHA-256 `fe51b90dbc0b4429a3d45b93ea9936ce658a7650925f7d3e72babe28809c1a5d`. The auxiliary result is uniform domination of every fixed polynomial in the iteration count. Erdős #410 is open.

## Proof structure

- `CP238ExactClass.lean` proves the reduction from rich words to exact representations on prime varieties with bounded ambient dimension, degree and rank. Here exact means that every transfer preserves the pole order sum for every relevant valuation. The arguments use samples disjoint in primes within each word.
- `CP238Peel.lean`, `CP238EndPlan.lean`, and `CP238MarkedEnds.lean` select shortest full rank blocks with right padding. Failed scans are bounded concatenations of brief words, words of lower rank and disconnected words covered by the lower width induction. The same bounded number of exceptional edges controls the whole component.
- `CP238BlockCurves.lean`, `CP238AffineEnds.lean`, `CP238CurveBlocks.lean`, and `CP238AlignedBlocks.lean` identify the shared end curves and put each in coordinates spanning its affine space. Choosing a spanning block suffices to represent the entire word. This avoids assuming that the original matching variety itself is a curve.
- `CP238MiddleConstruct.lean` takes two identified end curves, fixed endpoint labels, and the right padding. It establishes the positive pole orders and integral sample set required by `CP238MiddleBound.lean`, which combines the arithmetic map bound with the fixed map recovery result.
- `CP238CommonEnds.lean`, `CP238EndViews.lean`, `CP238FrameCount.lean`, `CP238FixedCandidates.lean`, `CP238FixedCount.lean`, and `CP238FixedColours.lean` handle one class with fixed ends. Using component colours on the aligned end realizations retains many samples per word. A chosen block misses the exceptional cuts. The middle and the two outside pieces recover the full word with bounded cost for the endpoint numberings.
- `CP238MarkCodes.lean` records the cuts as finite codes. `CP238MarkedCount.lean` counts different end lengths, words and codes. `CP238Words.lean` performs the rank and width inductions, proves `unlabelled_word_count_bound` and passes it to the existing `window_of_wordCount` and `growth_of_window`.

## Checks in progress

Lean 4.33.1 and the pinned Mathlib revision built the full `CP238Words` chain with exit 0. The separate `CheckUniform.lean` check passed with `-DautoImplicit=false -DwarningAsError=true`. It confirmed the exact auxiliary statement and `[propext, Classical.choice, Quot.sound]` as the only transitive axioms of the word count, the window assertion and the uniform growth theorem. See `UNIFORM_AXIOMS.log`. The all-source strict check and the protected auxiliary verdict are pending.

From the problem root, build the endpoint in the pinned workbench:

```powershell
wsl.exe -d Ubuntu --exec bash research/scripts/run.sh lake build Research410.Lemmas.CP238Words
```

`CheckUniform.lean` compares the exact natural-number statement of `Uniform.lean.in` to the final theorem and prints the transitive axioms. `check_strict.sh` rechecks the source files with `-DautoImplicit=false -DwarningAsError=true` in `lake env`. `verify_uniform.py --manifest` hashes the frozen challenge, the local sources and the staged submission. The default invocation submits the staged sources to the installed Comparator. Run it only after the local checks pass.

```powershell
$project = (Get-Location).Path
wsl.exe -d Ubuntu -u erdos410-judge --cd $project --exec /usr/bin/python3 -I -B research/notes/cp238_work/verify_uniform.py 2>&1 |
  Tee-Object -FilePath research/notes/cp238_work/UNIFORM_COMPARATOR.log
@{ exit_code = $LASTEXITCODE } | ConvertTo-Json -Compress |
  Set-Content -Encoding utf8 research/notes/cp238_work/UNIFORM_COMPARATOR_STATUS.json
```

Save the command exit status and exact stdout. An accepted auxiliary result certifies `Audit238.uniformSuperpolynomial`. Keep the published head at cp237 as instructed.

If the strict check process was interrupted, replay it from the problem root:

```powershell
$work = '/mnt/c/Users/chang/Projects/Math Proofs/erdos-410/research/notes/cp238_work'
wsl.exe -d Ubuntu --cd (Get-Location).Path --exec bash research/scripts/run.sh lake env bash "$work/check_strict.sh" "$work/CheckUniform.lean" 2>&1 |
  Tee-Object -FilePath research/notes/cp238_work/STRICT_SOURCES.log
@{ exit_code = $LASTEXITCODE; flags = @('-DautoImplicit=false','-DwarningAsError=true') } | ConvertTo-Json -Compress |
  Set-Content -Encoding utf8 research/notes/cp238_work/STRICT_STATUS.json
```

Once both saved exit codes are 0 and the Comparator receipt has `accepted: true`, run `.\computation\.venv\Scripts\python.exe -I -B research/notes/cp238_work/archive_uniform.py`. The script archives the exact checked sources, extracts a temporary copy and verifies that staging the restored copy reproduces the Comparator digests.

The context check ran the indexed input and pin checks and reached `check_current`. It reported `Unindexed later work` for the unpublished cp238 sources and notes. `CURRENT.md` matched cp237. This draft uses a separate proof archive and does not advance the published context index.
