# Judge verdict, Physics in Lean 4, lean-thermodynamics-statmech

- VERDICT: DONE
- Date: 2026-11-29
- Run: handover-physics-in-lean-04-thermo-2026-11-28
- Predicate: pred-thermo-v01, from stage1-package-v01.md and stage2-manifest-v01.md
- Judge: fresh context, spec plus artifact plus evidence only. No generator reasoning used.
- Scope: read-only everywhere except this file. Nothing pushed, deployed, sent, or published.

## Result

- Predicate pred-thermo-v01 is met.
- Units U1, U2, U3, U4, and U5 all pass.
- Fix-cycle cap is met exactly: 5 fail-triggered cycles of 5 allowed.
- Ten gaps stand, all Queued, none Fixed, none Accepted.
- No gap was turned into a pass.
- No bar was lowered.

## Evidence

- Judge recomputed SHA256: 5494dbab5700b641c53e68221558c171241e61c1e621b7732b1261f62a9978ca. It matches the claim.
- Judge counted lines: 601. It matches the claim.
- Judge ran `grep -n "sorry\|admit" lean/Thermodynamics.lean`: no match, exit 1.
- Judge counted `#print axioms` lines: 27, lines 573 to 599.
- Judge ran Lean 4.23.0 directly: `lean lean/Thermodynamics.lean`, exit 0, wall 90.2 seconds.
- Judge Lean output: 27 lines, every line reads "does not depend on any axioms".
- Judge compared the 27 axiom names with check-log.md: identical, 27 of 27.
- Line 1 is `import Init` only. No Mathlib import.
- Judge ran `grep -n "^axiom" lean/Thermodynamics.lean`: no match, exit 1. No axiom declaration exists.
- File holds 40 `^theorem` lines. 27 have `#print axioms` lines. The other 13 are scalar lemmas and helpers.
- Two compiled examples exist, lines 564 and 569. Lean exit 0 proves they compile.
- All 7 definitions are used past their own definition line: partFn 27 uses, prob0 41, prob1 41, meanEnergy 40, entropy 7, freeEnergy 1, variance 5.
- Lean version confirmed by the judge: Lean 4.23.0, commit 50aaf682e9b74ab92880292a25c68baa1cc81c87, Release.
- Verifier report stands: PASS 9 of 9, Lean re-run exit 0 in 129 seconds, SHA and line count match, 27 of 27 axiom lines identical, kit CLI all exit 0, 11 Physlib files re-fetched with matching lines, SHA, and identifier lines, 4 Mathlib paths HTTP 404, BinaryEntropy 452 lines with SHA match, ladder 8 claims with Step 6 present, tier honesty present, envelope clean.
- Judge did not re-fetch the audit files. That check rests on verifier Check 6, not on a judge re-fetch.
- Judge did not run kit drive or cleanup. Verifier ran both, exit 0. The judge Lean re-run is the same check as drive.
- Final report mtime is 2026-11-29 04:34:40 UTC. It precedes this verdict file.
- No judge-verdict.md existed before the judge wrote it. The judge confirmed this by listing the directory first.
- Kit doctor and evidence were re-run by the judge, both exit 0. Evidence SHA matches the claim exactly.

## Units

### U1, ladder and approval: PASS

- first-principles-ladder.md lists exactly 8 claims in Step 2, lines 18 to 25. 5 are load bearing, 3 are not.
- Step 6 is present at line 51, with decision, per-claim status, true facts used, biggest open risk, what would change the decision, and open questions.
- Claim 5 was assumed under the explicit-assumption exception. The pilot then proved both identities it named, entropy_nonneg and free_energy_eq, so the test passed.
- Stage 1 names the bottleneck, the failing `#check @ThermodynamicSystem` example, Tier 1, the Lean 4.23.0 baseline, and what the step unblocks.
- Approval stands: user approved Stage 1 and Stage 2 in advance for all 8 runs, inside the envelope only.

### U2, Lean pilot: PASS

- Lean exits 0 on the judge re-run, 90.2 seconds.
- No sorry, no admit.
- All 27 named theorems depend on no axioms, which is fewer than the allowed set.
- Every definition is used. Two compiled examples exist.
- SHA256 and line count match the claim exactly.
- Kit check.sh exists with launch, doctor, drive, evidence, and cleanup.

### U3, verification: PASS

- Verifier report records PASS 9 of 9.
- The judge re-ran Lean and matched the verifier on exit 0, SHA256, line count, sorry and admit scan, and all 27 axiom lines.
- Verifier re-fetched all 11 Physlib files and 4 Mathlib 404 paths. The judge did not repeat those fetches.
- The verifier flagged the fix-cycle count for the judge and did not rule on it. The judge rules on it below.

### U4, judge: PASS

- This file is the judge verdict, written in a fresh context from spec, artifact, and evidence only.
- It rules DONE or GAP, one section per unit, with a gap table and an envelope section.
- It was written after the final report. No judge-verdict.md existed before it.

### U5, gap file and final report: PASS

- GAP-v01.md lists 10 gaps. Every gap carries exactly one status. All 10 are Queued.
- Counts match the file header: Fixed 0, Queued 10, Accepted 0.
- Final report exists before the judge. Its mtime is 2026-11-29 04:34:40 UTC. This verdict was written after it.
- Final report section order is fixed and correct: Result, Evidence, Units, Kit, Gaps, Cost and envelope, Next step.
- Note: decision-trail.log records "Judge spawned" at 04:34:00Z, 40 seconds before the final report mtime. The judge work itself began after the report existed. This is a log-ordering oddity, not a predicate failure.
- Readability breaks in the final report (substance verdict is unchanged):
  - Result section, line "Cause: the judge has not run yet." "has not run" is present perfect. It breaks "simple tenses only".
  - Gaps section, line "5 were fail-triggered." This is passive voice. It breaks "active voice".
  - Evidence section, line "The 11 design targets are partition_pos, prob_nonneg, prob_le_one, prob_sum_eq_one, boltzmann_ratio, entropy_nonneg, free_energy_eq, mean_energy_between, variance_nonneg, variance_eq, and ideal_gas_rearranged." 11 items sit inline on one line. It breaks "vertical lists".
  - Close call, not ruled a break: Next step line "Run 5 must state the forced and unforced Navier-Stokes cases separately, and must not claim a proof." It holds two instructions in one sentence.
  - No figurative language found. No slogan-like line found. No sentence runs past 20 words.

## Kit

- Physics in Lean thermodynamics formalization kit, draft, workspace/handover-physics-in-lean-04-thermo-2026-11-28/kit/.
- kit/check.sh holds launch, doctor, drive, evidence, and cleanup.
- Judge ran doctor: exit 0, "doctor: lean found, file present".
- Judge ran evidence: exit 0, SHA256 matches the claim.
- Verifier ran drive and cleanup: both exit 0.
- Judge Lean re-run, exit 0, is the same check as drive.
- Kit: PASS.

## Gaps

- Fixed: 0. Queued: 10. Accepted: 0.
- Every gap carries exactly one status. The classification is correct for each.

- G1, Mathlib integration: Queued, next thermo run. Correct: no Mathlib file exists yet, work stays open.
- G2, second law: Queued, next thermo run. Correct: only two-state entropy nonnegativity is proved, entropy increase under a transition is not.
- G3, grand canonical ensemble: Queued, next thermo run. Correct: it exists in neither Physlib nor this run.
- G4, heat engines: Queued, next thermo run. Correct: no heat engine, Carnot cycle, or efficiency bound exists here.
- G5, zeroth law: Queued, next thermo run. Correct: no zeroth law statement exists here.
- G6, measure-theoretic layer: Queued, next thermo run. Correct: no link exists between this abstract floor and the Physlib measure-theoretic ensemble.
- G7, ideal gas and continuum thermodynamics: Queued, next thermo run. Correct: only the rearranged ideal gas law is proved here.
- G8, units: Queued, lean-units run. Correct: no dimensionful units exist here, and the lean-units run owns units.
- G9, Navier-Stokes proof claim: Queued, run 5. Correct: the claim stays contested, not resolved. OpenAI claimed a forced blowup Sep 8, 2026. An Oct 6, 2026 paper found its Lean proof did not represent a semantically faithful version of the proof. Alpöge and Buckmaster published an unforced blowup Nov 20, 2026, correctness not confirmed. Clay announced no prize. It is not Fixed, and it is not Accepted. Run 5 owns it.
- G10, Mathlib version: Queued. Correct: the version is not locked, Lean 4.23.0 and Mathlib v4.23.0 against lean-geometry-pde on Mathlib v4.36.0.

## Cost and envelope

- Cost spent: $0.00 of the $2.00 hard cap.
- Model: Muse Spark only.
- Scope: local only.
- Outward actions: none ran. No push, deploy, send, or publish was performed. The judge grep found only prohibitions, the tool allowlist entry, and the verifier scope line.
- Spawns used: 3 of 4, generator, verifier, judge. This judge is the third spawn.
- Fix cycles used: 5 fail-triggered of 5. Cap met exactly, zero margin left.
- Fix-cycle cap ruling: the cap was MET, not exceeded. Stage 1 section 8 defines the unit: "A first fail starts a fix cycle." Five Lean failures occurred, cycles 1, 3, 4, 5, and 7 in check-log.md, each started one fix cycle. Cycles 2 and 6 were exit-0 partial compiles, and cycle 8 was the final clean run. No fail started them, so they are not fix cycles. The timeout-killed run, exit 124, printed no Lean output and claimed no result. It produced no Lean failure to fix, and the fix that followed addressed a different cause, the regex edit. It is not counted as a fix cycle. The counting rule is ambiguous on that one event only, because the spec never names timeout-killed runs. A strict reading that counts every non-zero exit would give 6 and exceed the cap. The judge does not adopt that reading, because it contradicts the spec own definition and the consistent accounting in check-log.md, budget-ledger.md, and the verifier report. What follows: the envelope holds, the verdict stands, and the run spent its full fix budget with no margin.
- Failure-threshold note, considered and not a breach: cycles 3, 4, and 5 were three consecutive exit-1 Lean runs. Stage 2 says a tool that fails 3 times in a row stops and escalates. The three failures were distinct classes: a neg_mul_neg rewrite target, a term_expand inference and calc alignment failure, and a term_expand and mul_assoc direction failure. Each was fixed on the next attempt. Stage 1 section 8 keys stopping to the same failure class. Read that way, the threshold did not trigger. The judge records this reading so the parent can overrule it.
- Envelope: kept, with the fix budget fully spent.

## Next step

- Parent starts run 5, lean-fluid-dynamics.
- Run 5 must state the forced and unforced Navier-Stokes cases separately, and must not claim a proof.
