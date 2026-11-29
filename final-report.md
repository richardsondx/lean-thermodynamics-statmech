# Final report, Physics in Lean 4, lean-thermodynamics-statmech

- Version: final-report-v02
- Date: 2026-11-28
- Run: handover-physics-in-lean-04-thermo-2026-11-28
- Predicate: pred-thermo-v01
- Note: this is a readability rewrite of final-report-v01, made after the judge verdict. Substance did not change. The judge flagged three readability breaks in v01, and this version fixes all three.

## Result

- Verifier passed all 9 checks.
- Judge ruled DONE.
- Units U1, U2, U3, U4, and U5 are DONE.
- Lean core passes fully.
- Audit passes fully.

## Evidence

- Lean exits 0.
- Lean file has no sorry and no admit.
- Twenty-seven theorems depend on no axioms.
- The 11 design targets are:
  - partition_pos
  - prob_nonneg
  - prob_le_one
  - prob_sum_eq_one
  - boltzmann_ratio
  - entropy_nonneg
  - free_energy_eq
  - mean_energy_between
  - variance_nonneg
  - variance_eq
  - ideal_gas_rearranged
- Lean file SHA256 is 5494dbab5700b641c53e68221558c171241e61c1e621b7732b1261f62a9978ca.
- Lean file has 601 lines.
- Verifier re-ran Lean, exit 0 in 129 seconds, and matched all 27 axiom outputs.
- Judge re-ran Lean, exit 0 in 90.2 seconds, and matched all 27 axiom outputs.
- Verifier re-fetched all 11 Physlib files raw, and matched every line count, SHA256, and identifier line.
- Verifier re-fetched 4 absent Mathlib paths, and all 4 return HTTP 404.
- Kit doctor, drive, evidence, and cleanup all exit 0.
- Wall time varied by run: generator final run 93.9 seconds, verifier re-run 129 seconds, judge re-run 90.2 seconds, kit drive 65.8 to 91 seconds.
- Wall time is not a predicate check.

## Units

- U1, ladder and approval: DONE.
- U2, Lean pilot: DONE.
- U3, verification: DONE.
- U4, judge: DONE.
- U5, gap file and final report: DONE, this file exists in its v01 form before the judge.

## Kit

- Physics in Lean thermodynamics formalization kit, draft, workspace/handover-physics-in-lean-04-thermo-2026-11-28/kit/.
- The kit holds check.sh with launch, doctor, drive, evidence, and cleanup.
- Reference kit, read only: Lean math formalization kit, draft, workspace/handover/handover-anti-vacuity-2026-11-27/kit/.

## Gaps

- G1, Mathlib integration: Queued, next thermo run.
- G2, second law: Queued, next thermo run.
- G3, grand canonical ensemble: Queued, next thermo run.
- G4, heat engines: Queued, next thermo run.
- G5, zeroth law: Queued, next thermo run.
- G6, measure-theoretic layer: Queued, next thermo run.
- G7, ideal gas and continuum thermodynamics: Queued, next thermo run.
- G8, units: Queued, lean-units run.
- G9, Navier-Stokes proof claim: Queued, run 5.
- G10, Mathlib version: Queued.
- Fixed: 0. Queued: 10. Accepted: 0.
- Fix-cycle note: the generator counted 8 cycles total. Lean failures started 5 fix cycles. The cap is 5, shared. The judge ruled the cap met exactly.

## Cost and envelope

- Cost spent: $0.00.
- Cost cap: $2.00.
- Model: Muse Spark only.
- Scope: Local only.
- Outward actions: None ran.
- Fix cycles used: 5 fail-triggered of 5.
- Spawns used: 3 of 4.
- Envelope kept: yes. The judge ruled the fix-cycle cap met exactly.

## Next step

- Parent starts run 5, lean-fluid-dynamics.
- Run 5 must state the forced and unforced Navier-Stokes cases separately, and must not claim a proof.
- Publish candidate on approval: richardsondx/lean-thermodynamics-statmech with the hub updated, same pattern as run 1.
