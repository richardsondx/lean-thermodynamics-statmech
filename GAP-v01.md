# Gap file, Physics in Lean 4, lean-thermodynamics-statmech

- Version: GAP-v01
- Date: 2026-11-28
- Run: handover-physics-in-lean-04-thermo-2026-11-28
- Predicate: pred-thermo-v01
- Fixed: 0
- Queued: 10
- Accepted: 0

## Gaps

- G1 Mathlib integration: no Mathlib file exists for this floor. The run uses standalone Lean core only. Queued, next thermo run.
- G2 Second law: no general second law theorem exists in this run. Two-state entropy nonnegativity is proved. Entropy increase under a transition is not proved. Queued, next thermo run.
- G3 Grand canonical ensemble: no grand canonical ensemble exists in Physlib or in this run. Queued, next thermo run.
- G4 Heat engines: no heat engine, Carnot cycle, or efficiency bound exists in Physlib or in this run. Queued, next thermo run.
- G5 Zeroth law: no zeroth law statement exists in Physlib or in this run. Queued, next thermo run.
- G6 Measure-theoretic layer: no link exists between this abstract floor and the Physlib measure-theoretic canonical ensemble. Queued, next thermo run.
- G7 Ideal gas and continuum thermodynamics: only the rearranged ideal gas law is proved here. No continuum or flow thermodynamics exists in this run. Queued, next thermo run.
- G8 Units: no dimensionful units exist in this run. The lean-units run owns units. Queued, lean-units run.
- G9 Navier-Stokes proof claim: contested, not proved. OpenAI claimed a forced blowup Sep 8, 2026. An Oct 6, 2026 paper found its Lean proof did not represent a semantically faithful version of the proof. Alpöge and Buckmaster published an unforced blowup Nov 20, 2026, correctness not confirmed. Clay announced no prize. Queued for run 5.
- G10 Mathlib version: plan baseline is Lean 4.23.0 and Mathlib v4.23.0. lean-geometry-pde uses Mathlib v4.36.0 and toolchain v4.36.0. The version is not locked. Queued.

## Notes

- The generator counted 8 cycles total. 5 were fail-triggered. Cycles 2 and 6 were exit-0 partial compiles. Cycle 8 was the final clean run. The cap is 5, shared. The judge rules on the cap.
- One run was killed by a 120-second timeout while Lean was still starting up. It printed nothing. No result was claimed from it.
- The audit tree blob counts (2344 Physlib, 10906 Mathlib) were not re-verified by the verifier. They were not in the listed steps.
