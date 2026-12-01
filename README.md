# lean-thermodynamics-statmech

[![Lean](https://github.com/richardsondx/lean-thermodynamics-statmech/actions/workflows/lean.yml/badge.svg)](https://github.com/richardsondx/lean-thermodynamics-statmech/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.23.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.23.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)


Thermodynamics and statistical mechanics in standalone Lean core, with no Mathlib import. It builds Boltzmann weights, probabilities, entropy, free energy, mean energy, and variance for a two-state system. It proves the rearranged ideal gas law. Lean checks every theorem.

## Part of Physics in Lean

This project is part of [Physics in Lean](https://github.com/richardsondx/physics-in-lean). Physics in Lean builds the Lean libraries that physics needs. Lean checks every definition in the program.

## Where it sits

| **UPSTREAM** · [Mathlib](https://github.com/leanprover-community/mathlib4) ↑ |
| --- |
| Mathlib gives the base: manifolds, analysis, and algebra. This project builds on that base. |
| **THIS PROJECT** |
| A Tier 1 pilot. It uses standalone Lean core, with no Mathlib import. It builds on no floor repo. |
| **ADJACENT** · [Physlib](https://github.com/leanprover-community/physlib) → · [CSLib](https://github.com/leanprover/cslib) → |
| Physlib is the community physics library in Lean. CSLib is the community computer science library in Lean. This project is separate from both. |

## Status

Pilot done. Tier 1, 28 Nov 2026, judge verdict DONE.

## What Lean has checked

27 theorems, all with no axioms:

- `partition_pos` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): the partition function is positive. Axioms: none.
- `prob_nonneg` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): both state probabilities are non-negative. Axioms: none.
- `prob_le_one` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): both state probabilities are at most one. Axioms: none.
- `prob_sum_eq_one` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): the two state probabilities sum to one. Axioms: none.
- `boltzmann_ratio` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): the ratio of the two probabilities equals the ratio of the two Boltzmann weights. Axioms: none.
- `entropy_nonneg` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): entropy is non-negative. Axioms: none.
- `free_energy_eq` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): free energy equals mean energy minus temperature times entropy. Axioms: none.
- `mean_energy_between` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): mean energy lies between the two state energies. Axioms: none.
- `variance_nonneg` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): variance is non-negative. Axioms: none.
- `variance_eq` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): variance equals the weighted mean of squared energies minus the squared mean energy. Axioms: none.
- `ideal_gas_rearranged` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): from P times V equals N k T, with positive volume, pressure equals N k T divided by V. Axioms: none.
- `log_mul_eq` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): the log of a product equals the sum of the logs. Axioms: none.
- `log_mono_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): the log preserves order. Axioms: none.
- `two_pos` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): one plus one is positive. Axioms: none.
- `neg_add_cancel_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): a negation plus the value equals zero. Axioms: none.
- `neg_zero_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): the negation of zero is zero. Axioms: none.
- `mul_zero_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): a value times zero is zero. Axioms: none.
- `zero_mul_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): zero times a value is zero. Axioms: none.
- `mul_eq_zero_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): a product equal to zero forces a factor to be zero. Axioms: none.
- `inv_one_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): the inverse of one is one. Axioms: none.
- `le_trans_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): order is transitive. Axioms: none.
- `le_total_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): any two values compare in one direction or the other. Axioms: none.
- `lt_trans_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): strict order is transitive. Axioms: none.
- `lt_of_le_of_lt_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): a weak step then a strict step gives a strict step. Axioms: none.
- `lt_of_lt_of_le_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): a strict step then a weak step gives a strict step. Axioms: none.
- `inv_nonneg_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): the inverse of a non-negative value is non-negative. Axioms: none.
- `log_one_thm` in [lean/Thermodynamics.lean](lean/Thermodynamics.lean): the log of one is zero. Axioms: none.

Lean exits 0, no sorry, no admit. Every theorem depends on no axioms.

## What this project covers

- Boltzmann weights and the partition function for a two-state system.
- State probabilities, with non-negativity, bounds, and sum to one.
- Entropy and its non-negativity.
- Free energy as mean energy minus temperature times entropy.
- Mean energy and variance.
- The rearranged ideal gas law.

## What this project does not claim

- It does not prove the second law. It proves entropy non-negativity for two states only. It does not prove entropy increase under a transition.
- It does not build a grand canonical ensemble.
- It does not build heat engines, a Carnot cycle, or an efficiency bound.
- It does not prove the zeroth law.
- It does not link this abstract floor to the Physlib measure-theoretic canonical ensemble.
- It does not build continuum thermodynamics or flow thermodynamics. It proves only the rearranged ideal gas law.
- It does not add dimensionful units.
- It does not claim the Navier-Stokes proof. That claim stays contested.
- It does not add a Mathlib thermodynamics library.
- It does not claim any open problem as proved.

Those items stay open. See [GAP-v01.md](GAP-v01.md).

## Next work

- Parent starts run 5, lean-fluid-dynamics.
- Run 5 must state the forced and unforced Navier-Stokes cases separately, and must not claim a proof.
- Mathlib integration on the thermodynamics floor.
- Second law, grand canonical ensemble, heat engines, and zeroth law.
- The measure-theoretic layer.
- Ideal gas and continuum thermodynamics.
- Units, owned by the lean-units run.

Each item needs its own approval and its own run.

## How to build and check it

Baseline: Lean 4.23.0, standalone Lean core, no Mathlib import.

```bash
cd lean
lean Thermodynamics.lean
```

Exit 0, no sorry. The run report is [final-report.md](final-report.md). The audit is in [audit-v01.md](audit-v01.md). The judge verdict is [judge-verdict.md](judge-verdict.md).

Every file must pass with exit 0. Every file must have no sorry. Every file may use only three axioms: propext, Classical.choice, and Quot.sound.

## The rules

- Every item needs Lean exit 0, no sorry, and only three axioms: propext, Classical.choice, Quot.sound.
- A definition with no theorem is a definition. We label a theorem about algebra as algebra.
- We claim no proof unless Lean checks it. Each gap file lists every hypothesis with no Lean proof. For each one, it names the paper and theorem that prove it in mathematics. If no paper proves it, the file says `open`.
- AI tools draft the Lean code. Lean checks every claim. An independent judge pass checks each claim against the files. A human approves each push.

## How it relates to the other projects

This project is a Tier 1 pilot. It builds on no floor repo. It uses standalone Lean core, with no Mathlib import. The hub index is [physics-in-lean](https://github.com/richardsondx/physics-in-lean).

## Prior work

Physlib covers ensembles. It has canonical and microcanonical ensembles, temperature, the Boltzmann constant, ideal gas, and the identities F equals U minus TS and U equals minus d log Z over d beta. Physlib does not cover the general floor. It has no thermodynamics system structure, no second law, no grand canonical ensemble, no heat engine, and no zeroth law. Its Thermodynamics/Basic.lean is a 25-line placeholder. Mathlib has no thermodynamics or statistical mechanics library at the checked paths. Mathlib has BinaryEntropy, a binary entropy function only, not a thermodynamics library. This repo builds the abstract Tier 1 floor under the Physlib ensembles. Full detail is in [audit-v01.md](audit-v01.md).

## References

Full detail sits in [GAP-v01.md](GAP-v01.md) and [audit-v01.md](audit-v01.md).

## Citing the project

To cite this library, use:

```bibtex
@misc{lean-thermodynamics-statmech,
  author = {Dackam, Richardson and the Physics in Lean community},
  title = {lean-thermodynamics-statmech: Thermodynamics and Statistical Mechanics in Lean},
  year = {2026},
  publisher = {GitHub},
  journal = {GitHub repository},
  howpublished = {\url{https://github.com/richardsondx/lean-thermodynamics-statmech}},
}
```

Cite the hub for the program as a whole. Cite this repo for this library only.

## Author

Richardson Dackam, independent researcher, Toronto, Canada.
LinkedIn: https://linkedin.com/in/richardsondx
X: https://x.com/RichardsonDx

## License

MIT. See LICENSE.
