# Audit, Physics in Lean 4, lean-thermodynamics-statmech

- Version: audit-v01
- Date: 2026-11-28
- Run: handover-physics-in-lean-04-thermo-2026-11-28
- Physlib repo: leanprover-community/physlib, commit 044fec03c76fa14d51aa542517618eeb2151d4e4
- Mathlib repo: leanprover-community/mathlib4, commit 02a839bc624a28155c9f37ede1e7945c955633f4
- Method: raw fetch with curl, line counts with wc -l, SHA256 with sha256sum, key lines with grep -n. No browser-rendered line numbers were used.
- Fetch base: https://raw.githubusercontent.com/leanprover-community/physlib/<commit>/<path> and https://raw.githubusercontent.com/leanprover-community/mathlib4/<commit>/<path>.
- Raw copies kept in audit-raw/ under the file name with slashes replaced by underscores.

## Physlib, what exists

- Physlib/Thermodynamics/Temperature/Basic.lean, 239 lines, SHA256 2966a4ed3dc867ef2fe7e8c1844ce664d48edd9cb22b4a68a15a01955a2549df. Temperature structure line 32. toReal line 44. β line 60. ofβ line 66.
- Physlib/Thermodynamics/IdealGas/Basic.lean, 91 lines, SHA256 e50dbe2f245b810628c29c5334326707213e9f0665de7278da9fa66e6b621a44. entropy def line 34. adiabatic_relation_log line 46. adiabatic_relation_UaUbVaVb line 75.
- Physlib/StatisticalMechanics/BoltzmannConstant.lean, 132 lines, SHA256 38af2837f4450fa27de06c160baf5901d1060c37b719acef1e6af4c8ef0164eb. BoltzmannConstant structure line 50. boltzmannConstant line 110.
- Physlib/StatisticalMechanics/CanonicalEnsemble/Basic.lean, 814 lines, SHA256 e97dda8fd58da2d8b7670385e64b17ec1cd9b3a24fa4266a06c860f63d6d8486. CanonicalEnsemble structure line 113. μBolt line 296. mathematicalPartitionFunction line 362. probability line 423. meanEnergy line 526. differentialEntropy line 574. partitionFunction line 615. helmholtzFreeEnergy line 686. physicalProbability line 733. thermodynamicEntropy line 806.
- Physlib/StatisticalMechanics/CanonicalEnsemble/Finite.lean, 491 lines, SHA256 f0b13cbf5d41dac27f4934be9f79cc5a0c16d62462c8b3ab1a62fc917ec49b9d. shannonEntropy line 163. probability_nonneg_finite line 249. entropy_nonneg line 266. thermodynamicEntropy_eq_shannonEntropy line 283. fluctuation_dissipation_theorem_finite line 474.
- Physlib/StatisticalMechanics/CanonicalEnsemble/Lemmas.lean, 453 lines, SHA256 fa67c586078e41a54db91f2cca026d5434c73a9fa45eb8e800c551641a4489f9. mathematicalHelmholtzFreeEnergy line 71. helmholtzFreeEnergy_eq_meanEnergy_sub_temp_mul_thermodynamicEntropy line 174. meanEnergy_eq_neg_deriv_log_Z_of_beta line 362. heatCapacity line 418.
- Physlib/StatisticalMechanics/CanonicalEnsemble/TwoState.lean, 169 lines, SHA256 ce526e2c61e85e2ab15068d8c90c676baf9d3c88adb9c7b5a8a6c770464deff2. twoState line 29.
- Physlib/StatisticalMechanics/MicroCanonicalEnsemble/Basic.lean, 50 lines, SHA256 ebb4525026c169ab787166cb562181844fadc0355595b6f3686f3e0b62a93d7c. MicroHamiltonian structure line 27. NVEHamiltonian line 44.
- Physlib/StatisticalMechanics/MicroCanonicalEnsemble/IdealGas.lean, 217 lines, SHA256 617b81e2097df91d33cb434346924ac598e44a1bdd237bd04f4362467b7dec7e. IdealGas line 25. ideal_gas_law line 196.
- Physlib/StatisticalMechanics/MicroCanonicalEnsemble/ThermoQuantities.lean, 223 lines, SHA256 e751daa494f294b7ba206b34cb902eabe8d35607d0c00d0a08be5d36f45c6d8e. partitionZ line 28. internalU line 80. helmholtzA line 85. entropyS line 89. entropy_A_eq_entropy_Z line 133. β_eq_deriv_S_U line 168.
- Physlib/Thermodynamics/Basic.lean, 25 lines, SHA256 1a45f70d999d6463bc82f42ea66a3f57f96971014b1d783d6d8b1de36abadb04. The file says "This directory is currently a place holder. Please feel free to contribute!"

## Physlib, what does not exist in the fetched set

- No second law statement. Grep for secondLaw, "second law", grandCanonical, GrandCanonical over the 11 fetched files found no match.
- No grand canonical ensemble file. The tree listing at the pinned commit shows no GrandCanonical path under StatisticalMechanics.
- No heat engine, Carnot, or zeroth law file. The tree listing shows no such path under Thermodynamics.
- No general thermodynamics system structure. Thermodynamics/Basic.lean is a placeholder only.
- The fetched set is the Thermodynamics and StatisticalMechanics directory listings at the pinned commit, 2344 blobs total in the repo tree.

## Mathlib, what does not exist at the checked paths

- Mathlib/Thermodynamics/Basic.lean, HTTP 404 at the pinned commit.
- Mathlib/StatisticalMechanics/Basic.lean, HTTP 404 at the pinned commit.
- Mathlib/Probability/Entropy/Basic.lean, HTTP 404 at the pinned commit.
- Mathlib/Analysis/SpecialFunctions/Thermodynamics.lean, HTTP 404 at the pinned commit.
- Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean, HTTP 200, 452 lines, SHA256 1bdb25c5ea6d0c73fd8c83c152bf22d0e6a0a108b8db8e27cd7ec0464b0396e6. binEntropy def line 64. This is a binary entropy function only, not a thermodynamics library.
- Mathlib/Dynamics/TopologicalEntropy/CoverEntropy.lean and related files exist. These are topological entropy, not thermodynamics.
- The Mathlib tree listing at the pinned commit, 10906 blobs, shows no Thermodynamics, StatisticalMechanics, Boltzmann, Gibbs, or FreeEnergy path.

## Verdict

- Physlib covers ensembles: canonical and microcanonical ensembles, temperature, Boltzmann constant, ideal gas, and the identities F = U - TS and U = -d log Z / dβ.
- Physlib does not cover the general floor: no thermodynamics system structure, no second law, no grand canonical ensemble, no heat engine, no zeroth law.
- Mathlib does not cover thermodynamics or statistical mechanics at the checked paths.
- This run builds the abstract Tier 1 floor under the Physlib ensembles, and names the measure-theoretic and manifold layer as the bottleneck.
