module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Oswald Knoth, Peter
   Spichtinger, Hendrik Ranocha, "Structure-Preserving High-Order Methods for the Compressible
   Euler Equations in Potential Temperature Formulation for Atmospheric Flows",
   arXiv:2509.10311, https://arxiv.org/abs/2509.10311, DOI:
   https://doi.org/10.1016/j.jcp.2026.115221. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10311.Defs

/-!
# Section 5: Three-Dimensional Curvilinear DGSEM Operators and SBP Helpers

Foundation module for Section 5 of
*Structure-Preserving High-Order Methods for the Compressible Euler Equations in Potential
Temperature Formulation for Atmospheric Flows* (`arXiv:2509.10311`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
- 3D compressible Euler state carriers (`Fin 5 → ℝ`), equations of state, entropy variables, and
  flux potentials (`section5.tex:64-106`).
- Discrete contravariant metric identities (`SatisfiesMetricIdentities`) and free-stream
  preservation (`SatisfiesFreeStreamPreservation`, `section5.tex:167-170, 200, 245`).
- 3D curvilinear flux-differencing DGSEM volume and full semi-discrete operators, 3D TEC flux
  blocks, ETEC density mean
  (`etecRhoMean3D`), KEP flux blocks, and non-conservative geopotential fluctuations
  (`section5.tex:16-118, 125-128, 175, 185`).
- Shared 3D SBP contraction and surface-boundary helper theorems (`dotProduct_fin5`,
  `sum_fin3_eq`, `tecBlockFluxTheta3D_isEC`, `curvilinear_symm_pair_boundary`,
  `curvilinearDGSEMRHS3D_split_contract`) used across the Section 5 conservation, KPEP, and
  hydrostatic well-balancedness modules.

Theorem 5.1 (total energy conservation for `(ρ, ρu, ρv, ρw, ρθ)`) is formalized in
`Papers/arxiv_2509_10311/Section5Conservation3D.lean`; Theorems 5.2–5.3 (total energy conservation
for `(ρ, ρu, ρv, ρw, ρE)` and kinetic+potential energy preservation) are formalized in
`Papers/arxiv_2509_10311/Section5EnergyKPEP3D.lean`; Theorems 5.4–5.5 (isothermal and isentropic
hydrostatic well-balancedness) are formalized in
`Papers/arxiv_2509_10311/Section5WellBalanced3D.lean`, and the 3D curvilinear non-vacuity
witnesses are formalized in `Papers/arxiv_2509_10311/Section5Witness3D.lean`.

## Source correspondence

- `section5.tex`.

## Formalization notes

None in Section 5; `section5.tex:18-32` groups the outer quadrature factor `\omega_{jk}` across
all three spatial directions instead of `\omega_{jk}`, `\omega_{ik}`, `\omega_{ij}` matching the
surface terms (`section5.tex:33-38`), and `curvilinearDGSEMRHS3D` divides cleanly by `\omega_{ijk}`.
Moreover, the 2D momentum equation in `section5.tex:211-216` illustrates the general 3D statement
in `section5.tex:192-202`, which is proved in full 3D (`Fin 3 → Fin N`) for all five components
`Fin 5` in `Section5WellBalanced3D.lean`.
-/

@[expose] public section

open scoped Matrix
open NumericalAnalysis.SummationByParts

namespace Papers.arxiv_2509_10311

/-! ### 1. 3D Compressible Euler State Carriers, Thermodynamics, and Entropy Variables -/

section Euler3DDefs

/-- Admissible state set `{ (ρ, ρu, ρv, ρw, ρθ) | ρ > 0 ∧ ρθ > 0 }` for the 3D
potential-temperature compressible Euler equations. -/
def admissibleSetTheta3D : Set (Fin 5 → ℝ) := { U | 0 < U 0 ∧ 0 < U 4 }

theorem admissibleSetTheta3D_def :
    admissibleSetTheta3D = { U : Fin 5 → ℝ | 0 < U 0 ∧ 0 < U 4 } := rfl

@[simp, grind =]
theorem mem_admissibleSetTheta3D_iff (U : Fin 5 → ℝ) :
    U ∈ admissibleSetTheta3D ↔ 0 < U 0 ∧ 0 < U 4 := Iff.rfl

/-- Primitive velocity component `v_l = (ρ v_l) / ρ` (`l : Fin 3`) extracted from a 3D state
`U = (ρ, ρu, ρv, ρw, ·) : Fin 5 → ℝ`. -/
noncomputable def velocityComp3D (U : Fin 5 → ℝ) (l : Fin 3) : ℝ :=
  U ⟨l.1 + 1, by omega⟩ / U 0

theorem velocityComp3D_def (U : Fin 5 → ℝ) (l : Fin 3) :
    velocityComp3D U l = U ⟨l.1 + 1, by omega⟩ / U 0 := rfl

@[simp, grind =]
theorem velocityComp3D_apply (U : Fin 5 → ℝ) (l : Fin 3) :
    velocityComp3D U l = U ⟨l.1 + 1, by omega⟩ / U 0 := rfl

theorem velocityComp3D_zero (U : Fin 5 → ℝ) : velocityComp3D U 0 = U 1 / U 0 := rfl
theorem velocityComp3D_one (U : Fin 5 → ℝ) : velocityComp3D U 1 = U 2 / U 0 := rfl
theorem velocityComp3D_two (U : Fin 5 → ℝ) : velocityComp3D U 2 = U 3 / U 0 := rfl

/-- Ideal-gas pressure `p = K (ρθ)^γ` in 3D potential-temperature variables
`U = (ρ, ρu, ρv, ρw, ρθ)`. -/
noncomputable def pressureTheta3D (K γ : ℝ) (U : Fin 5 → ℝ) : ℝ := K * (U 4) ^ γ

theorem pressureTheta3D_def (K γ : ℝ) (U : Fin 5 → ℝ) :
    pressureTheta3D K γ U = K * (U 4) ^ γ := rfl

@[simp, grind =]
theorem pressureTheta3D_apply (K γ : ℝ) (U : Fin 5 → ℝ) :
    pressureTheta3D K γ U = K * (U 4) ^ γ := rfl

/-- Ideal-gas pressure `p = (γ - 1) (ρE - ((ρu)² + (ρv)² + (ρw)²) / (2 ρ))` in 3D total-energy
variables `U = (ρ, ρu, ρv, ρw, ρE)`. -/
noncomputable def pressureEnergy3D (γ : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  (γ - 1) * (U 4 - ((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (2 * U 0))

theorem pressureEnergy3D_def (γ : ℝ) (U : Fin 5 → ℝ) :
    pressureEnergy3D γ U =
      (γ - 1) * (U 4 - ((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (2 * U 0)) := rfl

@[simp, grind =]
theorem pressureEnergy3D_apply (γ : ℝ) (U : Fin 5 → ℝ) :
    pressureEnergy3D γ U =
      (γ - 1) * (U 4 - ((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (2 * U 0)) := rfl

/-- Total energy `U_{ρE} = K (ρθ)^γ / (γ - 1) + ((ρu)² + (ρv)² + (ρw)²) / (2 ρ)` in 3D
potential-temperature variables `U = (ρ, ρu, ρv, ρw, ρθ)`. -/
noncomputable def totalEnergyTheta3D (K γ : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  K * (U 4) ^ γ / (γ - 1) + ((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (2 * U 0)

theorem totalEnergyTheta3D_def (K γ : ℝ) (U : Fin 5 → ℝ) :
    totalEnergyTheta3D K γ U =
      K * (U 4) ^ γ / (γ - 1) + ((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (2 * U 0) := rfl

@[simp, grind =]
theorem totalEnergyTheta3D_apply (K γ : ℝ) (U : Fin 5 → ℝ) :
    totalEnergyTheta3D K γ U =
      K * (U 4) ^ γ / (γ - 1) + ((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (2 * U 0) := rfl

/-- Continuous 3D Euler flux `f_l(U)` (`l : Fin 3`) in potential-temperature variables
`(ρ, ρu, ρv, ρw, ρθ)` (`section5.tex:65-88`). -/
noncomputable def eulerFluxTheta3D (K γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![U ⟨l.1 + 1, by omega⟩,
    U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 0 + (if l = 0 then pressureTheta3D K γ U else 0),
    U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 1 + (if l = 1 then pressureTheta3D K γ U else 0),
    U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 2 + (if l = 2 then pressureTheta3D K γ U else 0),
    U 4 * velocityComp3D U l]

theorem eulerFluxTheta3D_def (K γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) :
    eulerFluxTheta3D K γ l U =
      ![U ⟨l.1 + 1, by omega⟩,
        U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 0 +
          (if l = 0 then pressureTheta3D K γ U else 0),
        U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 1 +
          (if l = 1 then pressureTheta3D K γ U else 0),
        U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 2 +
          (if l = 2 then pressureTheta3D K γ U else 0),
        U 4 * velocityComp3D U l] := rfl

@[simp, grind =] theorem eulerFluxTheta3D_zero (K γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) :
    eulerFluxTheta3D K γ l U 0 = U ⟨l.1 + 1, by omega⟩ := rfl
@[simp, grind =] theorem eulerFluxTheta3D_one (K γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) :
    eulerFluxTheta3D K γ l U 1 = U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 0 +
      (if l = 0 then pressureTheta3D K γ U else 0) := rfl
@[simp, grind =] theorem eulerFluxTheta3D_two (K γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) :
    eulerFluxTheta3D K γ l U 2 = U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 1 +
      (if l = 1 then pressureTheta3D K γ U else 0) := rfl
@[simp, grind =] theorem eulerFluxTheta3D_three (K γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) :
    eulerFluxTheta3D K γ l U 3 = U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 2 +
      (if l = 2 then pressureTheta3D K γ U else 0) := rfl
@[simp, grind =] theorem eulerFluxTheta3D_four (K γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) :
    eulerFluxTheta3D K γ l U 4 = U 4 * velocityComp3D U l := rfl

/-- Continuous 3D Euler flux `f_l(U)` (`l : Fin 3`) in total-energy variables
`(ρ, ρu, ρv, ρw, ρE)`. -/
noncomputable def eulerFluxEnergy3D (γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![U ⟨l.1 + 1, by omega⟩,
    U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 0 + (if l = 0 then pressureEnergy3D γ U else 0),
    U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 1 + (if l = 1 then pressureEnergy3D γ U else 0),
    U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 2 + (if l = 2 then pressureEnergy3D γ U else 0),
    (U 4 + pressureEnergy3D γ U) * velocityComp3D U l]

theorem eulerFluxEnergy3D_def (γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) :
    eulerFluxEnergy3D γ l U =
      ![U ⟨l.1 + 1, by omega⟩,
        U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 0 +
          (if l = 0 then pressureEnergy3D γ U else 0),
        U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 1 +
          (if l = 1 then pressureEnergy3D γ U else 0),
        U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 2 +
          (if l = 2 then pressureEnergy3D γ U else 0),
        (U 4 + pressureEnergy3D γ U) * velocityComp3D U l] := rfl

@[simp, grind =] theorem eulerFluxEnergy3D_zero (γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) :
    eulerFluxEnergy3D γ l U 0 = U ⟨l.1 + 1, by omega⟩ := rfl
@[simp, grind =] theorem eulerFluxEnergy3D_one (γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) :
    eulerFluxEnergy3D γ l U 1 = U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 0 +
      (if l = 0 then pressureEnergy3D γ U else 0) := rfl
@[simp, grind =] theorem eulerFluxEnergy3D_two (γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) :
    eulerFluxEnergy3D γ l U 2 = U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 1 +
      (if l = 1 then pressureEnergy3D γ U else 0) := rfl
@[simp, grind =] theorem eulerFluxEnergy3D_three (γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) :
    eulerFluxEnergy3D γ l U 3 = U ⟨l.1 + 1, by omega⟩ * velocityComp3D U 2 +
      (if l = 2 then pressureEnergy3D γ U else 0) := rfl
@[simp, grind =] theorem eulerFluxEnergy3D_four (γ : ℝ) (l : Fin 3) (U : Fin 5 → ℝ) :
    eulerFluxEnergy3D γ l U 4 = (U 4 + pressureEnergy3D γ U) * velocityComp3D U l := rfl

/-- 3D total-energy entropy variables `ω_{ρE, 3D}(U)` in potential-temperature coordinates
`(ρ, ρu, ρv, ρw, ρθ)`. -/
noncomputable def entropyVarEnergyTheta3D (K γ : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-(1 / 2 : ℝ) * (((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (U 0) ^ 2),
    velocityComp3D U 0, velocityComp3D U 1, velocityComp3D U 2,
    γ / (γ - 1) * K * (U 4) ^ (γ - 1)]

theorem entropyVarEnergyTheta3D_def (K γ : ℝ) (U : Fin 5 → ℝ) :
    entropyVarEnergyTheta3D K γ U =
      ![-(1 / 2 : ℝ) * (((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (U 0) ^ 2),
        velocityComp3D U 0, velocityComp3D U 1, velocityComp3D U 2,
        γ / (γ - 1) * K * (U 4) ^ (γ - 1)] := rfl

@[simp, grind =] theorem entropyVarEnergyTheta3D_zero (K γ : ℝ) (U : Fin 5 → ℝ) :
    entropyVarEnergyTheta3D K γ U 0 =
      -(1 / 2 : ℝ) * (((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (U 0) ^ 2) := rfl
@[simp, grind =] theorem entropyVarEnergyTheta3D_one (K γ : ℝ) (U : Fin 5 → ℝ) :
    entropyVarEnergyTheta3D K γ U 1 = velocityComp3D U 0 := rfl
@[simp, grind =] theorem entropyVarEnergyTheta3D_two (K γ : ℝ) (U : Fin 5 → ℝ) :
    entropyVarEnergyTheta3D K γ U 2 = velocityComp3D U 1 := rfl
@[simp, grind =] theorem entropyVarEnergyTheta3D_three (K γ : ℝ) (U : Fin 5 → ℝ) :
    entropyVarEnergyTheta3D K γ U 3 = velocityComp3D U 2 := rfl
@[simp, grind =] theorem entropyVarEnergyTheta3D_four (K γ : ℝ) (U : Fin 5 → ℝ) :
    entropyVarEnergyTheta3D K γ U 4 = γ / (γ - 1) * K * (U 4) ^ (γ - 1) := rfl

/-- Total-energy plus geopotential entropy variables `ω_{ρE, 3D}(U) + φ e₁` for 3D
potential-temperature states `U = (ρ, ρu, ρv, ρw, ρθ)` with geopotential `φ`. -/
noncomputable def totalEntropyVarEnergyTheta3D (K γ : ℝ) (U : Fin 5 → ℝ) (phi : ℝ) : Fin 5 → ℝ :=
  ![-(1 / 2 : ℝ) * (((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (U 0) ^ 2) + phi,
    velocityComp3D U 0, velocityComp3D U 1, velocityComp3D U 2,
    γ / (γ - 1) * K * (U 4) ^ (γ - 1)]

theorem totalEntropyVarEnergyTheta3D_def (K γ : ℝ) (U : Fin 5 → ℝ) (phi : ℝ) :
    totalEntropyVarEnergyTheta3D K γ U phi =
      ![-(1 / 2 : ℝ) * (((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (U 0) ^ 2) + phi,
        velocityComp3D U 0, velocityComp3D U 1, velocityComp3D U 2,
        γ / (γ - 1) * K * (U 4) ^ (γ - 1)] := rfl

@[simp, grind =] theorem totalEntropyVarEnergyTheta3D_zero (K γ : ℝ) (U : Fin 5 → ℝ) (phi : ℝ) :
    totalEntropyVarEnergyTheta3D K γ U phi 0 =
      -(1 / 2 : ℝ) * (((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (U 0) ^ 2) + phi := rfl
@[simp, grind =] theorem totalEntropyVarEnergyTheta3D_one (K γ : ℝ) (U : Fin 5 → ℝ) (phi : ℝ) :
    totalEntropyVarEnergyTheta3D K γ U phi 1 = velocityComp3D U 0 := rfl
@[simp, grind =] theorem totalEntropyVarEnergyTheta3D_two (K γ : ℝ) (U : Fin 5 → ℝ) (phi : ℝ) :
    totalEntropyVarEnergyTheta3D K γ U phi 2 = velocityComp3D U 1 := rfl
@[simp, grind =] theorem totalEntropyVarEnergyTheta3D_three (K γ : ℝ) (U : Fin 5 → ℝ) (phi : ℝ) :
    totalEntropyVarEnergyTheta3D K γ U phi 3 = velocityComp3D U 2 := rfl
@[simp, grind =] theorem totalEntropyVarEnergyTheta3D_four (K γ : ℝ) (U : Fin 5 → ℝ) (phi : ℝ) :
    totalEntropyVarEnergyTheta3D K γ U phi 4 = γ / (γ - 1) * K * (U 4) ^ (γ - 1) := rfl

/-- Directional total-energy flux potential `ψ_{ρE, l}(U) = p(U) v_l` (`l : Fin 3`) in 3D
potential-temperature coordinates. -/
noncomputable def fluxPotentialEnergyTheta3D (K γ : ℝ) (U : Fin 5 → ℝ) (l : Fin 3) : ℝ :=
  pressureTheta3D K γ U * velocityComp3D U l

theorem fluxPotentialEnergyTheta3D_def (K γ : ℝ) (U : Fin 5 → ℝ) (l : Fin 3) :
    fluxPotentialEnergyTheta3D K γ U l = pressureTheta3D K γ U * velocityComp3D U l := rfl
@[simp, grind =] theorem fluxPotentialEnergyTheta3D_apply (K γ : ℝ) (U : Fin 5 → ℝ) (l : Fin 3) :
    fluxPotentialEnergyTheta3D K γ U l = pressureTheta3D K γ U * velocityComp3D U l := rfl

/-- Gradient `ω_{ρE, 3D}(U) = (0, 0, 0, 0, 1)` of total energy `U_{ρE}(U) = U 4` in total-energy
coordinates `U = (ρ, ρu, ρv, ρw, ρE)`. -/
def omegaEnergy3D (_U : Fin 5 → ℝ) : Fin 5 → ℝ := ![0, 0, 0, 0, 1]

theorem omegaEnergy3D_def (U : Fin 5 → ℝ) : omegaEnergy3D U = ![0, 0, 0, 0, 1] := rfl
@[simp, grind =] theorem omegaEnergy3D_apply (U : Fin 5 → ℝ) :
    omegaEnergy3D U = ![0, 0, 0, 0, 1] := rfl

/-- Total-energy plus geopotential contraction vector `ω_{ρE, 3D}(U) + φ e₁ = (φ, 0, 0, 0, 1)` in
total-energy coordinates `U = (ρ, ρu, ρv, ρw, ρE)`. -/
def totalEntropyVarEnergy3D (_U : Fin 5 → ℝ) (phi : ℝ) : Fin 5 → ℝ := ![phi, 0, 0, 0, 1]

theorem totalEntropyVarEnergy3D_def (U : Fin 5 → ℝ) (phi : ℝ) :
    totalEntropyVarEnergy3D U phi = ![phi, 0, 0, 0, 1] := rfl
theorem totalEntropyVarEnergy3D_apply (U : Fin 5 → ℝ) (phi : ℝ) :
    totalEntropyVarEnergy3D U phi = ![phi, 0, 0, 0, 1] := rfl
@[simp, grind =] theorem totalEntropyVarEnergy3D_zero (U : Fin 5 → ℝ) (phi : ℝ) :
    totalEntropyVarEnergy3D U phi 0 = phi := rfl
@[simp, grind =] theorem totalEntropyVarEnergy3D_one (U : Fin 5 → ℝ) (phi : ℝ) :
    totalEntropyVarEnergy3D U phi 1 = 0 := rfl
@[simp, grind =] theorem totalEntropyVarEnergy3D_two (U : Fin 5 → ℝ) (phi : ℝ) :
    totalEntropyVarEnergy3D U phi 2 = 0 := rfl
@[simp, grind =] theorem totalEntropyVarEnergy3D_three (U : Fin 5 → ℝ) (phi : ℝ) :
    totalEntropyVarEnergy3D U phi 3 = 0 := rfl
@[simp, grind =] theorem totalEntropyVarEnergy3D_four (U : Fin 5 → ℝ) (phi : ℝ) :
    totalEntropyVarEnergy3D U phi 4 = 1 := rfl

/-- Kinetic-plus-potential-energy contraction vector `(-‖V‖² / 2 + φ, u, v, w, 0)` on 3D states
`U = (ρ, ρu, ρv, ρw, ·)` with geopotential `φ`. -/
noncomputable def kpEntropyVar3D (U : Fin 5 → ℝ) (phi : ℝ) : Fin 5 → ℝ :=
  ![-(1 / 2 : ℝ) * (((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (U 0) ^ 2) + phi,
    velocityComp3D U 0, velocityComp3D U 1, velocityComp3D U 2, 0]

theorem kpEntropyVar3D_def (U : Fin 5 → ℝ) (phi : ℝ) :
    kpEntropyVar3D U phi =
      ![-(1 / 2 : ℝ) * (((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (U 0) ^ 2) + phi,
        velocityComp3D U 0, velocityComp3D U 1, velocityComp3D U 2, 0] := rfl

@[simp, grind =] theorem kpEntropyVar3D_zero (U : Fin 5 → ℝ) (phi : ℝ) :
    kpEntropyVar3D U phi 0 =
      -(1 / 2 : ℝ) * (((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (U 0) ^ 2) + phi := rfl
@[simp, grind =] theorem kpEntropyVar3D_one (U : Fin 5 → ℝ) (phi : ℝ) :
    kpEntropyVar3D U phi 1 = velocityComp3D U 0 := rfl
@[simp, grind =] theorem kpEntropyVar3D_two (U : Fin 5 → ℝ) (phi : ℝ) :
    kpEntropyVar3D U phi 2 = velocityComp3D U 1 := rfl
@[simp, grind =] theorem kpEntropyVar3D_three (U : Fin 5 → ℝ) (phi : ℝ) :
    kpEntropyVar3D U phi 3 = velocityComp3D U 2 := rfl
@[simp, grind =] theorem kpEntropyVar3D_four (U : Fin 5 → ℝ) (phi : ℝ) :
    kpEntropyVar3D U phi 4 = 0 := rfl

end Euler3DDefs

/-! ### 2. Discrete Metric Identities, Free-Stream Preservation, and 3D Curvilinear Operators -/

section CurvilinearDGSEM3D

/-- Discrete free-stream preservation property (`section5.tex:200, 245`): along every physical
coordinate `l : Fin d` and node `idx : Fin d → Fin N`,
`∑ α, ∑ m, D (idx α) m * arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) = 0`. -/
def SatisfiesFreeStreamPreservation {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) : Prop :=
  ∀ (l : Fin d) (idx : Fin d → Fin N),
    ∑ α : Fin d, ∑ m : Fin N,
      D (idx α) m * arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) = 0

theorem satisfiesFreeStreamPreservation_def {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) :
    SatisfiesFreeStreamPreservation D Ja =
      (∀ (l : Fin d) (idx : Fin d → Fin N),
        ∑ α : Fin d, ∑ m : Fin N,
          D (idx α) m * arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) = 0) := rfl

@[simp, grind =]
theorem satisfiesFreeStreamPreservation_iff {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) :
    SatisfiesFreeStreamPreservation D Ja ↔
      ∀ (l : Fin d) (idx : Fin d → Fin N),
        ∑ α : Fin d, ∑ m : Fin N,
          D (idx α) m * arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) = 0 := Iff.rfl

/-- Discrete contravariant metric identities (`SatisfiesMetricIdentities D Ja`) imply discrete
free-stream preservation (`SatisfiesFreeStreamPreservation D Ja`) whenever `1 ∈ F`. -/
theorem satisfiesFreeStreamPreservation_of_metricIdentities {d N : ℕ}
    {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ}
    (hFSBP : IsFSBPOperator F x ω D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hmetric : SatisfiesMetricIdentities D Ja) :
    SatisfiesFreeStreamPreservation D Ja := by
  intro l idx
  have hdir : ∀ α : Fin d,
      (∑ m : Fin N, D (idx α) m * arithMean (Ja α l idx) (Ja α l (Function.update idx α m))) =
        (2⁻¹ : ℝ) * tensorDiff D α (Ja α l) idx := fun α ↦ by
    have hsplit : ∀ m : Fin N,
        D (idx α) m * arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) =
          (2⁻¹ : ℝ) * Ja α l idx * D (idx α) m +
            (2⁻¹ : ℝ) * (D (idx α) m * Ja α l (Function.update idx α m)) := fun m ↦ by
      rw [arithMean_apply]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
      hFSBP.row_sum_eq_zero h1 (idx α), mul_zero, zero_add, tensorDiff_apply]
  simp_rw [hdir, ← Finset.mul_sum, hmetric l idx, mul_zero]

/-- 3D curvilinear volume conservative + non-conservative flux-differencing operator
(`section5.tex:18-32, 43-47, 100-104`) divided by quadrature weight `ω_{ijk}`:
`-curvilinearFluxDiff D Ja fBlock u idx - nonconsVolume3D D Ja gBlock idx`. -/
noncomputable def curvilinearNonconsVolRHS3D {N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (idx : Fin 3 → Fin N) : Fin 5 → ℝ :=
  fun c ↦
    -curvilinearFluxDiff D Ja fBlock u idx c -
      ∑ α : Fin 3, ∑ m : Fin N, D (idx α) m *
        ∑ l : Fin 3, arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
          gBlock l idx (Function.update idx α m) c

theorem curvilinearNonconsVolRHS3D_def {N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) :
    curvilinearNonconsVolRHS3D D Ja fBlock gBlock u =
      fun idx c ↦
        -curvilinearFluxDiff D Ja fBlock u idx c -
          ∑ α : Fin 3, ∑ m : Fin N, D (idx α) m *
            ∑ l : Fin 3, arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
              gBlock l idx (Function.update idx α m) c := rfl

@[simp, grind =]
theorem curvilinearNonconsVolRHS3D_apply {N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (idx : Fin 3 → Fin N) (c : Fin 5) :
    curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx c =
      -curvilinearFluxDiff D Ja fBlock u idx c -
        ∑ α : Fin 3, ∑ m : Fin N, D (idx α) m *
          ∑ l : Fin 3, arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
            gBlock l idx (Function.update idx α m) c := rfl

/-- Full 3D curvilinear DGSEM semi-discrete operator `ω_{ijk}⁻¹ ℱ_{ijk}` (`\label{DGSEM3D}`,
`section5.tex:16-40`), combining `curvilinearNonconsVolRHS3D` with element-face conservative
and non-conservative surface flux penalties across `ξ^α = ±1` (`α : Fin 3`). -/
noncomputable def curvilinearDGSEMRHS3D {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (idx : Fin 3 → Fin N) : Fin 5 → ℝ :=
  fun c ↦
    curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx c +
      ∑ α : Fin 3, (ω (idx α))⁻¹ *
        ((if (idx α).1 = 0 then
            (fSurfL α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
              (2⁻¹ : ℝ) * gSurfL α idx c else 0) -
         (if (idx α).1 = N - 1 then
            (fSurfR α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
              (2⁻¹ : ℝ) * gSurfR α idx c else 0))

theorem curvilinearDGSEMRHS3D_def {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) :
    curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR u =
      fun idx c ↦
        curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx c +
          ∑ α : Fin 3, (ω (idx α))⁻¹ *
            ((if (idx α).1 = 0 then
                (fSurfL α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                  (2⁻¹ : ℝ) * gSurfL α idx c else 0) -
             (if (idx α).1 = N - 1 then
                (fSurfR α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                  (2⁻¹ : ℝ) * gSurfR α idx c else 0)) := rfl

@[simp, grind =]
theorem curvilinearDGSEMRHS3D_apply {N : ℕ}
    (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (idx : Fin 3 → Fin N) (c : Fin 5) :
    curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlock fSurfL fSurfR gSurfL gSurfR u idx c =
      curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx c +
        ∑ α : Fin 3, (ω (idx α))⁻¹ *
          ((if (idx α).1 = 0 then
              (fSurfL α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                (2⁻¹ : ℝ) * gSurfL α idx c else 0) -
           (if (idx α).1 = N - 1 then
              (fSurfR α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                (2⁻¹ : ℝ) * gSurfR α idx c else 0)) := rfl

/-- 3D total-energy-conservative (TEC) two-point flux block (`section5.tex:65-89, 118-120`) in
direction `l : Fin 3` for potential-temperature states `(ρ, ρu, ρv, ρw, ρθ)`. -/
noncomputable def tecBlockFluxTheta3D (K γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (l : Fin 3) (a b : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let fRho := rhoMean a b * arithMean (velocityComp3D a l) (velocityComp3D b l)
  let pMean := arithMean (pressureTheta3D K γ a) (pressureTheta3D K γ b)
  ![fRho,
    fRho * arithMean (velocityComp3D a 0) (velocityComp3D b 0) + (if l = 0 then pMean else 0),
    fRho * arithMean (velocityComp3D a 1) (velocityComp3D b 1) + (if l = 1 then pMean else 0),
    fRho * arithMean (velocityComp3D a 2) (velocityComp3D b 2) + (if l = 2 then pMean else 0),
    Real.stolarskyDiffMean γ (a 4) (b 4) * arithMean (velocityComp3D a l) (velocityComp3D b l)]

theorem tecBlockFluxTheta3D_def (K γ : ℝ) (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (l : Fin 3) (a b : Fin 5 → ℝ) :
    tecBlockFluxTheta3D K γ rhoMean l a b =
      let fRho := rhoMean a b * arithMean (velocityComp3D a l) (velocityComp3D b l)
      let pMean := arithMean (pressureTheta3D K γ a) (pressureTheta3D K γ b)
      ![fRho,
        fRho * arithMean (velocityComp3D a 0) (velocityComp3D b 0) +
          (if l = 0 then pMean else 0),
        fRho * arithMean (velocityComp3D a 1) (velocityComp3D b 1) +
          (if l = 1 then pMean else 0),
        fRho * arithMean (velocityComp3D a 2) (velocityComp3D b 2) +
          (if l = 2 then pMean else 0),
        Real.stolarskyDiffMean γ (a 4) (b 4) *
          arithMean (velocityComp3D a l) (velocityComp3D b l)] := rfl

@[simp, grind =] theorem tecBlockFluxTheta3D_zero (K γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3) (a b : Fin 5 → ℝ) :
    tecBlockFluxTheta3D K γ rhoMean l a b 0 =
      rhoMean a b * arithMean (velocityComp3D a l) (velocityComp3D b l) := rfl
@[simp, grind =] theorem tecBlockFluxTheta3D_one (K γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3) (a b : Fin 5 → ℝ) :
    tecBlockFluxTheta3D K γ rhoMean l a b 1 =
      tecBlockFluxTheta3D K γ rhoMean l a b 0 *
          arithMean (velocityComp3D a 0) (velocityComp3D b 0) +
        (if l = 0 then arithMean (pressureTheta3D K γ a) (pressureTheta3D K γ b) else 0) := rfl
@[simp, grind =] theorem tecBlockFluxTheta3D_two (K γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3) (a b : Fin 5 → ℝ) :
    tecBlockFluxTheta3D K γ rhoMean l a b 2 =
      tecBlockFluxTheta3D K γ rhoMean l a b 0 *
          arithMean (velocityComp3D a 1) (velocityComp3D b 1) +
        (if l = 1 then arithMean (pressureTheta3D K γ a) (pressureTheta3D K γ b) else 0) := rfl
@[simp, grind =] theorem tecBlockFluxTheta3D_three (K γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3) (a b : Fin 5 → ℝ) :
    tecBlockFluxTheta3D K γ rhoMean l a b 3 =
      tecBlockFluxTheta3D K γ rhoMean l a b 0 *
          arithMean (velocityComp3D a 2) (velocityComp3D b 2) +
        (if l = 2 then arithMean (pressureTheta3D K γ a) (pressureTheta3D K γ b) else 0) := rfl
@[simp, grind =] theorem tecBlockFluxTheta3D_four (K γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (l : Fin 3) (a b : Fin 5 → ℝ) :
    tecBlockFluxTheta3D K γ rhoMean l a b 4 =
      Real.stolarskyDiffMean γ (a 4) (b 4) *
        arithMean (velocityComp3D a l) (velocityComp3D b l) := rfl

/-- State-dependent density mean `⦃ρθ⦄_γ ⦃1 / θ⦄_{log}` generating the 3D ETEC flux. -/
noncomputable def etecRhoMean3D (γ : ℝ) (a b : Fin 5 → ℝ) : ℝ :=
  Real.stolarskyDiffMean γ (a 4) (b 4) * Real.logarithmicMean (a 0 / a 4) (b 0 / b 4)

theorem etecRhoMean3D_def (γ : ℝ) (a b : Fin 5 → ℝ) :
    etecRhoMean3D γ a b =
      Real.stolarskyDiffMean γ (a 4) (b 4) *
        Real.logarithmicMean (a 0 / a 4) (b 0 / b 4) := rfl

@[simp, grind =]
theorem etecRhoMean3D_apply (γ : ℝ) (a b : Fin 5 → ℝ) :
    etecRhoMean3D γ a b =
      Real.stolarskyDiffMean γ (a 4) (b 4) *
        Real.logarithmicMean (a 0 / a 4) (b 0 / b 4) := rfl

theorem etecRhoMean3D_consistent {γ : ℝ} (hγ : 1 < γ) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleSetTheta3D) :
    etecRhoMean3D γ U U = U 0 := by
  have hU1 := (mem_admissibleSetTheta3D_iff U).mp hU
  have hpos : 0 < U 0 / U 4 := div_pos hU1.1 hU1.2
  simp only [etecRhoMean3D_apply, Real.stolarskyDiffMean_self hγ hU1.2.le,
    Real.logarithmicMean_self hpos.le]
  field_simp [hU1.2.ne']

theorem etecRhoMean3D_symmetric (γ : ℝ) (a b : Fin 5 → ℝ) :
    etecRhoMean3D γ a b = etecRhoMean3D γ b a := by
  simp only [etecRhoMean3D_apply, Real.stolarskyDiffMean_comm, Real.logarithmicMean_comm]

/-- 3D kinetic-energy-preserving (KEP) block flux condition (`section5.tex:179`): in every
direction `l : Fin 3` and momentum component `d : Fin 3`,
`fBlock l a b (1 + d) = arithMean (v_a d) (v_b d) * fBlock l a b 0 + δ_{dl} arithMean p_a p_b`. -/
def IsKEPBlockFlux3D (p : (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) : Prop :=
  ∀ (l d : Fin 3) (a b : Fin 5 → ℝ),
    fBlock l a b ⟨d.1 + 1, by omega⟩ =
      arithMean (velocityComp3D a d) (velocityComp3D b d) * fBlock l a b 0 +
        (if d = l then arithMean (p a) (p b) else 0)

theorem isKEPBlockFlux3D_def (p : (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :
    IsKEPBlockFlux3D p fBlock =
      (∀ (l d : Fin 3) (a b : Fin 5 → ℝ),
        fBlock l a b ⟨d.1 + 1, by omega⟩ =
          arithMean (velocityComp3D a d) (velocityComp3D b d) * fBlock l a b 0 +
            (if d = l then arithMean (p a) (p b) else 0)) := rfl

@[simp, grind =]
theorem isKEPBlockFlux3D_iff (p : (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :
    IsKEPBlockFlux3D p fBlock ↔
      ∀ (l d : Fin 3) (a b : Fin 5 → ℝ),
        fBlock l a b ⟨d.1 + 1, by omega⟩ =
          arithMean (velocityComp3D a d) (velocityComp3D b d) * fBlock l a b 0 +
            (if d = l then arithMean (p a) (p b) else 0) := Iff.rfl

/-- `tecBlockFluxTheta3D` satisfies `IsKEPBlockFlux3D (pressureTheta3D K γ)`. -/
theorem isKEPBlockFlux3D_tecBlockFluxTheta3D (K γ : ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) :
    IsKEPBlockFlux3D (pressureTheta3D K γ) (tecBlockFluxTheta3D K γ rhoMean) := by
  intro l d a b
  fin_cases d <;> fin_cases l <;> simp <;> ring

/-- 3D non-conservative geopotential fluctuation block (`section5.tex:90-97, 118`) in direction
`l : Fin 3` with momentum fluctuation `rhoMean a b * jump phiA phiB`. -/
noncomputable def geopotentialBlockFlux3D (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) : Fin 5 → ℝ :=
  ![0,
    if l = 0 then rhoMean a b * jump phiA phiB else 0,
    if l = 1 then rhoMean a b * jump phiA phiB else 0,
    if l = 2 then rhoMean a b * jump phiA phiB else 0,
    0]

theorem geopotentialBlockFlux3D_def (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialBlockFlux3D rhoMean l a b phiA phiB =
      ![0,
        if l = 0 then rhoMean a b * jump phiA phiB else 0,
        if l = 1 then rhoMean a b * jump phiA phiB else 0,
        if l = 2 then rhoMean a b * jump phiA phiB else 0,
        0] := rfl

@[simp, grind =] theorem geopotentialBlockFlux3D_zero (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialBlockFlux3D rhoMean l a b phiA phiB 0 = 0 := rfl
@[simp, grind =] theorem geopotentialBlockFlux3D_one (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialBlockFlux3D rhoMean l a b phiA phiB 1 =
      if l = 0 then rhoMean a b * jump phiA phiB else 0 := rfl
@[simp, grind =] theorem geopotentialBlockFlux3D_two (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialBlockFlux3D rhoMean l a b phiA phiB 2 =
      if l = 1 then rhoMean a b * jump phiA phiB else 0 := rfl
@[simp, grind =] theorem geopotentialBlockFlux3D_three (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialBlockFlux3D rhoMean l a b phiA phiB 3 =
      if l = 2 then rhoMean a b * jump phiA phiB else 0 := rfl
@[simp, grind =] theorem geopotentialBlockFlux3D_four (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialBlockFlux3D rhoMean l a b phiA phiB 4 = 0 := rfl

/-- 3D non-conservative geopotential fluctuation block for the total-energy system
`(ρ, ρu, ρv, ρw, ρE)` (`section5.tex:167`), adding the energy source `fBlock l a b 0 * jump φ`. -/
noncomputable def geopotentialEnergyBlockFlux3D (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) : Fin 5 → ℝ :=
  ![0,
    if l = 0 then rhoMean a b * jump phiA phiB else 0,
    if l = 1 then rhoMean a b * jump phiA phiB else 0,
    if l = 2 then rhoMean a b * jump phiA phiB else 0,
    fBlock l a b 0 * jump phiA phiB]

theorem geopotentialEnergyBlockFlux3D_def (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialEnergyBlockFlux3D rhoMean fBlock l a b phiA phiB =
      ![0,
        if l = 0 then rhoMean a b * jump phiA phiB else 0,
        if l = 1 then rhoMean a b * jump phiA phiB else 0,
        if l = 2 then rhoMean a b * jump phiA phiB else 0,
        fBlock l a b 0 * jump phiA phiB] := rfl

@[simp, grind =] theorem geopotentialEnergyBlockFlux3D_zero
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialEnergyBlockFlux3D rhoMean fBlock l a b phiA phiB 0 = 0 := rfl
@[simp, grind =] theorem geopotentialEnergyBlockFlux3D_one
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialEnergyBlockFlux3D rhoMean fBlock l a b phiA phiB 1 =
      if l = 0 then rhoMean a b * jump phiA phiB else 0 := rfl
@[simp, grind =] theorem geopotentialEnergyBlockFlux3D_two
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialEnergyBlockFlux3D rhoMean fBlock l a b phiA phiB 2 =
      if l = 1 then rhoMean a b * jump phiA phiB else 0 := rfl
@[simp, grind =] theorem geopotentialEnergyBlockFlux3D_three
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialEnergyBlockFlux3D rhoMean fBlock l a b phiA phiB 3 =
      if l = 2 then rhoMean a b * jump phiA phiB else 0 := rfl
@[simp, grind =] theorem geopotentialEnergyBlockFlux3D_four
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (l : Fin 3) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) :
    geopotentialEnergyBlockFlux3D rhoMean fBlock l a b phiA phiB 4 =
      fBlock l a b 0 * jump phiA phiB := rfl

end CurvilinearDGSEM3D

/-! ### 3. Shared Algebraic Helpers for 3D SBP Contractions -/

section Helpers

theorem dotProduct_fin5 (a b : Fin 5 → ℝ) :
    a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 := by
  simp [dotProduct, Fin.sum_univ_five]

theorem sum_fin3_eq (f : Fin 3 → ℝ) : ∑ l : Fin 3, f l = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

theorem tecBlockFluxTheta3D_isEC {K γ : ℝ} (hγ : 1 < γ)
    {rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ}
    (hrhoCons : ∀ U ∈ admissibleSetTheta3D, rhoMean U U = U 0)
    (hrhoSym : ∀ a b, rhoMean a b = rhoMean b a) (l : Fin 3) :
    IsEntropyConservativeFlux admissibleSetTheta3D (eulerFluxTheta3D K γ l)
      (fun U ↦ (totalEnergyTheta3D K γ U + pressureTheta3D K γ U) * velocityComp3D U l)
      (entropyVarEnergyTheta3D K γ)
      (tecBlockFluxTheta3D K γ rhoMean l) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    have hU0 : U 0 ≠ 0 := hU.1.ne'
    ext c; fin_cases c <;> fin_cases l <;>
      simp [hrhoCons U hU, arithMean_apply, Real.stolarskyDiffMean_self hγ hU.2.le,
        velocityComp3D_apply, pressureTheta3D_apply, mul_div_cancel₀ _ hU0]
  · intro a _ b _
    ext c; fin_cases c <;>
      simp [hrhoSym a b, Real.stolarskyDiffMean_comm, arithMean_apply, mul_comm, add_comm]
  · intro a ha b hb
    have hγ0 : γ ≠ 0 := by linarith
    have hγ1 : γ - 1 ≠ 0 := by linarith
    have hsm := Real.stolarskyDiffMean_mul_sub_rpow hγ ha.2.le hb.2.le
    have hst :
        (γ / (γ - 1) * K * ((b 4) ^ (γ - 1) - (a 4) ^ (γ - 1))) *
            Real.stolarskyDiffMean γ (a 4) (b 4) =
          K * ((b 4) ^ γ - (a 4) ^ γ) := by
      calc
        (γ / (γ - 1) * K * ((b 4) ^ (γ - 1) - (a 4) ^ (γ - 1))) *
            Real.stolarskyDiffMean γ (a 4) (b 4)
          = -(γ / (γ - 1) * K *
              (Real.stolarskyDiffMean γ (a 4) (b 4) *
                ((a 4) ^ (γ - 1) - (b 4) ^ (γ - 1)))) := by ring
        _ = -(γ / (γ - 1) * K * (((γ - 1) / γ) * ((a 4) ^ γ - (b 4) ^ γ))) := by rw [hsm]
        _ = K * ((b 4) ^ γ - (a 4) ^ γ) := by field_simp [hγ0, hγ1]; ring
    have h1 : (⟨1, by omega⟩ : Fin 5) = 1 := rfl
    have h2 : (⟨2, by omega⟩ : Fin 5) = 2 := rfl
    have h3 : (⟨3, by omega⟩ : Fin 5) = 3 := rfl
    have hpot : ∀ U ∈ admissibleSetTheta3D,
        fluxPotential (eulerFluxTheta3D K γ l)
          (fun U ↦ (totalEnergyTheta3D K γ U + pressureTheta3D K γ U) * velocityComp3D U l)
          (entropyVarEnergyTheta3D K γ) U =
        K * (U 4) ^ γ * velocityComp3D U l := by
      intro U hU
      have hU0 : U 0 ≠ 0 := hU.1.ne'
      have hU4 : (U 4) ^ γ = (U 4) ^ (γ - 1) * U 4 := by
        rw [← Real.rpow_add_one hU.2.ne', sub_add_cancel]
      fin_cases l <;>
        · simp only [fluxPotential_apply, dotProduct_fin5, entropyVarEnergyTheta3D_zero,
            entropyVarEnergyTheta3D_one, entropyVarEnergyTheta3D_two,
            entropyVarEnergyTheta3D_three, entropyVarEnergyTheta3D_four,
            eulerFluxTheta3D_zero, eulerFluxTheta3D_one, eulerFluxTheta3D_two,
            eulerFluxTheta3D_three, eulerFluxTheta3D_four,
            totalEnergyTheta3D_apply, pressureTheta3D_apply, velocityComp3D_apply,
            Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one,
            one_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
          rw [h1, h2, h3, hU4]; field_simp [hU0, hγ1]; ring
    rw [hpot b hb, hpot a ha]
    fin_cases l
    · simp [dotProduct_fin5, entropyVarEnergyTheta3D_zero, entropyVarEnergyTheta3D_one,
        entropyVarEnergyTheta3D_two, entropyVarEnergyTheta3D_three, entropyVarEnergyTheta3D_four,
        tecBlockFluxTheta3D_zero, tecBlockFluxTheta3D_one, tecBlockFluxTheta3D_two,
        tecBlockFluxTheta3D_three, tecBlockFluxTheta3D_four, pressureTheta3D_apply,
        velocityComp3D_apply, arithMean_apply]
      linear_combination -((b 1 / b 0 + a 1 / a 0) / 2) * hst
    · simp [dotProduct_fin5, entropyVarEnergyTheta3D_zero, entropyVarEnergyTheta3D_one,
        entropyVarEnergyTheta3D_two, entropyVarEnergyTheta3D_three, entropyVarEnergyTheta3D_four,
        tecBlockFluxTheta3D_zero, tecBlockFluxTheta3D_one, tecBlockFluxTheta3D_two,
        tecBlockFluxTheta3D_three, tecBlockFluxTheta3D_four, pressureTheta3D_apply,
        velocityComp3D_apply, arithMean_apply]
      linear_combination -((b 2 / b 0 + a 2 / a 0) / 2) * hst
    · simp [dotProduct_fin5, entropyVarEnergyTheta3D_zero, entropyVarEnergyTheta3D_one,
        entropyVarEnergyTheta3D_two, entropyVarEnergyTheta3D_three, entropyVarEnergyTheta3D_four,
        tecBlockFluxTheta3D_zero, tecBlockFluxTheta3D_one, tecBlockFluxTheta3D_two,
        tecBlockFluxTheta3D_three, tecBlockFluxTheta3D_four, pressureTheta3D_apply,
        velocityComp3D_apply, arithMean_apply]
      linear_combination -((b 3 / b 0 + a 3 / a 0) / 2) * hst

theorem curvilinear_symm_pair_boundary {d N : ℕ} {ω : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ}
    (hN : 2 ≤ N) (hsbp : stiffnessMatrix ω D + (stiffnessMatrix ω D)ᵀ = sbpBoundaryOp N)
    (Φ : Fin d → (Fin d → Fin N) → (Fin d → Fin N) → ℝ)
    (hΦ_sym : ∀ l idx idx', Φ l idx idx' = Φ l idx' idx) :
    (∑ idx : Fin d → Fin N, tensorWeight ω idx *
        ∑ α : Fin d, ∑ r : Fin N, D (idx α) r *
          ∑ l : Fin d, arithMean (Ja α l idx) (Ja α l (Function.update idx α r)) *
            Φ l idx (Function.update idx α r)) =
      (2⁻¹ : ℝ) * ∑ α : Fin d, ∑ idx : Fin d → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) * sbpBoundaryOp N (idx α) (idx α) *
          (∑ l : Fin d, Ja α l idx * Φ l idx idx) := by
  have hQ_sbp : ∀ s r : Fin N,
      stiffnessMatrix ω D s r + stiffnessMatrix ω D r s = sbpBoundaryOp N s r := fun s r ↦ by
    simpa [Matrix.add_apply, Matrix.transpose_apply] using congr_fun (congr_fun hsbp s) r
  conv_lhs =>
    arg 2; ext idx; rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  let split := (Equiv.funSplitAt α (Fin N)).symm
  conv_lhs => rw [← split.sum_comp, Fintype.sum_prod_type_right]
  conv_rhs => arg 2; rw [← split.sum_comp, Fintype.sum_prod_type_right]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hslice_self : ∀ s : Fin N, split (s, j) α = s := fun s ↦ by
    simp [split, Equiv.funSplitAt, Equiv.piSplitAt]
  have hslice_upd : ∀ s r : Fin N,
      Function.update (split (s, j)) α r = split (r, j) := fun s r ↦ by
    ext β; by_cases hβ : β = α <;> simp [split, Equiv.funSplitAt, Equiv.piSplitAt, hβ]
  have hweight : ∀ s : Fin N,
      tensorWeight ω (split (s, j)) = ω s * ∏ β ∈ Finset.univ.erase α, ω (split (s, j) β) :=
    fun s ↦ by rw [tensorWeight_eq_mul_prod_erase ω α (split (s, j)), hslice_self s]
  have herase_const : ∀ s : Fin N,
      (∏ β ∈ Finset.univ.erase α, ω (split (s, j) β)) =
        ∏ β : {β : Fin d // β ≠ α}, ω (j β) := fun s ↦ by
    rw [← Finset.prod_coe_sort (Finset.univ.erase α)]
    exact Fintype.prod_equiv
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        invFun := fun y ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ y.1⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _ fun x ↦ by
      simp [split, Equiv.funSplitAt, Equiv.piSplitAt, (Finset.mem_erase.mp x.2).1]
  let Ψ : Fin N → Fin N → ℝ := fun s r ↦
    ∑ l : Fin d, arithMean (Ja α l (split (s, j))) (Ja α l (split (r, j))) *
      Φ l (split (s, j)) (split (r, j))
  have hΨ_sym : ∀ s r, Ψ s r = Ψ r s := fun s r ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [arithMean_comm, hΦ_sym l (split (s, j)) (split (r, j))]
  have hLHS :
      (∑ s : Fin N, tensorWeight ω (split (s, j)) *
          ∑ r : Fin N, D (split (s, j) α) r *
            ∑ l : Fin d, arithMean (Ja α l (split (s, j)))
              (Ja α l (Function.update (split (s, j)) α r)) *
              Φ l (split (s, j)) (Function.update (split (s, j)) α r)) =
        (∏ β : {β : Fin d // β ≠ α}, ω (j β)) *
          ∑ s : Fin N, ∑ r : Fin N, stiffnessMatrix ω D s r * Ψ s r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hweight s, herase_const s, hslice_self s]
    simp_rw [hslice_upd s]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [stiffnessMatrix_apply]; dsimp [Ψ]; ring
  have hquad :
      (∑ s : Fin N, ∑ r : Fin N, stiffnessMatrix ω D s r * Ψ s r) =
        (2⁻¹ : ℝ) * ∑ s : Fin N, sbpBoundaryOp N s s * Ψ s s := by
    have hswap :
        (∑ s : Fin N, ∑ r : Fin N, stiffnessMatrix ω D s r * Ψ s r) =
          ∑ s : Fin N, ∑ r : Fin N, stiffnessMatrix ω D r s * Ψ s r := by
      conv_lhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by rw [hΨ_sym r s]
    have h2 :
        2 * (∑ s : Fin N, ∑ r : Fin N, stiffnessMatrix ω D s r * Ψ s r) =
          ∑ s : Fin N, sbpBoundaryOp N s s * Ψ s s := by
      rw [two_mul]; nth_rw 2 [hswap]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single s]
      · linear_combination Ψ s s * hQ_sbp s s
      · intro r _ hrs
        have hsr := hQ_sbp s r
        rw [sbpBoundaryOp_apply_of_ne hN hrs.symm] at hsr
        linear_combination Ψ s r * hsr
      · intro hm; exact absurd (Finset.mem_univ s) hm
    linarith
  rw [hLHS, hquad]
  have hRHS :
      (∑ s : Fin N, (∏ β ∈ Finset.univ.erase α, ω (split (s, j) β)) *
          sbpBoundaryOp N (split (s, j) α) (split (s, j) α) *
          (∑ l : Fin d, Ja α l (split (s, j)) * Φ l (split (s, j)) (split (s, j)))) =
        (∏ β : {β : Fin d // β ≠ α}, ω (j β)) * ∑ s : Fin N, sbpBoundaryOp N s s * Ψ s s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [herase_const s, hslice_self s]
    simp only [Ψ, arithMean_self]
    ring
  rw [hRHS]; ring

theorem dot5_double_sum {N : ℕ} (w : Fin 5 → ℝ)
    (Drow : Fin 3 → Fin N → ℝ) (A : Fin 3 → Fin N → Fin 5 → ℝ) :
    w ⬝ᵥ (fun c ↦ ∑ α : Fin 3, ∑ m : Fin N, Drow α m * A α m c) =
      ∑ α : Fin 3, ∑ m : Fin N, Drow α m * (w ⬝ᵥ A α m) := by
  simp only [dotProduct_fin5, Fin.sum_univ_three, mul_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

theorem dot5_sub_double_sum {N : ℕ} (w : Fin 5 → ℝ)
    (Drow : Fin 3 → Fin N → ℝ) (A B : Fin 3 → Fin N → Fin 5 → ℝ) :
    w ⬝ᵥ (fun c ↦
        -(∑ α : Fin 3, ∑ m : Fin N, Drow α m * A α m c) -
          ∑ α : Fin 3, ∑ m : Fin N, Drow α m * B α m c) =
      ∑ α : Fin 3, ∑ m : Fin N, Drow α m * (w ⬝ᵥ fun c ↦ -A α m c - B α m c) := by
  simp only [dotProduct_fin5, Fin.sum_univ_three, mul_add, mul_neg, Finset.mul_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

theorem double_sum_sub_distrib {N : ℕ} (w : ℝ)
    (Drow : Fin 3 → Fin N → ℝ) (X Y : Fin 3 → Fin N → ℝ) :
    w * ∑ α : Fin 3, ∑ m : Fin N, Drow α m * (-X α m - Y α m) =
      -(w * ∑ α : Fin 3, ∑ m : Fin N, Drow α m * X α m) -
        w * ∑ α : Fin 3, ∑ m : Fin N, Drow α m * Y α m := by
  simp only [Fin.sum_univ_three, mul_add, mul_neg, Finset.mul_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

theorem curvilinearNonconsVolRHS3D_eq_sub_double_sum {N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (idx : Fin 3 → Fin N) :
    curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx =
      fun c ↦
        -(∑ α : Fin 3, ∑ m : Fin N, D (idx α) m *
            ∑ l : Fin 3, (Ja α l idx + Ja α l (Function.update idx α m)) *
              fBlock l (u idx) (u (Function.update idx α m)) c) -
          ∑ α : Fin 3, ∑ m : Fin N, D (idx α) m *
            ∑ l : Fin 3, arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
              gBlock l idx (Function.update idx α m) c := by
  ext c
  simp only [curvilinearNonconsVolRHS3D_apply, curvilinearFluxDiff_apply,
    curvilinearFluxDiffDir_eq_sum]

theorem curvilinearFluxDiff_eq_double_sum {N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (u : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (idx : Fin 3 → Fin N) :
    curvilinearFluxDiff D Ja fBlock u idx =
      fun c ↦
        ∑ α : Fin 3, ∑ m : Fin N, D (idx α) m *
          ∑ l : Fin 3, (Ja α l idx + Ja α l (Function.update idx α m)) *
            fBlock l (u idx) (u (Function.update idx α m)) c := by
  ext c
  simp only [curvilinearFluxDiff_apply, curvilinearFluxDiffDir_eq_sum]

theorem sum_sbpBoundaryOp_diag_tensor {d N : ℕ} (hN : 2 ≤ N) (ω : Fin N → ℝ)
    (g : Fin d → (Fin d → Fin N) → ℝ) :
    (∑ α : Fin d, ∑ idx : Fin d → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) * sbpBoundaryOp N (idx α) (idx α) * g α idx) =
      ∑ α : Fin d, ∑ idx : Fin d → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
          ((if (idx α).1 = N - 1 then g α idx else 0) -
            (if (idx α).1 = 0 then g α idx else 0)) := by
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
  have hdiag : sbpBoundaryOp N (idx α) (idx α) =
      if (idx α).1 = 0 then -1 else if (idx α).1 = N - 1 then 1 else 0 := by
    rw [sbpBoundaryOp_eq_diagonal hN, Matrix.diagonal_apply_eq]
  rw [hdiag]
  split_ifs <;> simp_all; omega

theorem dot5_surface_dir (ωα : ℝ) (hω : ωα ≠ 0) (w : Fin 5 → ℝ)
    (P0 PN : Prop) [Decidable P0] [Decidable PN]
    (fL fR gL gR : Fin 5 → ℝ) (Ja : Fin 3 → ℝ) (fPhys : Fin 3 → Fin 5 → ℝ) :
    ωα * (w ⬝ᵥ fun c ↦ ωα⁻¹ *
        ((if P0 then (fL c - ∑ l : Fin 3, Ja l * fPhys l c) + (2⁻¹ : ℝ) * gL c else 0) -
         (if PN then (fR c - ∑ l : Fin 3, Ja l * fPhys l c) + (2⁻¹ : ℝ) * gR c else 0))) =
      (if P0 then (w ⬝ᵥ fL - ∑ l : Fin 3, Ja l * (w ⬝ᵥ fPhys l)) + (2⁻¹ : ℝ) * (w ⬝ᵥ gL)
       else 0) -
      (if PN then (w ⬝ᵥ fR - ∑ l : Fin 3, Ja l * (w ⬝ᵥ fPhys l)) + (2⁻¹ : ℝ) * (w ⬝ᵥ gR)
       else 0) := by
  by_cases h0 : P0 <;> by_cases hN : PN <;>
    · simp only [dotProduct_fin5, Fin.sum_univ_three, h0, hN, ↓reduceIte]
      field_simp [hω]
      ring

theorem sum_curvilinear_surface_contract {N : ℕ}
    {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hFSBP : IsFSBPOperator F x ω D)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u w : (Fin 3 → Fin N) → (Fin 5 → ℝ)) :
    (∑ idx : Fin 3 → Fin N, tensorWeight ω idx * (w idx ⬝ᵥ
        fun c ↦ ∑ α : Fin 3, (ω (idx α))⁻¹ *
          ((if (idx α).1 = 0 then
              (fSurfL α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                (2⁻¹ : ℝ) * gSurfL α idx c else 0) -
           (if (idx α).1 = N - 1 then
              (fSurfR α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                (2⁻¹ : ℝ) * gSurfR α idx c else 0)))) =
      ∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
          ((if (idx α).1 = 0 then
              (w idx ⬝ᵥ fSurfL α idx -
                ∑ l : Fin 3, Ja α l idx * (w idx ⬝ᵥ fPhys l (u idx))) +
              (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfL α idx) else 0) -
           (if (idx α).1 = N - 1 then
              (w idx ⬝ᵥ fSurfR α idx -
                ∑ l : Fin 3, Ja α l idx * (w idx ⬝ᵥ fPhys l (u idx))) +
              (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfR α idx) else 0)) := by
  have hidx : ∀ idx : Fin 3 → Fin N,
      tensorWeight ω idx * (w idx ⬝ᵥ
        fun c ↦ ∑ α : Fin 3, (ω (idx α))⁻¹ *
          ((if (idx α).1 = 0 then
              (fSurfL α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                (2⁻¹ : ℝ) * gSurfL α idx c else 0) -
           (if (idx α).1 = N - 1 then
              (fSurfR α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                (2⁻¹ : ℝ) * gSurfR α idx c else 0))) =
        ∑ α : Fin 3, (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
          ((if (idx α).1 = 0 then
              (w idx ⬝ᵥ fSurfL α idx -
                ∑ l : Fin 3, Ja α l idx * (w idx ⬝ᵥ fPhys l (u idx))) +
              (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfL α idx) else 0) -
           (if (idx α).1 = N - 1 then
              (w idx ⬝ᵥ fSurfR α idx -
                ∑ l : Fin 3, Ja α l idx * (w idx ⬝ᵥ fPhys l (u idx))) +
              (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfR α idx) else 0)) := fun idx ↦ by
    have hsum : (w idx ⬝ᵥ fun c ↦ ∑ α : Fin 3, (ω (idx α))⁻¹ *
          ((if (idx α).1 = 0 then
              (fSurfL α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                (2⁻¹ : ℝ) * gSurfL α idx c else 0) -
           (if (idx α).1 = N - 1 then
              (fSurfR α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                (2⁻¹ : ℝ) * gSurfR α idx c else 0))) =
        ∑ α : Fin 3, w idx ⬝ᵥ fun c ↦ (ω (idx α))⁻¹ *
          ((if (idx α).1 = 0 then
              (fSurfL α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                (2⁻¹ : ℝ) * gSurfL α idx c else 0) -
           (if (idx α).1 = N - 1 then
              (fSurfR α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                (2⁻¹ : ℝ) * gSurfR α idx c else 0)) := by
      simp only [dotProduct_fin5, Fin.sum_univ_three]; ring
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [tensorWeight_eq_mul_prod_erase ω α idx, mul_comm (ω (idx α)), mul_assoc,
      dot5_surface_dir (ω (idx α)) (hFSBP.weight_pos (idx α)).ne' (w idx)
        ((idx α).1 = 0) ((idx α).1 = N - 1) (fSurfL α idx) (fSurfR α idx)
        (gSurfL α idx) (gSurfR α idx) (Ja α · idx) (fun l ↦ fPhys l (u idx))]
  rw [Finset.sum_congr rfl fun idx _ ↦ hidx idx, Finset.sum_comm]

theorem curvilinearDGSEMRHS3D_split_contract {N : ℕ}
    {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x ω D)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gBlock : Fin 3 → (Fin 3 → Fin N) → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    (u w : (Fin 3 → Fin N) → (Fin 5 → ℝ)) (B : Fin 3 → (Fin 3 → Fin N) → ℝ) (C : ℝ)
    (hvol :
      (∑ idx : Fin 3 → Fin N,
          tensorWeight ω idx * (w idx ⬝ᵥ curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx)) =
        (-∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
          (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
            sbpBoundaryOp N (idx α) (idx α) * B α idx) + C) :
    ∑ idx : Fin 3 → Fin N,
        tensorWeight ω idx *
          (w idx ⬝ᵥ curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlock
            fSurfL fSurfR gSurfL gSurfR u idx) =
      (∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
          ((if (idx α).1 = 0 then
              (w idx ⬝ᵥ fSurfL α idx +
                (B α idx - ∑ l : Fin 3, Ja α l idx * (w idx ⬝ᵥ fPhys l (u idx)))) +
              (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfL α idx) else 0) -
           (if (idx α).1 = N - 1 then
              (w idx ⬝ᵥ fSurfR α idx +
                (B α idx - ∑ l : Fin 3, Ja α l idx * (w idx ⬝ᵥ fPhys l (u idx)))) +
              (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfR α idx) else 0))) + C := by
  have hsplit : ∀ idx : Fin 3 → Fin N,
      tensorWeight ω idx *
          (w idx ⬝ᵥ curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlock
            fSurfL fSurfR gSurfL gSurfR u idx) =
        tensorWeight ω idx * (w idx ⬝ᵥ curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx) +
          tensorWeight ω idx * (w idx ⬝ᵥ
            fun c ↦ ∑ α : Fin 3, (ω (idx α))⁻¹ *
              ((if (idx α).1 = 0 then
                  (fSurfL α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                    (2⁻¹ : ℝ) * gSurfL α idx c else 0) -
               (if (idx α).1 = N - 1 then
                  (fSurfR α idx c - ∑ l : Fin 3, Ja α l idx * fPhys l (u idx) c) +
                    (2⁻¹ : ℝ) * gSurfR α idx c else 0))) := fun idx ↦ by
    simp only [curvilinearDGSEMRHS3D_def, dotProduct_fin5]; ring
  rw [Finset.sum_congr rfl fun idx _ ↦ hsplit idx, Finset.sum_add_distrib,
    hvol, sum_sbpBoundaryOp_diag_tensor hN ω B,
    sum_curvilinear_surface_contract hFSBP Ja fPhys fSurfL fSurfR gSurfL gSurfR u w]
  have hbdy : ∀ α : Fin 3, ∀ idx : Fin 3 → Fin N,
      -((∏ β ∈ Finset.univ.erase α, ω (idx β)) *
          ((if (idx α).1 = N - 1 then B α idx else 0) -
            (if (idx α).1 = 0 then B α idx else 0))) +
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
          ((if (idx α).1 = 0 then
              (w idx ⬝ᵥ fSurfL α idx - ∑ l : Fin 3, Ja α l idx * (w idx ⬝ᵥ fPhys l (u idx))) +
                (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfL α idx) else 0) -
           (if (idx α).1 = N - 1 then
              (w idx ⬝ᵥ fSurfR α idx - ∑ l : Fin 3, Ja α l idx * (w idx ⬝ᵥ fPhys l (u idx))) +
                (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfR α idx) else 0)) =
      (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
        ((if (idx α).1 = 0 then
            (w idx ⬝ᵥ fSurfL α idx +
              (B α idx - ∑ l : Fin 3, Ja α l idx * (w idx ⬝ᵥ fPhys l (u idx)))) +
              (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfL α idx) else 0) -
         (if (idx α).1 = N - 1 then
            (w idx ⬝ᵥ fSurfR α idx +
              (B α idx - ∑ l : Fin 3, Ja α l idx * (w idx ⬝ᵥ fPhys l (u idx)))) +
              (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfR α idx) else 0)) := fun α idx ↦ by
    split_ifs <;> ring
  rw [add_right_comm, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun idx _ ↦ hbdy α idx

theorem dot5_totalEntropyVarEnergyTheta3D_eulerFluxTheta3D {K γ : ℝ} (hγ : 1 < γ)
    {U : Fin 5 → ℝ} (hU : U ∈ admissibleSetTheta3D) (phi : ℝ) (l : Fin 3) :
    totalEntropyVarEnergyTheta3D K γ U phi ⬝ᵥ eulerFluxTheta3D K γ l U =
      ((totalEnergyTheta3D K γ U + pressureTheta3D K γ U) * velocityComp3D U l +
        phi * eulerFluxTheta3D K γ l U 0) +
        fluxPotentialEnergyTheta3D K γ U l := by
  have hU0 : U 0 ≠ 0 := hU.1.ne'
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hU4 : (U 4) ^ γ = (U 4) ^ (γ - 1) * U 4 := by
    rw [← Real.rpow_add_one hU.2.ne', sub_add_cancel]
  have h1 : (⟨1, by omega⟩ : Fin 5) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 5) = 2 := rfl
  have h3 : (⟨3, by omega⟩ : Fin 5) = 3 := rfl
  fin_cases l <;>
    · simp only [dotProduct_fin5, totalEntropyVarEnergyTheta3D_zero,
        totalEntropyVarEnergyTheta3D_one, totalEntropyVarEnergyTheta3D_two,
        totalEntropyVarEnergyTheta3D_three, totalEntropyVarEnergyTheta3D_four,
        eulerFluxTheta3D_zero, eulerFluxTheta3D_one, eulerFluxTheta3D_two,
        eulerFluxTheta3D_three, eulerFluxTheta3D_four, totalEnergyTheta3D_apply,
        pressureTheta3D_apply, velocityComp3D_apply, fluxPotentialEnergyTheta3D_apply,
        Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, one_ne_zero,
        Nat.reduceEqDiff, ↓reduceIte]
      rw [h1, h2, h3, hU4]; field_simp [hU0, hγ1]; ring

end Helpers

end Papers.arxiv_2509_10311
