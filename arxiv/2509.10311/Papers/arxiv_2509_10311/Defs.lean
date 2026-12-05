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

public import PaperLib.Analysis.Real.LogarithmicMean
public import PaperLib.Analysis.Real.StolarskyMean
public import PaperLib.NumericalAnalysis.SummationByParts.Nonconservative

/-!
# Core Definitions for Compressible Euler Potential-Temperature Fluxes

Canonical state representations (`Fin 3 → ℝ` in 1D, `Fin 4 → ℝ` in 2D, `Fin 5 → ℝ` in 3D),
discrete jump and mean operators, ideal-gas equation of state in potential-temperature variables,
mathematical entropy pairs `(U_{ρE}, F_{ρE})` and `(U_{ρs}, F_{ρs})`, structure-preserving flux
predicates (`IsTECFlux`, `IsECFlux`, `IsKEPFlux`, `IsPEPFlux`), and the newly constructed
two-point numerical fluxes (`tecFlux1D`, `ecFlux1D`, `etecFlux1D`, `tecFlux2D`).

## Main declarations

- **Discrete operators**: `jump`, `arithMean`, `geomMean`, `jump_mul`, `jump_sq`, `jump_inv`.
- **Thermodynamics & states**: `eosConst`, `admissibleSet1D`, `admissibleSetEnergy1D`,
  `velocity1D`, `thetaOfCons1D`, `pressureTheta1D`, `pressureEnergy1D`, `totalEnergyTheta1D`,
  `thermoEntropyTheta1D`, `eulerFluxTheta1D`, `eulerFluxEnergy1D`, `entropyVarEnergyTheta1D`,
  `fluxPotentialEnergyTheta1D`, `entropyVarThermoTheta1D`, `fluxPotentialThermoTheta1D`.
- **Structure-preserving predicates & fluxes**: `IsTECFlux`, `IsECFlux`, `IsKEPFlux`,
  `IsPEPFlux`, `tecFlux1D`, `ecFlux1D`, `etecFlux1D`, `tecFlux2D`.

## Source correspondence

- `section1.tex`.
- `section2.tex`.

## Formalization notes

None in definitions; see `Papers/arxiv_2509_10311/README.md` (`## Formalization Notes`) for minor
sign/index notes in derived expressions.
-/

@[expose] public section

open NumericalAnalysis.SummationByParts

namespace Papers.arxiv_2509_10311

/-! ### 1. Discrete Jump and Mean Operators -/

section DiscreteOperators

/-- Two-point jump `⟦a⟧ = a_R - a_L`. -/
def jump (aL aR : ℝ) : ℝ := aR - aL

theorem jump_def (aL aR : ℝ) : jump aL aR = aR - aL := rfl

@[simp, grind =]
theorem jump_apply (aL aR : ℝ) : jump aL aR = aR - aL := rfl

theorem jump_self (a : ℝ) : jump a a = 0 := sub_self a

theorem jump_skew (aL aR : ℝ) : jump aL aR = -jump aR aL := (neg_sub aL aR).symm

/-- Two-point arithmetic mean `⦃a⦄ = (a_L + a_R) / 2`. -/
noncomputable def arithMean (aL aR : ℝ) : ℝ := (aL + aR) / 2

theorem arithMean_def (aL aR : ℝ) : arithMean aL aR = (aL + aR) / 2 := rfl

@[simp, grind =]
theorem arithMean_apply (aL aR : ℝ) : arithMean aL aR = (aL + aR) / 2 := rfl

theorem arithMean_self (a : ℝ) : arithMean a a = a := add_self_div_two a

theorem arithMean_comm (aL aR : ℝ) : arithMean aL aR = arithMean aR aL := by
  simp only [arithMean_apply]; ring

/-- Two-point geometric mean `⦃a⦄_geo = √(a_L a_R)` on `ℝ`. -/
noncomputable def geomMean (aL aR : ℝ) : ℝ := Real.sqrt (aL * aR)

theorem geomMean_def (aL aR : ℝ) : geomMean aL aR = Real.sqrt (aL * aR) := rfl

@[simp, grind =]
theorem geomMean_apply (aL aR : ℝ) : geomMean aL aR = Real.sqrt (aL * aR) := rfl

/-- Discrete product rule `⟦ab⟧ = ⦃a⦄ ⟦b⟧ + ⦃b⦄ ⟦a⟧`. -/
theorem jump_mul (aL aR bL bR : ℝ) :
    jump (aL * bL) (aR * bR) = arithMean aL aR * jump bL bR + arithMean bL bR * jump aL aR := by
  simp only [jump_apply, arithMean_apply]; ring

/-- Discrete square rule `⟦a²⟧ = 2 ⟦a⟧ ⦃a⦄`. -/
theorem jump_sq (aL aR : ℝ) :
    jump (aL ^ 2) (aR ^ 2) = 2 * jump aL aR * arithMean aL aR := by
  simp only [jump_apply, arithMean_apply]; ring

/-- Discrete reciprocal rule `⟦1 / a⟧ = -⟦a⟧ / ⦃a⦄_geo²` for positive `a_L, a_R > 0`. -/
theorem jump_inv {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    jump aL⁻¹ aR⁻¹ = -jump aL aR / (geomMean aL aR) ^ 2 := by
  simp only [jump_apply, geomMean_apply, Real.sq_sqrt (mul_pos haL haR).le]
  have hL : aL ≠ 0 := haL.ne'
  have hR : aR ≠ 0 := haR.ne'
  field_simp
  ring

/-- Node reconstruction `a_L = ⦃a⦄ - ⟦a⟧ / 2`. -/
theorem left_eq_arithMean_sub_half_jump (aL aR : ℝ) :
    aL = arithMean aL aR - jump aL aR / 2 := by
  simp only [arithMean_apply, jump_apply]; ring

/-- Node reconstruction `a_R = ⦃a⦄ + ⟦a⟧ / 2`. -/
theorem right_eq_arithMean_add_half_jump (aL aR : ℝ) :
    aR = arithMean aL aR + jump aL aR / 2 := by
  simp only [arithMean_apply, jump_apply]; ring

end DiscreteOperators

/-! ### 2. 1D Euler State Carriers, Equation of State, and Entropy Pairs -/

section Euler1DDefs

/-- Ideal-gas potential-temperature pressure constant `K = p₀ (R / p₀) ^ γ`. -/
noncomputable def eosConst (p₀ R γ : ℝ) : ℝ := p₀ * (R / p₀) ^ γ

theorem eosConst_def (p₀ R γ : ℝ) : eosConst p₀ R γ = p₀ * (R / p₀) ^ γ := rfl

@[simp, grind =]
theorem eosConst_apply (p₀ R γ : ℝ) : eosConst p₀ R γ = p₀ * (R / p₀) ^ γ := rfl

theorem eosConst_pos {p₀ R γ : ℝ} (hp₀ : 0 < p₀) (hR : 0 < R) : 0 < eosConst p₀ R γ :=
  mul_pos hp₀ (Real.rpow_pos_of_pos (div_pos hR hp₀) γ)

/-- Admissible state set `G = { (ρ, m, ρθ) | ρ > 0 ∧ ρθ > 0 }` for 1D potential-temperature
Euler equations. -/
def admissibleSet1D : Set (Fin 3 → ℝ) := { u | 0 < u 0 ∧ 0 < u 2 }

theorem admissibleSet1D_def : admissibleSet1D = { u : Fin 3 → ℝ | 0 < u 0 ∧ 0 < u 2 } := rfl

@[simp, grind =]
theorem mem_admissibleSet1D_iff (u : Fin 3 → ℝ) :
    u ∈ admissibleSet1D ↔ 0 < u 0 ∧ 0 < u 2 := Iff.rfl

/-- Admissible state set `{ (ρ, m, ρE) | ρ > 0 ∧ (γ - 1) (ρE - m² / (2 ρ)) > 0 }` for 1D
total-energy Euler equations. -/
def admissibleSetEnergy1D (γ : ℝ) : Set (Fin 3 → ℝ) :=
  { u | 0 < u 0 ∧ 0 < (γ - 1) * (u 2 - (u 1) ^ 2 / (2 * u 0)) }

theorem admissibleSetEnergy1D_def (γ : ℝ) :
    admissibleSetEnergy1D γ =
      { u : Fin 3 → ℝ | 0 < u 0 ∧ 0 < (γ - 1) * (u 2 - (u 1) ^ 2 / (2 * u 0)) } :=
  rfl

@[simp, grind =]
theorem mem_admissibleSetEnergy1D_iff (γ : ℝ) (u : Fin 3 → ℝ) :
    u ∈ admissibleSetEnergy1D γ ↔ 0 < u 0 ∧ 0 < (γ - 1) * (u 2 - (u 1) ^ 2 / (2 * u 0)) :=
  Iff.rfl

/-- Primitive velocity `v = m / ρ` extracted from a 1D conserved state `u = (ρ, m, ·)`. -/
noncomputable def velocity1D (u : Fin 3 → ℝ) : ℝ := u 1 / u 0

theorem velocity1D_def (u : Fin 3 → ℝ) : velocity1D u = u 1 / u 0 := rfl

@[simp, grind =]
theorem velocity1D_apply (u : Fin 3 → ℝ) : velocity1D u = u 1 / u 0 := rfl

/-- Potential temperature `θ = (ρθ) / ρ` extracted from `u = (ρ, m, ρθ)`. -/
noncomputable def thetaOfCons1D (u : Fin 3 → ℝ) : ℝ := u 2 / u 0

theorem thetaOfCons1D_def (u : Fin 3 → ℝ) : thetaOfCons1D u = u 2 / u 0 := rfl

@[simp, grind =]
theorem thetaOfCons1D_apply (u : Fin 3 → ℝ) : thetaOfCons1D u = u 2 / u 0 := rfl

theorem thetaOfCons1D_pos {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    0 < thetaOfCons1D u := div_pos hu.2 hu.1

theorem inv_thetaOfCons1D_eq (u : Fin 3 → ℝ) :
    (thetaOfCons1D u)⁻¹ = u 0 / u 2 := by
  rw [thetaOfCons1D_apply, inv_div]

/-- Ideal-gas pressure `p = K (ρθ)^γ` in potential-temperature variables `u = (ρ, m, ρθ)`. -/
noncomputable def pressureTheta1D (K γ : ℝ) (u : Fin 3 → ℝ) : ℝ := K * (u 2) ^ γ

theorem pressureTheta1D_def (K γ : ℝ) (u : Fin 3 → ℝ) :
    pressureTheta1D K γ u = K * (u 2) ^ γ := rfl

@[simp, grind =]
theorem pressureTheta1D_apply (K γ : ℝ) (u : Fin 3 → ℝ) :
    pressureTheta1D K γ u = K * (u 2) ^ γ := rfl

theorem pressureTheta1D_pos {K γ : ℝ} (hK : 0 < K) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    0 < pressureTheta1D K γ u := mul_pos hK (Real.rpow_pos_of_pos hu.2 γ)

/-- Ideal-gas pressure `p = (γ - 1) (ρE - m² / (2 ρ))` in total-energy variables `u = (ρ, m, ρE)`.
-/
noncomputable def pressureEnergy1D (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (u 2 - (u 1) ^ 2 / (2 * u 0))

theorem pressureEnergy1D_def (γ : ℝ) (u : Fin 3 → ℝ) :
    pressureEnergy1D γ u = (γ - 1) * (u 2 - (u 1) ^ 2 / (2 * u 0)) := rfl

@[simp, grind =]
theorem pressureEnergy1D_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    pressureEnergy1D γ u = (γ - 1) * (u 2 - (u 1) ^ 2 / (2 * u 0)) := rfl

/-- Total energy `U_{ρE} = K (ρθ)^γ / (γ - 1) + m² / (2 ρ)` as a function of `(ρ, m, ρθ)`. -/
noncomputable def totalEnergyTheta1D (K γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  K * (u 2) ^ γ / (γ - 1) + (u 1) ^ 2 / (2 * u 0)

theorem totalEnergyTheta1D_def (K γ : ℝ) (u : Fin 3 → ℝ) :
    totalEnergyTheta1D K γ u = K * (u 2) ^ γ / (γ - 1) + (u 1) ^ 2 / (2 * u 0) := rfl

@[simp, grind =]
theorem totalEnergyTheta1D_apply (K γ : ℝ) (u : Fin 3 → ℝ) :
    totalEnergyTheta1D K γ u = K * (u 2) ^ γ / (γ - 1) + (u 1) ^ 2 / (2 * u 0) := rfl

/-- Thermodynamic entropy `U_{ρs} = ρ log(K (ρθ)^γ / ρ^γ)` in variables `(ρ, m, ρθ)`. -/
noncomputable def thermoEntropyTheta1D (K γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  u 0 * Real.log (K * (u 2) ^ γ / (u 0) ^ γ)

theorem thermoEntropyTheta1D_def (K γ : ℝ) (u : Fin 3 → ℝ) :
    thermoEntropyTheta1D K γ u = u 0 * Real.log (K * (u 2) ^ γ / (u 0) ^ γ) := rfl

@[simp, grind =]
theorem thermoEntropyTheta1D_apply (K γ : ℝ) (u : Fin 3 → ℝ) :
    thermoEntropyTheta1D K γ u = u 0 * Real.log (K * (u 2) ^ γ / (u 0) ^ γ) := rfl

/-- Continuous 1D Euler flux in potential-temperature variables `(ρ, m, ρθ)`. -/
noncomputable def eulerFluxTheta1D (K γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1, (u 1) ^ 2 / u 0 + pressureTheta1D K γ u, u 2 * velocity1D u]

theorem eulerFluxTheta1D_def (K γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFluxTheta1D K γ u = ![u 1, (u 1) ^ 2 / u 0 + pressureTheta1D K γ u, u 2 * velocity1D u] :=
  rfl

@[simp, grind =]
theorem eulerFluxTheta1D_zero (K γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFluxTheta1D K γ u 0 = u 1 := rfl

@[simp, grind =]
theorem eulerFluxTheta1D_one (K γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFluxTheta1D K γ u 1 = (u 1) ^ 2 / u 0 + pressureTheta1D K γ u := rfl

@[simp, grind =]
theorem eulerFluxTheta1D_two (K γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFluxTheta1D K γ u 2 = u 2 * velocity1D u := rfl

/-- Continuous 1D Euler flux in total-energy variables `(ρ, m, ρE)`. -/
noncomputable def eulerFluxEnergy1D (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1, (u 1) ^ 2 / u 0 + pressureEnergy1D γ u, (u 2 + pressureEnergy1D γ u) * velocity1D u]

theorem eulerFluxEnergy1D_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFluxEnergy1D γ u =
      ![u 1, (u 1) ^ 2 / u 0 + pressureEnergy1D γ u,
        (u 2 + pressureEnergy1D γ u) * velocity1D u] := rfl

@[simp, grind =]
theorem eulerFluxEnergy1D_zero (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFluxEnergy1D γ u 0 = u 1 := rfl

@[simp, grind =]
theorem eulerFluxEnergy1D_one (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFluxEnergy1D γ u 1 = (u 1) ^ 2 / u 0 + pressureEnergy1D γ u := rfl

@[simp, grind =]
theorem eulerFluxEnergy1D_two (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFluxEnergy1D γ u 2 = (u 2 + pressureEnergy1D γ u) * velocity1D u := rfl

/-- Total-energy mathematical entropy variables `ω_{ρE} = (-m²/(2ρ²), m/ρ, γ/(γ-1) K (ρθ)^{γ-1})`.
-/
noncomputable def entropyVarEnergyTheta1D (K γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(1 / 2 : ℝ) * ((u 1) ^ 2 / (u 0) ^ 2), velocity1D u,
    γ / (γ - 1) * K * (u 2) ^ (γ - 1)]

theorem entropyVarEnergyTheta1D_def (K γ : ℝ) (u : Fin 3 → ℝ) :
    entropyVarEnergyTheta1D K γ u =
      ![-(1 / 2 : ℝ) * ((u 1) ^ 2 / (u 0) ^ 2), velocity1D u,
        γ / (γ - 1) * K * (u 2) ^ (γ - 1)] := rfl

@[simp, grind =]
theorem entropyVarEnergyTheta1D_zero (K γ : ℝ) (u : Fin 3 → ℝ) :
    entropyVarEnergyTheta1D K γ u 0 = -(1 / 2 : ℝ) * ((u 1) ^ 2 / (u 0) ^ 2) := rfl

@[simp, grind =]
theorem entropyVarEnergyTheta1D_one (K γ : ℝ) (u : Fin 3 → ℝ) :
    entropyVarEnergyTheta1D K γ u 1 = velocity1D u := rfl

@[simp, grind =]
theorem entropyVarEnergyTheta1D_two (K γ : ℝ) (u : Fin 3 → ℝ) :
    entropyVarEnergyTheta1D K γ u 2 = γ / (γ - 1) * K * (u 2) ^ (γ - 1) := rfl

/-- Flux potential `ψ_{ρE} = K (ρθ)^γ (m / ρ)` associated with `U_{ρE}`. -/
noncomputable def fluxPotentialEnergyTheta1D (K γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  pressureTheta1D K γ u * velocity1D u

theorem fluxPotentialEnergyTheta1D_def (K γ : ℝ) (u : Fin 3 → ℝ) :
    fluxPotentialEnergyTheta1D K γ u = pressureTheta1D K γ u * velocity1D u := rfl

@[simp, grind =]
theorem fluxPotentialEnergyTheta1D_apply (K γ : ℝ) (u : Fin 3 → ℝ) :
    fluxPotentialEnergyTheta1D K γ u = pressureTheta1D K γ u * velocity1D u := rfl

/-- Thermodynamic entropy variables `ω_{ρs} = (log(K(ρθ)^γ / ρ^γ) - γ, 0, γ ρ / (ρθ))`. -/
noncomputable def entropyVarThermoTheta1D (K γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.log (K * (u 2) ^ γ / (u 0) ^ γ) - γ, 0, γ * (u 0 / u 2)]

theorem entropyVarThermoTheta1D_def (K γ : ℝ) (u : Fin 3 → ℝ) :
    entropyVarThermoTheta1D K γ u =
      ![Real.log (K * (u 2) ^ γ / (u 0) ^ γ) - γ, 0, γ * (u 0 / u 2)] := rfl

@[simp, grind =]
theorem entropyVarThermoTheta1D_zero (K γ : ℝ) (u : Fin 3 → ℝ) :
    entropyVarThermoTheta1D K γ u 0 = Real.log (K * (u 2) ^ γ / (u 0) ^ γ) - γ := rfl

@[simp, grind =]
theorem entropyVarThermoTheta1D_one (K γ : ℝ) (u : Fin 3 → ℝ) :
    entropyVarThermoTheta1D K γ u 1 = 0 := rfl

@[simp, grind =]
theorem entropyVarThermoTheta1D_two (K γ : ℝ) (u : Fin 3 → ℝ) :
    entropyVarThermoTheta1D K γ u 2 = γ * (u 0 / u 2) := rfl

/-- Flux potential `ψ_{ρs} = 0` associated with `U_{ρs}`. -/
def fluxPotentialThermoTheta1D (_u : Fin 3 → ℝ) : ℝ := 0

@[simp, grind =]
theorem fluxPotentialThermoTheta1D_apply (u : Fin 3 → ℝ) :
    fluxPotentialThermoTheta1D u = 0 := rfl

end Euler1DDefs

/-! ### 3. Structure-Preserving Two-Point Flux Predicates and Constructions -/

section FluxPredicates

variable (K γ : ℝ) (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))

/-- Total energy-conservative (TEC) two-point flux condition (eq. `(18)` `\label{TEC}`):
Tadmor's entropy-conservation identity for `U_{ρE}` on `admissibleSet1D`. -/
def IsTECFlux : Prop :=
  ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
    -(1 / 2 : ℝ) * jump ((uL 1) ^ 2 / (uL 0) ^ 2) ((uR 1) ^ 2 / (uR 0) ^ 2) * fNum uL uR 0 +
        jump (velocity1D uL) (velocity1D uR) * fNum uL uR 1 +
        γ / (γ - 1) * K * jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) * fNum uL uR 2 -
        K * jump ((uL 2) ^ γ * velocity1D uL) ((uR 2) ^ γ * velocity1D uR) = 0

theorem isTECFlux_def :
    IsTECFlux K γ fNum =
      (∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
        -(1 / 2 : ℝ) * jump ((uL 1) ^ 2 / (uL 0) ^ 2) ((uR 1) ^ 2 / (uR 0) ^ 2) * fNum uL uR 0 +
            jump (velocity1D uL) (velocity1D uR) * fNum uL uR 1 +
            γ / (γ - 1) * K * jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) * fNum uL uR 2 -
            K * jump ((uL 2) ^ γ * velocity1D uL) ((uR 2) ^ γ * velocity1D uR) = 0) := rfl

@[simp, grind =]
theorem isTECFlux_iff :
    IsTECFlux K γ fNum ↔
      ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
        -(1 / 2 : ℝ) * jump ((uL 1) ^ 2 / (uL 0) ^ 2) ((uR 1) ^ 2 / (uR 0) ^ 2) * fNum uL uR 0 +
            jump (velocity1D uL) (velocity1D uR) * fNum uL uR 1 +
            γ / (γ - 1) * K * jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) * fNum uL uR 2 -
            K * jump ((uL 2) ^ γ * velocity1D uL) ((uR 2) ^ γ * velocity1D uR) = 0 := Iff.rfl

/-- Thermodynamic entropy-conservative (EC) two-point flux condition (eq. `(24)`
`\label{ECCondition}`): `⟦log(ρ / (ρθ))⟧ f^{num}_ρ - ⟦ρ / (ρθ)⟧ f^{num}_{ρθ} = 0` on
`admissibleSet1D`. -/
def IsECFlux : Prop :=
  ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
    jump (Real.log (uL 0 / uL 2)) (Real.log (uR 0 / uR 2)) * fNum uL uR 0 -
      jump (uL 0 / uL 2) (uR 0 / uR 2) * fNum uL uR 2 = 0

theorem isECFlux_def :
    IsECFlux fNum =
      (∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
        jump (Real.log (uL 0 / uL 2)) (Real.log (uR 0 / uR 2)) * fNum uL uR 0 -
          jump (uL 0 / uL 2) (uR 0 / uR 2) * fNum uL uR 2 = 0) := rfl

@[simp, grind =]
theorem isECFlux_iff :
    IsECFlux fNum ↔
      ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
        jump (Real.log (uL 0 / uL 2)) (Real.log (uR 0 / uR 2)) * fNum uL uR 0 -
          jump (uL 0 / uL 2) (uR 0 / uR 2) * fNum uL uR 2 = 0 := Iff.rfl

/-- Kinetic energy preservation (KEP) property (Definition 2.1):
`f^{num}_{ρv} = ⦃v⦄ f^{num}_ρ + ⦃p⦄` on `admissibleSet1D`. -/
def IsKEPFlux : Prop :=
  ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
    fNum uL uR 1 =
      arithMean (velocity1D uL) (velocity1D uR) * fNum uL uR 0 +
        arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR)

theorem isKEPFlux_def :
    IsKEPFlux K γ fNum =
      (∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
        fNum uL uR 1 =
          arithMean (velocity1D uL) (velocity1D uR) * fNum uL uR 0 +
            arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR)) := rfl

@[simp, grind =]
theorem isKEPFlux_iff :
    IsKEPFlux K γ fNum ↔
      ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
        fNum uL uR 1 =
          arithMean (velocity1D uL) (velocity1D uR) * fNum uL uR 0 +
            arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) := Iff.rfl

/-- Pressure equilibrium preservation (PEP) property (Definition 2.2):
when `v_L = v_R = v` and `p_L = p_R = p` (equivalently `(ρθ)_L = (ρθ)_R = ρθ` for `K > 0, γ > 1`),
`f^{num}_{ρv} = v f^{num}_ρ + p` and `f^{num}_{ρθ} = (ρθ) v`. -/
def IsPEPFlux : Prop :=
  ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
    velocity1D uL = velocity1D uR →
    pressureTheta1D K γ uL = pressureTheta1D K γ uR →
    fNum uL uR 1 = velocity1D uL * fNum uL uR 0 + pressureTheta1D K γ uL ∧
      fNum uL uR 2 = uL 2 * velocity1D uL

theorem isPEPFlux_def :
    IsPEPFlux K γ fNum =
      (∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
        velocity1D uL = velocity1D uR →
        pressureTheta1D K γ uL = pressureTheta1D K γ uR →
        fNum uL uR 1 = velocity1D uL * fNum uL uR 0 + pressureTheta1D K γ uL ∧
          fNum uL uR 2 = uL 2 * velocity1D uL) := rfl

@[simp, grind =]
theorem isPEPFlux_iff :
    IsPEPFlux K γ fNum ↔
      ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
        velocity1D uL = velocity1D uR →
        pressureTheta1D K γ uL = pressureTheta1D K γ uR →
        fNum uL uR 1 = velocity1D uL * fNum uL uR 0 + pressureTheta1D K γ uL ∧
          fNum uL uR 2 = uL 2 * velocity1D uL := Iff.rfl

end FluxPredicates

section FluxConstructions

/-- The newly derived 1D **TEC flux**: given any density flux `fRho`,
sets `f^{num}_{ρv} = fRho * ⦃v⦄ + ⦃p⦄` and `f^{num}_{ρθ} = ⦃ρθ⦄_γ * ⦃v⦄`. -/
noncomputable def tecFlux1D (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![fRho uL uR,
    fRho uL uR * arithMean (velocity1D uL) (velocity1D uR) +
      arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR),
    Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR)]

theorem tecFlux1D_def (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (uL uR : Fin 3 → ℝ) :
    tecFlux1D K γ fRho uL uR =
      ![fRho uL uR,
        fRho uL uR * arithMean (velocity1D uL) (velocity1D uR) +
          arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR),
        Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR)] := rfl

@[simp, grind =]
theorem tecFlux1D_zero (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (uL uR : Fin 3 → ℝ) : tecFlux1D K γ fRho uL uR 0 = fRho uL uR := rfl

@[simp, grind =]
theorem tecFlux1D_one (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (uL uR : Fin 3 → ℝ) :
    tecFlux1D K γ fRho uL uR 1 =
      fRho uL uR * arithMean (velocity1D uL) (velocity1D uR) +
        arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) := rfl

@[simp, grind =]
theorem tecFlux1D_two (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (uL uR : Fin 3 → ℝ) :
    tecFlux1D K γ fRho uL uR 2 =
      Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR) := rfl

/-- The newly derived 1D **EC flux**: given any density flux `fRho`,
sets `f^{num}_{ρv} = fRho * ⦃v⦄ + ⦃p⦄` and `f^{num}_{ρθ} = fRho / ⦃1 / θ⦄_{log}`. -/
noncomputable def ecFlux1D (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![fRho uL uR,
    fRho uL uR * arithMean (velocity1D uL) (velocity1D uR) +
      arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR),
    fRho uL uR / Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2)]

theorem ecFlux1D_def (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (uL uR : Fin 3 → ℝ) :
    ecFlux1D K γ fRho uL uR =
      ![fRho uL uR,
        fRho uL uR * arithMean (velocity1D uL) (velocity1D uR) +
          arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR),
        fRho uL uR / Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2)] := rfl

@[simp, grind =]
theorem ecFlux1D_zero (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (uL uR : Fin 3 → ℝ) : ecFlux1D K γ fRho uL uR 0 = fRho uL uR := rfl

@[simp, grind =]
theorem ecFlux1D_one (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (uL uR : Fin 3 → ℝ) :
    ecFlux1D K γ fRho uL uR 1 =
      fRho uL uR * arithMean (velocity1D uL) (velocity1D uR) +
        arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) := rfl

@[simp, grind =]
theorem ecFlux1D_two (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (uL uR : Fin 3 → ℝ) :
    ecFlux1D K γ fRho uL uR 2 =
      fRho uL uR / Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) := rfl

/-- The newly derived 1D **ETEC flux** (Entropy and Total Energy Conservative):
`f^{num}_{ρθ} = ⦃ρθ⦄_γ ⦃v⦄`, `f^{num}_ρ = f^{num}_{ρθ} ⦃1 / θ⦄_{log}`, and
`f^{num}_{ρv} = f^{num}_ρ ⦃v⦄ + ⦃p⦄`. -/
noncomputable def etecFlux1D (K γ : ℝ) (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let fRhoTheta :=
    Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR)
  let fRho := fRhoTheta * Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2)
  ![fRho,
    fRho * arithMean (velocity1D uL) (velocity1D uR) +
      arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR),
    fRhoTheta]

theorem etecFlux1D_def (K γ : ℝ) (uL uR : Fin 3 → ℝ) :
    etecFlux1D K γ uL uR =
      let fRhoTheta :=
        Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR)
      let fRho := fRhoTheta * Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2)
      ![fRho,
        fRho * arithMean (velocity1D uL) (velocity1D uR) +
          arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR),
        fRhoTheta] := rfl

@[simp, grind =]
theorem etecFlux1D_zero (K γ : ℝ) (uL uR : Fin 3 → ℝ) :
    etecFlux1D K γ uL uR 0 =
      Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR) *
        Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) := rfl

@[simp, grind =]
theorem etecFlux1D_one (K γ : ℝ) (uL uR : Fin 3 → ℝ) :
    etecFlux1D K γ uL uR 1 =
      etecFlux1D K γ uL uR 0 * arithMean (velocity1D uL) (velocity1D uR) +
        arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) := rfl

@[simp, grind =]
theorem etecFlux1D_two (K γ : ℝ) (uL uR : Fin 3 → ℝ) :
    etecFlux1D K γ uL uR 2 =
      Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR) := rfl

/-- Two-dimensional `x`-direction TEC flux for states `(ρ, ρu, ρv, ρθ)`. -/
noncomputable def tecFlux2D (K γ : ℝ) (fRho : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uL uR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![fRho uL uR,
    fRho uL uR * arithMean (uL 1 / uL 0) (uR 1 / uR 0) +
      arithMean (K * (uL 3) ^ γ) (K * (uR 3) ^ γ),
    fRho uL uR * arithMean (uL 2 / uL 0) (uR 2 / uR 0),
    Real.stolarskyDiffMean γ (uL 3) (uR 3) * arithMean (uL 1 / uL 0) (uR 1 / uR 0)]

theorem tecFlux2D_def (K γ : ℝ) (fRho : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uL uR : Fin 4 → ℝ) :
    tecFlux2D K γ fRho uL uR =
      ![fRho uL uR,
        fRho uL uR * arithMean (uL 1 / uL 0) (uR 1 / uR 0) +
          arithMean (K * (uL 3) ^ γ) (K * (uR 3) ^ γ),
        fRho uL uR * arithMean (uL 2 / uL 0) (uR 2 / uR 0),
        Real.stolarskyDiffMean γ (uL 3) (uR 3) * arithMean (uL 1 / uL 0) (uR 1 / uR 0)] := rfl

@[simp, grind =]
theorem tecFlux2D_zero (K γ : ℝ) (fRho : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uL uR : Fin 4 → ℝ) : tecFlux2D K γ fRho uL uR 0 = fRho uL uR := rfl

@[simp, grind =]
theorem tecFlux2D_one (K γ : ℝ) (fRho : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uL uR : Fin 4 → ℝ) :
    tecFlux2D K γ fRho uL uR 1 =
      fRho uL uR * arithMean (uL 1 / uL 0) (uR 1 / uR 0) +
        arithMean (K * (uL 3) ^ γ) (K * (uR 3) ^ γ) := rfl

@[simp, grind =]
theorem tecFlux2D_two (K γ : ℝ) (fRho : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uL uR : Fin 4 → ℝ) :
    tecFlux2D K γ fRho uL uR 2 =
      fRho uL uR * arithMean (uL 2 / uL 0) (uR 2 / uR 0) := rfl

@[simp, grind =]
theorem tecFlux2D_three (K γ : ℝ) (fRho : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uL uR : Fin 4 → ℝ) :
    tecFlux2D K γ fRho uL uR 3 =
      Real.stolarskyDiffMean γ (uL 3) (uR 3) * arithMean (uL 1 / uL 0) (uR 1 / uR 0) := rfl

end FluxConstructions

end Papers.arxiv_2509_10311
