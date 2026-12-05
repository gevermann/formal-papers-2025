module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.MaxwellianBGK
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double-Distribution Quasi-Equilibrium Kinetic Model and H-Theorem

Continuous double-distribution quasi-equilibrium (QE) Bhatnagar--Gross--Krook (BGK) kinetic
model for compressible perfect-gas flows with variable specific heat ratio and Prandtl number.

## Main declarations

- `EnergySplit`: total energy split (`I`) vs. internal non-translational energy split (`II`).
- `tauMom`, `tauTh`, `prandtlFromTimes`: momentum/thermal relaxation times and Prandtl number.
- `pressure`, `heatCapacityP`, `adiabaticExp`, `kineticEnergy`, `internalEnergy`, `totalEnergy`,
  `nonTransInternalEnergy`, `specificNonTransEnergy`: perfect-gas thermodynamic quantities and
  monatomic limit remarks (`nonTransInternalEnergy_monatomic`).
- `fEq`, `gEq`, `gEq_eq_nonTransInternalEnergy_div_rho`, `gEq_monatomic`, `energyIntegrand`,
  `energyFluxIntegrand`: Maxwell--Boltzmann and second-population equilibria and energy
  observables under splits `I` and `II`.
- `qeCollisionOp`, `qeCollisionOpAlt`, `qeCollisionOp_eq_alt`, `qeCollisionOpParallel`,
  `effectiveRelaxTime`, `qeCollisionOp_eq_parallel`: serial, BGK-perturbation, and parallel
  two-relaxation-time quasi-equilibrium BGK collision operators.
- `boltzmannH`, `thermodynamicEntropy`, `gibbs_h_minimization`, `qedf_h_minimization`,
  `qedf_consistent_with_eq_ae`, `qedf_consistent_with_eq`, `qedf_h_hierarchy`,
  `qe_h_theorem_entropy_production`, `qe_h_theorem_of_log_multipliers`,
  `qe_entropy_production_hierarchy_sharp`: Boltzmann $H$-function, thermodynamic entropy,
  general QEDF $H$-minimization and consistency, $H$-hierarchy, non-positive entropy production
  under `0 < τ₁ ≤ τ₂`, and discrete sharpness counterexample.
- `HasConservedMoments`, `HasQuasiEqMoments`: conserved and quasi-conserved moment constraints.

## Source correspondence

- `_main.tex` (`arXiv:2510.04197v2`, Section 2.1
  `\label{sec:model-background}` lines 167--365, Section 2.2 `\label{sec:model-description}`
  lines 367--625, and Section 2.3 `\label{sec:CE}` lines 703--711):
  - `\label{eq:MB-equilibrium}` (`_main.tex:189-193`): `fEq` (via `KineticTransport.maxwellian`).
  - `\label{C_v_tr}` (`_main.tex:218`) and monatomic remark (`_main.tex:381`):
    `specificNonTransEnergy_monatomic`, `nonTransInternalEnergy_monatomic`, `gEq_monatomic`.
  - `\label{eq:H-function}`, `\label{eq:Htheorem}` (`_main.tex:225-248`):
    `boltzmannH`, `thermodynamicEntropy` (`_main.tex:247`), `gibbs_h_minimization`.
  - `\label{eq:QEsingleArgmin}`, `\label{eq:fstar(feq)=feq}` (`_main.tex:296-318`):
    `qedf_h_minimization`, `qedf_h_minimization_eq_iff`, `qedf_consistent_with_eq_ae`,
    `qedf_consistent_with_eq`, `qedf_h_hierarchy`.
  - `\label{eq:Qstar}`,
    `\label{eq:QEmodel_f_Htheorem}` (`_main.tex:324-361`): `qeCollisionOp`,
    `qeCollisionOp_eq_alt`, `qeCollisionOpParallel`, `effectiveRelaxTime`,
    `qeCollisionOp_eq_parallel`, `qe_h_theorem_entropy_production`,
    `qe_h_theorem_of_log_multipliers`.
  - `\label{new_collision_f_serial}`,
    `\label{eq:slowfast_doubledist}` (`_main.tex:398-422`).
  - `\label{eq:Total_energy_MB}`, `\label{energy_eq_1}` (`_main.tex:450-497`): `totalEnergy`,
    `nonTransInternalEnergy` (`_main.tex:466`), `specificNonTransEnergy`, `gEq`,
    `gEq_eq_nonTransInternalEnergy_div_rho` (`_main.tex:466, 487, 492`), `energyIntegrand`.
  - `\label{eq_con_fstar1}`--`\label{eq:QE_Pr>1_conserved}` (`_main.tex:510-611`):
    `HasConservedMoments`, `HasQuasiEqMoments`, `energyFluxIntegrand`.
  - `\label{eq:Pr_times_cases}` (`_main.tex:703-711`): `tauMom`, `tauTh`, `prandtlFromTimes`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_04197

/-! ### 1. Energy splits and relaxation-time hierarchy -/

/-- Choice of double-distribution energy splitting between the mass-momentum distribution `f` and
the secondary energy distribution `g`: total energy on `g` (`I`) or internal non-translational
energy on `g` (`II`). -/
inductive EnergySplit : Type
  | totalEnergy : EnergySplit
  | internalNonTranslational : EnergySplit
  deriving DecidableEq, Repr

/-- Momentum-stress relaxation time selected from `(τ₁, τ₂)` according to the Prandtl regime:
`τ₁` for `Pr ≤ 1` and `τ₂` for `Pr > 1`. -/
def tauMom (Pr τ₁ τ₂ : ℝ) : ℝ :=
  if Pr ≤ 1 then τ₁ else τ₂

theorem tauMom_def (Pr τ₁ τ₂ : ℝ) :
    tauMom Pr τ₁ τ₂ = if Pr ≤ 1 then τ₁ else τ₂ := tauMom.eq_1 Pr τ₁ τ₂

@[simp, grind =]
theorem tauMom_of_le_one {Pr : ℝ} (hPr : Pr ≤ 1) (τ₁ τ₂ : ℝ) :
    tauMom Pr τ₁ τ₂ = τ₁ := by
  rw [tauMom_def, ite_eq_left_iff]; exact fun h ↦ absurd hPr h

@[simp, grind =]
theorem tauMom_of_one_lt {Pr : ℝ} (hPr : 1 < Pr) (τ₁ τ₂ : ℝ) :
    tauMom Pr τ₁ τ₂ = τ₂ := by
  rw [tauMom_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hPr)

/-- Thermal-conductivity relaxation time selected from `(τ₁, τ₂)` according to the Prandtl
regime: `τ₂` for `Pr ≤ 1` and `τ₁` for `Pr > 1`. -/
def tauTh (Pr τ₁ τ₂ : ℝ) : ℝ :=
  if Pr ≤ 1 then τ₂ else τ₁

theorem tauTh_def (Pr τ₁ τ₂ : ℝ) :
    tauTh Pr τ₁ τ₂ = if Pr ≤ 1 then τ₂ else τ₁ := tauTh.eq_1 Pr τ₁ τ₂

@[simp, grind =]
theorem tauTh_of_le_one {Pr : ℝ} (hPr : Pr ≤ 1) (τ₁ τ₂ : ℝ) :
    tauTh Pr τ₁ τ₂ = τ₂ := by
  rw [tauTh_def, ite_eq_left_iff]; exact fun h ↦ absurd hPr h

@[simp, grind =]
theorem tauTh_of_one_lt {Pr : ℝ} (hPr : 1 < Pr) (τ₁ τ₂ : ℝ) :
    tauTh Pr τ₁ τ₂ = τ₁ := by
  rw [tauTh_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hPr)

/-- Effective Prandtl number `τ₁ / τ₂` for `Pr ≤ 1` and `τ₂ / τ₁` for `Pr > 1`. -/
def prandtlFromTimes (Pr τ₁ τ₂ : ℝ) : ℝ :=
  tauMom Pr τ₁ τ₂ / tauTh Pr τ₁ τ₂

theorem prandtlFromTimes_def (Pr τ₁ τ₂ : ℝ) :
    prandtlFromTimes Pr τ₁ τ₂ = tauMom Pr τ₁ τ₂ / tauTh Pr τ₁ τ₂ :=
  prandtlFromTimes.eq_1 Pr τ₁ τ₂

@[simp, grind =]
theorem prandtlFromTimes_of_le_one {Pr : ℝ} (hPr : Pr ≤ 1) (τ₁ τ₂ : ℝ) :
    prandtlFromTimes Pr τ₁ τ₂ = τ₁ / τ₂ := by
  rw [prandtlFromTimes_def, tauMom_of_le_one hPr, tauTh_of_le_one hPr]

@[simp, grind =]
theorem prandtlFromTimes_of_one_lt {Pr : ℝ} (hPr : 1 < Pr) (τ₁ τ₂ : ℝ) :
    prandtlFromTimes Pr τ₁ τ₂ = τ₂ / τ₁ := by
  rw [prandtlFromTimes_def, tauMom_of_one_lt hPr, tauTh_of_one_lt hPr]

/-- Under the fast-slow relaxation hierarchy `0 < τ₁ ≤ τ₂`, `prandtlFromTimes` satisfies `≤ 1`
when `Pr ≤ 1`, `> 1` when `Pr > 1` with `τ₁ < τ₂`, and equals `1` when `τ₁ = τ₂ ≠ 0`. -/
theorem prandtlFromTimes_hierarchy {Pr τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) :
    (Pr ≤ 1 → prandtlFromTimes Pr τ₁ τ₂ ≤ 1) ∧
    (1 < Pr → τ₁ < τ₂ → 1 < prandtlFromTimes Pr τ₁ τ₂) ∧
    (τ₁ = τ₂ → prandtlFromTimes Pr τ₁ τ₂ = 1) := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  refine ⟨fun hPr ↦ ?_, fun hPr hlt ↦ ?_, fun heq ↦ ?_⟩
  · rw [prandtlFromTimes_of_le_one hPr, div_le_one hτ₂]; exact hτ
  · rw [prandtlFromTimes_of_one_lt hPr, one_lt_div hτ₁]; exact hlt
  · subst heq
    rcases le_or_gt Pr 1 with hPr | hPr
    · rw [prandtlFromTimes_of_le_one hPr, div_self hτ₁.ne']
    · rw [prandtlFromTimes_of_one_lt hPr, div_self hτ₁.ne']

/-! ### 2. Thermodynamic quantities and continuous equilibrium distributions -/

/-- Ideal gas pressure `p = ρ * R * T` at unit particle mass. -/
def pressure (ρ R T : ℝ) : ℝ := ρ * R * T

theorem pressure_def (ρ R T : ℝ) : pressure ρ R T = ρ * R * T := pressure.eq_1 ρ R T

/-- Specific heat capacity at constant pressure `Cₚ = Cᵥ + R`. -/
def heatCapacityP (R Cᵥ : ℝ) : ℝ := Cᵥ + R

theorem heatCapacityP_def (R Cᵥ : ℝ) : heatCapacityP R Cᵥ = Cᵥ + R :=
  heatCapacityP.eq_1 R Cᵥ

/-- Adiabatic exponent `γ = Cₚ / Cᵥ = (Cᵥ + R) / Cᵥ`. -/
def adiabaticExp (R Cᵥ : ℝ) : ℝ := heatCapacityP R Cᵥ / Cᵥ

theorem adiabaticExp_def (R Cᵥ : ℝ) : adiabaticExp R Cᵥ = (Cᵥ + R) / Cᵥ := by
  rw [adiabaticExp.eq_1 R Cᵥ, heatCapacityP_def]

/-- Macroscopic kinetic energy density `K = ρ * ‖u‖² / 2`. -/
def kineticEnergy {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2

theorem kineticEnergy_def {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    kineticEnergy ρ u = (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 := kineticEnergy.eq_1 ρ u

/-- Internal energy density `U = ρ * Cᵥ * T`. -/
def internalEnergy (ρ Cᵥ T : ℝ) : ℝ := ρ * Cᵥ * T

theorem internalEnergy_def (ρ Cᵥ T : ℝ) : internalEnergy ρ Cᵥ T = ρ * Cᵥ * T :=
  internalEnergy.eq_1 ρ Cᵥ T

/-- Total energy density `E = U + K = ρ * (Cᵥ * T + ‖u‖² / 2)`. -/
def totalEnergy {d : ℕ} (ρ Cᵥ T : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ρ * (Cᵥ * T + (1 / 2 : ℝ) * ‖u‖ ^ 2)

theorem totalEnergy_def {d : ℕ} (ρ Cᵥ T : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    totalEnergy ρ Cᵥ T u = ρ * (Cᵥ * T + (1 / 2 : ℝ) * ‖u‖ ^ 2) :=
  totalEnergy.eq_1 ρ Cᵥ T u

theorem totalEnergy_eq_internal_add_kinetic {d : ℕ} (ρ Cᵥ T : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    totalEnergy ρ Cᵥ T u = internalEnergy ρ Cᵥ T + kineticEnergy ρ u := by
  rw [totalEnergy_def, internalEnergy_def, kineticEnergy_def]; ring

/-- Volumetric non-translational internal energy `U' = U - ρ * d * R * T / 2`. -/
def nonTransInternalEnergy (d : ℕ) (ρ R Cᵥ T : ℝ) : ℝ :=
  internalEnergy ρ Cᵥ T - ρ * ((d : ℝ) * R * T / 2)

theorem nonTransInternalEnergy_def (d : ℕ) (ρ R Cᵥ T : ℝ) :
    nonTransInternalEnergy d ρ R Cᵥ T = ρ * Cᵥ * T - ρ * ((d : ℝ) * R * T / 2) := by
  rw [nonTransInternalEnergy.eq_1 d ρ R Cᵥ T, internalEnergy_def]

/-- Specific non-translational internal energy `u' = Cᵥ * T - d * R * T / 2`. -/
def specificNonTransEnergy (d : ℕ) (R Cᵥ T : ℝ) : ℝ :=
  Cᵥ * T - (d : ℝ) * R * T / 2

theorem specificNonTransEnergy_def (d : ℕ) (R Cᵥ T : ℝ) :
    specificNonTransEnergy d R Cᵥ T = Cᵥ * T - (d : ℝ) * R * T / 2 :=
  specificNonTransEnergy.eq_1 d R Cᵥ T

theorem nonTransInternalEnergy_eq_mul_specific (d : ℕ) (ρ R Cᵥ T : ℝ) :
    nonTransInternalEnergy d ρ R Cᵥ T = ρ * specificNonTransEnergy d R Cᵥ T := by
  rw [nonTransInternalEnergy_def, specificNonTransEnergy_def]; ring

/-- In the monatomic limit `Cᵥ = d * R / 2`, specific and volumetric non-translational internal
energies vanish identically (`\label{C_v_tr}`, `_main.tex:218, 381`). -/
theorem specificNonTransEnergy_monatomic (d : ℕ) (R T : ℝ) :
    specificNonTransEnergy d R ((d : ℝ) * R / 2) T = 0 := by
  rw [specificNonTransEnergy_def]; ring

/-- In the monatomic limit `Cᵥ = d * R / 2`, the volumetric non-translational internal energy
`U^{ntr}` vanishes identically (`_main.tex:381, 466`). -/
theorem nonTransInternalEnergy_monatomic (d : ℕ) (ρ R T : ℝ) :
    nonTransInternalEnergy d ρ R ((d : ℝ) * R / 2) T = 0 := by
  rw [nonTransInternalEnergy_eq_mul_specific, specificNonTransEnergy_monatomic, mul_zero]

/-- In the monatomic limit `Cᵥ = d * R / 2` given as an explicit equality, the volumetric
non-translational internal energy vanishes identically (`_main.tex:381`). -/
theorem nonTransInternalEnergy_of_monatomic (d : ℕ) (ρ R T : ℝ) {Cᵥ : ℝ}
    (hCᵥ : Cᵥ = (d : ℝ) * R / 2) :
    nonTransInternalEnergy d ρ R Cᵥ T = 0 := by
  subst hCᵥ; exact nonTransInternalEnergy_monatomic d ρ R T

/-- Maxwell--Boltzmann equilibrium distribution `f^{eq}` with gas variance `θ = R * T`. -/
def fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (R T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  KineticTransport.maxwellian d ρ u (R * T) v

theorem fEq_def (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (R T : ℝ) :
    fEq d ρ u R T = KineticTransport.maxwellian d ρ u (R * T) :=
  funext fun v ↦ fEq.eq_1 d ρ u R T v

@[simp, grind =]
theorem fEq_apply (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (R T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    fEq d ρ u R T v = KineticTransport.maxwellian d ρ u (R * T) v :=
  fEq.eq_1 d ρ u R T v

/-- Second equilibrium distribution `g^{eq}` under total energy split (`I`) or internal
non-translational energy split (`II`). -/
def gEq (split : EnergySplit) (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (R Cᵥ T : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  match split with
  | .totalEnergy => (specificNonTransEnergy d R Cᵥ T + (1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v
  | .internalNonTranslational => specificNonTransEnergy d R Cᵥ T * fEq d ρ u R T v

@[simp, grind =]
theorem gEq_totalEnergy (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (R Cᵥ T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    gEq .totalEnergy d ρ u R Cᵥ T v =
      (specificNonTransEnergy d R Cᵥ T + (1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v :=
  gEq.eq_1 d ρ u R Cᵥ T v

@[simp, grind =]
theorem gEq_internalNonTranslational (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (R Cᵥ T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    gEq .internalNonTranslational d ρ u R Cᵥ T v =
      specificNonTransEnergy d R Cᵥ T * fEq d ρ u R T v :=
  gEq.eq_2 d ρ u R Cᵥ T v

theorem gEq_def (split : EnergySplit) (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (R Cᵥ T : ℝ) :
    gEq split d ρ u R Cᵥ T = fun v ↦
      match split with
      | .totalEnergy =>
          (specificNonTransEnergy d R Cᵥ T + (1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v
      | .internalNonTranslational => specificNonTransEnergy d R Cᵥ T * fEq d ρ u R T v := by
  ext v
  cases split
  · exact gEq_totalEnergy d ρ u R Cᵥ T v
  · exact gEq_internalNonTranslational d ρ u R Cᵥ T v

/-- Energy integrand associated with a pair `(f, g)` under split `I` or `II`. -/
def energyIntegrand {d : ℕ} (split : EnergySplit) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  match split with
  | .totalEnergy => g v
  | .internalNonTranslational => g v + (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v

@[simp, grind =]
theorem energyIntegrand_totalEnergy {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    energyIntegrand .totalEnergy f g v = g v :=
  energyIntegrand.eq_1 f g v

@[simp, grind =]
theorem energyIntegrand_internalNonTranslational {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    energyIntegrand .internalNonTranslational f g v = g v + (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v :=
  energyIntegrand.eq_2 f g v

theorem energyIntegrand_def {d : ℕ} (split : EnergySplit)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    energyIntegrand split f g = fun v ↦
      match split with
      | .totalEnergy => g v
      | .internalNonTranslational => g v + (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v := by
  ext v
  cases split
  · exact energyIntegrand_totalEnergy f g v
  · exact energyIntegrand_internalNonTranslational f g v

theorem energyIntegrand_eq_of_split {d : ℕ} (split : EnergySplit) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (R Cᵥ T : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    energyIntegrand split (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T) v =
      (specificNonTransEnergy d R Cᵥ T + (1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v := by
  cases split
  · rw [energyIntegrand_totalEnergy, gEq_totalEnergy]
  · rw [energyIntegrand_internalNonTranslational, gEq_internalNonTranslational]; ring

/-- Consistency of the second equilibrium distribution `g^{eq}` with the volumetric
non-translational internal energy `U^{ntr}` (`\label{energy_eq_1}`, `_main.tex:466, 487, 492`):
for `ρ ≠ 0`, `U^{ntr} / ρ` coincides with the specific non-translational internal energy `u'`. -/
theorem gEq_eq_nonTransInternalEnergy_div_rho {d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) (R Cᵥ T : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    gEq .internalNonTranslational d ρ u R Cᵥ T v =
      (nonTransInternalEnergy d ρ R Cᵥ T / ρ) * fEq d ρ u R T v ∧
    gEq .totalEnergy d ρ u R Cᵥ T v =
      (nonTransInternalEnergy d ρ R Cᵥ T / ρ + ‖v‖ ^ 2 / 2) * fEq d ρ u R T v := by
  have hspec : nonTransInternalEnergy d ρ R Cᵥ T / ρ = specificNonTransEnergy d R Cᵥ T := by
    rw [nonTransInternalEnergy_eq_mul_specific, mul_div_cancel_left₀ _ hρ]
  rw [hspec, gEq_internalNonTranslational, gEq_totalEnergy]
  exact ⟨rfl, by ring⟩

/-- Monatomic dilute-gas limit of `g^{eq}` (`Cᵥ = d * R / 2`, `_main.tex:218, 381`):
under split `II` the secondary equilibrium vanishes identically (`g^{eq} = 0`), while under
split `I` it carries only the translational kinetic energy `(‖v‖² / 2) * f^{eq}`. -/
theorem gEq_monatomic {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (R T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    gEq .internalNonTranslational d ρ u R ((d : ℝ) * R / 2) T v = 0 ∧
    gEq .totalEnergy d ρ u R ((d : ℝ) * R / 2) T v =
      (‖v‖ ^ 2 / 2) * fEq d ρ u R T v := by
  rw [gEq_internalNonTranslational, gEq_totalEnergy, specificNonTransEnergy_monatomic, zero_mul,
    zero_add]
  exact ⟨rfl, by ring⟩

/-- Monatomic dilute-gas limit of `g^{eq}` for any `Cᵥ = d * R / 2` (`_main.tex:381`). -/
theorem gEq_of_monatomic {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R Cᵥ T : ℝ}
    (hCᵥ : Cᵥ = (d : ℝ) * R / 2) (v : EuclideanSpace ℝ (Fin d)) :
    gEq .internalNonTranslational d ρ u R Cᵥ T v = 0 ∧
    gEq .totalEnergy d ρ u R Cᵥ T v = (‖v‖ ^ 2 / 2) * fEq d ρ u R T v := by
  subst hCᵥ; exact gEq_monatomic ρ u R T v

/-- Energy flux integrand associated with a pair `(f, g)` under split `I` or `II`. -/
def energyFluxIntegrand {d : ℕ} (split : EnergySplit) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  energyIntegrand split f g v • v

theorem energyFluxIntegrand_def {d : ℕ} (split : EnergySplit)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    energyFluxIntegrand split f g = fun v ↦ energyIntegrand split f g v • v :=
  funext fun v ↦ energyFluxIntegrand.eq_1 split f g v

@[simp, grind =]
theorem energyFluxIntegrand_apply {d : ℕ} (split : EnergySplit)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    energyFluxIntegrand split f g v = energyIntegrand split f g v • v :=
  energyFluxIntegrand.eq_1 split f g v

/-! ### 3. Quasi-equilibrium BGK collision operator and H-theorem -/

/-- Two-step quasi-equilibrium BGK collision operator
`(1 / τ₁) * (f* - f) + (1 / τ₂) * (f^{eq} - f*)`. -/
def qeCollisionOp {d : ℕ} (τ₁ τ₂ : ℝ) (fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / τ₁) * (fStar v - f v) + (1 / τ₂) * (fEquil v - fStar v)

theorem qeCollisionOp_def {d : ℕ} (τ₁ τ₂ : ℝ) (fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ) :
    qeCollisionOp τ₁ τ₂ fEquil fStar f = fun v ↦
      (1 / τ₁) * (fStar v - f v) + (1 / τ₂) * (fEquil v - fStar v) :=
  funext fun v ↦ qeCollisionOp.eq_1 τ₁ τ₂ fEquil fStar f v

@[simp, grind =]
theorem qeCollisionOp_apply {d : ℕ} (τ₁ τ₂ : ℝ)
    (fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    qeCollisionOp τ₁ τ₂ fEquil fStar f v =
      (1 / τ₁) * (fStar v - f v) + (1 / τ₂) * (fEquil v - fStar v) :=
  qeCollisionOp.eq_1 τ₁ τ₂ fEquil fStar f v

/-- Equivalent single-plus-QE splitting form of the generalized BGK collision operator:
`(1 / τ₁) * (f^{eq} - f) + (1 / τ₁ - 1 / τ₂) * (f* - f^{eq})`. -/
def qeCollisionOpAlt {d : ℕ} (τ₁ τ₂ : ℝ) (fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / τ₁) * (fEquil v - f v) + (1 / τ₁ - 1 / τ₂) * (fStar v - fEquil v)

theorem qeCollisionOpAlt_def {d : ℕ} (τ₁ τ₂ : ℝ)
    (fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ) :
    qeCollisionOpAlt τ₁ τ₂ fEquil fStar f = fun v ↦
      (1 / τ₁) * (fEquil v - f v) + (1 / τ₁ - 1 / τ₂) * (fStar v - fEquil v) :=
  funext fun v ↦ qeCollisionOpAlt.eq_1 τ₁ τ₂ fEquil fStar f v

@[simp, grind =]
theorem qeCollisionOpAlt_apply {d : ℕ} (τ₁ τ₂ : ℝ)
    (fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    qeCollisionOpAlt τ₁ τ₂ fEquil fStar f v =
      (1 / τ₁) * (fEquil v - f v) + (1 / τ₁ - 1 / τ₂) * (fStar v - fEquil v) :=
  qeCollisionOpAlt.eq_1 τ₁ τ₂ fEquil fStar f v

/-- Exact algebraic equivalence between the serial QE form and the BGK-perturbation form. -/
theorem qeCollisionOp_eq_alt {d : ℕ} (τ₁ τ₂ : ℝ)
    (fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ) :
    qeCollisionOp τ₁ τ₂ fEquil fStar f = qeCollisionOpAlt τ₁ τ₂ fEquil fStar f := by
  ext v; rw [qeCollisionOp_apply, qeCollisionOpAlt_apply]; ring

/-- At `Pr = 1` (either `τ₁ = τ₂` or `f* = f^{eq}`), the QE collision operator reduces to the
standard BGK collision operator with relaxation time `τ₁`. -/
theorem qeCollisionOp_eq_bgk_of_tau_eq {d : ℕ} (τ : ℝ)
    (fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    qeCollisionOp τ τ fEquil fStar f v = (1 / τ) * (fEquil v - f v) := by
  rw [qeCollisionOp_apply]; ring

theorem qeCollisionOp_eq_bgk_of_star_eq {d : ℕ} (τ₁ τ₂ : ℝ)
    (fEquil f : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    qeCollisionOp τ₁ τ₂ fEquil fEquil f v = (1 / τ₁) * (fEquil v - f v) := by
  rw [qeCollisionOp_apply, sub_self, mul_zero, add_zero]

/-- Parallel two-relaxation-time quasi-equilibrium BGK collision operator
`-(1 / θ) * (f - f*) - (1 / τ₂) * (f - f^{eq})` (`\label{eq:Qstar1}`, `_main.tex:335`). -/
def qeCollisionOpParallel {d : ℕ} (θ τ₂ : ℝ) (fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / θ) * (f v - fStar v) - (1 / τ₂) * (f v - fEquil v)

theorem qeCollisionOpParallel_def {d : ℕ} (θ τ₂ : ℝ)
    (fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ) :
    qeCollisionOpParallel θ τ₂ fEquil fStar f = fun v ↦
      -(1 / θ) * (f v - fStar v) - (1 / τ₂) * (f v - fEquil v) :=
  funext fun v ↦ qeCollisionOpParallel.eq_1 θ τ₂ fEquil fStar f v

@[simp, grind =]
theorem qeCollisionOpParallel_apply {d : ℕ} (θ τ₂ : ℝ)
    (fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    qeCollisionOpParallel θ τ₂ fEquil fStar f v =
      -(1 / θ) * (f v - fStar v) - (1 / τ₂) * (f v - fEquil v) :=
  qeCollisionOpParallel.eq_1 θ τ₂ fEquil fStar f v

/-- Effective fast-to-intermediate relaxation time `θ = τ₁ * τ₂ / (τ₂ - τ₁)` in the parallel
QE-BGK form (`\label{eq:taueff}`, `_main.tex:341`). -/
def effectiveRelaxTime (τ₁ τ₂ : ℝ) : ℝ :=
  τ₁ * τ₂ / (τ₂ - τ₁)

theorem effectiveRelaxTime_def (τ₁ τ₂ : ℝ) :
    effectiveRelaxTime τ₁ τ₂ = τ₁ * τ₂ / (τ₂ - τ₁) :=
  effectiveRelaxTime.eq_1 τ₁ τ₂

/-- Positivity of the effective relaxation time `θ > 0` under `0 < τ₁ < τ₂`
(`\label{eq:taueff}`, `_main.tex:341-347`). -/
theorem effectiveRelaxTime_pos {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    0 < effectiveRelaxTime τ₁ τ₂ := by
  rw [effectiveRelaxTime_def]
  have hτ₂ : 0 < τ₂ := lt_trans hτ₁ hτ
  exact div_pos (mul_pos hτ₁ hτ₂) (sub_pos.mpr hτ)

/-- Inverse effective relaxation rate `1 / θ = 1 / τ₁ - 1 / τ₂` for nonzero distinct
relaxation times `τ₁ ≠ τ₂` (`\label{eq:Qstar1}`, `_main.tex:335, 341`). -/
theorem inv_effectiveRelaxTime {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hne : τ₁ ≠ τ₂) :
    1 / effectiveRelaxTime τ₁ τ₂ = 1 / τ₁ - 1 / τ₂ := by
  rw [effectiveRelaxTime_def]
  have hsub : τ₂ - τ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hτ₁, hτ₂, hsub]

/-- Exact equivalence between the serial QE-BGK collision operator `\label{eq:Qstar}` and its
parallel representation `\label{eq:Qstar1}` when `1 / θ = 1 / τ₁ - 1 / τ₂`
(`_main.tex:333-342`). -/
theorem qeCollisionOp_eq_parallel_of_inv_eq {d : ℕ} {τ₁ τ₂ θ : ℝ}
    (hθ : 1 / θ = 1 / τ₁ - 1 / τ₂) (fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ) :
    qeCollisionOp τ₁ τ₂ fEquil fStar f = qeCollisionOpParallel θ τ₂ fEquil fStar f := by
  ext v
  rw [qeCollisionOp_apply, qeCollisionOpParallel_apply, hθ]
  ring

/-- Exact equivalence between the serial QE-BGK collision operator and the parallel form with
effective relaxation time `effectiveRelaxTime τ₁ τ₂` (`\label{eq:Qstar1}`,
`_main.tex:335-342`). -/
theorem qeCollisionOp_eq_parallel {d : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0)
    (hne : τ₁ ≠ τ₂) (fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ) :
    qeCollisionOp τ₁ τ₂ fEquil fStar f =
      qeCollisionOpParallel (effectiveRelaxTime τ₁ τ₂) τ₂ fEquil fStar f :=
  qeCollisionOp_eq_parallel_of_inv_eq (inv_effectiveRelaxTime hτ₁ hτ₂ hne) fEquil fStar f

/-- Continuous Boltzmann $H$-functional `H(f) = ∫ v, f(v) * log(f(v))`
(`\label{eq:H-function}`, `_main.tex:226`). -/
def boltzmannH {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ v, f v * Real.log (f v)

theorem boltzmannH_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    boltzmannH f = ∫ v, f v * Real.log (f v) := boltzmannH.eq_1 f

/-- Equilibrium thermodynamic entropy `s = -k_B * H(f^{eq})` (`_main.tex:247`). -/
def thermodynamicEntropy {d : ℕ} (kB : ℝ) (fEquil : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  -kB * boltzmannH fEquil

theorem thermodynamicEntropy_def {d : ℕ} (kB : ℝ) (fEquil : EuclideanSpace ℝ (Fin d) → ℝ) :
    thermodynamicEntropy kB fEquil = -kB * boltzmannH fEquil :=
  thermodynamicEntropy.eq_1 kB fEquil

@[simp, grind =]
theorem thermodynamicEntropy_apply {d : ℕ} (kB : ℝ) (fEquil : EuclideanSpace ℝ (Fin d) → ℝ) :
    thermodynamicEntropy kB fEquil = -kB * boltzmannH fEquil :=
  thermodynamicEntropy.eq_1 kB fEquil

/-- Decreasing Boltzmann $H$-functional yields non-decreasing thermodynamic entropy for `k_B ≥ 0`
(`_main.tex:247-249`). -/
theorem thermodynamicEntropy_le_of_h_le {d : ℕ} {kB : ℝ} (hkB : 0 ≤ kB)
    {fEquil f : EuclideanSpace ℝ (Fin d) → ℝ} (hH : boltzmannH fEquil ≤ boltzmannH f) :
    thermodynamicEntropy kB f ≤ thermodynamicEntropy kB fEquil := by
  rw [thermodynamicEntropy_apply, thermodynamicEntropy_apply]
  nlinarith

private lemma mul_log_sub_add_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - a + b := by
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hmul : a * Real.log (b / a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left hlog ha.le
  have hdiv : Real.log (b / a) = -Real.log (a / b) := by
    rw [← inv_div a b, Real.log_inv]
  have hba : a * (b / a - 1) = b - a := by field_simp [ha.ne']
  rw [hdiv, hba] at hmul
  linarith

private lemma mul_log_sub_mul_log_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * (1 + Real.log b) ≤ a * Real.log a - b * Real.log b := by
  have h := mul_log_sub_add_nonneg ha hb
  rw [Real.log_div ha.ne' hb.ne'] at h
  linarith

/-- **Gibbs' $H$-minimization theorem**: among positive velocity distributions having the same
mass density, momentum, and translational energy as `fEq d ρ u R T`, `fEq` minimizes
`boltzmannH`. -/
theorem gibbs_h_minimization {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin d))
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ v, 0 < f v) (hf_int : Integrable f)
    (hvf_int : Integrable (fun v ↦ f v • v)) (hv2f_int : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog_int : Integrable (fun v ↦ f v * Real.log (f v)))
    (hEqlog_int : Integrable (fun v ↦ fEq d ρ u R T v * Real.log (fEq d ρ u R T v)))
    (hmass : ∫ v, f v = ρ) (hmom : ∫ v, f v • v = ρ • u)
    (henergy : ∫ v, ‖v‖ ^ 2 * f v = ρ * (‖u‖ ^ 2 + (d : ℝ) * (R * T))) :
    boltzmannH (fEq d ρ u R T) ≤ boltzmannH f := by
  have hθ : 0 < R * T := mul_pos hR hT
  let θ := R * T
  let c₀ : ℝ := Real.log (ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)) - ‖u‖ ^ 2 / (2 * θ)
  let c₁ : EuclideanSpace ℝ (Fin d) := θ⁻¹ • u
  let c₂ : ℝ := (2 * θ)⁻¹
  have hlogEq : ∀ v, Real.log (fEq d ρ u R T v) = c₀ + ⟪v, c₁⟫_ℝ - c₂ * ‖v‖ ^ 2 :=
    fun v ↦ by rw [fEq_apply]; exact KineticTransport.log_maxwellian_eq d hρ u hθ v
  have hfeq_int : Integrable (fEq d ρ u R T) := by
    rw [fEq_def]; exact KineticTransport.integrable_maxwellian d ρ u hθ
  have hvfeq_int : Integrable (fun v ↦ fEq d ρ u R T v • v) := by
    simp_rw [fEq_apply]; exact KineticTransport.integrable_smul_maxwellian d ρ u hθ
  have hv2feq_int : Integrable (fun v ↦ ‖v‖ ^ 2 * fEq d ρ u R T v) := by
    simp_rw [fEq_apply]; exact KineticTransport.integrable_norm_sq_mul_maxwellian d ρ u hθ
  have hsplit : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ),
      (fun v ↦ g v * Real.log (fEq d ρ u R T v)) = fun v ↦
        (c₀ * g v + (innerSL ℝ c₁) (g v • v)) - c₂ * (‖v‖ ^ 2 * g v) := by
    intro g; ext v; rw [hlogEq v, innerSL_apply_apply]
    simp_rw [real_inner_smul_right, real_inner_comm c₁ v]; ring
  have hf_logEq_int : Integrable (fun v ↦ f v * Real.log (fEq d ρ u R T v)) := by
    rw [hsplit f]
    exact ((hf_int.const_mul c₀).add ((innerSL ℝ c₁).integrable_comp hvf_int)).sub
      (hv2f_int.const_mul c₂)
  have hf_logEq_val : ∫ v, f v * Real.log (fEq d ρ u R T v) =
      ∫ v, fEq d ρ u R T v * Real.log (fEq d ρ u R T v) := by
    have eval_int : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ),
        Integrable g → Integrable (fun v ↦ g v • v) → Integrable (fun v ↦ ‖v‖ ^ 2 * g v) →
        ∫ v, g v * Real.log (fEq d ρ u R T v) =
          c₀ * (∫ v, g v) + (innerSL ℝ c₁) (∫ v, g v • v) - c₂ * (∫ v, ‖v‖ ^ 2 * g v) := by
      intro g hg hgv hgv2
      have ha : Integrable (fun v ↦ c₀ * g v) := hg.const_mul c₀
      have hb : Integrable (fun v ↦ (innerSL ℝ c₁) (g v • v)) :=
        (innerSL ℝ c₁).integrable_comp hgv
      have hc : Integrable (fun v ↦ c₂ * (‖v‖ ^ 2 * g v)) := hgv2.const_mul c₂
      have hab : Integrable (fun v ↦ c₀ * g v + (innerSL ℝ c₁) (g v • v)) := ha.add hb
      rw [hsplit g]
      rw [show (∫ v, c₀ * g v + (innerSL ℝ c₁) (g v • v) - c₂ * (‖v‖ ^ 2 * g v)) =
        (∫ v, c₀ * g v + (innerSL ℝ c₁) (g v • v)) - ∫ v, c₂ * (‖v‖ ^ 2 * g v)
        from integral_sub hab hc]
      rw [show (∫ v, c₀ * g v + (innerSL ℝ c₁) (g v • v)) =
        (∫ v, c₀ * g v) + ∫ v, (innerSL ℝ c₁) (g v • v) from integral_add ha hb,
        integral_const_mul, (innerSL ℝ c₁).integral_comp_comm hgv, integral_const_mul]
    rw [eval_int f hf_int hvf_int hv2f_int, eval_int (fEq d ρ u R T) hfeq_int hvfeq_int hv2feq_int,
      hmass, hmom, henergy]
    simp_rw [fEq_apply]
    rw [KineticTransport.integral_maxwellian d ρ u hθ,
      KineticTransport.integral_smul_maxwellian d ρ u hθ,
      KineticTransport.integral_norm_sq_mul_maxwellian d ρ u hθ]
  have hdiff_pt : ∀ v, (f v - fEq d ρ u R T v) * (1 + Real.log (fEq d ρ u R T v)) ≤
      f v * Real.log (f v) - fEq d ρ u R T v * Real.log (fEq d ρ u R T v) := fun v ↦ by
    rw [fEq_apply]
    exact mul_log_sub_mul_log_ge (hf_pos v) (KineticTransport.maxwellian_pos d hρ u hθ v)
  have hrew : (fun v ↦ (f v - fEq d ρ u R T v) * (1 + Real.log (fEq d ρ u R T v))) = fun v ↦
      (f v - fEq d ρ u R T v) +
        (f v * Real.log (fEq d ρ u R T v) - fEq d ρ u R T v * Real.log (fEq d ρ u R T v)) := by
    ext v; ring
  have hint_lhs : Integrable (fun v ↦
      (f v - fEq d ρ u R T v) * (1 + Real.log (fEq d ρ u R T v))) := by
    rw [hrew]; exact (hf_int.sub hfeq_int).add (hf_logEq_int.sub hEqlog_int)
  have hle : ∫ v, (f v - fEq d ρ u R T v) * (1 + Real.log (fEq d ρ u R T v)) ≤
      (∫ v, f v * Real.log (f v)) - ∫ v, fEq d ρ u R T v * Real.log (fEq d ρ u R T v) := by
    have h0 := integral_mono hint_lhs (hflog_int.sub hEqlog_int) hdiff_pt
    rwa [show (∫ x, ((fun v ↦ f v * Real.log (f v)) -
        fun v ↦ fEq d ρ u R T v * Real.log (fEq d ρ u R T v)) x) =
      (∫ v, f v * Real.log (f v)) - ∫ v, fEq d ρ u R T v * Real.log (fEq d ρ u R T v)
      from integral_sub hflog_int hEqlog_int] at h0
  have hlhs_zero : ∫ v, (f v - fEq d ρ u R T v) * (1 + Real.log (fEq d ρ u R T v)) = 0 := by
    rw [hrew]
    have h_a : Integrable (fun v ↦ f v - fEq d ρ u R T v) := hf_int.sub hfeq_int
    have h_b : Integrable (fun v ↦ f v * Real.log (fEq d ρ u R T v) -
        fEq d ρ u R T v * Real.log (fEq d ρ u R T v)) := hf_logEq_int.sub hEqlog_int
    rw [show (∫ v, f v - fEq d ρ u R T v +
        (f v * Real.log (fEq d ρ u R T v) - fEq d ρ u R T v * Real.log (fEq d ρ u R T v))) =
        (∫ v, f v - fEq d ρ u R T v) +
        (∫ v, f v * Real.log (fEq d ρ u R T v) - fEq d ρ u R T v * Real.log (fEq d ρ u R T v))
      from integral_add h_a h_b]
    rw [show (∫ v, f v - fEq d ρ u R T v) = (∫ v, f v) - ∫ v, fEq d ρ u R T v
      from integral_sub hf_int hfeq_int]
    rw [show (∫ v, f v * Real.log (fEq d ρ u R T v) -
        fEq d ρ u R T v * Real.log (fEq d ρ u R T v)) =
        (∫ v, f v * Real.log (fEq d ρ u R T v)) -
        ∫ v, fEq d ρ u R T v * Real.log (fEq d ρ u R T v)
      from integral_sub hf_logEq_int hEqlog_int]
    rw [hmass, fEq_def, KineticTransport.integral_maxwellian d ρ u hθ, ← fEq_def,
      hf_logEq_val, sub_self, sub_self, add_zero]
  rw [hlhs_zero, sub_nonneg] at hle
  rw [boltzmannH_def, boltzmannH_def]
  exact hle

private lemma integrable_fin_sum {d n : ℕ} (F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ i, Integrable (F i)) : Integrable (fun v ↦ ∑ i, F i v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hF 0).add (ih (fun i ↦ F i.succ) (fun i ↦ hF i.succ))

private lemma integral_fin_sum {d n : ℕ} (F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ i, Integrable (F i)) : ∫ v, ∑ i, F i v = ∑ i, ∫ v, F i v := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Fin.sum_univ_succ]
    rw [integral_add (hF 0) (integrable_fin_sum _ fun i ↦ hF i.succ),
      ih (fun i ↦ F i.succ) (fun i ↦ hF i.succ)]

private lemma mul_log_sub_add_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (a / b) - a + b = 0 ↔ a = b := by
  constructor
  · intro h
    by_contra hne
    have hba_pos : 0 < b / a := div_pos hb ha
    have hba_ne : b / a ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq ha.ne').mp h1).symm
    have hlog_ne : Real.log (b / a) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hba_pos hba_ne
    have hlt := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log hba_pos] at hlt
    have hmul : a * Real.log (b / a) < a * (b / a - 1) :=
      mul_lt_mul_of_pos_left (by linarith) ha
    have hdiv : Real.log (b / a) = -Real.log (a / b) := by
      rw [← inv_div a b, Real.log_inv]
    have hba : a * (b / a - 1) = b - a := by field_simp [ha.ne']
    rw [hdiv, hba] at hmul
    linarith
  · rintro rfl
    rw [div_self ha.ne', Real.log_one]
    ring

private lemma gibbs_pt_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a * Real.log a - b * Real.log b - (a - b) * (1 + Real.log b) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp; linarith
  · have h := mul_log_sub_add_nonneg ha_pos hb
    rw [Real.log_div ha_pos.ne' hb.ne'] at h
    linarith

private lemma gibbs_pt_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log a - b * Real.log b - (a - b) * (1 + Real.log b) = 0 ↔ a = b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_mul, zero_sub, neg_mul, sub_neg_eq_add]
    constructor <;> intro h <;> linarith
  · have hrew : a * Real.log a - b * Real.log b - (a - b) * (1 + Real.log b) =
        a * Real.log (a / b) - a + b := by
      rw [Real.log_div ha_pos.ne' hb.ne']; ring
    rw [hrew]
    exact mul_log_sub_add_eq_zero_iff ha_pos hb

/-- Orthogonality of a log-exponential quasi-equilibrium state `f*` (`\label{eq:lnfstar}`,
`_main.tex:302`) to any difference `f* - f` matching the conserved moments `M` and
quasi-conserved moments `N` (`_main.tex:308-315`). -/
theorem integral_log_mul_sub_eq_zero_of_expFamily {d k m : ℕ}
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin k → ℝ} {beta : Fin m → ℝ} {fStar f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfs_log : ∀ v, Real.log (fStar v) = ∑ i, lam i * M i v + ∑ j, beta j * N j v)
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar v))
    (hM_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fStar v)
    (hN_eq : ∀ j, ∫ v, N j v * f v = ∫ v, N j v * fStar v) :
    Integrable (fun v ↦ (fStar v - f v) * Real.log (fStar v)) ∧
    ∫ v, (fStar v - f v) * Real.log (fStar v) = 0 := by
  let fM : Fin k → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i v ↦ lam i * (M i v * fStar v - M i v * f v)
  let fN : Fin m → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j v ↦ beta j * (N j v * fStar v - N j v * f v)
  have hfM : ∀ i, Integrable (fM i) := fun i ↦ ((hfsM_int i).sub (hfM_int i)).const_mul _
  have hfN : ∀ j, Integrable (fN j) := fun j ↦ ((hfsN_int j).sub (hfN_int j)).const_mul _
  have hrew : (fun v ↦ (fStar v - f v) * Real.log (fStar v)) =
      fun v ↦ ∑ i, fM i v + ∑ j, fN j v := by
    ext v
    rw [hfs_log v, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by dsimp [fM]; ring
    · exact Finset.sum_congr rfl fun j _ ↦ by dsimp [fN]; ring
  rw [hrew]
  refine ⟨(integrable_fin_sum fM hfM).add (integrable_fin_sum fN hfN), ?_⟩
  rw [integral_add (integrable_fin_sum fM hfM) (integrable_fin_sum fN hfN),
    integral_fin_sum fM hfM, integral_fin_sum fN hfN]
  have hM0 : ∑ i, ∫ v, fM i v = 0 := Finset.sum_eq_zero fun i _ ↦ by
    dsimp [fM]; rw [integral_const_mul, integral_sub (hfsM_int i) (hfM_int i), hM_eq i]; simp
  have hN0 : ∑ j, ∫ v, fN j v = 0 := Finset.sum_eq_zero fun j _ ↦ by
    dsimp [fN]; rw [integral_const_mul, integral_sub (hfsN_int j) (hfN_int j), hN_eq j]; simp
  rw [hM0, hN0, add_zero]

private lemma qedf_gibbs_diff_integral {d k m : ℕ}
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin k → ℝ} {beta : Fin m → ℝ}
    {fStar f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ᵐ v, 0 ≤ f v) (hfs_pos : ∀ v, 0 < fStar v)
    (hfs_log : ∀ v, Real.log (fStar v) = ∑ i, lam i * M i v + ∑ j, beta j * N j v)
    (hf_int : Integrable f) (hfs_int : Integrable fStar)
    (hflog_int : Integrable (fun v ↦ f v * Real.log (f v)))
    (hfslog_int : Integrable (fun v ↦ fStar v * Real.log (fStar v)))
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar v))
    (hmass : ∫ v, f v = ∫ v, fStar v)
    (hM_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fStar v)
    (hN_eq : ∀ j, ∫ v, N j v * f v = ∫ v, N j v * fStar v) :
    let D : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
      f v * Real.log (f v) - fStar v * Real.log (fStar v) -
        (f v - fStar v) * (1 + Real.log (fStar v))
    Integrable D ∧ (0 ≤ᵐ[volume] D) ∧ ∫ v, D v = boltzmannH f - boltzmannH fStar := by
  intro D
  obtain ⟨horth_int, horth_val⟩ := integral_log_mul_sub_eq_zero_of_expFamily hfs_log
    hfM_int hfsM_int hfN_int hfsN_int hM_eq hN_eq
  have hlin_eq : (fun v ↦ (f v - fStar v) * (1 + Real.log (fStar v))) =
      fun v ↦ (f v - fStar v) - (fStar v - f v) * Real.log (fStar v) := by
    ext v; ring
  have hlin_int : Integrable (fun v ↦ (f v - fStar v) * (1 + Real.log (fStar v))) := by
    rw [hlin_eq]; exact (hf_int.sub hfs_int).sub horth_int
  have hlin_zero : ∫ v, (f v - fStar v) * (1 + Real.log (fStar v)) = 0 := by
    rw [hlin_eq]
    rw [show (∫ v, (f v - fStar v) - (fStar v - f v) * Real.log (fStar v)) =
        (∫ v, f v - fStar v) - ∫ v, (fStar v - f v) * Real.log (fStar v)
      from integral_sub (hf_int.sub hfs_int) horth_int]
    rw [show (∫ v, f v - fStar v) = (∫ v, f v) - ∫ v, fStar v
      from integral_sub hf_int hfs_int]
    rw [hmass, sub_self, horth_val, sub_zero]
  have hD_int : Integrable D := (hflog_int.sub hfslog_int).sub hlin_int
  have hD_nonneg : 0 ≤ᵐ[volume] D :=
    hf_nonneg.mono fun v hv ↦ gibbs_pt_nonneg hv (hfs_pos v)
  have hD_val : ∫ v, D v = boltzmannH f - boltzmannH fStar := by
    rw [show (∫ v, D v) = (∫ v, f v * Real.log (f v) - fStar v * Real.log (fStar v)) -
        ∫ v, (f v - fStar v) * (1 + Real.log (fStar v))
      from integral_sub (hflog_int.sub hfslog_int) hlin_int]
    rw [show (∫ v, f v * Real.log (f v) - fStar v * Real.log (fStar v)) =
        (∫ v, f v * Real.log (f v)) - ∫ v, fStar v * Real.log (fStar v)
      from integral_sub hflog_int hfslog_int]
    rw [hlin_zero, sub_zero, boltzmannH_def, boltzmannH_def]
  exact ⟨hD_int, hD_nonneg, hD_val⟩

/-- **General QEDF $H$-minimization** (`\label{eq:QEsingleArgmin}`,
`_main.tex:297-306`): any quasi-equilibrium distribution `f*` in the exponential family spanned
by conserved moments `M` and quasi-conserved moments `N` minimizes `boltzmannH` among all a.e.
nonnegative distributions sharing mass, `M`, and `N` with `f*`. -/
theorem qedf_h_minimization {d k m : ℕ}
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin k → ℝ} {beta : Fin m → ℝ} {fStar f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ᵐ v, 0 ≤ f v) (hfs_pos : ∀ v, 0 < fStar v)
    (hfs_log : ∀ v, Real.log (fStar v) = ∑ i, lam i * M i v + ∑ j, beta j * N j v)
    (hf_int : Integrable f) (hfs_int : Integrable fStar)
    (hflog_int : Integrable (fun v ↦ f v * Real.log (f v)))
    (hfslog_int : Integrable (fun v ↦ fStar v * Real.log (fStar v)))
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar v))
    (hmass : ∫ v, f v = ∫ v, fStar v)
    (hM_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fStar v)
    (hN_eq : ∀ j, ∫ v, N j v * f v = ∫ v, N j v * fStar v) :
    boltzmannH fStar ≤ boltzmannH f := by
  obtain ⟨_, hD_nonneg, hD_val⟩ := qedf_gibbs_diff_integral hf_nonneg hfs_pos hfs_log
    hf_int hfs_int hflog_int hfslog_int hfM_int hfsM_int hfN_int hfsN_int hmass hM_eq hN_eq
  have hnonneg : 0 ≤ ∫ v, (f v * Real.log (f v) - fStar v * Real.log (fStar v) -
      (f v - fStar v) * (1 + Real.log (fStar v))) := integral_nonneg_of_ae hD_nonneg
  linarith

/-- Uniqueness of the QEDF $H$-minimizer (`_main.tex:306`): under the hypotheses of
`qedf_h_minimization`, `boltzmannH fStar = boltzmannH f` holds if and only if `f =ᵐ[volume] f*`.
-/
theorem qedf_h_minimization_eq_iff {d k m : ℕ}
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin k → ℝ} {beta : Fin m → ℝ} {fStar f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ᵐ v, 0 ≤ f v) (hfs_pos : ∀ v, 0 < fStar v)
    (hfs_log : ∀ v, Real.log (fStar v) = ∑ i, lam i * M i v + ∑ j, beta j * N j v)
    (hf_int : Integrable f) (hfs_int : Integrable fStar)
    (hflog_int : Integrable (fun v ↦ f v * Real.log (f v)))
    (hfslog_int : Integrable (fun v ↦ fStar v * Real.log (fStar v)))
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar v))
    (hmass : ∫ v, f v = ∫ v, fStar v)
    (hM_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fStar v)
    (hN_eq : ∀ j, ∫ v, N j v * f v = ∫ v, N j v * fStar v) :
    boltzmannH fStar = boltzmannH f ↔ f =ᵐ[volume] fStar := by
  obtain ⟨hD_int, hD_nonneg, hD_val⟩ := qedf_gibbs_diff_integral hf_nonneg hfs_pos hfs_log
    hf_int hfs_int hflog_int hfslog_int hfM_int hfsM_int hfN_int hfsN_int hmass hM_eq hN_eq
  constructor
  · intro heq
    have hD_zero : ∫ v, (f v * Real.log (f v) - fStar v * Real.log (fStar v) -
        (f v - fStar v) * (1 + Real.log (fStar v))) = 0 := by linarith
    have hD_ae : (fun v ↦ f v * Real.log (f v) - fStar v * Real.log (fStar v) -
        (f v - fStar v) * (1 + Real.log (fStar v))) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hD_nonneg hD_int).mp hD_zero
    exact (hf_nonneg.and hD_ae).mono fun v ⟨hv0, hDv⟩ ↦
      (gibbs_pt_eq_zero_iff hv0 (hfs_pos v)).mp hDv
  · intro hae
    rw [boltzmannH_def, boltzmannH_def]
    exact integral_congr_ae (hae.symm.mono fun v hv ↦ by simp [hv])

/-- **QEDF consistency with equilibrium** (`\label{eq:fstar(feq)=feq}`, `_main.tex:316-320`):
if a quasi-equilibrium exponential family `f*` in `(M, N)` matches an equilibrium exponential
family `f^{eq}` in `M` on both `M` and `N`, then `f* =ᵐ[volume] f^{eq}`. -/
theorem qedf_consistent_with_eq_ae {d k m : ℕ}
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lamEq lamStar : Fin k → ℝ} {beta : Fin m → ℝ}
    {fEquil fStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfe_pos : ∀ v, 0 < fEquil v) (hfs_pos : ∀ v, 0 < fStar v)
    (hfe_log : ∀ v, Real.log (fEquil v) = ∑ i, lamEq i * M i v)
    (hfs_log : ∀ v, Real.log (fStar v) = ∑ i, lamStar i * M i v + ∑ j, beta j * N j v)
    (hfeM_int : ∀ i, Integrable (fun v ↦ M i v * fEquil v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar v))
    (hfeN_int : ∀ j, Integrable (fun v ↦ N j v * fEquil v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar v))
    (hM_eq : ∀ i, ∫ v, M i v * fStar v = ∫ v, M i v * fEquil v)
    (hN_eq : ∀ j, ∫ v, N j v * fStar v = ∫ v, N j v * fEquil v) :
    fStar =ᵐ[volume] fEquil := by
  let fM : Fin k → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i v ↦ (lamStar i - lamEq i) * (M i v * fStar v - M i v * fEquil v)
  let fN : Fin m → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j v ↦ beta j * (N j v * fStar v - N j v * fEquil v)
  have hfM : ∀ i, Integrable (fM i) := fun i ↦ ((hfsM_int i).sub (hfeM_int i)).const_mul _
  have hfN : ∀ j, Integrable (fN j) := fun j ↦ ((hfsN_int j).sub (hfeN_int j)).const_mul _
  have hrew : (fun v ↦ -((fStar v - fEquil v) * Real.log (fEquil v / fStar v))) =
      fun v ↦ ∑ i, fM i v + ∑ j, fN j v := by
    ext v
    rw [Real.log_div (hfe_pos v).ne' (hfs_pos v).ne', hfe_log v, hfs_log v, neg_mul_eq_neg_mul]
    have hsplit : -(fStar v - fEquil v) *
        (∑ i, lamEq i * M i v - (∑ i, lamStar i * M i v + ∑ j, beta j * N j v)) =
        (fStar v - fEquil v) * ∑ i, (lamStar i - lamEq i) * M i v +
          (fStar v - fEquil v) * ∑ j, beta j * N j v := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hsplit, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by dsimp [fM]; ring
    · exact Finset.sum_congr rfl fun j _ ↦ by dsimp [fN]; ring
  have hG_int : Integrable (fun v ↦ -((fStar v - fEquil v) * Real.log (fEquil v / fStar v))) := by
    rw [hrew]; exact (integrable_fin_sum fM hfM).add (integrable_fin_sum fN hfN)
  have hG_nonneg :
      0 ≤ᵐ[volume] fun v ↦ -((fStar v - fEquil v) * Real.log (fEquil v / fStar v)) :=
    Eventually.of_forall fun v ↦
      neg_nonneg.mpr (KineticTransport.sub_mul_log_div_nonpos (hfs_pos v) (hfe_pos v))
  have hG_zero : ∫ v, -((fStar v - fEquil v) * Real.log (fEquil v / fStar v)) = 0 := by
    rw [hrew, integral_add (integrable_fin_sum fM hfM) (integrable_fin_sum fN hfN),
      integral_fin_sum fM hfM, integral_fin_sum fN hfN]
    have hM0 : ∑ i, ∫ v, fM i v = 0 := Finset.sum_eq_zero fun i _ ↦ by
      dsimp [fM]; rw [integral_const_mul, integral_sub (hfsM_int i) (hfeM_int i), hM_eq i]; simp
    have hN0 : ∑ j, ∫ v, fN j v = 0 := Finset.sum_eq_zero fun j _ ↦ by
      dsimp [fN]; rw [integral_const_mul, integral_sub (hfsN_int j) (hfeN_int j), hN_eq j]; simp
    rw [hM0, hN0, add_zero]
  have hG_ae : (fun v ↦ -((fStar v - fEquil v) * Real.log (fEquil v / fStar v))) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hG_nonneg hG_int).mp hG_zero
  exact hG_ae.mono fun v hv ↦
    (KineticTransport.sub_mul_log_div_eq_zero_iff (hfs_pos v) (hfe_pos v)).mp (neg_eq_zero.mp hv)

/-- Pointwise **QEDF consistency with equilibrium** (`\label{eq:fstar(feq)=feq}`,
`_main.tex:316-320`): under continuity of `f*` and `f^{eq}`, `f* = f^{eq}` everywhere. -/
theorem qedf_consistent_with_eq {d k m : ℕ}
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lamEq lamStar : Fin k → ℝ} {beta : Fin m → ℝ}
    {fEquil fStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfe_cont : Continuous fEquil) (hfs_cont : Continuous fStar)
    (hfe_pos : ∀ v, 0 < fEquil v) (hfs_pos : ∀ v, 0 < fStar v)
    (hfe_log : ∀ v, Real.log (fEquil v) = ∑ i, lamEq i * M i v)
    (hfs_log : ∀ v, Real.log (fStar v) = ∑ i, lamStar i * M i v + ∑ j, beta j * N j v)
    (hfeM_int : ∀ i, Integrable (fun v ↦ M i v * fEquil v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar v))
    (hfeN_int : ∀ j, Integrable (fun v ↦ N j v * fEquil v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar v))
    (hM_eq : ∀ i, ∫ v, M i v * fStar v = ∫ v, M i v * fEquil v)
    (hN_eq : ∀ j, ∫ v, N j v * fStar v = ∫ v, N j v * fEquil v) :
    fStar = fEquil :=
  (Continuous.ae_eq_iff_eq volume hfs_cont hfe_cont).mp
    (qedf_consistent_with_eq_ae hfe_pos hfs_pos hfe_log hfs_log
      hfeM_int hfsM_int hfeN_int hfsN_int hM_eq hN_eq)

/-- **$H$-hierarchy of equilibrium, quasi-equilibrium, and general states** (`_main.tex:252-269`,
`296-306`, `Fig.~\ref{fig:BGKandQEBGKs}`): `H(f^{eq}) ≤ H(f*) ≤ H(f)`. -/
theorem qedf_h_hierarchy {d k m : ℕ}
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lamEq lamStar : Fin k → ℝ} {beta : Fin m → ℝ}
    {fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ᵐ v, 0 ≤ f v) (hfs_pos : ∀ v, 0 < fStar v) (hfe_pos : ∀ v, 0 < fEquil v)
    (hfe_log : ∀ v, Real.log (fEquil v) = ∑ i, lamEq i * M i v)
    (hfs_log : ∀ v, Real.log (fStar v) = ∑ i, lamStar i * M i v + ∑ j, beta j * N j v)
    (hf_int : Integrable f) (hfs_int : Integrable fStar) (hfe_int : Integrable fEquil)
    (hflog_int : Integrable (fun v ↦ f v * Real.log (f v)))
    (hfslog_int : Integrable (fun v ↦ fStar v * Real.log (fStar v)))
    (hfelog_int : Integrable (fun v ↦ fEquil v * Real.log (fEquil v)))
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar v))
    (hfeM_int : ∀ i, Integrable (fun v ↦ M i v * fEquil v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar v))
    (hmass_fs : ∫ v, f v = ∫ v, fStar v) (hmass_se : ∫ v, fStar v = ∫ v, fEquil v)
    (hMs_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fStar v)
    (hMe_eq : ∀ i, ∫ v, M i v * fStar v = ∫ v, M i v * fEquil v)
    (hNs_eq : ∀ j, ∫ v, N j v * f v = ∫ v, N j v * fStar v) :
    boltzmannH fEquil ≤ boltzmannH fStar ∧ boltzmannH fStar ≤ boltzmannH f := by
  refine ⟨?_, qedf_h_minimization hf_nonneg hfs_pos hfs_log hf_int hfs_int hflog_int hfslog_int
    hfM_int hfsM_int hfN_int hfsN_int hmass_fs hMs_eq hNs_eq⟩
  refine qedf_h_minimization (M := M) (N := Fin.elim0) (lam := lamEq) (beta := Fin.elim0)
    (Eventually.of_forall fun v ↦ (hfs_pos v).le) hfe_pos (fun v ↦ by simp [hfe_log v])
    hfs_int hfe_int hfslog_int hfelog_int hfsM_int hfeM_int (fun j ↦ Fin.elim0 j)
    (fun j ↦ Fin.elim0 j) hmass_se hMe_eq (fun j ↦ Fin.elim0 j)

/-- $H$-hierarchy specialization to the Maxwell--Boltzmann equilibrium `fEq d ρ u R T`:
`H(f^{eq}) ≤ H(f*) ≤ H(f)`. -/
theorem qedf_h_hierarchy_fEq {d k m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin k → ℝ} {beta : Fin m → ℝ}
    {fStar f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ᵐ v, 0 ≤ f v) (hfs_pos : ∀ v, 0 < fStar v)
    (hfs_log : ∀ v, Real.log (fStar v) = ∑ i, lam i * M i v + ∑ j, beta j * N j v)
    (hf_int : Integrable f) (hfs_int : Integrable fStar)
    (hvfs_int : Integrable (fun v ↦ fStar v • v))
    (hv2fs_int : Integrable (fun v ↦ ‖v‖ ^ 2 * fStar v))
    (hflog_int : Integrable (fun v ↦ f v * Real.log (f v)))
    (hfslog_int : Integrable (fun v ↦ fStar v * Real.log (fStar v)))
    (hEqlog_int : Integrable (fun v ↦ fEq d ρ u R T v * Real.log (fEq d ρ u R T v)))
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar v))
    (hmass_fs : ∫ v, f v = ∫ v, fStar v)
    (hmass_se : ∫ v, fStar v = ρ)
    (hmom_se : ∫ v, fStar v • v = ρ • u)
    (henergy_se : ∫ v, ‖v‖ ^ 2 * fStar v = ρ * (‖u‖ ^ 2 + (d : ℝ) * (R * T)))
    (hMs_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fStar v)
    (hNs_eq : ∀ j, ∫ v, N j v * f v = ∫ v, N j v * fStar v) :
    boltzmannH (fEq d ρ u R T) ≤ boltzmannH fStar ∧ boltzmannH fStar ≤ boltzmannH f :=
  ⟨gibbs_h_minimization hρ u hR hT hfs_pos hfs_int hvfs_int hv2fs_int hfslog_int hEqlog_int
      hmass_se hmom_se henergy_se,
   qedf_h_minimization hf_nonneg hfs_pos hfs_log hf_int hfs_int hflog_int hfslog_int
      hfM_int hfsM_int hfN_int hfsN_int hmass_fs hMs_eq hNs_eq⟩

/-- **Quasi-equilibrium $H$-theorem**: under the relaxation hierarchy `0 < τ₁ ≤ τ₂`, when
`f*` and `f^{eq}` sit at the respective $H$-minimization attractors (so `f - f*` is orthogonal to
`log f*` and `f - f^{eq}` is orthogonal to `log f^{eq}`), the generalized QE-BGK entropy production
`∫ qeCollisionOp τ₁ τ₂ fEq fStar f * log f` is non-positive. -/
theorem qe_h_theorem_entropy_production {d : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂)
    {fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ v, 0 < f v) (hfs_pos : ∀ v, 0 < fStar v) (hfe_pos : ∀ v, 0 < fEquil v)
    (h1 : Integrable (fun v ↦ (fStar v - f v) * Real.log (f v)))
    (h2 : Integrable (fun v ↦ (fEquil v - f v) * Real.log (f v)))
    (h3 : Integrable (fun v ↦ (fStar v - f v) * Real.log (fStar v)))
    (h4 : Integrable (fun v ↦ (fEquil v - f v) * Real.log (fEquil v)))
    (h_orth_star : ∫ v, (fStar v - f v) * Real.log (fStar v) = 0)
    (h_orth_eq : ∫ v, (fEquil v - f v) * Real.log (fEquil v) = 0) :
    ∫ v, qeCollisionOp τ₁ τ₂ fEquil fStar f v * Real.log (f v) ≤ 0 := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  have hcoeff1 : 0 ≤ 1 / τ₁ - 1 / τ₂ := sub_nonneg.mpr (one_div_le_one_div_of_le hτ₁ hτ)
  have hcoeff2 : 0 ≤ 1 / τ₂ := one_div_nonneg.mpr hτ₂.le
  have hdecomp : (fun v ↦ qeCollisionOp τ₁ τ₂ fEquil fStar f v * Real.log (f v)) = fun v ↦
      (1 / τ₁ - 1 / τ₂) * ((fStar v - f v) * Real.log (f v)) +
        (1 / τ₂) * ((fEquil v - f v) * Real.log (f v)) := by
    ext v; rw [qeCollisionOp_apply]; ring
  rw [hdecomp, integral_add (h1.const_mul _) (h2.const_mul _),
    integral_const_mul, integral_const_mul]
  have hs_le : ∫ v, (fStar v - f v) * Real.log (f v) ≤ 0 := by
    have hpt : ∀ v, (fStar v - f v) * Real.log (f v) -
        (fStar v - f v) * Real.log (fStar v) ≤ 0 := fun v ↦ by
      have h : (fStar v - f v) * Real.log (f v) - (fStar v - f v) * Real.log (fStar v) =
          (fStar v - f v) * Real.log (f v / fStar v) := by
        rw [Real.log_div (hf_pos v).ne' (hfs_pos v).ne']; ring
      rw [h]; exact KineticTransport.sub_mul_log_div_nonpos (hfs_pos v) (hf_pos v)
    have hint : ∫ v, ((fStar v - f v) * Real.log (f v) -
        (fStar v - f v) * Real.log (fStar v)) ≤ 0 :=
      integral_nonpos_of_ae (Eventually.of_forall hpt)
    rw [integral_sub h1 h3, h_orth_star, sub_zero] at hint; exact hint
  have he_le : ∫ v, (fEquil v - f v) * Real.log (f v) ≤ 0 := by
    have hpt : ∀ v, (fEquil v - f v) * Real.log (f v) -
        (fEquil v - f v) * Real.log (fEquil v) ≤ 0 := fun v ↦ by
      have h : (fEquil v - f v) * Real.log (f v) - (fEquil v - f v) * Real.log (fEquil v) =
          (fEquil v - f v) * Real.log (f v / fEquil v) := by
        rw [Real.log_div (hf_pos v).ne' (hfe_pos v).ne']; ring
      rw [h]; exact KineticTransport.sub_mul_log_div_nonpos (hfe_pos v) (hf_pos v)
    have hint : ∫ v, ((fEquil v - f v) * Real.log (f v) -
        (fEquil v - f v) * Real.log (fEquil v)) ≤ 0 :=
      integral_nonpos_of_ae (Eventually.of_forall hpt)
    rw [integral_sub h2 h4, h_orth_eq, sub_zero] at hint; exact hint
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hcoeff1 hs_le)
    (mul_nonpos_of_nonneg_of_nonpos hcoeff2 he_le)

/-- Non-positivity of the relaxation entropy production channel `∫ (f* - f) * log f ≤ 0`
from the log-multiplier representation `\label{eq:lnfstar}` (`_main.tex:302, 353-360`). -/
theorem integral_sub_mul_log_nonpos_of_expFamily {d k m : ℕ}
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin k → ℝ} {beta : Fin m → ℝ}
    {fStar f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ v, 0 < f v) (hfs_pos : ∀ v, 0 < fStar v)
    (hfs_log : ∀ v, Real.log (fStar v) = ∑ i, lam i * M i v + ∑ j, beta j * N j v)
    (hlogf_int : Integrable (fun v ↦ (fStar v - f v) * Real.log (f v)))
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar v))
    (hM_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fStar v)
    (hN_eq : ∀ j, ∫ v, N j v * f v = ∫ v, N j v * fStar v) :
    ∫ v, (fStar v - f v) * Real.log (f v) ≤ 0 := by
  obtain ⟨h3, h_orth⟩ := integral_log_mul_sub_eq_zero_of_expFamily hfs_log
    hfM_int hfsM_int hfN_int hfsN_int hM_eq hN_eq
  have hpt : ∀ v, (fStar v - f v) * Real.log (f v) -
      (fStar v - f v) * Real.log (fStar v) ≤ 0 := fun v ↦ by
    have h : (fStar v - f v) * Real.log (f v) - (fStar v - f v) * Real.log (fStar v) =
        (fStar v - f v) * Real.log (f v / fStar v) := by
      rw [Real.log_div (hf_pos v).ne' (hfs_pos v).ne']; ring
    rw [h]; exact KineticTransport.sub_mul_log_div_nonpos (hfs_pos v) (hf_pos v)
  have hint : ∫ v, ((fStar v - f v) * Real.log (f v) -
      (fStar v - f v) * Real.log (fStar v)) ≤ 0 :=
    integral_nonpos_of_ae (Eventually.of_forall hpt)
  rw [integral_sub hlogf_int h3, h_orth, sub_zero] at hint
  exact hint

private lemma integral_log_mul_sub_eq_zero_of_M {d k : ℕ}
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin k → ℝ}
    {fEquil f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfe_log : ∀ v, Real.log (fEquil v) = ∑ i, lam i * M i v)
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f v))
    (hfeM_int : ∀ i, Integrable (fun v ↦ M i v * fEquil v))
    (hMe_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fEquil v) :
    Integrable (fun v ↦ (fEquil v - f v) * Real.log (fEquil v)) ∧
    ∫ v, (fEquil v - f v) * Real.log (fEquil v) = 0 :=
  integral_log_mul_sub_eq_zero_of_expFamily (N := Fin.elim0) (lam := lam) (beta := Fin.elim0)
    (fun v ↦ by simp [hfe_log v]) hfM_int hfeM_int (fun j ↦ Fin.elim0 j)
    (fun j ↦ Fin.elim0 j) hMe_eq (fun j ↦ Fin.elim0 j)

private lemma log_div_mul_sub_props {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ v, 0 < f v) (hg_pos : ∀ v, 0 < g v)
    (hlogf_int : Integrable (fun v ↦ (g v - f v) * Real.log (f v)))
    (hlogg_int : Integrable (fun v ↦ (g v - f v) * Real.log (g v)))
    (h_orth : ∫ v, (g v - f v) * Real.log (g v) = 0) :
    Integrable (fun v ↦ Real.log (f v / g v) * (f v - g v)) ∧
    (0 ≤ᵐ[volume] fun v ↦ Real.log (f v / g v) * (f v - g v)) ∧
    ∫ v, (g v - f v) * Real.log (f v) =
      -∫ v, Real.log (f v / g v) * (f v - g v) := by
  have hrew : (fun v ↦ Real.log (f v / g v) * (f v - g v)) = fun v ↦
      (g v - f v) * Real.log (g v) - (g v - f v) * Real.log (f v) := by
    ext v; rw [Real.log_div (hf_pos v).ne' (hg_pos v).ne']; ring
  have hint : Integrable (fun v ↦ Real.log (f v / g v) * (f v - g v)) := by
    rw [hrew]; exact hlogg_int.sub hlogf_int
  have hnonneg : 0 ≤ᵐ[volume] fun v ↦ Real.log (f v / g v) * (f v - g v) :=
    Eventually.of_forall fun v ↦ by
      dsimp only
      have h := KineticTransport.sub_mul_log_div_nonpos (hg_pos v) (hf_pos v)
      rw [show Real.log (f v / g v) * (f v - g v) =
          -((g v - f v) * Real.log (f v / g v)) by ring]
      exact neg_nonneg.mpr h
  have hid : ∫ v, (g v - f v) * Real.log (f v) =
      -∫ v, Real.log (f v / g v) * (f v - g v) := by
    rw [hrew, show (∫ v, (g v - f v) * Real.log (g v) - (g v - f v) * Real.log (f v)) =
        (∫ v, (g v - f v) * Real.log (g v)) - ∫ v, (g v - f v) * Real.log (f v)
      from integral_sub hlogg_int hlogf_int, h_orth, zero_sub, neg_neg]
  exact ⟨hint, hnonneg, hid⟩

/-- Exact log-ratio decomposition of QE-BGK entropy production `\label{eq:QEmodel_f_Htheorem}`
(`_main.tex:353-360`) from the log-multiplier expansions `\label{eq:lnfstar}`. -/
theorem qe_entropy_production_eq_log_div {d k m : ℕ} (τ₁ τ₂ : ℝ)
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lamEq lamStar : Fin k → ℝ} {beta : Fin m → ℝ}
    {fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ v, 0 < f v) (hfs_pos : ∀ v, 0 < fStar v) (hfe_pos : ∀ v, 0 < fEquil v)
    (hfe_log : ∀ v, Real.log (fEquil v) = ∑ i, lamEq i * M i v)
    (hfs_log : ∀ v, Real.log (fStar v) = ∑ i, lamStar i * M i v + ∑ j, beta j * N j v)
    (hfs_logf_int : Integrable (fun v ↦ (fStar v - f v) * Real.log (f v)))
    (hfe_logf_int : Integrable (fun v ↦ (fEquil v - f v) * Real.log (f v)))
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar v))
    (hfeM_int : ∀ i, Integrable (fun v ↦ M i v * fEquil v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar v))
    (hMs_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fStar v)
    (hMe_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fEquil v)
    (hNs_eq : ∀ j, ∫ v, N j v * f v = ∫ v, N j v * fStar v) :
    ∫ v, Real.log (f v) * qeCollisionOp τ₁ τ₂ fEquil fStar f v =
      -(1 / τ₁ - 1 / τ₂) * (∫ v, Real.log (f v / fStar v) * (f v - fStar v)) -
        (1 / τ₂) * ∫ v, Real.log (f v / fEquil v) * (f v - fEquil v) := by
  obtain ⟨h3, h_orth_star⟩ := integral_log_mul_sub_eq_zero_of_expFamily hfs_log
    hfM_int hfsM_int hfN_int hfsN_int hMs_eq hNs_eq
  obtain ⟨h4, h_orth_eq⟩ := integral_log_mul_sub_eq_zero_of_M hfe_log hfM_int hfeM_int hMe_eq
  obtain ⟨_, _, hs_id⟩ := log_div_mul_sub_props hf_pos hfs_pos hfs_logf_int h3 h_orth_star
  obtain ⟨_, _, he_id⟩ := log_div_mul_sub_props hf_pos hfe_pos hfe_logf_int h4 h_orth_eq
  have hdecomp : (fun v ↦ Real.log (f v) * qeCollisionOp τ₁ τ₂ fEquil fStar f v) = fun v ↦
      (1 / τ₁ - 1 / τ₂) * ((fStar v - f v) * Real.log (f v)) +
        (1 / τ₂) * ((fEquil v - f v) * Real.log (f v)) := by
    ext v; rw [qeCollisionOp_apply]; ring
  rw [hdecomp, integral_add (hfs_logf_int.const_mul _) (hfe_logf_int.const_mul _),
    integral_const_mul, integral_const_mul, hs_id, he_id]
  ring

/-- **QE $H$-theorem from log-multipliers** (`\label{eq:lnfstar}`, `_main.tex:302, 346-361`):
under `0 < τ₁ ≤ τ₂`, the entropy
production `∫ log f * Q^{QE}(f)` is non-positive. -/
theorem qe_h_theorem_of_log_multipliers {d k m : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂)
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lamEq lamStar : Fin k → ℝ} {beta : Fin m → ℝ}
    {fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ v, 0 < f v) (hfs_pos : ∀ v, 0 < fStar v) (hfe_pos : ∀ v, 0 < fEquil v)
    (hfe_log : ∀ v, Real.log (fEquil v) = ∑ i, lamEq i * M i v)
    (hfs_log : ∀ v, Real.log (fStar v) = ∑ i, lamStar i * M i v + ∑ j, beta j * N j v)
    (hfs_logf_int : Integrable (fun v ↦ (fStar v - f v) * Real.log (f v)))
    (hfe_logf_int : Integrable (fun v ↦ (fEquil v - f v) * Real.log (f v)))
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar v))
    (hfeM_int : ∀ i, Integrable (fun v ↦ M i v * fEquil v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar v))
    (hMs_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fStar v)
    (hMe_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fEquil v)
    (hNs_eq : ∀ j, ∫ v, N j v * f v = ∫ v, N j v * fStar v) :
    ∫ v, Real.log (f v) * qeCollisionOp τ₁ τ₂ fEquil fStar f v ≤ 0 := by
  obtain ⟨h3, h_orth_star⟩ := integral_log_mul_sub_eq_zero_of_expFamily hfs_log
    hfM_int hfsM_int hfN_int hfsN_int hMs_eq hNs_eq
  obtain ⟨h4, h_orth_eq⟩ := integral_log_mul_sub_eq_zero_of_M hfe_log hfM_int hfeM_int hMe_eq
  have hmain := qe_h_theorem_entropy_production hτ₁ hτ hf_pos hfs_pos hfe_pos
    hfs_logf_int hfe_logf_int h3 h4 h_orth_star h_orth_eq
  simpa [mul_comm] using hmain

/-- Parallel-form QE $H$-theorem from log-multipliers under `0 < τ₁ < τ₂`
(`\label{eq:Qstar1}`,
`_main.tex:335-360`). -/
theorem qe_h_theorem_parallel_of_log_multipliers {d k m : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁)
    (hτ : τ₁ < τ₂)
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lamEq lamStar : Fin k → ℝ} {beta : Fin m → ℝ}
    {fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ v, 0 < f v) (hfs_pos : ∀ v, 0 < fStar v) (hfe_pos : ∀ v, 0 < fEquil v)
    (hfe_log : ∀ v, Real.log (fEquil v) = ∑ i, lamEq i * M i v)
    (hfs_log : ∀ v, Real.log (fStar v) = ∑ i, lamStar i * M i v + ∑ j, beta j * N j v)
    (hfs_logf_int : Integrable (fun v ↦ (fStar v - f v) * Real.log (f v)))
    (hfe_logf_int : Integrable (fun v ↦ (fEquil v - f v) * Real.log (f v)))
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar v))
    (hfeM_int : ∀ i, Integrable (fun v ↦ M i v * fEquil v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar v))
    (hMs_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fStar v)
    (hMe_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fEquil v)
    (hNs_eq : ∀ j, ∫ v, N j v * f v = ∫ v, N j v * fStar v) :
    ∫ v, Real.log (f v) *
        qeCollisionOpParallel (effectiveRelaxTime τ₁ τ₂) τ₂ fEquil fStar f v ≤ 0 := by
  have hτ₂ : 0 < τ₂ := lt_trans hτ₁ hτ
  rw [← qeCollisionOp_eq_parallel hτ₁.ne' hτ₂.ne' hτ.ne]
  exact qe_h_theorem_of_log_multipliers hτ₁ hτ.le hf_pos hfs_pos hfe_pos hfe_log hfs_log
    hfs_logf_int hfe_logf_int hfM_int hfsM_int hfeM_int hfN_int hfsN_int hMs_eq hMe_eq hNs_eq

/-- Equilibrium characterization of zero QE-BGK entropy production (`_main.tex:353-360`):
under `0 < τ₁ ≤ τ₂`, entropy production vanishes if and only if `f =ᵐ[volume] f^{eq}`. -/
theorem qe_h_theorem_of_log_multipliers_eq_zero_iff {d k m : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁)
    (hτ : τ₁ ≤ τ₂)
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lamEq lamStar : Fin k → ℝ} {beta : Fin m → ℝ}
    {fEquil fStar f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ v, 0 < f v) (hfs_pos : ∀ v, 0 < fStar v) (hfe_pos : ∀ v, 0 < fEquil v)
    (hfe_log : ∀ v, Real.log (fEquil v) = ∑ i, lamEq i * M i v)
    (hfs_log : ∀ v, Real.log (fStar v) = ∑ i, lamStar i * M i v + ∑ j, beta j * N j v)
    (hfs_logf_int : Integrable (fun v ↦ (fStar v - f v) * Real.log (f v)))
    (hfe_logf_int : Integrable (fun v ↦ (fEquil v - f v) * Real.log (f v)))
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar v))
    (hfeM_int : ∀ i, Integrable (fun v ↦ M i v * fEquil v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar v))
    (hMs_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fStar v)
    (hMe_eq : ∀ i, ∫ v, M i v * f v = ∫ v, M i v * fEquil v)
    (hNs_eq : ∀ j, ∫ v, N j v * f v = ∫ v, N j v * fStar v) :
    ∫ v, Real.log (f v) * qeCollisionOp τ₁ τ₂ fEquil fStar f v = 0 ↔ f =ᵐ[volume] fEquil := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  rw [qe_entropy_production_eq_log_div τ₁ τ₂ hf_pos hfs_pos hfe_pos hfe_log hfs_log
    hfs_logf_int hfe_logf_int hfM_int hfsM_int hfeM_int hfN_int hfsN_int hMs_eq hMe_eq hNs_eq]
  obtain ⟨h3, h_orth_star⟩ := integral_log_mul_sub_eq_zero_of_expFamily hfs_log
    hfM_int hfsM_int hfN_int hfsN_int hMs_eq hNs_eq
  obtain ⟨h4, h_orth_eq⟩ := integral_log_mul_sub_eq_zero_of_M hfe_log hfM_int hfeM_int hMe_eq
  obtain ⟨_, hs_nonneg_pt, _⟩ := log_div_mul_sub_props hf_pos hfs_pos hfs_logf_int h3 h_orth_star
  obtain ⟨he_int, he_nonneg_pt, _⟩ := log_div_mul_sub_props hf_pos hfe_pos hfe_logf_int h4 h_orth_eq
  have hs_nonneg : 0 ≤ ∫ v, Real.log (f v / fStar v) * (f v - fStar v) :=
    integral_nonneg_of_ae hs_nonneg_pt
  have he_nonneg : 0 ≤ ∫ v, Real.log (f v / fEquil v) * (f v - fEquil v) :=
    integral_nonneg_of_ae he_nonneg_pt
  have hc1 : 0 ≤ 1 / τ₁ - 1 / τ₂ := sub_nonneg.mpr (one_div_le_one_div_of_le hτ₁ hτ)
  have hc2 : 0 < 1 / τ₂ := one_div_pos.mpr hτ₂
  constructor
  · intro hz
    let A := ∫ v, Real.log (f v / fStar v) * (f v - fStar v)
    let B := ∫ v, Real.log (f v / fEquil v) * (f v - fEquil v)
    have hsum0 : (1 / τ₁ - 1 / τ₂) * A + (1 / τ₂) * B = 0 := by
      have hz' : -(1 / τ₁ - 1 / τ₂) * A - (1 / τ₂) * B = 0 := hz
      linarith
    have ht1 : 0 ≤ (1 / τ₁ - 1 / τ₂) * A := mul_nonneg hc1 hs_nonneg
    have ht2 : 0 ≤ (1 / τ₂) * B := mul_nonneg hc2.le he_nonneg
    have hB0 : B = 0 := (mul_eq_zero.mp (by linarith : (1 / τ₂) * B = 0)).resolve_left hc2.ne'
    have he_ae := (integral_eq_zero_iff_of_nonneg_ae he_nonneg_pt he_int).mp hB0
    exact he_ae.mono fun v hv ↦ by
      simp only [Pi.zero_apply] at hv
      have hsub : (fEquil v - f v) * Real.log (f v / fEquil v) = 0 := by
        rw [show (fEquil v - f v) * Real.log (f v / fEquil v) =
            -(Real.log (f v / fEquil v) * (f v - fEquil v)) by ring, hv, neg_zero]
      exact ((KineticTransport.sub_mul_log_div_eq_zero_iff (hfe_pos v) (hf_pos v)).mp hsub).symm
  · intro hae
    have hfeN_int : ∀ j, Integrable (fun v ↦ N j v * fEquil v) := fun j ↦
      (hfN_int j).congr (hae.mono fun v hv ↦ by simp [hv])
    have hMse_eq : ∀ i, ∫ v, M i v * fStar v = ∫ v, M i v * fEquil v := fun i ↦ by
      rw [← hMs_eq i, hMe_eq i]
    have hNse_eq : ∀ j, ∫ v, N j v * fStar v = ∫ v, N j v * fEquil v := fun j ↦ by
      rw [← hNs_eq j]
      exact integral_congr_ae (hae.mono fun v hv ↦ by simp [hv])
    have hstar_ae : fStar =ᵐ[volume] fEquil := qedf_consistent_with_eq_ae hfe_pos hfs_pos
      hfe_log hfs_log hfeM_int hfsM_int hfeN_int hfsN_int hMse_eq hNse_eq
    have hfs_ae : f =ᵐ[volume] fStar := hae.trans hstar_ae.symm
    have hs0 : ∫ v, Real.log (f v / fStar v) * (f v - fStar v) = 0 := by
      have hae0 : (fun v ↦ Real.log (f v / fStar v) * (f v - fStar v)) =ᵐ[volume] fun _ ↦ 0 :=
        hfs_ae.mono fun v hv ↦ by simp [hv]
      rw [integral_congr_ae hae0]; simp
    have he0 : ∫ v, Real.log (f v / fEquil v) * (f v - fEquil v) = 0 := by
      have hae0 : (fun v ↦ Real.log (f v / fEquil v) * (f v - fEquil v)) =ᵐ[volume] fun _ ↦ 0 :=
        hae.mono fun v hv ↦ by simp [hv]
      rw [integral_congr_ae hae0]; simp
    rw [hs0, he0]; ring

/-- Sharpness of the relaxation-time hierarchy `τ₁ ≤ τ₂` in discrete three-state entropy
production: when `τ₁ > τ₂ > 0`, a quasi-equilibrium state `f*` minimizing `H` at fixed moments
with `f` can produce strictly positive entropy production. -/
theorem qe_entropy_production_hierarchy_sharp :
    ∃ (τ₁ τ₂ : ℝ) (fEquil fStar f : Fin 3 → ℝ),
      0 < τ₂ ∧ τ₂ < τ₁ ∧
      (∀ i, 0 < fEquil i) ∧ (∀ i, 0 < fStar i) ∧ (∀ i, 0 < f i) ∧
      (∑ i, f i = ∑ i, fEquil i) ∧
      (∑ i, (fStar i - f i) * Real.log (fStar i) = 0) ∧
      (∑ i, (fEquil i - f i) * Real.log (fEquil i) = 0) ∧
      (0 < ∑ i, ((1 / τ₁) * (fStar i - f i) + (1 / τ₂) * (fEquil i - fStar i)) *
        Real.log (f i)) := by
  let fEquil : Fin 3 → ℝ := ![1, 1, 1]
  let fStar : Fin 3 → ℝ := ![5 / 4, 5 / 4, 1 / 2]
  let f : Fin 3 → ℝ := ![39 / 16, 1 / 16, 1 / 2]
  have hf_sum : ∑ i : Fin 3, f i = ∑ i : Fin 3, fEquil i := by
    simp [Fin.sum_univ_three, f, fEquil]; norm_num
  have hf_orth : ∑ i : Fin 3, (fStar i - f i) * Real.log (fStar i) = 0 := by
    simp [Fin.sum_univ_three, fStar, f]; ring
  have he_orth : ∑ i : Fin 3, (fEquil i - f i) * Real.log (fEquil i) = 0 := by
    simp [Fin.sum_univ_three, fEquil, f]
  let A := -(∑ i : Fin 3, (fStar i - f i) * Real.log (f i))
  let B := -(∑ i : Fin 3, (fEquil i - f i) * Real.log (f i))
  have hA : 0 < A := by
    have hlog1 : 0 < Real.log (39 / 16 : ℝ) := Real.log_pos (by norm_num)
    have hlog2 : Real.log (1 / 16 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hval : A = (19 / 16 : ℝ) * (Real.log (39 / 16 : ℝ) - Real.log (1 / 16 : ℝ)) := by
      dsimp [A]; simp [Fin.sum_univ_three, fStar, f]; ring
    rw [hval]; linarith
  have hAB : 0 < A - B := by
    have hdiff : A - B = (1 / 4 : ℝ) * Real.log (64 / 39 : ℝ) := by
      dsimp [A, B]; rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [fEquil, fStar, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hl1 : Real.log (64 / 39 : ℝ) =
          -Real.log (39 / 16 : ℝ) - Real.log (1 / 16 : ℝ) + 2 * Real.log (1 / 2 : ℝ) := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          show (64 : ℝ) = 2 ^ 6 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
          Real.log_pow, Real.log_pow, Real.log_one]
        ring
      rw [hl1]; ring
    rw [hdiff]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  let τ₂ : ℝ := 1
  let τ₁ : ℝ := 2 * A / (A - B)
  have hB : 0 < B := by
    have hpt : (0 : ℝ) < ((39 / 16 : ℝ) - 1) * Real.log (39 / 16 : ℝ) +
        ((1 / 16 : ℝ) - 1) * Real.log (1 / 16 : ℝ) +
        ((1 / 2 : ℝ) - 1) * Real.log (1 / 2 : ℝ) := by
      have hl1 : 0 < Real.log (39 / 16 : ℝ) := Real.log_pos (by norm_num)
      have hl2 : Real.log (1 / 16 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have hl3 : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      nlinarith
    have hval : B = ((39 / 16 : ℝ) - 1) * Real.log (39 / 16 : ℝ) +
        ((1 / 16 : ℝ) - 1) * Real.log (1 / 16 : ℝ) +
        ((1 / 2 : ℝ) - 1) * Real.log (1 / 2 : ℝ) := by
      dsimp [B]; simp [Fin.sum_univ_three, fEquil, f]; ring
    linarith
  have hτ₁ : 1 < τ₁ := by
    dsimp [τ₁]; rw [one_lt_div hAB]; linarith
  refine ⟨τ₁, τ₂, fEquil, fStar, f, one_pos, hτ₁, ?_, ?_, ?_, hf_sum, hf_orth, he_orth, ?_⟩
  · intro i; fin_cases i <;> norm_num [fEquil]
  · intro i; fin_cases i <;> norm_num [fStar]
  · intro i; fin_cases i <;> norm_num [f]
  · have hid : ∑ i : Fin 3, ((1 / τ₁) * (fStar i - f i) + (1 / τ₂) * (fEquil i - fStar i)) *
        Real.log (f i) =
        -(1 / τ₁ - 1 / τ₂) * A - (1 / τ₂) * B := by
      dsimp [A, B]
      simp only [Fin.sum_univ_three]
      ring
    rw [hid]
    have hval : -(1 / τ₁ - 1 / τ₂) * A - (1 / τ₂) * B = (A - B) - A / τ₁ := by
      dsimp [τ₂]; ring
    have hAτ : A / τ₁ = (A - B) / 2 := by
      dsimp [τ₁]; field_simp [hA.ne', hAB.ne']
    linarith

/-! ### 4. Conserved and quasi-conserved moment constraints -/

/-- Conserved moment conditions for `(f, g)` and `(f*, g*)` matching `(ρ, ρ • u, E)`:
mass, momentum, and total energy under energy split `split`. -/
def HasConservedMoments {d : ℕ} (split : EnergySplit) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Cᵥ T : ℝ)
    (f g fEquil gEquil fStar gStar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∫ v, fStar v = ρ ∧ ∫ v, f v = ρ ∧ ∫ v, fEquil v = ρ) ∧
  (∫ v, fStar v • v = ρ • u ∧ ∫ v, f v • v = ρ • u ∧ ∫ v, fEquil v • v = ρ • u) ∧
  (∫ v, energyIntegrand split fStar gStar v = totalEnergy ρ Cᵥ T u ∧
   ∫ v, energyIntegrand split f g v = totalEnergy ρ Cᵥ T u ∧
   ∫ v, energyIntegrand split fEquil gEquil v = totalEnergy ρ Cᵥ T u)

theorem hasConservedMoments_def {d : ℕ} (split : EnergySplit) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Cᵥ T : ℝ)
    (f g fEquil gEquil fStar gStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasConservedMoments split ρ u Cᵥ T f g fEquil gEquil fStar gStar ↔
      (∫ v, fStar v = ρ ∧ ∫ v, f v = ρ ∧ ∫ v, fEquil v = ρ) ∧
      (∫ v, fStar v • v = ρ • u ∧ ∫ v, f v • v = ρ • u ∧ ∫ v, fEquil v • v = ρ • u) ∧
      (∫ v, energyIntegrand split fStar gStar v = totalEnergy ρ Cᵥ T u ∧
       ∫ v, energyIntegrand split f g v = totalEnergy ρ Cᵥ T u ∧
       ∫ v, energyIntegrand split fEquil gEquil v = totalEnergy ρ Cᵥ T u) := by
  rw [HasConservedMoments.eq_1]

/-- Quasi-equilibrium moment constraints on pressure tensor `∫ v_α v_β f*` and heat flux vector
`∫ energyFlux f* g* - u · ∫ (v ⊗ v) f*` for `Pr < 1`, `Pr = 1`, and `Pr > 1`. -/
def HasQuasiEqMoments {d : ℕ} (split : EnergySplit) (Pr : ℝ)
    (u : EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  if Pr < 1 then
    (∀ α β : Fin d, ∫ v, v α * v β * fStar v = ∫ v, v α * v β * fEquil v) ∧
    (∀ α : Fin d,
      (∫ v, (energyFluxIntegrand split fStar gStar v) α) -
          ∑ β : Fin d, u β * ∫ v, v β * v α * fStar v =
      (∫ v, (energyFluxIntegrand split f g v) α) -
          ∑ β : Fin d, u β * ∫ v, v β * v α * f v)
  else if 1 < Pr then
    (∀ α β : Fin d, ∫ v, v α * v β * fStar v = ∫ v, v α * v β * f v) ∧
    (∀ α : Fin d,
      (∫ v, (energyFluxIntegrand split fStar gStar v) α) -
          ∑ β : Fin d, u β * ∫ v, v β * v α * fStar v =
      (∫ v, (energyFluxIntegrand split fEquil gEquil v) α) -
          ∑ β : Fin d, u β * ∫ v, v β * v α * fEquil v)
  else
    fStar = fEquil ∧ gStar = gEquil

theorem hasQuasiEqMoments_def {d : ℕ} (split : EnergySplit) (Pr : ℝ)
    (u : EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasQuasiEqMoments split Pr u f g fEquil gEquil fStar gStar ↔
      (if Pr < 1 then
        (∀ α β : Fin d, ∫ v, v α * v β * fStar v = ∫ v, v α * v β * fEquil v) ∧
        (∀ α : Fin d,
          (∫ v, (energyFluxIntegrand split fStar gStar v) α) -
              ∑ β : Fin d, u β * ∫ v, v β * v α * fStar v =
          (∫ v, (energyFluxIntegrand split f g v) α) -
              ∑ β : Fin d, u β * ∫ v, v β * v α * f v)
      else if 1 < Pr then
        (∀ α β : Fin d, ∫ v, v α * v β * fStar v = ∫ v, v α * v β * f v) ∧
        (∀ α : Fin d,
          (∫ v, (energyFluxIntegrand split fStar gStar v) α) -
              ∑ β : Fin d, u β * ∫ v, v β * v α * fStar v =
          (∫ v, (energyFluxIntegrand split fEquil gEquil v) α) -
              ∑ β : Fin d, u β * ∫ v, v β * v α * fEquil v)
      else
        fStar = fEquil ∧ gStar = gEquil) := by
  rw [HasQuasiEqMoments.eq_1]

@[simp, grind =]
theorem hasQuasiEqMoments_of_lt_one {d : ℕ} (split : EnergySplit) {Pr : ℝ} (hPr : Pr < 1)
    (u : EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasQuasiEqMoments split Pr u f g fEquil gEquil fStar gStar ↔
      (∀ α β : Fin d, ∫ v, v α * v β * fStar v = ∫ v, v α * v β * fEquil v) ∧
      (∀ α : Fin d,
        (∫ v, (energyFluxIntegrand split fStar gStar v) α) -
            ∑ β : Fin d, u β * ∫ v, v β * v α * fStar v =
        (∫ v, (energyFluxIntegrand split f g v) α) -
            ∑ β : Fin d, u β * ∫ v, v β * v α * f v) := by
  rw [hasQuasiEqMoments_def, ite_eq_left_iff.mpr (fun h ↦ absurd hPr h)]

@[simp, grind =]
theorem hasQuasiEqMoments_of_one_lt {d : ℕ} (split : EnergySplit) {Pr : ℝ} (hPr : 1 < Pr)
    (u : EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasQuasiEqMoments split Pr u f g fEquil gEquil fStar gStar ↔
      (∀ α β : Fin d, ∫ v, v α * v β * fStar v = ∫ v, v α * v β * f v) ∧
      (∀ α : Fin d,
        (∫ v, (energyFluxIntegrand split fStar gStar v) α) -
            ∑ β : Fin d, u β * ∫ v, v β * v α * fStar v =
        (∫ v, (energyFluxIntegrand split fEquil gEquil v) α) -
            ∑ β : Fin d, u β * ∫ v, v β * v α * fEquil v) := by
  rw [hasQuasiEqMoments_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hPr.asymm),
    ite_eq_left_iff.mpr (fun h ↦ absurd hPr h)]

@[simp, grind =]
theorem hasQuasiEqMoments_of_eq_one {d : ℕ} (split : EnergySplit)
    (u : EuclideanSpace ℝ (Fin d))
    (f g fEquil gEquil fStar gStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasQuasiEqMoments split 1 u f g fEquil gEquil fStar gStar ↔
      fStar = fEquil ∧ gStar = gEquil := by
  rw [hasQuasiEqMoments_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl (1 : ℝ))),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl (1 : ℝ)))]

end Papers.arxiv_2510_04197
