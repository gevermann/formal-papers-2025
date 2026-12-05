module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukthesh Mahadev, Marc Gerritsma,
   "Space-time discretization for barotropic flow stemming from a multisymplectic variational
   formulation", arXiv:2512.08841 (v1), https://arxiv.org/abs/2512.08841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2512_08841.LagrangianContinuum
public import Papers.arxiv_2512_08841.SpaceTimeBasis
public import Papers.arxiv_2512_08841.AlgebraicReduction
public import Papers.arxiv_2512_08841.NonzeroPressureSolvability
public import Papers.arxiv_2512_08841.NonlinearPressureSolvability
public import Papers.arxiv_2512_08841.NonlinearStackedSolvability
public import Papers.arxiv_2512_08841.ConservationLaws

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polytropic Equation of State, Benchmarks, and Non-Vacuity Witnesses

This module formalizes (under standard Lean axioms) the polytropic ideal-gas barotropic equation
of state, the Section 7.1 benchmark configuration, and non-degenerate continuum and discrete GLL
space-time joint satisfiability witnesses (including Section 7.1 applications of the continuum weak
formulations and conservation laws) in Mukthesh Mahadev and Marc Gerritsma, *"Space-time
discretization for barotropic flow stemming from a multisymplectic variational formulation"*,
`arXiv:2512.08841v1`. Compiling counterexamples for the Section 5–6 source discrepancies appear
in `ErrataCounterexamples.lean`.

## Main declarations

- **Polytropic barotropic equation of state & Section 7.1 setup**: `polytropicPressure`,
  `polytropicInternalEnergy`, `contDiffOn_polytropicInternalEnergy`,
  `materialPressure_polytropicInternalEnergy`, `materialPressure_polytropicInternalEnergy_apply`,
  `polytropic_reference_equilibrium`, `polytropic_gauge_pressure_zero_at_reference`, `expRhoRef`,
  `expGamma`, `expPRef`, `expAlphaExpansion`, `expAlphaCompression`, `expDt`, `expTFinal`,
  `expPicardTol`, `expBoundaryPressure`, `exp_parameters_valid`,
  `exp_reference_gauge_pressure_zero`.
- **Continuum polytropic flows and weak-solution satisfiability**: `affineBarotropicFlow`,
  `affineBarotropicFlow_unit_zero`, `contDiff_affineBarotropicFlow`,
  `materialVelocity_affineBarotropicFlow`, `materialAccel_affineBarotropicFlow`,
  `deformGrad_affineBarotropicFlow`, `jacobianDet_affineBarotropicFlow`,
  `jacobianDet_affineBarotropicFlow_pos`, `eulerLagrangeResidual_affineBarotropicFlow_polytropic`,
  `isPreFinalWeakSolution_affineBarotropic_polytropic`, `uniformTranslationFlow`,
  `contDiff_uniformTranslationFlow`, `deformGrad_uniformTranslationFlow`,
  `jacobianDet_uniformTranslationFlow`, `materialVelocity_uniformTranslationFlow`,
  `materialAccel_uniformTranslationFlow`, `eulerLagrangeResidual_uniformTranslation_polytropic`,
  `isPreFinalWeakSolution_uniformTranslation_polytropic`,
  `isGaugeWeakSolution_uniformTranslation_polytropic`,
  `isFinalWeakSolution_uniformTranslation_polytropic`,
  `exists_nontrivial_isGaugeWeakSolution_polytropic`,
  `continuous_conservation_uniformTranslation_polytropic`.
- **Discrete GLL space-time non-vacuity, nonlinear solvability, and time-stacked witnesses**:
  `exists_nontrivial_discrete_solution_gll`, `discreteGrad2DMatrix_affine_gll_eq_one`,
  `polytropicGaugePressureLaw`, `polytropicGaugePressureLaw_eq_materialPressure`,
  `contDiffOn_polytropicGaugePressureLaw`, `existsUnique_nonlinear_polytropic_gll`,
  `exists_nonlinear_polytropic_timeStacked_gll`, `exists_nontrivial_exp_timeStacked_gll`.

## Source correspondence

- `main.tex`, Section 2 (`\label{eq:material_pressure}`, L121) &
  Section 7.1 (`Table 4`, L1198–1226): `polytropicPressure`,
  `polytropicInternalEnergy`, `contDiffOn_polytropicInternalEnergy`,
  `materialPressure_polytropicInternalEnergy`, `polytropicGaugePressureLaw`, `expRhoRef`,
  `expGamma`, `expPRef`, `expAlphaExpansion`, `expAlphaCompression`, `expDt`, `expTFinal`,
  `expPicardTol`, `expBoundaryPressure`.
- `main.tex`, Section 2, Section 5.1, Section 5.3, Section 5.4, Section 6 & Section 7.1:
  `isPreFinalWeakSolution_affineBarotropic_polytropic`,
  `isPreFinalWeakSolution_uniformTranslation_polytropic`,
  `isFinalWeakSolution_uniformTranslation_polytropic`,
  `exists_nontrivial_isGaugeWeakSolution_polytropic`,
  `continuous_conservation_uniformTranslation_polytropic`,
  `exists_nontrivial_discrete_solution_gll`, `existsUnique_nonlinear_polytropic_gll`,
  `exists_nonlinear_polytropic_timeStacked_gll`, `exists_nontrivial_exp_timeStacked_gll`.
-/

namespace Papers.arxiv_2512_08841

open Matrix MeasureTheory Set
open scoped BigOperators Interval Polynomial ContDiff

public section

/-! ## 1. Polytropic Equation of State and Section 7.1 Experimental Setup -/

/-- Polytropic / isentropic ideal-gas barotropic pressure law
`p(ρ) = P_ref * (ρ / ρ_ref) ^ γ`. -/
noncomputable def polytropicPressure (P_ref ρ_ref γ ρ : ℝ) : ℝ :=
  P_ref * (ρ / ρ_ref) ^ γ

/-- Unapplied definitional unfolding of `polytropicPressure`. -/
theorem polytropicPressure_def (P_ref ρ_ref γ : ℝ) :
    polytropicPressure P_ref ρ_ref γ = fun ρ ↦ P_ref * (ρ / ρ_ref) ^ γ := by rfl

/-- Pointwise evaluation formula for `polytropicPressure`. -/
@[simp, grind =]
theorem polytropicPressure_apply (P_ref ρ_ref γ ρ : ℝ) :
    polytropicPressure P_ref ρ_ref γ ρ = P_ref * (ρ / ρ_ref) ^ γ := by rfl

/-- Specific internal energy `W_poly(P_ref, ρ_ref, γ, r, J)` generating `polytropicPressure`. -/
noncomputable def polytropicInternalEnergy (P_ref ρ_ref γ r J : ℝ) : ℝ :=
  (P_ref / ((γ - 1) * r)) * (r / ρ_ref) ^ γ * J ^ (1 - γ)

/-- Unapplied definitional unfolding of `polytropicInternalEnergy`. -/
theorem polytropicInternalEnergy_def (P_ref ρ_ref γ : ℝ) :
    polytropicInternalEnergy P_ref ρ_ref γ =
      fun r J ↦ (P_ref / ((γ - 1) * r)) * (r / ρ_ref) ^ γ * J ^ (1 - γ) := by rfl

/-- Pointwise evaluation formula for `polytropicInternalEnergy`. -/
@[simp, grind =]
theorem polytropicInternalEnergy_apply (P_ref ρ_ref γ r J : ℝ) :
    polytropicInternalEnergy P_ref ρ_ref γ r J =
      (P_ref / ((γ - 1) * r)) * (r / ρ_ref) ^ γ * J ^ (1 - γ) := by rfl

/-- Smoothness of `polytropicInternalEnergy P_ref ρ_ref γ` on the physical positive orthant
`{(r, J) | 0 < r ∧ 0 < J}` for `γ ≠ 1` and `ρ_ref ≠ 0`. -/
theorem contDiffOn_polytropicInternalEnergy {m : ℕ∞ω} {P_ref ρ_ref γ : ℝ}
    (hγ : γ ≠ 1) (hρ : ρ_ref ≠ 0) :
    ContDiffOn ℝ m (Function.uncurry (polytropicInternalEnergy P_ref ρ_ref γ))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  have hfun : Function.uncurry (polytropicInternalEnergy P_ref ρ_ref γ) =
      fun p : ℝ × ℝ ↦ (P_ref / ((γ - 1) * p.1)) * (p.1 / ρ_ref) ^ γ * p.2 ^ (1 - γ) := rfl
  rw [hfun]
  have h1 : ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ P_ref / ((γ - 1) * p.1))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    contDiffOn_const.div (contDiffOn_const.mul contDiff_fst.contDiffOn)
      fun p hp ↦ mul_ne_zero (sub_ne_zero.mpr hγ) hp.1.ne'
  have h2 : ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ (p.1 / ρ_ref) ^ γ)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (contDiff_fst.contDiffOn.div_const ρ_ref).rpow contDiffOn_const
      fun p hp ↦ div_ne_zero hp.1.ne' hρ
  have h3 : ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ p.2 ^ (1 - γ))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    contDiff_snd.contDiffOn.rpow contDiffOn_const fun _ hp ↦ hp.2.ne'
  exact (h1.mul h2).mul h3

private lemma rpow_div_pos_eq_mul_neg {a J γ : ℝ} (ha : a ≠ 0) (hJ : 0 < J) :
    (a / J) ^ γ = a ^ γ * J ^ (-γ) := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hdiv_neg : a / J < 0 := div_neg_of_neg_of_pos ha_neg hJ
    rw [Real.rpow_def_of_neg hdiv_neg, Real.rpow_def_of_neg ha_neg, Real.rpow_def_of_pos hJ,
      Real.log_div ha hJ.ne']
    have hexp : Real.exp ((Real.log a - Real.log J) * γ) =
        Real.exp (Real.log a * γ) * Real.exp (Real.log J * (-γ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  · rw [Real.div_rpow ha_pos.le hJ.le, Real.rpow_neg hJ.le, div_eq_mul_inv]

/-- First-law thermodynamic consistency of `polytropicInternalEnergy`: for `γ ≠ 1`, `r ≠ 0`,
`ρ_ref ≠ 0`, and `0 < J`, the work-conjugate material pressure equals `polytropicPressure`
evaluated at the deformed density `r / J`. -/
theorem materialPressure_polytropicInternalEnergy {P_ref ρ_ref γ r J : ℝ}
    (hγ : γ ≠ 1) (hr : r ≠ 0) (hρ : ρ_ref ≠ 0) (hJ : 0 < J) :
    materialPressure (polytropicInternalEnergy P_ref ρ_ref γ) r J =
      polytropicPressure P_ref ρ_ref γ (r / J) := by
  let c : ℝ := (P_ref / ((γ - 1) * r)) * (r / ρ_ref) ^ γ
  have hpow : HasDerivAt (fun K : ℝ ↦ K ^ (1 - γ)) ((1 - γ) * J ^ (1 - γ - 1)) J :=
    Real.hasDerivAt_rpow_const (Or.inl hJ.ne')
  have hfun : polytropicInternalEnergy P_ref ρ_ref γ r = fun K : ℝ ↦ c * K ^ (1 - γ) := by
    ext K; simp [c, polytropicInternalEnergy_apply]
  have hd : HasDerivAt (polytropicInternalEnergy P_ref ρ_ref γ r)
      (c * ((1 - γ) * J ^ (1 - γ - 1))) J := by
    rw [hfun]; exact hpow.const_mul c
  have hsub : 1 - γ - 1 = -γ := by ring
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [materialPressure_apply, hd.deriv, hsub, polytropicPressure_apply,
    div_right_comm r J ρ_ref, rpow_div_pos_eq_mul_neg (div_ne_zero hr hρ) hJ]
  dsimp only [c]
  field_simp [hγ1, hr]
  ring

/-- Expanded formula for `materialPressure (polytropicInternalEnergy P_ref ρ_ref γ) r J`. -/
theorem materialPressure_polytropicInternalEnergy_apply {P_ref ρ_ref γ r J : ℝ}
    (hγ : γ ≠ 1) (hr : r ≠ 0) (hρ : ρ_ref ≠ 0) (hJ : 0 < J) :
    materialPressure (polytropicInternalEnergy P_ref ρ_ref γ) r J =
      P_ref * ((r / J) / ρ_ref) ^ γ :=
  (materialPressure_polytropicInternalEnergy hγ hr hρ hJ).trans
    (polytropicPressure_apply P_ref ρ_ref γ (r / J))

/-- Reference equilibrium pressure identity: at `r = ρ_ref` and `J = 1`, `materialPressure`
reproduces `P_ref`. -/
theorem polytropic_reference_equilibrium {P_ref ρ_ref γ : ℝ} (hγ : γ ≠ 1) (hρ : ρ_ref ≠ 0) :
    materialPressure (polytropicInternalEnergy P_ref ρ_ref γ) ρ_ref 1 = P_ref := by
  rw [materialPressure_polytropicInternalEnergy_apply hγ hρ hρ zero_lt_one, div_one,
    div_self hρ, Real.one_rpow, mul_one]

/-- Zero gauge pressure `P_W(ρ_ref, 1) - P_ref = 0` at the undeformed reference state. -/
theorem polytropic_gauge_pressure_zero_at_reference {P_ref ρ_ref γ : ℝ}
    (hγ : γ ≠ 1) (hρ : ρ_ref ≠ 0) :
    materialPressure (polytropicInternalEnergy P_ref ρ_ref γ) ρ_ref 1 - P_ref = 0 := by
  rw [polytropic_reference_equilibrium hγ hρ, sub_self]

/-- Section 7.1 reference mass density `ρ_ref = 1.25 kg m⁻³`. -/
noncomputable def expRhoRef : ℝ := 5 / 4

theorem expRhoRef_def : expRhoRef = 5 / 4 := by rfl

@[simp, grind =]
theorem expRhoRef_eq : expRhoRef = 5 / 4 := by rfl

/-- Section 7.1 diatomic specific heat ratio `γ = 1.4`. -/
noncomputable def expGamma : ℝ := 7 / 5

theorem expGamma_def : expGamma = 7 / 5 := by rfl

@[simp, grind =]
theorem expGamma_eq : expGamma = 7 / 5 := by rfl

/-- Section 7.1 reference pressure `P_ref = 1 Pa`. -/
def expPRef : ℝ := 1

theorem expPRef_def : expPRef = 1 := by rfl

@[simp, grind =]
theorem expPRef_eq : expPRef = 1 := by rfl

/-- Section 7.1 expansion boundary pressure ratio `α = 0.85`. -/
noncomputable def expAlphaExpansion : ℝ := 17 / 20

theorem expAlphaExpansion_def : expAlphaExpansion = 17 / 20 := by rfl

@[simp, grind =]
theorem expAlphaExpansion_eq : expAlphaExpansion = 17 / 20 := by rfl

/-- Section 7.1 compression boundary pressure ratio `α = 1.15`. -/
noncomputable def expAlphaCompression : ℝ := 23 / 20

theorem expAlphaCompression_def : expAlphaCompression = 23 / 20 := by rfl

@[simp, grind =]
theorem expAlphaCompression_eq : expAlphaCompression = 23 / 20 := by rfl

/-- Section 7.1 time-step size `Δt = 0.01 s`. -/
noncomputable def expDt : ℝ := 1 / 100

theorem expDt_def : expDt = 1 / 100 := by rfl

@[simp, grind =]
theorem expDt_eq : expDt = 1 / 100 := by rfl

/-- Section 7.1 total simulation duration `T_final = 7 s`. -/
def expTFinal : ℝ := 7

theorem expTFinal_def : expTFinal = 7 := by rfl

@[simp, grind =]
theorem expTFinal_eq : expTFinal = 7 := by rfl

/-- Section 7.1 Picard iteration stopping tolerance `tol = 10⁻¹²`. -/
noncomputable def expPicardTol : ℝ := (10 : ℝ) ^ (-12 : ℤ)

theorem expPicardTol_def : expPicardTol = (10 : ℝ) ^ (-12 : ℤ) := by rfl

/-- Ambient boundary pressure `P_env(α) = α * P_ref` for Section 7.1 test cases. -/
def expBoundaryPressure (α : ℝ) : ℝ := α * expPRef

theorem expBoundaryPressure_def (α : ℝ) : expBoundaryPressure α = α * expPRef := by rfl

@[simp, grind =]
theorem expBoundaryPressure_apply (α : ℝ) : expBoundaryPressure α = α * expPRef := by rfl

/-- Physical positivity and expansion/compression regime inequalities for Section 7.1. -/
theorem exp_parameters_valid :
    0 < expRhoRef ∧ 1 < expGamma ∧ 0 < expPRef ∧
    0 < expDt ∧ 0 < expTFinal ∧ 0 < expPicardTol ∧
    expBoundaryPressure expAlphaExpansion = 17 / 20 ∧
    expBoundaryPressure expAlphaExpansion < expPRef ∧
    expBoundaryPressure expAlphaCompression = 23 / 20 ∧
    expPRef < expBoundaryPressure expAlphaCompression := by
  refine ⟨by rw [expRhoRef_eq]; norm_num, by rw [expGamma_eq]; norm_num,
    by rw [expPRef_eq]; norm_num, by rw [expDt_eq]; norm_num,
    by rw [expTFinal_eq]; norm_num, by rw [expPicardTol_def]; positivity,
    ?_, ?_, ?_, ?_⟩ <;>
    simp [expBoundaryPressure_apply, expAlphaExpansion_eq, expAlphaCompression_eq, expPRef_eq] <;>
    norm_num

/-- Reference gauge pressure vanishes identically for the Section 7.1 parameters. -/
theorem exp_reference_gauge_pressure_zero :
    materialPressure (polytropicInternalEnergy expPRef expRhoRef expGamma) expRhoRef 1 -
      expPRef = 0 :=
  polytropic_gauge_pressure_zero_at_reference
    (by rw [expGamma_eq]; norm_num) (by rw [expRhoRef_eq]; norm_num)

/-! ## 2. Continuum Polytropic Affine Flows and Weak-Solution Satisfiability -/

/-- Time-dependent 2D affine barotropic deformation family
`φ(t, X) = ((a₀ + v₀ t) X₀, (b₀ + v₀ t) X₁)`. -/
def affineBarotropicFlow (a₀ b₀ v₀ : ℝ) (t : ℝ) (X : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(a₀ + v₀ * t) * X 0, (b₀ + v₀ * t) * X 1]

/-- Unapplied definitional unfolding of `affineBarotropicFlow`. -/
theorem affineBarotropicFlow_def (a₀ b₀ v₀ : ℝ) :
    affineBarotropicFlow a₀ b₀ v₀ =
      fun t X ↦ ![(a₀ + v₀ * t) * X 0, (b₀ + v₀ * t) * X 1] := by rfl

/-- Pointwise evaluation formula for `affineBarotropicFlow`. -/
@[simp, grind =]
theorem affineBarotropicFlow_apply (a₀ b₀ v₀ t : ℝ) (X : Fin 2 → ℝ) :
    affineBarotropicFlow a₀ b₀ v₀ t X = ![(a₀ + v₀ * t) * X 0, (b₀ + v₀ * t) * X 1] := by rfl

/-- At `a₀ = b₀ = 1` and `t = 0`, `affineBarotropicFlow` reduces to the identity map. -/
theorem affineBarotropicFlow_unit_zero (v₀ : ℝ) (X : Fin 2 → ℝ) :
    affineBarotropicFlow 1 1 v₀ 0 X = X := by
  ext i; fin_cases i <;> simp

/-- `affineBarotropicFlow` is `C²` in space-time. -/
theorem contDiff_affineBarotropicFlow (a₀ b₀ v₀ : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (affineBarotropicFlow a₀ b₀ v₀)) := by
  have hc : ∀ (c : ℝ) (k : Fin 2),
      ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ (c + v₀ * p.1) * p.2 k) := fun c k ↦
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).contDiff.comp contDiff_snd)
  have hfun : Function.uncurry (affineBarotropicFlow a₀ b₀ v₀) =
      fun p : ℝ × (Fin 2 → ℝ) ↦
        ((a₀ + v₀ * p.1) * p.2 0) • Pi.single (0 : Fin 2) 1 +
          ((b₀ + v₀ * p.1) * p.2 1) • Pi.single (1 : Fin 2) 1 := by
    ext ⟨t, X⟩ i; fin_cases i <;> simp [affineBarotropicFlow_apply]
  rw [hfun]
  exact ((hc a₀ 0).smul contDiff_const).add ((hc b₀ 1).smul contDiff_const)

/-- Material velocity of `affineBarotropicFlow` equals `(v₀ X₀, v₀ X₁)`. -/
theorem materialVelocity_affineBarotropicFlow (a₀ b₀ v₀ t : ℝ) (X : Fin 2 → ℝ) :
    materialVelocity (affineBarotropicFlow a₀ b₀ v₀) t X = ![v₀ * X 0, v₀ * X 1] := by
  ext i
  rw [materialVelocity_apply]
  fin_cases i
  · simp only [Fin.zero_eta]
    have hd : HasDerivAt (fun s : ℝ ↦ (a₀ + v₀ * s) * X 0) (v₀ * X 0) t := by
      simpa using (((hasDerivAt_id t).const_mul v₀).const_add a₀).mul_const (X 0)
    have hfun : (fun s : ℝ ↦ affineBarotropicFlow a₀ b₀ v₀ s X 0) =
        fun s ↦ (a₀ + v₀ * s) * X 0 := rfl
    rw [hfun, hd.deriv]; rfl
  · simp only [Fin.mk_one]
    have hd : HasDerivAt (fun s : ℝ ↦ (b₀ + v₀ * s) * X 1) (v₀ * X 1) t := by
      simpa using (((hasDerivAt_id t).const_mul v₀).const_add b₀).mul_const (X 1)
    have hfun : (fun s : ℝ ↦ affineBarotropicFlow a₀ b₀ v₀ s X 1) =
        fun s ↦ (b₀ + v₀ * s) * X 1 := rfl
    rw [hfun, hd.deriv]; rfl

/-- Material acceleration of `affineBarotropicFlow` vanishes identically. -/
theorem materialAccel_affineBarotropicFlow (a₀ b₀ v₀ t : ℝ) (X : Fin 2 → ℝ) :
    materialAccel (affineBarotropicFlow a₀ b₀ v₀) t X = 0 := by
  ext i
  rw [materialAccel_apply]
  have hconst : (fun s : ℝ ↦ deriv (fun τ ↦ affineBarotropicFlow a₀ b₀ v₀ τ X i) s) =
      fun _ ↦ materialVelocity (affineBarotropicFlow a₀ b₀ v₀) t X i := by
    ext s
    rw [← materialVelocity_apply, materialVelocity_affineBarotropicFlow,
      materialVelocity_affineBarotropicFlow]
  rw [hconst, deriv_const', Pi.zero_apply]

/-- Deformation gradient of `affineBarotropicFlow` is `diag(a₀ + v₀ t, b₀ + v₀ t)`. -/
theorem deformGrad_affineBarotropicFlow (a₀ b₀ v₀ t : ℝ) (X : Fin 2 → ℝ) :
    deformGrad (affineBarotropicFlow a₀ b₀ v₀) t X = !![a₀ + v₀ * t, 0; 0, b₀ + v₀ * t] := by
  ext i j
  rw [deformGrad_apply]
  have hproj : ∀ k : Fin 2, HasFDerivAt (fun Y : Fin 2 → ℝ ↦ Y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k) X := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).hasFDerivAt
  fin_cases i
  · simp only [Fin.zero_eta]
    have hd := ((hproj 0).const_mul (a₀ + v₀ * t)).fderiv
    have hfun : (fun Y : Fin 2 → ℝ ↦ affineBarotropicFlow a₀ b₀ v₀ t Y 0) =
        fun Y ↦ (a₀ + v₀ * t) * Y 0 := rfl
    rw [hfun, hd]
    fin_cases j <;> simp
  · simp only [Fin.mk_one]
    have hd := ((hproj 1).const_mul (b₀ + v₀ * t)).fderiv
    have hfun : (fun Y : Fin 2 → ℝ ↦ affineBarotropicFlow a₀ b₀ v₀ t Y 1) =
        fun Y ↦ (b₀ + v₀ * t) * Y 1 := rfl
    rw [hfun, hd]
    fin_cases j <;> simp

/-- Jacobian determinant of `affineBarotropicFlow` equals `(a₀ + v₀ t) * (b₀ + v₀ t)`. -/
theorem jacobianDet_affineBarotropicFlow (a₀ b₀ v₀ t : ℝ) (X : Fin 2 → ℝ) :
    jacobianDet (affineBarotropicFlow a₀ b₀ v₀) t X = (a₀ + v₀ * t) * (b₀ + v₀ * t) := by
  rw [jacobianDet_apply, deformGrad_affineBarotropicFlow, Matrix.det_fin_two]
  simp

/-- Positivity of `jacobianDet (affineBarotropicFlow a₀ b₀ v₀) t X` for `0 < a₀`, `0 < b₀`,
`0 ≤ v₀`, and `0 ≤ t`. -/
theorem jacobianDet_affineBarotropicFlow_pos {a₀ b₀ v₀ t : ℝ}
    (ha : 0 < a₀) (hb : 0 < b₀) (hv : 0 ≤ v₀) (ht : 0 ≤ t) (X : Fin 2 → ℝ) :
    0 < jacobianDet (affineBarotropicFlow a₀ b₀ v₀) t X := by
  rw [jacobianDet_affineBarotropicFlow]
  have h1 : 0 < a₀ + v₀ * t := by nlinarith
  have h2 : 0 < b₀ + v₀ * t := by nlinarith
  exact mul_pos h1 h2

/-- Strong-form Euler–Lagrange residual vanishes identically for `affineBarotropicFlow` under
constant reference density `r₀`, zero body potential, and `polytropicInternalEnergy`. -/
theorem eulerLagrangeResidual_affineBarotropicFlow_polytropic
    (P_ref ρ_ref γ r₀ a₀ b₀ v₀ t : ℝ) (X : Fin 2 → ℝ) :
    eulerLagrangeResidual (polytropicInternalEnergy P_ref ρ_ref γ)
      (fun _ ↦ 0) (fun _ ↦ r₀) (affineBarotropicFlow a₀ b₀ v₀) t X = 0 := by
  ext i
  rw [congrFun₂ (eulerLagrangeResidual_def (polytropicInternalEnergy P_ref ρ_ref γ)
    (fun _ ↦ 0) (fun _ ↦ r₀) (affineBarotropicFlow a₀ b₀ v₀)) t X]
  dsimp only
  have haccel : materialAccel (affineBarotropicFlow a₀ b₀ v₀) t X i = 0 := by
    rw [materialAccel_affineBarotropicFlow]; rfl
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    piolaKirchhoffStress (polytropicInternalEnergy P_ref ρ_ref γ) r₀
      !![a₀ + v₀ * t, 0; 0, b₀ + v₀ * t]
  have hstress : ∀ j : Fin 2, fderiv ℝ (fun Y : Fin 2 → ℝ ↦
      piolaKirchhoffStress (polytropicInternalEnergy P_ref ρ_ref γ) r₀
        (deformGrad (affineBarotropicFlow a₀ b₀ v₀) t Y) i j) X (Pi.single j 1) = 0 := by
    intro j
    have hconst : (fun Y : Fin 2 → ℝ ↦
        piolaKirchhoffStress (polytropicInternalEnergy P_ref ρ_ref γ) r₀
          (deformGrad (affineBarotropicFlow a₀ b₀ v₀) t Y) i j) = fun _ ↦ P₀ i j := by
      ext Y; rw [deformGrad_affineBarotropicFlow]
    rw [hconst, fderiv_const_apply]; simp
  have hpot : fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ))
      (affineBarotropicFlow a₀ b₀ v₀ t X) (Pi.single i 1) = 0 := by
    rw [fderiv_const_apply]; simp
  rw [haccel, hpot, Finset.sum_eq_zero fun j _ ↦ hstress j]; simp

/-- For any nonnegative expansion rate `0 ≤ v₀`, the time-varying affine flow
`affineBarotropicFlow 1 1 v₀` (whose Jacobian determinant `(1 + v₀ t)²` stays strictly positive
on `[0, expTFinal]`) paired with `expRhoRef • materialVelocity φ` satisfies
`IsPreFinalWeakSolution` on `[0, 1]^2 × [0, expTFinal]` for the Section 7.1 polytropic EOS. -/
theorem isPreFinalWeakSolution_affineBarotropic_polytropic {v₀ : ℝ} (hv : 0 ≤ v₀) :
    let φ := affineBarotropicFlow 1 1 v₀
    IsPreFinalWeakSolution (polytropicInternalEnergy expPRef expRhoRef expGamma)
      (fun _ ↦ 0) (fun _ ↦ expRhoRef) (Set.Icc 0 (fun _ ↦ 1)) expTFinal
      φ (fun t X ↦ expRhoRef • materialVelocity φ t X) := by
  intro φ
  have hγ : expGamma ≠ 1 := by rw [expGamma_eq]; norm_num
  have hρ_ne : expRhoRef ≠ 0 := by rw [expRhoRef_eq]; norm_num
  have hρ_pos : (0 : ℝ) < expRhoRef := by rw [expRhoRef_eq]; norm_num
  have hT : (0 : ℝ) ≤ expTFinal := by rw [expTFinal_eq]; norm_num
  have hab : (0 : Fin 2 → ℝ) ≤ fun _ ↦ 1 := fun _ ↦ zero_le_one
  exact isPreFinalWeakSolution_of_eulerLagrangeResidual_eq_zero hab hT
    (contDiffOn_polytropicInternalEnergy hγ hρ_ne) contDiff_const contDiff_const
    (contDiff_affineBarotropicFlow 1 1 v₀) (fun _ _ ↦ hρ_pos)
    (fun t ht X _ ↦ jacobianDet_affineBarotropicFlow_pos zero_lt_one zero_lt_one hv ht.1 X)
    (fun _ _ _ _ ↦ rfl)
    (fun t _ X _ ↦ eulerLagrangeResidual_affineBarotropicFlow_polytropic
      expPRef expRhoRef expGamma expRhoRef 1 1 v₀ t X)

/-- Uniform translational flow `φ(t, X) = X + t • c` in 2D. -/
def uniformTranslationFlow (c : Fin 2 → ℝ) (t : ℝ) (X : Fin 2 → ℝ) : Fin 2 → ℝ :=
  X + t • c

/-- Unapplied definitional unfolding of `uniformTranslationFlow`. -/
theorem uniformTranslationFlow_def (c : Fin 2 → ℝ) :
    uniformTranslationFlow c = fun t X ↦ X + t • c := by rfl

/-- Pointwise evaluation formula for `uniformTranslationFlow`. -/
@[simp, grind =]
theorem uniformTranslationFlow_apply (c : Fin 2 → ℝ) (t : ℝ) (X : Fin 2 → ℝ) :
    uniformTranslationFlow c t X = X + t • c := by rfl

/-- `uniformTranslationFlow c` is `C²` in space-time. -/
theorem contDiff_uniformTranslationFlow (c : Fin 2 → ℝ) :
    ContDiff ℝ 2 (Function.uncurry (uniformTranslationFlow c)) := by
  have hfun : Function.uncurry (uniformTranslationFlow c) =
      fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 + p.1 • c := rfl
  rw [hfun]
  exact contDiff_snd.add (contDiff_fst.smul contDiff_const)

/-- Deformation gradient of `uniformTranslationFlow c` is the `2 × 2` identity matrix. -/
theorem deformGrad_uniformTranslationFlow (c : Fin 2 → ℝ) (t : ℝ) (X : Fin 2 → ℝ) :
    deformGrad (uniformTranslationFlow c) t X = 1 := by
  ext i j
  rw [deformGrad_apply]
  have hproj : HasFDerivAt (fun Y : Fin 2 → ℝ ↦ Y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) X :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt
  have hfun : (fun Y : Fin 2 → ℝ ↦ uniformTranslationFlow c t Y i) =
      fun Y ↦ Y i + t * c i := by ext Y; simp [uniformTranslationFlow_apply]
  rw [hfun, (hproj.add_const (t * c i)).fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

/-- Jacobian determinant of `uniformTranslationFlow c` equals `1`. -/
theorem jacobianDet_uniformTranslationFlow (c : Fin 2 → ℝ) (t : ℝ) (X : Fin 2 → ℝ) :
    jacobianDet (uniformTranslationFlow c) t X = 1 := by
  rw [jacobianDet_apply, deformGrad_uniformTranslationFlow, Matrix.det_one]

/-- Material velocity of `uniformTranslationFlow c` equals `c`. -/
theorem materialVelocity_uniformTranslationFlow (c : Fin 2 → ℝ) (t : ℝ) (X : Fin 2 → ℝ) :
    materialVelocity (uniformTranslationFlow c) t X = c := by
  ext i
  rw [materialVelocity_apply]
  have hd : HasDerivAt (fun s : ℝ ↦ X i + s * c i) (c i) t := by
    simpa using ((hasDerivAt_id t).mul_const (c i)).const_add (X i)
  have hfun : (fun s : ℝ ↦ uniformTranslationFlow c s X i) = fun s ↦ X i + s * c i := by
    ext s; simp [uniformTranslationFlow_apply]
  rw [hfun, hd.deriv]

/-- Material acceleration of `uniformTranslationFlow c` vanishes identically. -/
theorem materialAccel_uniformTranslationFlow (c : Fin 2 → ℝ) (t : ℝ) (X : Fin 2 → ℝ) :
    materialAccel (uniformTranslationFlow c) t X = 0 := by
  ext i
  rw [materialAccel_apply]
  have hconst : (fun s : ℝ ↦ deriv (fun τ ↦ uniformTranslationFlow c τ X i) s) =
      fun _ ↦ c i := funext fun s ↦ by
    rw [← materialVelocity_apply, materialVelocity_uniformTranslationFlow]
  rw [hconst, deriv_const', Pi.zero_apply]

/-- Strong-form Euler–Lagrange residual vanishes identically for `uniformTranslationFlow c` under
constant reference density `r₀`, zero body potential, and `polytropicInternalEnergy`. -/
theorem eulerLagrangeResidual_uniformTranslation_polytropic
    (P_ref ρ_ref γ r₀ : ℝ) (c : Fin 2 → ℝ) (t : ℝ) (X : Fin 2 → ℝ) :
    eulerLagrangeResidual (polytropicInternalEnergy P_ref ρ_ref γ)
      (fun _ ↦ 0) (fun _ ↦ r₀) (uniformTranslationFlow c) t X = 0 := by
  ext i
  rw [congrFun₂ (eulerLagrangeResidual_def (polytropicInternalEnergy P_ref ρ_ref γ)
    (fun _ ↦ 0) (fun _ ↦ r₀) (uniformTranslationFlow c)) t X]
  dsimp only
  have haccel : materialAccel (uniformTranslationFlow c) t X i = 0 := by
    rw [materialAccel_uniformTranslationFlow]; rfl
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    piolaKirchhoffStress (polytropicInternalEnergy P_ref ρ_ref γ) r₀ 1
  have hstress : ∀ j : Fin 2, fderiv ℝ (fun Y : Fin 2 → ℝ ↦
      piolaKirchhoffStress (polytropicInternalEnergy P_ref ρ_ref γ) r₀
        (deformGrad (uniformTranslationFlow c) t Y) i j) X (Pi.single j 1) = 0 := fun j ↦ by
    have hconst : (fun Y : Fin 2 → ℝ ↦
        piolaKirchhoffStress (polytropicInternalEnergy P_ref ρ_ref γ) r₀
          (deformGrad (uniformTranslationFlow c) t Y) i j) = fun _ ↦ P₀ i j :=
      funext fun Y ↦ by rw [deformGrad_uniformTranslationFlow]
    rw [hconst, fderiv_const_apply]; simp
  have hpot : fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ))
      (uniformTranslationFlow c t X) (Pi.single i 1) = 0 := by
    rw [fderiv_const_apply]; simp
  rw [haccel, hpot, Finset.sum_eq_zero fun j _ ↦ hstress j]; simp

/-- For any translation velocity `c : Fin 2 → ℝ`,
`(uniformTranslationFlow c, fun _ _ ↦ expRhoRef • c)` satisfies the two-field pre-final weak
formulation `IsPreFinalWeakSolution` on `[0, 1]^2 × [0, expTFinal]` under zero body force and
the Section 7.1 polytropic EOS. -/
theorem isPreFinalWeakSolution_uniformTranslation_polytropic (c : Fin 2 → ℝ) :
    IsPreFinalWeakSolution (polytropicInternalEnergy expPRef expRhoRef expGamma)
      (fun _ ↦ 0) (fun _ ↦ expRhoRef) (Set.Icc 0 (fun _ ↦ 1)) expTFinal
      (uniformTranslationFlow c) (fun _ _ ↦ expRhoRef • c) := by
  have hγ : expGamma ≠ 1 := by rw [expGamma_eq]; norm_num
  have hρ_ne : expRhoRef ≠ 0 := by rw [expRhoRef_eq]; norm_num
  have hρ_pos : (0 : ℝ) < expRhoRef := by rw [expRhoRef_eq]; norm_num
  have hT : (0 : ℝ) ≤ expTFinal := by rw [expTFinal_eq]; norm_num
  have hab : (0 : Fin 2 → ℝ) ≤ fun _ ↦ 1 := fun _ ↦ zero_le_one
  exact isPreFinalWeakSolution_of_eulerLagrangeResidual_eq_zero hab hT
    (contDiffOn_polytropicInternalEnergy hγ hρ_ne) contDiff_const contDiff_const
    (contDiff_uniformTranslationFlow c) (fun _ _ ↦ hρ_pos)
    (fun t _ X _ ↦ by rw [jacobianDet_uniformTranslationFlow]; exact zero_lt_one)
    (fun t _ X _ ↦ by rw [materialVelocity_uniformTranslationFlow])
    (fun t _ X _ ↦ eulerLagrangeResidual_uniformTranslation_polytropic
      expPRef expRhoRef expGamma expRhoRef c t X)

private lemma integrable_Ioc_Icc_of_cont {a b : Fin 2 → ℝ} {T : ℝ}
    {f : ℝ × (Fin 2 → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f ((volume.restrict (Set.uIoc 0 T)).prod (volume.restrict (Set.Icc a b))) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Subset.rfl)

/-- For any translation velocity `c : Fin 2 → ℝ`,
`(uniformTranslationFlow c, fun _ _ ↦ expRhoRef • c)` is an exact solution of
`IsGaugeWeakSolution` on `[0, 1]^2 × [0, expTFinal]` for the Section 7.1 polytropic EOS. -/
theorem isGaugeWeakSolution_uniformTranslation_polytropic (c : Fin 2 → ℝ) :
    IsGaugeWeakSolution (polytropicInternalEnergy expPRef expRhoRef expGamma)
      (fun _ ↦ expRhoRef) 0 (fun _ ↦ 1) expTFinal expPRef
      (uniformTranslationFlow c) (fun _ _ ↦ expRhoRef • c) := by
  rw [isGaugeWeakSolution_iff]
  refine ⟨by rw [expTFinal_eq]; norm_num, fun _ ↦ zero_le_one,
    fun δφ hδφ ↦ ?_, fun δπ _ ↦ ?_⟩
  · have hstress_zero : ∀ t X,
        matInner ((materialPressure (polytropicInternalEnergy expPRef expRhoRef expGamma)
          expRhoRef (jacobianDet (uniformTranslationFlow c) t X) - expPRef) •
          (deformGrad (uniformTranslationFlow c) t X).adjugateᵀ)
          (spatialGradVec (δφ t) X) = 0 := fun t X ↦ by
      rw [jacobianDet_uniformTranslationFlow, exp_reference_gauge_pressure_zero, zero_smul,
        matInner_apply]
      simp
    simp only [hstress_zero, add_zero, MeasureTheory.integral_zero,
      intervalIntegral.integral_zero]
    let v : Fin 2 → ℝ := expRhoRef • c
    have hc_coord : ∀ i : Fin 2, ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ δφ p.1 p.2 i) := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.comp hδφ
    have hcd_t : ∀ (i : Fin 2) (t : ℝ) (X : Fin 2 → ℝ),
        HasDerivAt (fun s : ℝ ↦ δφ s X i)
          (fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ δφ q.1 q.2 i) (t, X) (1, 0)) t :=
      fun i t X ↦ by
        have hf : HasFDerivAt (fun q : ℝ × (Fin 2 → ℝ) ↦ δφ q.1 q.2 i)
            (fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ δφ q.1 q.2 i) (t, X)) (t, X) :=
          ((hc_coord i).differentiable one_ne_zero (t, X)).hasFDerivAt
        exact hf.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t X))
    have hvel_cont : Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ v ⬝ᵥ materialVelocity δφ p.1 p.2) := by
      simp_rw [dotProduct]
      refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
      have hfun : (fun p : ℝ × (Fin 2 → ℝ) ↦ materialVelocity δφ p.1 p.2 i) =
          fun p ↦ fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ δφ q.1 q.2 i) p (1, 0) :=
        funext fun p ↦ by rw [materialVelocity_apply, (hcd_t i p.1 p.2).deriv]
      rw [hfun]
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin 2 → ℝ))).continuous.comp
        ((hc_coord i).continuous_fderiv one_ne_zero)
    rw [MeasureTheory.intervalIntegral_integral_swap
      (integrable_Ioc_Icc_of_cont (f := Function.uncurry fun t X ↦ v ⬝ᵥ materialVelocity δφ t X)
        hvel_cont)]
    have hinner : (∫ X in Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1),
        ∫ t in (0 : ℝ)..expTFinal, v ⬝ᵥ materialVelocity δφ t X) =
        ∫ X in Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1), (v ⬝ᵥ δφ expTFinal X - v ⬝ᵥ δφ 0 X) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun X _ ↦ ?_
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) expTFinal,
          HasDerivAt (fun s : ℝ ↦ v ⬝ᵥ δφ s X) (v ⬝ᵥ materialVelocity δφ t X) t := fun t _ ↦ by
        simp_rw [dotProduct]
        refine HasDerivAt.fun_sum fun i _ ↦ ?_
        have hdi : HasDerivAt (fun s : ℝ ↦ δφ s X i) (materialVelocity δφ t X i) t := by
          rw [materialVelocity_apply]
          exact (hcd_t i t X).differentiableAt.hasDerivAt
        exact hdi.const_mul (v i)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hvel_cont.comp (Continuous.prodMk_left X)).intervalIntegrable 0 expTFinal)
    have hit : ∀ t₀ : ℝ, IntegrableOn (fun X : Fin 2 → ℝ ↦ v ⬝ᵥ δφ t₀ X)
        (Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1)) := fun t₀ ↦ by
      have hc : Continuous (fun X : Fin 2 → ℝ ↦ v ⬝ᵥ δφ t₀ X) := by
        simp_rw [dotProduct]
        exact continuous_finsetSum _ fun i _ ↦
          continuous_const.mul ((hc_coord i).continuous.comp (Continuous.prodMk_right t₀))
      exact hc.integrableOn_Icc
    rw [hinner, MeasureTheory.integral_sub (hit expTFinal) (hit 0)]
    dsimp only [v]
    ring
  · have hzero : ∀ t X,
        (expRhoRef • c) ⬝ᵥ δπ t X -
          expRhoRef * (materialVelocity (uniformTranslationFlow c) t X ⬝ᵥ δπ t X) = 0 := by
      intro t X
      rw [materialVelocity_uniformTranslationFlow, smul_dotProduct, smul_eq_mul, sub_self]
    simp_rw [hzero, MeasureTheory.integral_zero, intervalIntegral.integral_zero]

/-- Intended-domain joint satisfiability witness for `IsGaugeWeakSolution`: for the exact
Section 7.1 polytropic parameters on `[0, 1]^2 × [0, expTFinal]`, there exists a smooth
non-identity flow `φ` with `jacobianDet φ = 1 > 0` and strictly positive kinetic energy. -/
theorem exists_nontrivial_isGaugeWeakSolution_polytropic :
    ∃ φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ContDiff ℝ 2 (Function.uncurry φ) ∧
      Continuous (Function.uncurry π_tilde) ∧
      (∀ t X, jacobianDet φ t X = 1) ∧
      (∀ t X, 0 < jacobianDet φ t X) ∧
      (∃ t X, φ t X ≠ X) ∧
      (∀ t, 0 < ∫ X in Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1),
        kineticDensity (fun _ ↦ expRhoRef) φ t X) ∧
      IsGaugeWeakSolution (polytropicInternalEnergy expPRef expRhoRef expGamma)
        (fun _ ↦ expRhoRef) 0 (fun _ ↦ 1) expTFinal expPRef φ π_tilde := by
  let c : Fin 2 → ℝ := ![1, 0]
  refine ⟨uniformTranslationFlow c, fun _ _ ↦ expRhoRef • c,
    contDiff_uniformTranslationFlow c, continuous_const,
    jacobianDet_uniformTranslationFlow c,
    fun t X ↦ by rw [jacobianDet_uniformTranslationFlow]; exact zero_lt_one,
    ⟨1, 0, fun h ↦ by have h0 := congrFun h 0; simp [c, uniformTranslationFlow_apply] at h0⟩,
    fun t ↦ ?_, isGaugeWeakSolution_uniformTranslation_polytropic c⟩
  have hkin : ∀ X : Fin 2 → ℝ,
      kineticDensity (fun _ ↦ expRhoRef) (uniformTranslationFlow c) t X =
        (5 / 8 : ℝ) := fun X ↦ by
    rw [congrFun₂ (kineticDensity_def (fun _ ↦ expRhoRef) (uniformTranslationFlow c)) t X,
      materialVelocity_uniformTranslationFlow, dotProduct, Fin.sum_univ_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      expRhoRef_eq]
    norm_num
  simp_rw [hkin, MeasureTheory.setIntegral_const, smul_eq_mul]
  have hvol_pos : 0 < volume (Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1)) := by
    let box : Set (Fin 2 → ℝ) := Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1)
    have hopen : IsOpen box := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hpt : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ box := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
    have hsub : box ⊆ Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1) :=
      fun X hX ↦ ⟨fun i ↦ (hX i trivial).1.le, fun i ↦ (hX i trivial).2.le⟩
    exact (hopen.measure_pos volume ⟨_, hpt⟩).trans_le (measure_mono hsub)
  have hvol_real : 0 < volume.real (Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1)) :=
    ENNReal.toReal_pos hvol_pos.ne' isCompact_Icc.measure_lt_top.ne
  exact mul_pos hvol_real (by norm_num)

/-- Under constant ambient pressure `expPRef`, `(uniformTranslationFlow c, fun _ _ ↦ expRhoRef • c)`
is also an exact `IsFinalWeakSolution` on `[0, 1]^2 × [0, expTFinal]` for the Section 7.1
polytropic EOS (`isFinalWeakSolution_iff_isGaugeWeakSolution`). -/
theorem isFinalWeakSolution_uniformTranslation_polytropic (c : Fin 2 → ℝ) :
    IsFinalWeakSolution (polytropicInternalEnergy expPRef expRhoRef expGamma)
      (fun _ ↦ expRhoRef) 0 (fun _ ↦ 1) expTFinal (fun _ _ ↦ expPRef)
      (uniformTranslationFlow c) (fun _ _ ↦ expRhoRef • c) :=
  (isFinalWeakSolution_iff_isGaugeWeakSolution
    (contDiffOn_polytropicInternalEnergy (by rw [expGamma_eq]; norm_num)
      (by rw [expRhoRef_eq]; norm_num))
    continuous_const (contDiff_uniformTranslationFlow c) continuous_const
    (fun _ _ ↦ by rw [expRhoRef_eq]; norm_num)
    (fun _ _ _ _ ↦ by rw [jacobianDet_uniformTranslationFlow]; exact zero_lt_one)).mpr
      (isGaugeWeakSolution_uniformTranslation_polytropic c)

/-- Joint instantiation of continuous mass, linear momentum, angular momentum, and total energy
conservation (`ConservationLaws.lean`) on `uniformTranslationFlow c` under the Section 7.1
polytropic EOS. -/
theorem continuous_conservation_uniformTranslation_polytropic (c : Fin 2 → ℝ) (t : ℝ) :
    totalDeformedMass (fun _ ↦ expRhoRef) (uniformTranslationFlow c)
        (Set.Icc 0 (fun _ ↦ 1)) t =
      totalReferenceMass (fun _ ↦ expRhoRef) (Set.Icc 0 (fun _ ↦ 1)) ∧
    continuousLinearMomentum (fun _ _ ↦ expRhoRef • c) (Set.Icc 0 (fun _ ↦ 1)) expTFinal =
      continuousLinearMomentum (fun _ _ ↦ expRhoRef • c) (Set.Icc 0 (fun _ ↦ 1)) 0 ∧
    continuousAngularMomentum (uniformTranslationFlow c) (fun _ _ ↦ expRhoRef • c)
        (Set.Icc 0 (fun _ ↦ 1)) expTFinal =
      continuousAngularMomentum (uniformTranslationFlow c) (fun _ _ ↦ expRhoRef • c)
        (Set.Icc 0 (fun _ ↦ 1)) 0 ∧
    continuousTotalEnergy (polytropicInternalEnergy expPRef expRhoRef expGamma)
        (fun _ ↦ expRhoRef) expPRef (uniformTranslationFlow c)
        (Set.Icc 0 (fun _ ↦ 1)) expTFinal =
      continuousTotalEnergy (polytropicInternalEnergy expPRef expRhoRef expGamma)
        (fun _ ↦ expRhoRef) expPRef (uniformTranslationFlow c)
        (Set.Icc 0 (fun _ ↦ 1)) 0 := by
  have hsol := isGaugeWeakSolution_uniformTranslation_polytropic c
  have hφ := contDiff_uniformTranslationFlow c
  have hW : ContDiffOn ℝ 1
      (Function.uncurry (polytropicInternalEnergy expPRef expRhoRef expGamma))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    contDiffOn_polytropicInternalEnergy (by rw [expGamma_eq]; norm_num)
      (by rw [expRhoRef_eq]; norm_num)
  have hρ_pos : ∀ X ∈ Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1), (0 : ℝ) < expRhoRef :=
    fun _ _ ↦ by rw [expRhoRef_eq]; norm_num
  have hJ_pos : ∀ s ∈ Set.Icc 0 expTFinal, ∀ X ∈ Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1),
      0 < jacobianDet (uniformTranslationFlow c) s X :=
    fun _ _ _ _ ↦ by rw [jacobianDet_uniformTranslationFlow]; exact zero_lt_one
  refine ⟨continuous_mass_conservation_Icc fun _ _ ↦ by
      rw [jacobianDet_uniformTranslationFlow]; exact one_ne_zero,
    continuous_linear_momentum_conservation hsol,
    continuous_angular_momentum_conservation hsol (hφ.of_le one_le_two) continuous_const
      continuous_const,
    continuous_energy_conservation hsol hφ hW continuous_const continuous_const hρ_pos hJ_pos⟩

/-! ## 3. Discrete GLL Space-Time Non-Vacuity & Equilibrium Witness -/

private lemma poly_eval_cont (q : ℝ[X]) : Continuous fun x : ℝ ↦ q.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (q.hasDerivAt x).continuousAt

private lemma integral_edgePoly_neg_one_one {Nt : ℕ} (hNt : 1 ≤ Nt) {τ : Fin (Nt + 1) → ℝ}
    (hτ : Function.Injective τ) (hτ0 : τ 0 = -1) (hτ1 : τ (Fin.last Nt) = 1) (k : Fin Nt) :
    ∫ t in (-1 : ℝ)..1, (FiniteElement.edgePoly τ k).eval t = 1 := by
  rw [FiniteElement.edgePoly_integral_eq]
  have heval1 : ∀ m : Fin (Nt + 1), (FiniteElement.nodalPoly τ m).eval 1 =
      if m = Fin.last Nt then 1 else 0 := fun m ↦ by
    conv_lhs => rw [← hτ1]
    exact FiniteElement.nodalPoly_eval hτ m (Fin.last Nt)
  have heval0 : ∀ m : Fin (Nt + 1), (FiniteElement.nodalPoly τ m).eval (-1) =
      if m = 0 then 1 else 0 := fun m ↦ by
    conv_lhs => rw [← hτ0]
    exact FiniteElement.nodalPoly_eval hτ m 0
  have hsum : (∑ m : Fin (Nt + 1), if m.val ≤ k.val then
      (FiniteElement.nodalPoly τ m).eval 1 - (FiniteElement.nodalPoly τ m).eval (-1) else 0) =
      -1 := by
    rw [Finset.sum_eq_single (0 : Fin (Nt + 1))]
    · have h0_ne : (0 : Fin (Nt + 1)) ≠ Fin.last Nt := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_zero, Fin.val_last] at hv
        omega
      simp [heval1, heval0, h0_ne]
    · intro m _ hm
      split_ifs with hle
      · have hm_ne_last : m ≠ Fin.last Nt := by
          intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_last] at hv
          omega
        simp [heval1, heval0, hm_ne_last, hm]
      · rfl
    · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
  rw [hsum]; norm_num

private lemma sum_nodalMass1D_row {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (i : Fin (N + 1)) :
    (∑ i' : Fin (N + 1), FiniteElement.nodalMass1D ξ i i') =
      ∫ x in (-1 : ℝ)..1, (FiniteElement.nodalPoly ξ i).eval x := by
  have hcont : ∀ i' : Fin (N + 1), Continuous fun x : ℝ ↦
      (FiniteElement.nodalPoly ξ i).eval x * (FiniteElement.nodalPoly ξ i').eval x := fun i' ↦
    (poly_eval_cont (FiniteElement.nodalPoly ξ i)).mul
      (poly_eval_cont (FiniteElement.nodalPoly ξ i'))
  simp_rw [FiniteElement.nodalMass1D_apply]
  rw [← intervalIntegral.integral_finsetSum (fun i' _ ↦ (hcont i').intervalIntegrable (-1) 1)]
  congr 1; ext x
  rw [← Finset.mul_sum]
  have h1 : (∑ i' : Fin (N + 1), (FiniteElement.nodalPoly ξ i').eval x) = 1 := by
    simpa [Polynomial.eval_finsetSum] using
      congrArg (Polynomial.eval x) (FiniteElement.sum_nodalPoly hξ)
  rw [h1, mul_one]

private lemma sum_edgeMass1D_mul_diff {Nt : ℕ} (hNt : 1 ≤ Nt) {τ : Fin (Nt + 1) → ℝ}
    (hτ : Function.Injective τ) (hτ0 : τ 0 = -1) (hτ1 : τ (Fin.last Nt) = 1) (k : Fin Nt) :
    (∑ k' : Fin Nt, FiniteElement.edgeMass1D τ k k' * (τ k'.succ - τ k'.castSucc)) = 1 := by
  have hcont : ∀ k' : Fin Nt, Continuous fun t : ℝ ↦
      (FiniteElement.edgePoly τ k).eval t *
        ((τ k'.succ - τ k'.castSucc) * (FiniteElement.edgePoly τ k').eval t) := fun k' ↦
    (poly_eval_cont (FiniteElement.edgePoly τ k)).mul
      (continuous_const.mul (poly_eval_cont (FiniteElement.edgePoly τ k')))
  have hterm : ∀ k' : Fin Nt,
      FiniteElement.edgeMass1D τ k k' * (τ k'.succ - τ k'.castSucc) =
        ∫ t in (-1 : ℝ)..1, (FiniteElement.edgePoly τ k).eval t *
          ((τ k'.succ - τ k'.castSucc) * (FiniteElement.edgePoly τ k').eval t) := fun k' ↦ by
    rw [FiniteElement.edgeMass1D_apply, mul_comm, ← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum (fun k' _ ↦ (hcont k').intervalIntegrable (-1) 1)]
  have h1 : ∀ t : ℝ, (∑ k' : Fin Nt,
      (τ k'.succ - τ k'.castSucc) * (FiniteElement.edgePoly τ k').eval t) = 1 := fun t ↦ by
    simpa [Polynomial.eval_finsetSum] using
      congrArg (Polynomial.eval t) (FiniteElement.sum_edgePoly hNt hτ)
  have hint_eq : (∫ t in (-1 : ℝ)..1, ∑ k' : Fin Nt,
      (FiniteElement.edgePoly τ k).eval t *
        ((τ k'.succ - τ k'.castSucc) * (FiniteElement.edgePoly τ k').eval t)) =
      ∫ t in (-1 : ℝ)..1, (FiniteElement.edgePoly τ k).eval t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← Finset.mul_sum, h1 t, mul_one]
  rw [hint_eq, integral_edgePoly_neg_one_one hNt hτ hτ0 hτ1 k]

private lemma sum_nodalWeight_eq_two {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ) :
    (∑ i : Fin (N + 1), ∫ x in (-1 : ℝ)..1, (FiniteElement.nodalPoly ξ i).eval x) = 2 := by
  rw [← intervalIntegral.integral_finsetSum
    (fun i _ ↦ (poly_eval_cont (FiniteElement.nodalPoly ξ i)).intervalIntegrable (-1) 1)]
  have h1 : ∀ x : ℝ, (∑ i : Fin (N + 1), (FiniteElement.nodalPoly ξ i).eval x) = 1 := fun x ↦ by
    simpa [Polynomial.eval_finsetSum] using
      congrArg (Polynomial.eval x) (FiniteElement.sum_nodalPoly hξ)
  simp_rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  norm_num

private lemma sum_fin_succ_sub_castSucc_aux : ∀ {n : ℕ} (f : Fin (n + 1) → ℝ),
    (∑ k : Fin n, (f k.succ - f k.castSucc)) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub_castSucc_aux (fun k : Fin (n + 1) ↦ f k.castSucc)
    have hstep : (∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hstep, ih]; simp only [Fin.castSucc_zero, Fin.succ_last]; ring

private lemma transpose_spaceTimeEt_mulVec_const_time_aux {N Nt : ℕ} (p : SpatialNodeIdx N → ℝ) :
    (spaceTimeEt N Nt)ᵀ *ᵥ (fun (i, j, _) ↦ p (i, j)) =
      temporalTraceFinal N Nt *ᵥ p - temporalTraceInit N Nt *ᵥ p := by
  suffices h : ∀ ψ : PrimalNodeIdx N Nt → ℝ,
      ψ ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ (fun (i, j, _) ↦ p (i, j)) -
        (temporalTraceFinal N Nt *ᵥ p - temporalTraceInit N Nt *ᵥ p)) = 0 from
    sub_eq_zero.mp (dotProduct_self_eq_zero.mp (h _))
  intro ψ
  rw [dotProduct_sub, dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, spaceTimeEt_mulVec, dotProduct_temporalTraceFinal_mulVec,
    dotProduct_temporalTraceInit_mulVec]
  have hlhs : (FiniteElement.tensorGrad ψ).2.2 ⬝ᵥ (fun (i, j, _) ↦ p (i, j)) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (ψ (i, j, Fin.last Nt) - ψ (i, j, 0)) * p (i, j) := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sum_fin_succ_sub_castSucc_aux (fun k ↦ ψ (i, j, k)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [FiniteElement.tensorGrad_snd_snd_apply]
  rw [hlhs, sub_eq_zero, dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum3_prod {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ) :
    (∑ i : α, ∑ j : β, ∑ k : γ, f i * g j * h k) =
      (∑ i : α, f i) * (∑ j : β, g j) * (∑ k : γ, h k) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- Non-vacuity and exact solvability of the discrete GLL space-time system at equilibrium gauge
pressure `Pw = 0` for any spatial order `N : ℕ` and temporal order `1 ≤ Nt`: the affine flow
`φx (i, j, k) = ξ i + u₀ (τ k + 1)`, `φy (i, j, k) = ξ j + v₀ (τ k + 1)` with uniform physical
momentum density `expRhoRef * (u₀, v₀)` is an exact, time-varying (`u₀ ≠ 0`) solution of
`IsDiscreteSpaceTimeSolution` on `[-1, 1]^3`. -/
theorem exists_nontrivial_discrete_solution_gll (N : ℕ) {Nt : ℕ} (hNt : 1 ≤ Nt)
    {u₀ v₀ : ℝ} (hu₀ : u₀ ≠ 0) :
    let ξ := FiniteElement.symmGLLNodes N
    let τ := FiniteElement.symmGLLNodes Nt
    let φ0_x : SpatialNodeIdx N → ℝ := fun (i, _) ↦ ξ i
    let φ0_y : SpatialNodeIdx N → ℝ := fun (_, j) ↦ ξ j
    let φx : PrimalNodeIdx N Nt → ℝ := fun (i, _, k) ↦ ξ i + u₀ * (τ k + 1)
    let φy : PrimalNodeIdx N Nt → ℝ := fun (_, j, k) ↦ ξ j + v₀ * (τ k + 1)
    ∃ (πhat0_x πhat0_y πhat1_x πhat1_y : SpatialNodeIdx N → ℝ)
      (πx πy : TauEdgeIdx N Nt → ℝ),
      IsDiscreteSpaceTimeSolution ξ ξ τ expRhoRef (fun _ _ _ ↦ 0)
        φ0_x φ0_y πhat0_x πhat0_y πx πy φx φy πhat1_x πhat1_y ∧
      φx (0, 0, Fin.last Nt) ≠ φx (0, 0, 0) ∧
      πx ≠ 0 ∧
      spatialRefIntegral (spatialDualExpand ξ ξ πhat0_x) = 4 * expRhoRef * u₀ ∧
      spatialRefIntegral (spatialDualExpand ξ ξ πhat1_x) =
        spatialRefIntegral (spatialDualExpand ξ ξ πhat0_x) := by
  intro ξ τ φ0_x φ0_y φx φy
  have hξ := FiniteElement.injective_symmGLLNodes N
  have hτ := FiniteElement.injective_symmGLLNodes Nt
  have hτ0 : τ 0 = -1 := FiniteElement.symmGLLNodes_zero Nt
  have hτ1 : τ (Fin.last Nt) = 1 := FiniteElement.symmGLLNodes_last hNt
  have hρ : (0 : ℝ) < expRhoRef := by rw [expRhoRef_eq]; norm_num
  let w : Fin (N + 1) → ℝ := fun i ↦ ∫ x in (-1 : ℝ)..1, (FiniteElement.nodalPoly ξ i).eval x
  let πhat0_x : SpatialNodeIdx N → ℝ := fun (i, j) ↦ expRhoRef * u₀ * w i * w j
  let πhat0_y : SpatialNodeIdx N → ℝ := fun (i, j) ↦ expRhoRef * v₀ * w i * w j
  let πx : TauEdgeIdx N Nt → ℝ := fun (i, j, _) ↦ πhat0_x (i, j)
  let πy : TauEdgeIdx N Nt → ℝ := fun (i, j, _) ↦ πhat0_y (i, j)
  have hEt_x : spaceTimeEt N Nt *ᵥ φx = fun (_, _, k) ↦ u₀ * (τ k.succ - τ k.castSucc) := by
    ext ⟨i, j, k⟩
    rw [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply]
    dsimp only [φx]; ring
  have hEt_y : spaceTimeEt N Nt *ᵥ φy = fun (_, _, k) ↦ v₀ * (τ k.succ - τ k.castSucc) := by
    ext ⟨i, j, k⟩
    rw [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply]
    dsimp only [φy]; ring
  have hmass_mul : ∀ (c : ℝ),
      velocityMassMatrix ξ ξ τ expRhoRef *ᵥ (fun (_, _, k) ↦ c * (τ k.succ - τ k.castSucc)) =
        fun (i, j, _) ↦ expRhoRef * c * w i * w j := by
    intro c
    ext ⟨i, j, k⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, velocityMassMatrix_tensor_apply]
    have hfactor : ∀ (i' j' : Fin (N + 1)) (k' : Fin Nt),
        expRhoRef * (FiniteElement.nodalMass1D ξ i i' * FiniteElement.nodalMass1D ξ j j' *
          FiniteElement.edgeMass1D τ k k') * (c * (τ k'.succ - τ k'.castSucc)) =
        ((expRhoRef * c) * FiniteElement.nodalMass1D ξ i i') *
          FiniteElement.nodalMass1D ξ j j' *
          (FiniteElement.edgeMass1D τ k k' * (τ k'.succ - τ k'.castSucc)) := by
      intro i' j' k'; ring
    simp_rw [hfactor]
    rw [sum3_prod (fun i' ↦ (expRhoRef * c) * FiniteElement.nodalMass1D ξ i i')
        (fun j' ↦ FiniteElement.nodalMass1D ξ j j')
        (fun k' ↦ FiniteElement.edgeMass1D τ k k' * (τ k'.succ - τ k'.castSucc)),
      sum_edgeMass1D_mul_diff hNt hτ hτ0 hτ1 k, mul_one,
      sum_nodalMass1D_row hξ j, ← Finset.mul_sum, sum_nodalMass1D_row hξ i]
  have hconst_x : (velocityMassMatrix ξ ξ τ expRhoRef)⁻¹ *ᵥ πx - spaceTimeEt N Nt *ᵥ φx = 0 := by
    rw [algebraicConstitutive_iff_eq_mulVec hρ hξ hξ hτ, hEt_x, hmass_mul u₀]
  have hconst_y : (velocityMassMatrix ξ ξ τ expRhoRef)⁻¹ *ᵥ πy - spaceTimeEt N Nt *ᵥ φy = 0 := by
    rw [algebraicConstitutive_iff_eq_mulVec hρ hξ hξ hτ, hEt_y, hmass_mul v₀]
  have hmom_x : (spaceTimeEt N Nt)ᵀ *ᵥ πx +
      discretePKMatrix ξ ξ τ (fun _ _ _ ↦ 0) *ᵥ φy -
      temporalTraceFinal N Nt *ᵥ πhat0_x = -(temporalTraceInit N Nt *ᵥ πhat0_x) := by
    rw [discretePKMatrix_zero, Matrix.zero_mulVec, add_zero,
      transpose_spaceTimeEt_mulVec_const_time_aux πhat0_x]
    ext ⟨i, j, k⟩; simp
  have hmom_y : (spaceTimeEt N Nt)ᵀ *ᵥ πy -
      discretePKMatrix ξ ξ τ (fun _ _ _ ↦ 0) *ᵥ φx -
      temporalTraceFinal N Nt *ᵥ πhat0_y = -(temporalTraceInit N Nt *ᵥ πhat0_y) := by
    rw [discretePKMatrix_zero, Matrix.zero_mulVec, sub_zero,
      transpose_spaceTimeEt_mulVec_const_time_aux πhat0_y]
    ext ⟨i, j, k⟩; simp
  have hinit_x : (temporalTraceInit N Nt)ᵀ *ᵥ φx = φ0_x := by
    ext ⟨i, j⟩; rw [transpose_temporalTraceInit_mulVec]; simp [φx, φ0_x, hτ0]
  have hinit_y : (temporalTraceInit N Nt)ᵀ *ᵥ φy = φ0_y := by
    ext ⟨i, j⟩; rw [transpose_temporalTraceInit_mulVec]; simp [φy, φ0_y, hτ0]
  have hφ_ne : φx (0, 0, Fin.last Nt) ≠ φx (0, 0, 0) := by
    intro heq
    dsimp only [φx] at heq
    rw [hτ1, hτ0] at heq
    have hu0 : u₀ = 0 := by linarith
    exact hu₀ hu0
  have hmom_tot : spatialRefIntegral (spatialDualExpand ξ ξ πhat0_x) = 4 * expRhoRef * u₀ := by
    rw [spatialRefIntegral_dual_eq_sum hξ hξ, Fintype.sum_prod_type]
    have hsum : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), πhat0_x (i, j)) =
        expRhoRef * u₀ * (∑ i : Fin (N + 1), w i) * (∑ j : Fin (N + 1), w j) := by
      simp only [πhat0_x, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum, sum_nodalWeight_eq_two hξ]
    ring
  have hπx_ne : πx ≠ 0 := by
    intro h0
    have hπ0 : πhat0_x = 0 := by ext ⟨i, j⟩; exact congrFun h0 (i, j, ⟨0, by omega⟩)
    rw [hπ0] at hmom_tot
    have hzero : spatialRefIntegral (spatialDualExpand ξ ξ (0 : SpatialNodeIdx N → ℝ)) = 0 := by
      rw [spatialRefIntegral_dual_eq_sum hξ hξ]; simp
    rw [hzero, expRhoRef_eq] at hmom_tot
    have hu0 : u₀ = 0 := by linarith
    exact hu₀ hu0
  refine ⟨πhat0_x, πhat0_y, πhat0_x, πhat0_y, πx, πy, ?_, hφ_ne, hπx_ne, hmom_tot, rfl⟩
  rw [isDiscreteSpaceTimeSolution_iff]
  exact ⟨hconst_x, hconst_y, hmom_x, hmom_y, hinit_x, hinit_y⟩

private lemma sum3_prod_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {F : α → β → γ → ℝ} (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ)
    (hF : ∀ i j k, F i j k = f i * g j * h k) :
    (∑ i : α, ∑ j : β, ∑ k : γ, F i j k) =
      (∑ i : α, f i) * (∑ j : β, g j) * (∑ k : γ, h k) := by
  simp_rw [hF]; exact sum3_prod f g h

private lemma psi0Expand_affine {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (a b c d x y t : ℝ)
    (hlin_x : (∑ i : Fin (N + 1), ξ i * (FiniteElement.nodalPoly ξ i).eval x) = x)
    (hlin_y : (∑ j : Fin (N + 1), η j * (FiniteElement.nodalPoly η j).eval y) = y)
    (hlin_t : (∑ k : Fin (Nt + 1), τ k * (FiniteElement.nodalPoly τ k).eval t) = t) :
    psi0Expand ξ η τ (fun (i, j, k) ↦ a * ξ i + b * η j + c * τ k + d) x y t =
      a * x + b * y + c * t + d := by
  have hsum : ∀ (M : ℕ) (ζ : Fin (M + 1) → ℝ), Function.Injective ζ → ∀ s : ℝ,
      (∑ i : Fin (M + 1), (FiniteElement.nodalPoly ζ i).eval s) = 1 := fun M ζ hζ s ↦ by
    simpa [Polynomial.eval_finsetSum] using
      congrArg (Polynomial.eval s) (FiniteElement.sum_nodalPoly hζ)
  rw [psi0Expand_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ∑ k : Fin (Nt + 1),
      a * ξ i * ((FiniteElement.nodalPoly ξ i).eval x *
        (FiniteElement.nodalPoly η j).eval y * (FiniteElement.nodalPoly τ k).eval t)) =
      a * x := by
    rw [sum3_prod_eq (fun i ↦ a * (ξ i * (FiniteElement.nodalPoly ξ i).eval x))
        (fun j ↦ (FiniteElement.nodalPoly η j).eval y)
        (fun k ↦ (FiniteElement.nodalPoly τ k).eval t) (fun _ _ _ ↦ by ring),
      hsum Nt τ hτ t, hsum N η hη y, ← Finset.mul_sum, hlin_x]
    ring
  have h2 : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ∑ k : Fin (Nt + 1),
      b * η j * ((FiniteElement.nodalPoly ξ i).eval x *
        (FiniteElement.nodalPoly η j).eval y * (FiniteElement.nodalPoly τ k).eval t)) =
      b * y := by
    rw [sum3_prod_eq (fun i ↦ b * (FiniteElement.nodalPoly ξ i).eval x)
        (fun j ↦ η j * (FiniteElement.nodalPoly η j).eval y)
        (fun k ↦ (FiniteElement.nodalPoly τ k).eval t) (fun _ _ _ ↦ by ring),
      hsum Nt τ hτ t, hlin_y, ← Finset.mul_sum, hsum N ξ hξ x]
    ring
  have h3 : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ∑ k : Fin (Nt + 1),
      c * τ k * ((FiniteElement.nodalPoly ξ i).eval x *
        (FiniteElement.nodalPoly η j).eval y * (FiniteElement.nodalPoly τ k).eval t)) =
      c * t := by
    rw [sum3_prod_eq (fun i ↦ c * (FiniteElement.nodalPoly ξ i).eval x)
        (fun j ↦ (FiniteElement.nodalPoly η j).eval y)
        (fun k ↦ τ k * (FiniteElement.nodalPoly τ k).eval t) (fun _ _ _ ↦ by ring),
      hlin_t, hsum N η hη y, ← Finset.mul_sum, hsum N ξ hξ x]
    ring
  have h4 : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ∑ k : Fin (Nt + 1),
      d * ((FiniteElement.nodalPoly ξ i).eval x *
        (FiniteElement.nodalPoly η j).eval y * (FiniteElement.nodalPoly τ k).eval t)) =
      d := by
    rw [sum3_prod_eq (fun i ↦ d * (FiniteElement.nodalPoly ξ i).eval x)
        (fun j ↦ (FiniteElement.nodalPoly η j).eval y)
        (fun k ↦ (FiniteElement.nodalPoly τ k).eval t) (fun _ _ _ ↦ by ring),
      hsum Nt τ hτ t, hsum N η hη y, ← Finset.mul_sum, hsum N ξ hξ x]
    ring
  rw [h1, h2, h3, h4]

/-- For `1 ≤ N` and `1 ≤ Nt`, the discrete deformation gradient `discreteGrad2DMatrix` of the
affine GLL solution `φx (i, j, k) = ξ i + u₀ (τ k + 1)`, `φy (i, j, k) = ξ j + v₀ (τ k + 1)`
equals the `2 × 2` identity matrix everywhere on `ℝ³` with determinant `1`. -/
theorem discreteGrad2DMatrix_affine_gll_eq_one {N Nt : ℕ} (hN : 1 ≤ N) (hNt : 1 ≤ Nt)
    (u₀ v₀ x y t : ℝ) :
    let ξ := FiniteElement.symmGLLNodes N
    let τ := FiniteElement.symmGLLNodes Nt
    let φx : PrimalNodeIdx N Nt → ℝ := fun (i, _, k) ↦ ξ i + u₀ * (τ k + 1)
    let φy : PrimalNodeIdx N Nt → ℝ := fun (_, j, k) ↦ ξ j + v₀ * (τ k + 1)
    discreteGrad2DMatrix ξ ξ τ φx φy x y t = 1 ∧
      (discreteGrad2DMatrix ξ ξ τ φx φy x y t).det = 1 := by
  intro ξ τ φx φy
  have hξ := FiniteElement.injective_symmGLLNodes N
  have hτ := FiniteElement.injective_symmGLLNodes Nt
  have hlin : ∀ {M : ℕ} (hM : 1 ≤ M) {ζ : Fin (M + 1) → ℝ} (hζ : Function.Injective ζ) (s : ℝ),
      (∑ i : Fin (M + 1), ζ i * (FiniteElement.nodalPoly ζ i).eval s) = s := by
    intro M hM ζ hζ s
    have hdeg : (Polynomial.X : ℝ[X]).degree < ((M + 1 : ℕ) : WithBot ℕ) :=
      Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (by simp; omega))
    simpa [Polynomial.eval_finsetSum] using
      congrArg (Polynomial.eval s) (FiniteElement.nodalPoly_reproduce hζ Polynomial.X hdeg)
  have hφx_eval : ∀ x' y' t', psi0Expand ξ ξ τ φx x' y' t' = x' + u₀ * (t' + 1) := by
    intro x' y' t'
    have hfun : φx = fun (i, j, k) ↦ 1 * ξ i + 0 * ξ j + u₀ * τ k + u₀ := by
      ext ⟨i, j, k⟩; dsimp only [φx]; ring
    rw [hfun, psi0Expand_affine hξ hξ hτ 1 0 u₀ u₀ x' y' t' (hlin hN hξ x')
      (hlin hN hξ y') (hlin hNt hτ t')]
    ring
  have hφy_eval : ∀ x' y' t', psi0Expand ξ ξ τ φy x' y' t' = y' + v₀ * (t' + 1) := by
    intro x' y' t'
    have hfun : φy = fun (i, j, k) ↦ 0 * ξ i + 1 * ξ j + v₀ * τ k + v₀ := by
      ext ⟨i, j, k⟩; dsimp only [φy]; ring
    rw [hfun, psi0Expand_affine hξ hξ hτ 0 1 v₀ v₀ x' y' t' (hlin hN hξ x')
      (hlin hN hξ y') (hlin hNt hτ t')]
    ring
  have hd_xx : deriv (fun s ↦ psi0Expand ξ ξ τ φx s y t) x = 1 := by simp_rw [hφx_eval]; simp
  have hd_xy : deriv (fun s ↦ psi0Expand ξ ξ τ φx x s t) y = 0 := by simp_rw [hφx_eval]; simp
  have hd_yx : deriv (fun s ↦ psi0Expand ξ ξ τ φy s y t) x = 0 := by simp_rw [hφy_eval]; simp
  have hd_yy : deriv (fun s ↦ psi0Expand ξ ξ τ φy x s t) y = 1 := by simp_rw [hφy_eval]; simp
  have hgrad : discreteGrad2DMatrix ξ ξ τ φx φy x y t = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, discreteGrad2DMatrix_zero_zero, Matrix.one_apply_eq]; exact hd_xx
    · simp only [Fin.zero_eta, Fin.mk_one, discreteGrad2DMatrix_zero_one]
      rw [Matrix.one_apply_ne (by decide)]; exact hd_xy
    · simp only [Fin.zero_eta, Fin.mk_one, discreteGrad2DMatrix_one_zero]
      rw [Matrix.one_apply_ne (by decide)]; exact hd_yx
    · simp only [Fin.mk_one, discreteGrad2DMatrix_one_one, Matrix.one_apply_eq]; exact hd_yy
  exact ⟨hgrad, by rw [hgrad, Matrix.det_one]⟩

/-- Section 7.1 polytropic gauge pressure law `P_w(J) = P_ref * J^(-γ) - P_env` for reference
density `ρ_ref` (`P_W(ρ_ref, J) - P_env`), smooth (`ContDiffOn ℝ 1`) on `Set.Ioi 0`. -/
noncomputable def polytropicGaugePressureLaw (P_ref γ P_env J : ℝ) : ℝ :=
  P_ref * J ^ (-γ) - P_env

theorem polytropicGaugePressureLaw_def (P_ref γ P_env : ℝ) :
    polytropicGaugePressureLaw P_ref γ P_env = fun J ↦ P_ref * J ^ (-γ) - P_env := by rfl

@[simp, grind =]
theorem polytropicGaugePressureLaw_apply (P_ref γ P_env J : ℝ) :
    polytropicGaugePressureLaw P_ref γ P_env J = P_ref * J ^ (-γ) - P_env := by rfl

theorem polytropicGaugePressureLaw_eq_materialPressure {P_ref ρ_ref γ P_env J : ℝ}
    (hγ : γ ≠ 1) (hρ : ρ_ref ≠ 0) (hJ : 0 < J) :
    polytropicGaugePressureLaw P_ref γ P_env J =
      materialPressure (polytropicInternalEnergy P_ref ρ_ref γ) ρ_ref J - P_env := by
  rw [polytropicGaugePressureLaw_apply,
    materialPressure_polytropicInternalEnergy_apply hγ hρ hρ hJ, div_right_comm, div_self hρ,
    one_div, Real.inv_rpow hJ.le, ← Real.rpow_neg hJ.le]

theorem contDiffOn_polytropicGaugePressureLaw (P_ref γ P_env : ℝ) :
    ContDiffOn ℝ 1 (polytropicGaugePressureLaw P_ref γ P_env) (Set.Ioi 0) := by
  have hfun : polytropicGaugePressureLaw P_ref γ P_env = fun J : ℝ ↦ P_ref * J ^ (-γ) - P_env :=
    rfl
  rw [hfun]
  exact (contDiffOn_const.mul
    (contDiffOn_id.rpow contDiffOn_const fun J hJ ↦ ne_of_gt hJ)).sub contDiffOn_const

/-- Nonlinear polytropic local well-posedness on Gauss–Lobatto–Legendre space-time elements:
for any `1 ≤ N`, `1 ≤ Nt`, and Section 7.1 polytropic parameters `(P_ref, γ, P_env)`, there exist
`R, δ, ρ_min > 0` such that for all `ρ₀ ≥ ρ_min` and initial data within `δ` of the reference
state, the nonlinear polytropic space-time system admits a unique solution in `closedBall 0 R`
with `1 / 2 ≤ det F_h ≤ 3 / 2` everywhere on `[-1, 1]^3`. -/
theorem existsUnique_nonlinear_polytropic_gll (N Nt : ℕ) (hN : 1 ≤ N) (hNt : 1 ≤ Nt)
    (P_ref γ P_env : ℝ) :
    let ξ := FiniteElement.symmGLLNodes N
    let τ := FiniteElement.symmGLLNodes Nt
    ∃ R > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ ρ_min > (0 : ℝ),
      ∀ {ρ₀ : ℝ}, ρ_min ≤ ρ₀ →
      ∀ (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ),
        ‖φ0_x - (fun p : SpatialNodeIdx N ↦ ξ p.1)‖ ≤ δ →
        ‖φ0_y - (fun p : SpatialNodeIdx N ↦ ξ p.2)‖ ≤ δ →
        ‖πhat0_x‖ ≤ δ →
        ‖πhat0_y‖ ≤ δ →
        ∃! sol : { s : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ) ×
            (PrimalNodeIdx N Nt → ℝ) × (PrimalNodeIdx N Nt → ℝ) ×
            (SpatialNodeIdx N → ℝ) × (SpatialNodeIdx N → ℝ) //
            (spaceTimeEt N Nt *ᵥ s.2.2.1, spaceTimeEt N Nt *ᵥ s.2.2.2.1) ∈
              Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R },
          IsDiscreteSpaceTimeSolution ξ ξ τ ρ₀
            (fun x y t ↦ polytropicGaugePressureLaw P_ref γ P_env
              (discreteGrad2DMatrix ξ ξ τ sol.1.2.2.1 sol.1.2.2.2.1 x y t).det)
            φ0_x φ0_y πhat0_x πhat0_y
            sol.1.1 sol.1.2.1 sol.1.2.2.1 sol.1.2.2.2.1 sol.1.2.2.2.2.1 sol.1.2.2.2.2.2 ∧
          (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
            (1 / 2 : ℝ) ≤ (discreteGrad2DMatrix ξ ξ τ sol.1.2.2.1 sol.1.2.2.2.1 x y t).det ∧
            (discreteGrad2DMatrix ξ ξ τ sol.1.2.2.1 sol.1.2.2.2.1 x y t).det ≤ 3 / 2) :=
  existsUnique_nonlinear_isDiscreteSpaceTimeSolution_local hN hNt
    (FiniteElement.injective_symmGLLNodes N) (FiniteElement.injective_symmGLLNodes N)
    (FiniteElement.injective_symmGLLNodes Nt)
    (polytropicGaugePressureLaw P_ref γ P_env)
    (contDiffOn_polytropicGaugePressureLaw P_ref γ P_env)

/-- Multi-slab nonlinear polytropic local well-posedness and exact conservation on Gauss–Lobatto–
Legendre space-time elements: for any `1 ≤ N`, `1 ≤ Nt`, horizon `K : ℕ`, and Section 7.1
polytropic parameters `(P_ref, γ, P_env)`, there exist `R, δ, ρ_min > 0` such that for all
`ρ₀ ≥ ρ_min` and initial data within `δ` of equilibrium, there exists a multi-slab
`IsTimeStackedSolution` on `0, ..., K` with `1 / 2 ≤ det F_h^m ≤ 3 / 2`, exact stacked linear
and angular momentum conservation, and slab-wise uniqueness within `closedBall 0 R`. -/
theorem exists_nonlinear_polytropic_timeStacked_gll (N Nt K : ℕ) (hN : 1 ≤ N) (hNt : 1 ≤ Nt)
    (P_ref γ P_env : ℝ) :
    let ξ := FiniteElement.symmGLLNodes N
    let τ := FiniteElement.symmGLLNodes Nt
    ∃ R > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ ρ_min > (0 : ℝ),
      ∀ {ρ₀ : ℝ}, ρ_min ≤ ρ₀ →
      ∀ (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ),
        ‖φ0_x - (fun p : SpatialNodeIdx N ↦ ξ p.1)‖ ≤ δ →
        ‖φ0_y - (fun p : SpatialNodeIdx N ↦ ξ p.2)‖ ≤ δ →
        ‖πhat0_x‖ ≤ δ → ‖πhat0_y‖ ≤ δ →
        ∃ (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
          (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ),
          IsTimeStackedSolution ξ ξ τ ρ₀
            (fun m x y t ↦ polytropicGaugePressureLaw P_ref γ P_env
              (discreteGrad2DMatrix ξ ξ τ (φx m) (φy m) x y t).det)
            φ0_x φ0_y πhat0_x πhat0_y πx πy φx φy πhat1_x πhat1_y K ∧
          (∀ m : ℕ, m ≤ K →
            (spaceTimeEt N Nt *ᵥ φx m, spaceTimeEt N Nt *ᵥ φy m) ∈
              Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R ∧
            (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
              (1 / 2 : ℝ) ≤ (discreteGrad2DMatrix ξ ξ τ (φx m) (φy m) x y t).det ∧
              (discreteGrad2DMatrix ξ ξ τ (φx m) (φy m) x y t).det ≤ 3 / 2)) ∧
          (discreteTotalMomentum ξ ξ (πhat1_x K) = discreteTotalMomentum ξ ξ πhat0_x ∧
            discreteTotalMomentum ξ ξ (πhat1_y K) = discreteTotalMomentum ξ ξ πhat0_y) ∧
          discreteTotalAngularMomentum ((temporalTraceFinal N Nt)ᵀ *ᵥ φx K)
              ((temporalTraceFinal N Nt)ᵀ *ᵥ φy K) (πhat1_x K) (πhat1_y K) =
            discreteTotalAngularMomentum φ0_x φ0_y πhat0_x πhat0_y ∧
          ∀ πx' πy' φx' φy' πhat1_x' πhat1_y',
            IsTimeStackedSolution ξ ξ τ ρ₀
              (fun m x y t ↦ polytropicGaugePressureLaw P_ref γ P_env
                (discreteGrad2DMatrix ξ ξ τ (φx' m) (φy' m) x y t).det)
              φ0_x φ0_y πhat0_x πhat0_y πx' πy' φx' φy' πhat1_x' πhat1_y' K →
            (∀ m : ℕ, m ≤ K →
              (spaceTimeEt N Nt *ᵥ φx' m, spaceTimeEt N Nt *ᵥ φy' m) ∈
                Metric.closedBall (0 : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)) R) →
            ∀ m : ℕ, m ≤ K → πx' m = πx m ∧ πy' m = πy m ∧ φx' m = φx m ∧
              φy' m = φy m ∧ πhat1_x' m = πhat1_x m ∧ πhat1_y' m = πhat1_y m :=
  exists_nonlinear_isTimeStackedSolution_local hN hNt
    (FiniteElement.injective_symmGLLNodes N) (FiniteElement.injective_symmGLLNodes N)
    (FiniteElement.injective_symmGLLNodes Nt)
    (polytropicGaugePressureLaw P_ref γ P_env)
    (contDiffOn_polytropicGaugePressureLaw P_ref γ P_env) K

/-- Unconditional Section 7.1 multi-slab GLL witness for `K + 1` time-stacked elements with
reference density `expRhoRef = 1.25`, nonzero constant gauge pressure `c > 0`, and exact
conservation of total linear momentum (`1`) and total angular momentum (`-1`). -/
theorem exists_nontrivial_exp_timeStacked_gll (N : ℕ) {Nt K : ℕ} (hNt : 1 ≤ Nt) :
    let ξ := FiniteElement.symmGLLNodes N
    let τ := FiniteElement.symmGLLNodes Nt
    let φ0_x : SpatialNodeIdx N → ℝ := fun (i, _) ↦ ξ i
    let φ0_y : SpatialNodeIdx N → ℝ := fun (_, j) ↦ ξ j
    let πhat0_x : SpatialNodeIdx N → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
    let πhat0_y : SpatialNodeIdx N → ℝ := 0
    τ 0 = -1 ∧ τ (Fin.last Nt) = 1 ∧
    discreteTotalMomentum ξ ξ πhat0_x = 1 ∧
    discreteTotalAngularMomentum φ0_x φ0_y πhat0_x πhat0_y = -1 ∧
    ∃ (c : ℝ) (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
      (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ),
      0 < c ∧
      IsTimeStackedSolution ξ ξ τ expRhoRef (fun _ _ _ _ ↦ c) φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y K ∧
      (discreteTotalMomentum ξ ξ (πhat1_x K) = discreteTotalMomentum ξ ξ πhat0_x ∧
        discreteTotalMomentum ξ ξ (πhat1_y K) = discreteTotalMomentum ξ ξ πhat0_y) ∧
      discreteTotalAngularMomentum ((temporalTraceFinal N Nt)ᵀ *ᵥ φx K)
          ((temporalTraceFinal N Nt)ᵀ *ᵥ φy K) (πhat1_x K) (πhat1_y K) =
        discreteTotalAngularMomentum φ0_x φ0_y πhat0_x πhat0_y :=
  exists_nontrivial_timeStacked_nonzero_pressure_gll N hNt
    (by rw [expRhoRef_eq]; norm_num : (0 : ℝ) < expRhoRef)

end

end Papers.arxiv_2512_08841
