module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2507_17697.GeneralVariationalLaplaceCounterexampleModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Moments.Variance

/-!
# Explicit Derivatives, Score, and Fisher Exchange Identities for the Counterexample

This module develops the first and second parameter derivatives `ceDerivQ` and `ceDeriv2Q` of the
marginal density `qY`, the global integrable envelope `ceEnvY`, the score function `ceScore`, the
second derivative `d2pJoint` of `pJoint`, and both the literal and intended
differentiation-under-the-integral equations (`fisherconditions`) for the shrinking-scale
counterexample density family `pJoint` in Janis Keck, *Frequentist Asymptotics of Variational
Laplace* (`arXiv:2507.17697`).

## Main declarations

* `Papers.arxiv_2507_17697.ceDerivQ`, `Papers.arxiv_2507_17697.ceDeriv2Q`: explicit first and
  second `θ`-derivatives of `qY θ y`, with `hasDerivAt_qY`, `hasDerivAt_ceDerivQ`,
  integrability, and vanishing integrals `integral_ceDerivQ_eq_zero`,
  `integral_ceDeriv2Q_eq_zero`.
* `Papers.arxiv_2507_17697.ceEnvY`: globally integrable `θ`-uniform envelope dominating `qY` and
  `|ceDerivQ|`.
* `Papers.arxiv_2507_17697.ceScore`: parametric score `ceScore θ (y, z)` with
  `hasDerivAt_log_pJoint`, `ceScore_zero`, and `measurable_ceScore`.
* `Papers.arxiv_2507_17697.d2pJoint`, `Papers.arxiv_2507_17697.hasDerivAt_dpJoint`,
  `Papers.arxiv_2507_17697.integrable_d2pJoint`,
  `Papers.arxiv_2507_17697.integral_d2pJoint_eq_zero`: explicit second parameter derivative of
  `pJoint` and its vanishing integral.
* `Papers.arxiv_2507_17697.hasDerivAt_integral_qY`,
  `Papers.arxiv_2507_17697.fisherconditions_first`,
  `Papers.arxiv_2507_17697.fisherconditions_second`: global differentiation under the integral
  sign for `qY` and `pJoint` (both literal and intended forms).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_17697

/-! ### 1. Explicit Derivatives `ceDerivQ` and `ceDeriv2Q` of `qY` -/

private lemma hasDerivAt_cutoffChi (θ : ℝ) : HasDerivAt cutoffChi (deriv cutoffChi θ) θ :=
  (contDiff_cutoffChi.differentiable (by norm_num)).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_cutoffChi (θ : ℝ) :
    HasDerivAt (deriv cutoffChi) (deriv (deriv cutoffChi) θ) θ :=
  (((contDiff_succ_iff_deriv (n := 2)).mp
    contDiff_cutoffChi).2.2.differentiable (by norm_num)).differentiableAt.hasDerivAt

private lemma differentiable_deriv_deriv_cutoffChi :
    Differentiable ℝ (deriv (deriv cutoffChi)) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp
    ((contDiff_succ_iff_deriv (n := 2)).mp contDiff_cutoffChi).2.2).2.2.differentiable
      (by norm_num)

private lemma differentiable_deriv_deriv_ceBump : Differentiable ℝ (deriv (deriv ceBump)) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp
    ((contDiff_succ_iff_deriv (n := 2)).mp contDiff_ceBump).2.2).2.2.differentiable
      (by norm_num)

/-- Explicit first `θ`-derivative of `qY θ y`. -/
noncomputable def ceDerivQ (θ y : ℝ) : ℝ :=
  ceEps * deriv cutoffChi θ * ceBump (y / ceScale θ) -
    3 / 2 * ceEps * cutoffChi θ * θ⁻¹ * (y / ceScale θ) * deriv ceBump (y / ceScale θ)

/-- Unfolding lemma for `ceDerivQ`. -/
theorem ceDerivQ_def (θ y : ℝ) :
    ceDerivQ θ y =
      ceEps * deriv cutoffChi θ * ceBump (y / ceScale θ) -
        3 / 2 * ceEps * cutoffChi θ * θ⁻¹ * (y / ceScale θ) *
          deriv ceBump (y / ceScale θ) := by rfl

/-- Explicit second `θ`-derivative of `qY θ y`. -/
noncomputable def ceDeriv2Q (θ y : ℝ) : ℝ :=
  ceEps * deriv (deriv cutoffChi) θ * ceBump (y / ceScale θ) +
    (-3 * ceEps * θ⁻¹ * deriv cutoffChi θ + 15 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ) *
      (y / ceScale θ) * deriv ceBump (y / ceScale θ) +
    9 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ * (y / ceScale θ) ^ 2 *
      deriv (deriv ceBump) (y / ceScale θ)

/-- Unfolding lemma for `ceDeriv2Q`. -/
theorem ceDeriv2Q_def (θ y : ℝ) :
    ceDeriv2Q θ y =
      ceEps * deriv (deriv cutoffChi) θ * ceBump (y / ceScale θ) +
        (-3 * ceEps * θ⁻¹ * deriv cutoffChi θ +
            15 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ) *
          (y / ceScale θ) * deriv ceBump (y / ceScale θ) +
        9 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ * (y / ceScale θ) ^ 2 *
          deriv (deriv ceBump) (y / ceScale θ) := by rfl

/-- At `θ = 0`, `ceDerivQ 0 y = 0`. -/
@[simp] theorem ceDerivQ_zero (y : ℝ) : ceDerivQ 0 y = 0 := by
  simp [ceDerivQ_def, ceBump_of_notMem_Ioo, deriv_ceBump_of_notMem_Ioo]

/-- At `θ = 0`, `ceDeriv2Q 0 y = 0`. -/
@[simp] theorem ceDeriv2Q_zero (y : ℝ) : ceDeriv2Q 0 y = 0 := by
  simp [ceDeriv2Q_def, ceBump_of_notMem_Ioo, deriv_ceBump_of_notMem_Ioo,
    deriv_deriv_ceBump_of_notMem_Ioo]

/-- Antisymmetry of `ceDerivQ`: `ceDerivQ (-θ) y = -ceDerivQ θ y`. -/
theorem ceDerivQ_neg (θ y : ℝ) : ceDerivQ (-θ) y = -ceDerivQ θ y := by
  simp only [ceDerivQ_def, cutoffChi_neg, deriv_cutoffChi_neg, ceScale_neg, inv_neg]
  ring

/-- Symmetry of `ceDeriv2Q`: `ceDeriv2Q (-θ) y = ceDeriv2Q θ y`. -/
theorem ceDeriv2Q_neg (θ y : ℝ) : ceDeriv2Q (-θ) y = ceDeriv2Q θ y := by
  simp only [ceDeriv2Q_def, cutoffChi_neg, deriv_cutoffChi_neg, deriv_deriv_cutoffChi_neg,
    ceScale_neg, inv_neg, neg_sq]
  ring

/-- Outside `(-1/10000, 1/10000)`, `ceDerivQ θ y = 0`. -/
theorem ceDerivQ_eq_zero_of_le_abs {θ : ℝ} (hθ : 1 / 10000 ≤ |θ|) (y : ℝ) :
    ceDerivQ θ y = 0 := by
  simp [ceDerivQ_def, cutoffChi_eq_zero_of_le_abs hθ, deriv_cutoffChi_eq_zero_of_le_abs hθ]

/-- Outside `(-1/10000, 1/10000)`, `ceDeriv2Q θ y = 0`. -/
theorem ceDeriv2Q_eq_zero_of_le_abs {θ : ℝ} (hθ : 1 / 10000 ≤ |θ|) (y : ℝ) :
    ceDeriv2Q θ y = 0 := by
  simp [ceDeriv2Q_def, cutoffChi_eq_zero_of_le_abs hθ,
    deriv_cutoffChi_eq_zero_of_le_abs hθ, deriv_deriv_cutoffChi_eq_zero_of_le_abs hθ]

/-- Outside the bump support `y / ceScale θ ∈ (1, 3)`, `ceDerivQ θ y = 0`. -/
theorem ceDerivQ_eq_zero_of_notMem_Ioo {θ y : ℝ} (hu : y / ceScale θ ∉ Set.Ioo 1 3) :
    ceDerivQ θ y = 0 := by
  simp [ceDerivQ_def, ceBump_of_notMem_Ioo hu, deriv_ceBump_of_notMem_Ioo hu]

/-- Outside the bump support `y / ceScale θ ∈ (1, 3)`, `ceDeriv2Q θ y = 0`. -/
theorem ceDeriv2Q_eq_zero_of_notMem_Ioo {θ y : ℝ} (hu : y / ceScale θ ∉ Set.Ioo 1 3) :
    ceDeriv2Q θ y = 0 := by
  simp [ceDeriv2Q_def, ceBump_of_notMem_Ioo hu, deriv_ceBump_of_notMem_Ioo hu,
    deriv_deriv_ceBump_of_notMem_Ioo hu]

/-- Simplified expression for `ceDerivQ θ y` when `|θ| ≤ 1 / 20000`. -/
theorem ceDerivQ_eq_of_abs_le {θ : ℝ} (hθ : |θ| ≤ 1 / 20000) (y : ℝ) :
    ceDerivQ θ y =
      -3 / 2 * ceEps * θ⁻¹ * (y / ceScale θ) * deriv ceBump (y / ceScale θ) := by
  simp only [ceDerivQ_def, cutoffChi_eq_one_of_abs_le hθ,
    deriv_cutoffChi_eq_zero_of_abs_le hθ]
  ring

/-- Simplified expression for `ceDeriv2Q θ y` when `|θ| ≤ 1 / 20000`. -/
theorem ceDeriv2Q_eq_of_abs_le {θ : ℝ} (hθ : |θ| ≤ 1 / 20000) (y : ℝ) :
    ceDeriv2Q θ y =
      15 / 4 * ceEps * (θ ^ 2)⁻¹ * (y / ceScale θ) * deriv ceBump (y / ceScale θ) +
        9 / 4 * ceEps * (θ ^ 2)⁻¹ * (y / ceScale θ) ^ 2 *
          deriv (deriv ceBump) (y / ceScale θ) := by
  simp only [ceDeriv2Q_def, cutoffChi_eq_one_of_abs_le hθ,
    deriv_cutoffChi_eq_zero_of_abs_le hθ, deriv_deriv_cutoffChi_eq_zero_of_abs_le hθ]
  ring

private lemma div_ceScale_notMem_Ioo_near_zero (y : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y / ceScale t ∉ Set.Ioo 1 3 := by
  rcases le_or_gt y 0 with hy | hy
  · refine Eventually.of_forall fun t hmem ↦ ?_
    have hle : y / ceScale t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy (ceScale_nonneg t)
    linarith [hmem.1]
  · have hlt : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ceScale t < y / 3 :=
      continuous_ceScale.continuousAt.eventually (gt_mem_nhds (by rw [ceScale_zero]; positivity))
    filter_upwards [hlt] with t ht hmem
    by_cases h0 : t = 0
    · subst h0; simp at hmem; norm_num at hmem
    · have hpos : 0 < ceScale t := ceScale_pos h0
      have hlt' : y < 3 * ceScale t := (div_lt_iff₀ hpos).mp hmem.2
      linarith

/-- Pointwise `θ`-derivative of `qY t y` equals `ceDerivQ θ y`. -/
theorem hasDerivAt_qY (θ y : ℝ) : HasDerivAt (fun t ↦ qY t y) (ceDerivQ θ y) θ := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · rw [ceDerivQ_zero]
    exact (hasDerivAt_const 0 (gaussianPDFReal 0 1 y)).congr_of_eventuallyEq
      (qY_eventuallyEq_near_zero y)
  · rw [show (fun t ↦ qY t y) =
        fun t ↦ gaussianPDFReal 0 1 y +
          (ceEps * cutoffChi t) * (ceBump ∘ fun s ↦ y / ceScale s) t from
      funext fun t ↦ by simp only [qY_def, Function.comp_apply]]
    have hu := hasDerivAt_div_ceScale y hθ
    have hcb : HasDerivAt (ceBump ∘ fun s ↦ y / ceScale s)
        (deriv ceBump (y / ceScale θ) * (-(3 / 2) * θ⁻¹ * (y / ceScale θ))) θ :=
      (hasDerivAt_ceBump (y / ceScale θ)).comp θ hu
    have hmul := ((hasDerivAt_cutoffChi θ).const_mul ceEps).mul hcb
    exact ((hasDerivAt_const θ (gaussianPDFReal 0 1 y)).add hmul).congr_deriv
      (by simp only [ceDerivQ_def, Function.comp_apply]; ring)

/-- Pointwise `θ`-derivative of `ceDerivQ t y` equals `ceDeriv2Q θ y`. -/
theorem hasDerivAt_ceDerivQ (θ y : ℝ) :
    HasDerivAt (fun t ↦ ceDerivQ t y) (ceDeriv2Q θ y) θ := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · have hev : (fun t ↦ ceDerivQ t y) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [div_ceScale_notMem_Ioo_near_zero y] with t ht
      exact ceDerivQ_eq_zero_of_notMem_Ioo ht
    rw [ceDeriv2Q_zero]
    exact (hasDerivAt_const 0 0).congr_of_eventuallyEq hev
  · rw [show (fun t ↦ ceDerivQ t y) =
        fun t ↦ (ceEps * deriv cutoffChi t) * (ceBump ∘ fun s ↦ y / ceScale s) t -
          (3 / 2 * ceEps * (cutoffChi t * t⁻¹)) *
            ((y / ceScale t) * ((deriv ceBump) ∘ fun s ↦ y / ceScale s) t) from
      funext fun t ↦ by simp only [ceDerivQ_def, Function.comp_apply]; ring]
    have hu := hasDerivAt_div_ceScale y hθ
    have hcb0 : HasDerivAt (ceBump ∘ fun s ↦ y / ceScale s)
        (deriv ceBump (y / ceScale θ) * (-(3 / 2) * θ⁻¹ * (y / ceScale θ))) θ :=
      (hasDerivAt_ceBump (y / ceScale θ)).comp θ hu
    have hcb1 : HasDerivAt ((deriv ceBump) ∘ fun s ↦ y / ceScale s)
        (deriv (deriv ceBump) (y / ceScale θ) * (-(3 / 2) * θ⁻¹ * (y / ceScale θ))) θ :=
      (hasDerivAt_deriv_ceBump (y / ceScale θ)).comp θ hu
    have hterm1 := ((hasDerivAt_deriv_cutoffChi θ).const_mul ceEps).mul hcb0
    have hchi_inv : HasDerivAt (fun t ↦ 3 / 2 * ceEps * (cutoffChi t * t⁻¹))
        (3 / 2 * ceEps * (deriv cutoffChi θ * θ⁻¹ + cutoffChi θ * -(θ ^ 2)⁻¹)) θ :=
      ((hasDerivAt_cutoffChi θ).mul (hasDerivAt_inv hθ)).const_mul (3 / 2 * ceEps)
    have hudb : HasDerivAt (fun t ↦ (y / ceScale t) * ((deriv ceBump) ∘ fun s ↦ y / ceScale s) t)
        (-(3 / 2) * θ⁻¹ * (y / ceScale θ) * deriv ceBump (y / ceScale θ) +
          (y / ceScale θ) * (deriv (deriv ceBump) (y / ceScale θ) *
            (-(3 / 2) * θ⁻¹ * (y / ceScale θ)))) θ :=
      hu.mul hcb1
    have hterm2 := hchi_inv.mul hudb
    refine (hterm1.fun_sub hterm2).congr_deriv ?_
    simp only [ceDeriv2Q_def, Function.comp_apply]
    ring

/-- Nonnegativity of `ceEps`. -/
theorem ceEps_nonneg : (0 : ℝ) ≤ ceEps := by rw [ceEps_def]; norm_num

/-- Cutoff amplitude bound `|cutoffChi θ| ≤ 1`. -/
theorem abs_cutoffChi_le_one (θ : ℝ) : |cutoffChi θ| ≤ 1 :=
  abs_le.mpr ⟨by linarith [cutoffChi_nonneg θ], cutoffChi_le_one θ⟩

/-- Standard normal density is globally bounded by `1`. -/
theorem gaussianPDFReal_le_one_std (m y : ℝ) : gaussianPDFReal m 1 y ≤ 1 := by
  rw [gaussianPDFReal_def]; dsimp only
  have hsqrt : 1 ≤ √(2 * Real.pi * (1 : ℝ≥0)) := by
    rw [NNReal.coe_one, mul_one, Real.le_sqrt zero_le_one (by positivity)]
    linarith [Real.two_le_pi]
  have hexp : Real.exp (-(y - m) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  nlinarith [inv_le_one_of_one_le₀ hsqrt, Real.exp_pos (-(y - m) ^ 2 / (2 * (1 : ℝ≥0)))]

/-! ### 2. Measurability, Integrability, and Differentiability of `ceDerivQ` and `ceDeriv2Q` -/

private lemma integrable_comp_div_Ioo {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : ∀ u ∉ Set.Ioo (1 : ℝ) 3, f u = 0) (θ : ℝ) :
    Integrable (fun y : ℝ ↦ f (y / ceScale θ)) volume := by
  by_cases hθ : θ = 0
  · subst hθ; simp [hsupp 0 (by simp)]
  · refine (hf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 3))
        fun u hu ↦ by
          by_contra hnot
          exact hu (hsupp u fun h' ↦ hnot ⟨h'.1.le, h'.2.le⟩))).comp_div
      (ceScale_pos hθ).ne'

/-- `ceDerivQ θ` is Borel-measurable for every `θ ∈ ℝ`. -/
theorem measurable_ceDerivQ (θ : ℝ) : Measurable (ceDerivQ θ) := by
  rw [show ceDerivQ θ = fun y ↦
      ceEps * deriv cutoffChi θ * ceBump (y / ceScale θ) -
        3 / 2 * ceEps * cutoffChi θ * θ⁻¹ *
          ((y / ceScale θ) * deriv ceBump (y / ceScale θ)) from
    funext fun y ↦ by simp only [ceDerivQ_def]; ring]
  have hm_u : Measurable (fun y : ℝ ↦ y / ceScale θ) := measurable_id.div_const (ceScale θ)
  have hm_b0 : Measurable (fun y : ℝ ↦ ceBump (y / ceScale θ)) :=
    contDiff_ceBump.continuous.measurable.comp hm_u
  have hm_b1 : Measurable (fun y : ℝ ↦ deriv ceBump (y / ceScale θ)) :=
    (contDiff_ceBump.continuous_deriv (by norm_num)).measurable.comp hm_u
  exact (hm_b0.const_mul _).sub ((hm_u.mul hm_b1).const_mul _)

/-- `ceDeriv2Q θ` is Borel-measurable for every `θ ∈ ℝ`. -/
theorem measurable_ceDeriv2Q (θ : ℝ) : Measurable (ceDeriv2Q θ) := by
  rw [show ceDeriv2Q θ = fun y ↦
      ceEps * deriv (deriv cutoffChi) θ * ceBump (y / ceScale θ) +
        (-3 * ceEps * θ⁻¹ * deriv cutoffChi θ +
            15 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ) *
          ((y / ceScale θ) * deriv ceBump (y / ceScale θ)) +
        9 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ *
          ((y / ceScale θ) ^ 2 * deriv (deriv ceBump) (y / ceScale θ)) from
    funext fun y ↦ by simp only [ceDeriv2Q_def]; ring]
  have hm_u : Measurable (fun y : ℝ ↦ y / ceScale θ) := measurable_id.div_const (ceScale θ)
  have hm_b0 : Measurable (fun y : ℝ ↦ ceBump (y / ceScale θ)) :=
    contDiff_ceBump.continuous.measurable.comp hm_u
  have hm_b1 : Measurable (fun y : ℝ ↦ deriv ceBump (y / ceScale θ)) :=
    (contDiff_ceBump.continuous_deriv (by norm_num)).measurable.comp hm_u
  have hm_b2 : Measurable (fun y : ℝ ↦ deriv (deriv ceBump) (y / ceScale θ)) :=
    continuous_deriv_deriv_ceBump.measurable.comp hm_u
  exact ((hm_b0.const_mul _).add ((hm_u.mul hm_b1).const_mul _)).add
    (((hm_u.pow_const 2).mul hm_b2).const_mul _)

/-- `θ ↦ ceDeriv2Q θ y` is everywhere differentiable on `ℝ` for every `y ∈ ℝ`. -/
theorem differentiable_ceDeriv2Q (y : ℝ) : Differentiable ℝ (fun θ ↦ ceDeriv2Q θ y) := by
  intro θ
  rcases eq_or_ne θ 0 with rfl | hθ
  · have hev : (fun t ↦ ceDeriv2Q t y) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [div_ceScale_notMem_Ioo_near_zero y] with t ht
      exact ceDeriv2Q_eq_zero_of_notMem_Ioo ht
    exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
  · have hd_chi0 : DifferentiableAt ℝ cutoffChi θ := (hasDerivAt_cutoffChi θ).differentiableAt
    have hd_chi1 : DifferentiableAt ℝ (deriv cutoffChi) θ :=
      (hasDerivAt_deriv_cutoffChi θ).differentiableAt
    have hd_chi2 : DifferentiableAt ℝ (deriv (deriv cutoffChi)) θ :=
      differentiable_deriv_deriv_cutoffChi θ
    have hd_inv : DifferentiableAt ℝ (fun t : ℝ ↦ t⁻¹) θ := (hasDerivAt_inv hθ).differentiableAt
    have hd_inv2 : DifferentiableAt ℝ (fun t : ℝ ↦ (t ^ 2)⁻¹) θ :=
      ((differentiableAt_id (𝕜 := ℝ)).pow 2).inv (pow_ne_zero 2 hθ)
    have hd_u : DifferentiableAt ℝ (fun t : ℝ ↦ y / ceScale t) θ :=
      (hasDerivAt_div_ceScale y hθ).differentiableAt
    have hd_b0 : DifferentiableAt ℝ (fun t ↦ ceBump (y / ceScale t)) θ :=
      (hasDerivAt_ceBump _).differentiableAt.comp θ hd_u
    have hd_b1 : DifferentiableAt ℝ (fun t ↦ deriv ceBump (y / ceScale t)) θ :=
      (hasDerivAt_deriv_ceBump _).differentiableAt.comp θ hd_u
    have hd_b2 : DifferentiableAt ℝ (fun t ↦ deriv (deriv ceBump) (y / ceScale t)) θ :=
      (differentiable_deriv_deriv_ceBump _).comp θ hd_u
    have hd_coeff : DifferentiableAt ℝ (fun t : ℝ ↦
        -3 * ceEps * t⁻¹ * deriv cutoffChi t + 15 / 4 * ceEps * (t ^ 2)⁻¹ * cutoffChi t) θ :=
      (((hd_inv.const_mul (-3 * ceEps)).mul hd_chi1)).add
        ((hd_inv2.const_mul (15 / 4 * ceEps)).mul hd_chi0)
    rw [show (fun t ↦ ceDeriv2Q t y) = fun t ↦
        ceEps * deriv (deriv cutoffChi) t * ceBump (y / ceScale t) +
          (-3 * ceEps * t⁻¹ * deriv cutoffChi t + 15 / 4 * ceEps * (t ^ 2)⁻¹ * cutoffChi t) *
            (y / ceScale t) * deriv ceBump (y / ceScale t) +
          9 / 4 * ceEps * (t ^ 2)⁻¹ * cutoffChi t * (y / ceScale t) ^ 2 *
            deriv (deriv ceBump) (y / ceScale t) from funext fun t ↦ ceDeriv2Q_def t y]
    exact (((hd_chi2.const_mul ceEps).mul hd_b0).add
      ((hd_coeff.mul hd_u).mul hd_b1)).add
      ((((hd_inv2.const_mul (9 / 4 * ceEps)).mul hd_chi0).mul (hd_u.pow 2)).mul hd_b2)

/-- `ceDerivQ θ` is Lebesgue-integrable over `ℝ` for every `θ ∈ ℝ`. -/
theorem integrable_ceDerivQ (θ : ℝ) : Integrable (ceDerivQ θ) volume := by
  rw [show ceDerivQ θ = fun y ↦
      ceEps * deriv cutoffChi θ * ceBump (y / ceScale θ) -
        3 / 2 * ceEps * cutoffChi θ * θ⁻¹ *
          ((y / ceScale θ) * deriv ceBump (y / ceScale θ)) from
    funext fun y ↦ by simp only [ceDerivQ_def]; ring]
  have h1 := (integrable_comp_div_Ioo contDiff_ceBump.continuous
    (fun _ ↦ ceBump_of_notMem_Ioo) θ).const_mul (ceEps * deriv cutoffChi θ)
  have h2 := (integrable_comp_div_Ioo
    (continuous_id.mul (contDiff_ceBump.continuous_deriv (by norm_num)))
    (fun u hu ↦ by simp [deriv_ceBump_of_notMem_Ioo hu]) θ).const_mul
    (3 / 2 * ceEps * cutoffChi θ * θ⁻¹)
  exact h1.sub h2

/-- Total integral of `ceDerivQ θ` vanishes for every `θ ∈ ℝ`. -/
theorem integral_ceDerivQ_eq_zero (θ : ℝ) : ∫ y : ℝ, ceDerivQ θ y = 0 := by
  by_cases hθ : θ = 0
  · subst hθ; simp [ceDerivQ_zero]
  · let f1 : ℝ → ℝ := fun y ↦ ceEps * deriv cutoffChi θ * ceBump (y / ceScale θ)
    let f2 : ℝ → ℝ := fun y ↦
      3 / 2 * ceEps * cutoffChi θ * θ⁻¹ * ((y / ceScale θ) * deriv ceBump (y / ceScale θ))
    have h1 : Integrable f1 volume := (integrable_comp_div_Ioo contDiff_ceBump.continuous
      (fun _ ↦ ceBump_of_notMem_Ioo) θ).const_mul _
    have h2 : Integrable f2 volume := (integrable_comp_div_Ioo
      (continuous_id.mul (contDiff_ceBump.continuous_deriv (by norm_num)))
      (fun u hu ↦ by simp [deriv_ceBump_of_notMem_Ioo hu]) θ).const_mul _
    have heq : ceDerivQ θ = fun y ↦ f1 y - f2 y := funext fun y ↦ by
      simp only [ceDerivQ_def, f1, f2]; ring
    rw [heq]; dsimp only; rw [integral_sub h1 h2]
    simp only [f1, f2, integral_const_mul, Measure.integral_comp_div ceBump (ceScale θ),
      Measure.integral_comp_div (fun u : ℝ ↦ u * deriv ceBump u) (ceScale θ),
      smul_eq_mul, integral_ceBump, integral_mul_deriv_ceBump, mul_zero, sub_self]

/-- `ceDeriv2Q θ` is Lebesgue-integrable over `ℝ` for every `θ ∈ ℝ`. -/
theorem integrable_ceDeriv2Q (θ : ℝ) : Integrable (ceDeriv2Q θ) volume := by
  rw [show ceDeriv2Q θ = fun y ↦
      ceEps * deriv (deriv cutoffChi) θ * ceBump (y / ceScale θ) +
        (-3 * ceEps * θ⁻¹ * deriv cutoffChi θ +
            15 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ) *
          ((y / ceScale θ) * deriv ceBump (y / ceScale θ)) +
        9 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ *
          ((y / ceScale θ) ^ 2 * deriv (deriv ceBump) (y / ceScale θ)) from
    funext fun y ↦ by simp only [ceDeriv2Q_def]; ring]
  have h1 := (integrable_comp_div_Ioo contDiff_ceBump.continuous
    (fun _ ↦ ceBump_of_notMem_Ioo) θ).const_mul (ceEps * deriv (deriv cutoffChi) θ)
  have h2 := (integrable_comp_div_Ioo
    (continuous_id.mul (contDiff_ceBump.continuous_deriv (by norm_num)))
    (fun u hu ↦ by simp [deriv_ceBump_of_notMem_Ioo hu]) θ).const_mul
    (-3 * ceEps * θ⁻¹ * deriv cutoffChi θ + 15 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ)
  have h3 := (integrable_comp_div_Ioo
    ((continuous_pow 2).mul continuous_deriv_deriv_ceBump)
    (fun u hu ↦ by simp [deriv_deriv_ceBump_of_notMem_Ioo hu]) θ).const_mul
    (9 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ)
  exact (h1.add h2).add h3

/-- Total integral of `ceDeriv2Q θ` vanishes for every `θ ∈ ℝ`. -/
theorem integral_ceDeriv2Q_eq_zero (θ : ℝ) : ∫ y : ℝ, ceDeriv2Q θ y = 0 := by
  by_cases hθ : θ = 0
  · subst hθ; simp [ceDeriv2Q_zero]
  · let f1 : ℝ → ℝ := fun y ↦ ceEps * deriv (deriv cutoffChi) θ * ceBump (y / ceScale θ)
    let f2 : ℝ → ℝ := fun y ↦
      (-3 * ceEps * θ⁻¹ * deriv cutoffChi θ + 15 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ) *
        ((y / ceScale θ) * deriv ceBump (y / ceScale θ))
    let f3 : ℝ → ℝ := fun y ↦
      9 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ *
        ((y / ceScale θ) ^ 2 * deriv (deriv ceBump) (y / ceScale θ))
    have h1 : Integrable f1 volume := (integrable_comp_div_Ioo contDiff_ceBump.continuous
      (fun _ ↦ ceBump_of_notMem_Ioo) θ).const_mul _
    have h2 : Integrable f2 volume := (integrable_comp_div_Ioo
      (continuous_id.mul (contDiff_ceBump.continuous_deriv (by norm_num)))
      (fun u hu ↦ by simp [deriv_ceBump_of_notMem_Ioo hu]) θ).const_mul _
    have h3 : Integrable f3 volume := (integrable_comp_div_Ioo
      ((continuous_pow 2).mul continuous_deriv_deriv_ceBump)
      (fun u hu ↦ by simp [deriv_deriv_ceBump_of_notMem_Ioo hu]) θ).const_mul _
    have h12 : Integrable (fun y ↦ f1 y + f2 y) volume := h1.add h2
    have heq : ceDeriv2Q θ = fun y ↦ (f1 y + f2 y) + f3 y := funext fun y ↦ by
      simp only [ceDeriv2Q_def, f1, f2, f3]; ring
    rw [heq]; dsimp only; rw [integral_add h12 h3, integral_add h1 h2]
    simp only [f1, f2, f3, integral_const_mul, Measure.integral_comp_div ceBump (ceScale θ),
      Measure.integral_comp_div (fun u : ℝ ↦ u * deriv ceBump u) (ceScale θ),
      Measure.integral_comp_div (fun u : ℝ ↦ u ^ 2 * deriv (deriv ceBump) u) (ceScale θ),
      smul_eq_mul, integral_ceBump, integral_mul_deriv_ceBump,
      integral_sq_mul_deriv_deriv_ceBump, mul_zero, add_zero]

/-! ### 3. Global Envelope `ceEnvY`, Score `ceScore`, `d2pJoint`, and `fisherconditions` -/

/-- Global integrable `θ`-uniform envelope dominating `qY θ` and `|ceDerivQ θ|`. -/
noncomputable def ceEnvY (y : ℝ) : ℝ :=
  gaussianPDFReal 0 1 y + if 0 < y ∧ y < 1 then 200 * y ^ (-(2 / 3 : ℝ)) else 0

/-- Unfolding lemma for `ceEnvY`. -/
theorem ceEnvY_def (y : ℝ) :
    ceEnvY y = gaussianPDFReal 0 1 y + if 0 < y ∧ y < 1 then 200 * y ^ (-(2 / 3 : ℝ)) else 0 :=
  by rfl

/-- `ceEnvY` is Lebesgue-integrable over `ℝ`. -/
theorem integrable_ceEnvY : Integrable ceEnvY volume := by
  rw [show ceEnvY = fun y : ℝ ↦ gaussianPDFReal 0 1 y +
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun y : ℝ ↦ 200 * y ^ (-(2 / 3 : ℝ))) y from
    funext fun y ↦ by simp [ceEnvY_def, Set.indicator_apply, Set.mem_Ioo]]
  have hint_Ioc : IntegrableOn (fun y : ℝ ↦ y ^ (-(2 / 3 : ℝ))) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (by norm_num))
  have hint_Ioo : IntegrableOn (fun y : ℝ ↦ 200 * y ^ (-(2 / 3 : ℝ))) (Set.Ioo 0 1) volume :=
    (hint_Ioc.mono_set Set.Ioo_subset_Ioc_self).const_mul 200
  exact (integrable_gaussianPDFReal 0 1).add (hint_Ioo.integrable_indicator measurableSet_Ioo)

/-- `ceEnvY y` is everywhere nonnegative. -/
theorem ceEnvY_nonneg (y : ℝ) : 0 ≤ ceEnvY y := by
  rw [ceEnvY_def]; refine add_nonneg (gaussianPDFReal_nonneg 0 1 y) ?_
  split_ifs with hy
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hy.1.le _)
  · exact le_rfl

/-- Standard normal density is dominated by `ceEnvY`. -/
theorem gaussianPDFReal_le_ceEnvY (y : ℝ) : gaussianPDFReal 0 1 y ≤ ceEnvY y := by
  rw [ceEnvY_def]; refine le_add_of_nonneg_right ?_
  split_ifs with hy
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hy.1.le _)
  · exact le_rfl

private lemma ceEnvY_eq_of_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ceEnvY y = gaussianPDFReal 0 1 y + 200 * y ^ (-(2 / 3 : ℝ)) := by
  simp [ceEnvY_def, hy.1, hy.2]

private lemma shrinking_scale_bounds {θ y : ℝ} (hθ : |θ| < 1 / 10000)
    (hu : y / ceScale θ ∈ Set.Ioo 1 3) :
    θ ≠ 0 ∧ 0 < y ∧ y < 1 ∧ 1 ≤ y ^ (-(2 / 3 : ℝ)) ∧ |θ|⁻¹ ≤ 3 * y ^ (-(2 / 3 : ℝ)) := by
  have hne : θ ≠ 0 := by rintro rfl; simp at hu; norm_num at hu
  have hcs_pos : 0 < ceScale θ := ceScale_pos hne
  have hcs_le : ceScale θ < 1 / 10000 :=
    (ceScale_le_abs_of_abs_le_one (by linarith [hθ])).trans_lt hθ
  have hy1 : ceScale θ < y := by simpa using (lt_div_iff₀ hcs_pos).mp hu.1
  have hy3 : y < 3 * ceScale θ := (div_lt_iff₀ hcs_pos).mp hu.2
  have hy_pos : 0 < y := hcs_pos.trans hy1
  have hy_lt1 : y < 1 := by linarith
  have hy_rpow_ge : 1 ≤ y ^ (-(2 / 3 : ℝ)) := by
    rw [Real.rpow_neg hy_pos.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hy_pos _) |>.mpr
      (Real.rpow_le_one hy_pos.le hy_lt1.le (by norm_num))
  have htheta_pos : 0 < |θ| := abs_pos.mpr hne
  have hpow3 : (|θ|⁻¹ * y ^ (2 / 3 : ℝ)) ^ 3 ≤ 3 ^ 3 := by
    have hy2 : (y ^ (2 / 3 : ℝ)) ^ 3 = y ^ 2 := by
      rw [← Real.rpow_natCast (y ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hy_pos.le,
        show (2 / 3 : ℝ) * (3 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hysq : y ^ 2 < 9 * |θ| ^ 3 := by
      have hsq1 : y ^ 2 < (3 * ceScale θ) ^ 2 :=
        pow_lt_pow_left₀ hy3 hy_pos.le (by norm_num)
      have hsq2 : (3 * ceScale θ) ^ 2 = 9 * |θ| ^ 3 := by
        rw [mul_pow, ceScale_sq θ]; norm_num
      linarith
    have hmul : |θ|⁻¹ ^ 3 * (9 * |θ| ^ 3) = 9 := by
      rw [mul_comm (9 : ℝ), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ htheta_pos.ne', one_pow,
        one_mul]
    calc (|θ|⁻¹ * y ^ (2 / 3 : ℝ)) ^ 3 = |θ|⁻¹ ^ 3 * (y ^ (2 / 3 : ℝ)) ^ 3 := mul_pow _ _ 3
      _ = |θ|⁻¹ ^ 3 * y ^ 2 := by rw [hy2]
      _ ≤ |θ|⁻¹ ^ 3 * (9 * |θ| ^ 3) := mul_le_mul_of_nonneg_left hysq.le (by positivity)
      _ = 9 := hmul
      _ ≤ 3 ^ 3 := by norm_num
  have hprod : |θ|⁻¹ * y ^ (2 / 3 : ℝ) ≤ 3 :=
    (pow_le_pow_iff_left₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 3)
      (by norm_num : 3 ≠ 0)).mp hpow3
  have hinv_le : |θ|⁻¹ ≤ 3 * y ^ (-(2 / 3 : ℝ)) := by
    rw [Real.rpow_neg hy_pos.le]
    exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hy_pos (2 / 3 : ℝ))).mpr hprod
  exact ⟨hne, hy_pos, hy_lt1, hy_rpow_ge, hinv_le⟩

/-- Uniform domination `qY θ y ≤ ceEnvY y`. -/
theorem qY_le_ceEnvY (θ y : ℝ) : qY θ y ≤ ceEnvY y := by
  by_cases hθ : 1 / 10000 ≤ |θ|
  · rw [qY_eq_of_le_abs hθ y]; exact gaussianPDFReal_le_ceEnvY y
  · by_cases hu : y / ceScale θ ∈ Set.Ioo 1 3
    · push Not at hθ
      obtain ⟨_, hy_pos, hy_lt1, hy_rpow_ge, _⟩ := shrinking_scale_bounds hθ hu
      have hc1 := cutoffChi_le_one θ
      have hc0 := cutoffChi_nonneg θ
      have hb := (abs_le.mp (abs_ceBump_le (y / ceScale θ))).2
      have hpert : ceEps * cutoffChi θ * ceBump (y / ceScale θ) ≤ 200 * y ^ (-(2 / 3 : ℝ)) := by
        have h1 : ceEps * cutoffChi θ * ceBump (y / ceScale θ) ≤ 3 / 1000 := by
          rw [ceEps_def]; nlinarith
        linarith
      rw [qY_def, ceEnvY_eq_of_mem_Ioo ⟨hy_pos, hy_lt1⟩]
      exact add_le_add_right hpert (gaussianPDFReal 0 1 y)
    · rw [qY_eq_of_notMem_Ioo hu]; exact gaussianPDFReal_le_ceEnvY y

/-- Uniform domination `|ceDerivQ θ y| ≤ ceEnvY y`. -/
theorem abs_ceDerivQ_le_ceEnvY (θ y : ℝ) : |ceDerivQ θ y| ≤ ceEnvY y := by
  by_cases hθ : 1 / 10000 ≤ |θ|
  · rw [ceDerivQ_eq_zero_of_le_abs hθ y, abs_zero]; exact ceEnvY_nonneg y
  · by_cases hu : y / ceScale θ ∈ Set.Ioo 1 3
    · push Not at hθ
      obtain ⟨_, hy_pos, hy_lt1, hy_rpow_ge, hinv_le⟩ := shrinking_scale_bounds hθ hu
      have htri : |ceDerivQ θ y| ≤ |ceEps * deriv cutoffChi θ * ceBump (y / ceScale θ)| +
          |3 / 2 * ceEps * cutoffChi θ * θ⁻¹ * (y / ceScale θ) *
            deriv ceBump (y / ceScale θ)| := by
        rw [ceDerivQ_def]; exact abs_sub _ _
      have hterm1 : |ceEps * deriv cutoffChi θ * ceBump (y / ceScale θ)| ≤
          180 * y ^ (-(2 / 3 : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg ceEps_nonneg, ceEps_def]
        have hdchi := abs_deriv_cutoffChi_le θ
        have hb := abs_ceBump_le (y / ceScale θ)
        have h180 : 1 / 1000 * |deriv cutoffChi θ| * |ceBump (y / ceScale θ)| ≤ 180 := by
          calc 1 / 1000 * |deriv cutoffChi θ| * |ceBump (y / ceScale θ)|
              ≤ 1 / 1000 * 60000 * 3 := by gcongr
            _ = 180 := by norm_num
        linarith
      have hterm2 : |3 / 2 * ceEps * cutoffChi θ * θ⁻¹ * (y / ceScale θ) *
          deriv ceBump (y / ceScale θ)| ≤ 27 / 50 * y ^ (-(2 / 3 : ℝ)) := by
        have hsplit : 3 / 2 * ceEps * cutoffChi θ * θ⁻¹ * (y / ceScale θ) *
            deriv ceBump (y / ceScale θ) =
            ((3 / 2 * ceEps * cutoffChi θ) * ((y / ceScale θ) *
              deriv ceBump (y / ceScale θ))) * θ⁻¹ := by ring
        rw [hsplit, abs_mul, abs_inv]
        have hc0 := cutoffChi_nonneg θ
        have hc1 := cutoffChi_le_one θ
        have hce : |3 / 2 * ceEps * cutoffChi θ| ≤ 3 / 2000 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
            abs_of_nonneg ceEps_nonneg, abs_of_nonneg hc0, ceEps_def]
          linarith
        have hud : |(y / ceScale θ) * deriv ceBump (y / ceScale θ)| ≤ 120 := by
          rw [abs_mul, abs_of_pos (by linarith [hu.1] : 0 < y / ceScale θ)]
          have hd := abs_deriv_ceBump_le (y / ceScale θ)
          nlinarith [hu.1, hu.2]
        have hfac : |(3 / 2 * ceEps * cutoffChi θ) *
            ((y / ceScale θ) * deriv ceBump (y / ceScale θ))| ≤ 9 / 50 := by
          rw [abs_mul]
          calc |3 / 2 * ceEps * cutoffChi θ| *
                |(y / ceScale θ) * deriv ceBump (y / ceScale θ)|
              ≤ (3 / 2000) * 120 := mul_le_mul hce hud (abs_nonneg _) (by positivity)
            _ = 9 / 50 := by norm_num
        calc |(3 / 2 * ceEps * cutoffChi θ) *
                ((y / ceScale θ) * deriv ceBump (y / ceScale θ))| * |θ|⁻¹
            ≤ (9 / 50) * (3 * y ^ (-(2 / 3 : ℝ))) :=
              mul_le_mul hfac hinv_le (by positivity) (by norm_num)
          _ = 27 / 50 * y ^ (-(2 / 3 : ℝ)) := by ring
      rw [ceEnvY_eq_of_mem_Ioo ⟨hy_pos, hy_lt1⟩]
      linarith [gaussianPDFReal_nonneg 0 1 y, Real.rpow_nonneg hy_pos.le (-(2 / 3 : ℝ))]
    · rw [ceDerivQ_eq_zero_of_notMem_Ioo hu, abs_zero]; exact ceEnvY_nonneg y

private lemma hasDerivAt_gaussianPDFReal_mean (θ z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ gaussianPDFReal t 1 z) ((z - θ) * gaussianPDFReal θ 1 z) θ := by
  rw [show (fun t : ℝ ↦ gaussianPDFReal t 1 z) = fun t : ℝ ↦
      (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(z - t) ^ 2 / (2 * (1 : ℝ≥0))) from
    funext fun t ↦ congrFun (gaussianPDFReal_def t 1) z]
  have h1 : HasDerivAt (fun t : ℝ ↦ z - t) (-1) θ :=
    ((hasDerivAt_const θ z).fun_sub (hasDerivAt_id' θ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ -(z - t) ^ 2 / (2 * (1 : ℝ≥0))) (z - θ) θ :=
    (((h1.pow 2).neg).div_const (2 * ((1 : ℝ≥0) : ℝ))).congr_deriv
      (by simp only [NNReal.coe_one]; ring)
  refine (h2.exp.const_mul (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹).congr_deriv ?_
  rw [congrFun (gaussianPDFReal_def θ 1) z]; ring

private lemma hasDerivAt_log_gaussianPDFReal_mean (θ z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (gaussianPDFReal t 1 z)) (z - θ) θ := by
  have hpos := (gaussianPDFReal_pos θ 1 z one_ne_zero).ne'
  exact ((hasDerivAt_gaussianPDFReal_mean θ z).log hpos).congr_deriv (by field_simp [hpos])

/-- Explicit `θ`-score of the counterexample model `pJoint`:
`ceScore θ (y, z) = (z - θ) + (∂_θ qY θ y) / qY θ y`. -/
noncomputable def ceScore (θ : ℝ) (yz : ℝ × ℝ) : ℝ :=
  (yz.2 - θ) + deriv (fun t ↦ qY t yz.1) θ / qY θ yz.1

/-- Unfolding lemma for `ceScore`. -/
theorem ceScore_def (θ : ℝ) (yz : ℝ × ℝ) :
    ceScore θ yz = (yz.2 - θ) + deriv (fun t ↦ qY t yz.1) θ / qY θ yz.1 := by rfl

/-- Explicit expression `ceScore θ (y, z) = (z - θ) + ceDerivQ θ y / qY θ y`. -/
theorem ceScore_eq (θ : ℝ) (yz : ℝ × ℝ) :
    ceScore θ yz = (yz.2 - θ) + ceDerivQ θ yz.1 / qY θ yz.1 := by
  rw [ceScore_def, (hasDerivAt_qY θ yz.1).deriv]

/-- At `θ = 0`, `ceScore 0 (y, z) = z`. -/
@[simp] theorem ceScore_zero (yz : ℝ × ℝ) : ceScore 0 yz = yz.2 := by
  simp [ceScore_eq]

/-- `ceScore θ` is Borel-measurable for every `θ ∈ ℝ`. -/
theorem measurable_ceScore (θ : ℝ) : Measurable (ceScore θ) := by
  rw [show ceScore θ = fun yz : ℝ × ℝ ↦ (yz.2 - θ) + ceDerivQ θ yz.1 / qY θ yz.1 from
    funext (ceScore_eq θ)]
  exact (measurable_snd.sub measurable_const).add
    (((measurable_ceDerivQ θ).div (measurable_qY θ)).comp measurable_fst)

/-- Pointwise `θ`-derivative of `Real.log (pJoint t yz)` equals `ceScore θ yz`. -/
theorem hasDerivAt_log_pJoint (θ : ℝ) (yz : ℝ × ℝ) :
    HasDerivAt (fun t ↦ Real.log (pJoint t yz)) (ceScore θ yz) θ := by
  have heq : (fun t ↦ Real.log (pJoint t yz)) =
      fun t ↦ Real.log (gaussianPDFReal t 1 yz.2) + Real.log (qY t yz.1) := by
    ext t; rw [pJoint_def, Real.log_mul (gaussianPDFReal_pos t 1 yz.2 one_ne_zero).ne'
      (qY_pos t yz.1).ne']
  rw [heq, ceScore_eq]
  exact (hasDerivAt_log_gaussianPDFReal_mean θ yz.2).add
    ((hasDerivAt_qY θ yz.1).log (qY_pos θ yz.1).ne')

private noncomputable def dpJoint (θ : ℝ) (yz : ℝ × ℝ) : ℝ :=
  (yz.2 - θ) * gaussianPDFReal θ 1 yz.2 * qY θ yz.1 + gaussianPDFReal θ 1 yz.2 * ceDerivQ θ yz.1

private lemma hasDerivAt_pJoint (θ : ℝ) (yz : ℝ × ℝ) :
    HasDerivAt (fun t ↦ pJoint t yz) (dpJoint θ yz) θ := by
  rw [show (fun t ↦ pJoint t yz) = fun t ↦ gaussianPDFReal t 1 yz.2 * qY t yz.1 from
    funext fun t ↦ pJoint_def t yz]
  exact ((hasDerivAt_gaussianPDFReal_mean θ yz.2).mul (hasDerivAt_qY θ yz.1)).congr_deriv
    (by simp [dpJoint])

private lemma deriv_pJoint_eq (θ : ℝ) (yz : ℝ × ℝ) :
    deriv (fun t ↦ pJoint t yz) θ = dpJoint θ yz :=
  (hasDerivAt_pJoint θ yz).deriv

/-- Explicit second `θ`-derivative of `pJoint θ yz`. -/
noncomputable def d2pJoint (θ : ℝ) (yz : ℝ × ℝ) : ℝ :=
  ((yz.2 - θ) ^ 2 - 1) * gaussianPDFReal θ 1 yz.2 * qY θ yz.1 +
    2 * (yz.2 - θ) * gaussianPDFReal θ 1 yz.2 * ceDerivQ θ yz.1 +
    gaussianPDFReal θ 1 yz.2 * ceDeriv2Q θ yz.1

/-- Unfolding lemma for `d2pJoint`. -/
theorem d2pJoint_def (θ : ℝ) (yz : ℝ × ℝ) :
    d2pJoint θ yz =
      ((yz.2 - θ) ^ 2 - 1) * gaussianPDFReal θ 1 yz.2 * qY θ yz.1 +
        2 * (yz.2 - θ) * gaussianPDFReal θ 1 yz.2 * ceDerivQ θ yz.1 +
        gaussianPDFReal θ 1 yz.2 * ceDeriv2Q θ yz.1 := by rfl

/-- Pointwise second `θ`-derivative of `pJoint`:
`HasDerivAt (fun t ↦ deriv (fun s ↦ pJoint s yz) t) (d2pJoint θ yz) θ`. -/
theorem hasDerivAt_dpJoint (θ : ℝ) (yz : ℝ × ℝ) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ pJoint s yz) t) (d2pJoint θ yz) θ := by
  rw [show (fun t ↦ deriv (fun s ↦ pJoint s yz) t) =
      fun t ↦ (yz.2 - t) * gaussianPDFReal t 1 yz.2 * qY t yz.1 +
        gaussianPDFReal t 1 yz.2 * ceDerivQ t yz.1 from
    funext fun t ↦ deriv_pJoint_eq t yz]
  have h1 : HasDerivAt (fun t : ℝ ↦ yz.2 - t) (-1) θ :=
    ((hasDerivAt_const θ yz.2).fun_sub (hasDerivAt_id' θ)).congr_deriv (by ring)
  have h2 := hasDerivAt_gaussianPDFReal_mean θ yz.2
  have h12 : HasDerivAt (fun t ↦ (yz.2 - t) * gaussianPDFReal t 1 yz.2)
      (((yz.2 - θ) ^ 2 - 1) * gaussianPDFReal θ 1 yz.2) θ :=
    (h1.mul h2).congr_deriv (by ring)
  have hterm1 := h12.mul (hasDerivAt_qY θ yz.1)
  have hterm2 := h2.mul (hasDerivAt_ceDerivQ θ yz.1)
  exact (hterm1.fun_add hterm2).congr_deriv (by simp only [d2pJoint_def]; ring)

private lemma abs_add_one_le_four_exp (u : ℝ) : |u| + 1 ≤ 4 * Real.exp (u ^ 2 / 8) := by
  nlinarith [Real.add_one_le_exp (u ^ 2 / 8), sq_nonneg (|u| - 1), sq_abs u]

private lemma gaussianPDFReal_ball_le (θ t z : ℝ) (ht : t ∈ Metric.ball θ 1) :
    gaussianPDFReal t 1 z ≤ Real.exp (1 / 2) * Real.exp (-(z - θ) ^ 2 / 4) := by
  have hdist : |t - θ| < 1 := by simpa [Real.dist_eq] using ht
  have hsq : (z - θ) ^ 2 ≤ 2 * (z - t) ^ 2 + 2 := by
    have h2 : (t - θ) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (t - θ)]
    nlinarith [sq_nonneg ((z - t) - (t - θ))]
  have hpdf : gaussianPDFReal t 1 z ≤ Real.exp (-(z - t) ^ 2 / 2) := by
    rw [congrFun (gaussianPDFReal_def t 1) z]
    have hsqrt : 1 ≤ √(2 * Real.pi * (1 : ℝ≥0)) := by
      rw [NNReal.coe_one, mul_one, Real.le_sqrt zero_le_one (by positivity)]
      linarith [Real.two_le_pi]
    have he : Real.exp (-(z - t) ^ 2 / (2 * (1 : ℝ≥0))) = Real.exp (-(z - t) ^ 2 / 2) := by simp
    rw [he]; exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ hsqrt)
  calc gaussianPDFReal t 1 z ≤ Real.exp (-(z - t) ^ 2 / 2) := hpdf
    _ ≤ Real.exp (1 / 2 - (z - θ) ^ 2 / 4) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (1 / 2) * Real.exp (-(z - θ) ^ 2 / 4) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_div]

/-- Lebesgue integrability of scaled shifted Gaussian tails `c * exp (-(z - θ) ^ 2 * a)`. -/
theorem integrable_exp_neg_div (θ c a : ℝ) (ha : 0 < a) :
    Integrable (fun z : ℝ ↦ c * Real.exp (-(z - θ) ^ 2 * a)) volume := by
  have hbase := ((integrable_exp_neg_mul_sq ha).comp_sub_right θ).const_mul c
  exact (show (fun z : ℝ ↦ c * Real.exp (-a * (z - θ) ^ 2)) =
    fun z : ℝ ↦ c * Real.exp (-(z - θ) ^ 2 * a) from by ext z; congr 2; ring) ▸ hbase

private lemma integrable_sub_mul_gaussianPDFReal (θ : ℝ) :
    Integrable (fun z : ℝ ↦ (z - θ) * gaussianPDFReal θ 1 z) volume := by
  have heq : Integrable (fun z : ℝ ↦ 4 * Real.exp (1 / 2) * Real.exp (-(z - θ) ^ 2 / 8))
      volume := by
    simpa [div_eq_mul_inv] using integrable_exp_neg_div θ (4 * Real.exp (1 / 2)) (1 / 8)
      (by norm_num)
  refine heq.mono' (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
  have h1 := abs_add_one_le_four_exp (z - θ)
  have h2 := gaussianPDFReal_ball_le θ θ z (Metric.mem_ball_self zero_lt_one)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg θ 1 z)]
  have hmul := mul_le_mul (by linarith : |z - θ| ≤ 4 * Real.exp ((z - θ) ^ 2 / 8)) h2
    (gaussianPDFReal_nonneg θ 1 z) (by positivity)
  calc |z - θ| * gaussianPDFReal θ 1 z
      ≤ 4 * Real.exp (1 / 2) * (Real.exp ((z - θ) ^ 2 / 8) *
          Real.exp (-(z - θ) ^ 2 / 4)) := by linarith
    _ = 4 * Real.exp (1 / 2) * Real.exp (-(z - θ) ^ 2 / 8) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma integrable_sub_sq_sub_one_mul_gaussianPDFReal (θ : ℝ) :
    Integrable (fun z : ℝ ↦ ((z - θ) ^ 2 - 1) * gaussianPDFReal θ 1 z) volume := by
  have heq : Integrable (fun z : ℝ ↦ 8 * Real.exp (1 / 2) * Real.exp (-(z - θ) ^ 2 / 8))
      volume := by
    simpa [div_eq_mul_inv] using integrable_exp_neg_div θ (8 * Real.exp (1 / 2)) (1 / 8)
      (by norm_num)
  refine heq.mono' (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
  have h1 : |(z - θ) ^ 2 - 1| ≤ 8 * Real.exp ((z - θ) ^ 2 / 8) := by
    have htri : |(z - θ) ^ 2 - 1| ≤ (z - θ) ^ 2 + 1 :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (sq_nonneg _), abs_one])
    have hexp : (z - θ) ^ 2 / 8 + 1 ≤ Real.exp ((z - θ) ^ 2 / 8) := Real.add_one_le_exp _
    linarith
  have h2 := gaussianPDFReal_ball_le θ θ z (Metric.mem_ball_self zero_lt_one)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg θ 1 z)]
  calc |(z - θ) ^ 2 - 1| * gaussianPDFReal θ 1 z
      ≤ (8 * Real.exp ((z - θ) ^ 2 / 8)) *
          (Real.exp (1 / 2) * Real.exp (-(z - θ) ^ 2 / 4)) :=
        mul_le_mul h1 h2 (gaussianPDFReal_nonneg θ 1 z) (by positivity)
    _ = 8 * Real.exp (1 / 2) * (Real.exp ((z - θ) ^ 2 / 8) * Real.exp (-(z - θ) ^ 2 / 4)) := by
        ring
    _ = 8 * Real.exp (1 / 2) * Real.exp (-(z - θ) ^ 2 / 8) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma integral_sub_mul_gaussianPDFReal_eq_zero (θ : ℝ) :
    ∫ z : ℝ, (z - θ) * gaussianPDFReal θ 1 z = 0 := by
  have htr : ∫ z : ℝ, (z - θ) * gaussianPDFReal θ 1 z =
      ∫ z : ℝ, z * gaussianPDFReal 0 1 z := by
    rw [← integral_add_right_eq_self (fun z : ℝ ↦ (z - θ) * gaussianPDFReal θ 1 z) θ]
    congr 1; ext z; simp only [add_sub_cancel_right, gaussianPDFReal_def]; congr 2; ring
  rw [htr]
  have hodd := integral_neg_eq_self (μ := volume) (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z)
  have hneg : (fun z : ℝ ↦ (-z) * gaussianPDFReal 0 1 (-z)) =
      fun z : ℝ ↦ -(z * gaussianPDFReal 0 1 z) := by ext z; simp [gaussianPDFReal_def]
  rw [hneg, integral_neg] at hodd; linarith

private lemma integral_sub_sq_sub_one_mul_gaussianPDFReal_eq_zero (θ : ℝ) :
    ∫ z : ℝ, ((z - θ) ^ 2 - 1) * gaussianPDFReal θ 1 z = 0 := by
  have hvar : Var[fun z : ℝ ↦ z; gaussianReal θ 1] = (1 : ℝ≥0) :=
    variance_fun_id_gaussianReal
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simp only [integral_id_gaussianReal, NNReal.coe_one] at hvar
  have hsq : ∫ z : ℝ, (z - θ) ^ 2 * gaussianPDFReal θ 1 z = 1 := by
    have hwd : ∫ z : ℝ, (z - θ) ^ 2 ∂gaussianReal θ 1 =
        ∫ z : ℝ, gaussianPDFReal θ 1 z * (z - θ) ^ 2 := by
      rw [gaussianReal_of_var_ne_zero θ one_ne_zero, gaussianPDF_def,
        integral_withDensity_eq_integral_toReal_smul
          (measurable_gaussianPDFReal θ 1).ennreal_ofReal
          (Eventually.of_forall fun z ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg θ 1 z), smul_eq_mul]
    rw [← hvar, hwd]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
  have hint_sq : Integrable (fun z : ℝ ↦ (z - θ) ^ 2 * gaussianPDFReal θ 1 z) volume := by
    have heq : (fun z : ℝ ↦ (z - θ) ^ 2 * gaussianPDFReal θ 1 z) =
        fun z ↦ ((z - θ) ^ 2 - 1) * gaussianPDFReal θ 1 z + gaussianPDFReal θ 1 z := by
      ext z; ring
    rw [heq]
    exact (integrable_sub_sq_sub_one_mul_gaussianPDFReal θ).add (integrable_gaussianPDFReal θ 1)
  have heq : (fun z : ℝ ↦ ((z - θ) ^ 2 - 1) * gaussianPDFReal θ 1 z) =
      fun z ↦ (z - θ) ^ 2 * gaussianPDFReal θ 1 z - gaussianPDFReal θ 1 z := by
    ext z; ring
  rw [heq, integral_sub hint_sq (integrable_gaussianPDFReal θ 1), hsq,
    integral_gaussianPDFReal_eq_one θ one_ne_zero, sub_self]

/-- `d2pJoint θ` is Lebesgue-integrable over `ℝ × ℝ` for every `θ ∈ ℝ`. -/
theorem integrable_d2pJoint (θ : ℝ) : Integrable (d2pJoint θ) volume := by
  let f1 : ℝ × ℝ → ℝ := fun yz ↦ qY θ yz.1 * (((yz.2 - θ) ^ 2 - 1) * gaussianPDFReal θ 1 yz.2)
  let f2 : ℝ × ℝ → ℝ := fun yz ↦ ceDerivQ θ yz.1 * (2 * (yz.2 - θ) * gaussianPDFReal θ 1 yz.2)
  let f3 : ℝ × ℝ → ℝ := fun yz ↦ ceDeriv2Q θ yz.1 * gaussianPDFReal θ 1 yz.2
  have hz2 : Integrable (fun z : ℝ ↦ 2 * (z - θ) * gaussianPDFReal θ 1 z) volume := by
    simpa only [mul_assoc] using (integrable_sub_mul_gaussianPDFReal θ).const_mul 2
  have h1 : Integrable f1 (volume.prod volume) :=
    (integrable_qY θ).mul_prod (integrable_sub_sq_sub_one_mul_gaussianPDFReal θ)
  have h2 : Integrable f2 (volume.prod volume) :=
    (integrable_ceDerivQ θ).mul_prod hz2
  have h3 : Integrable f3 (volume.prod volume) :=
    (integrable_ceDeriv2Q θ).mul_prod (integrable_gaussianPDFReal θ 1)
  have heq : d2pJoint θ = fun yz ↦ (f1 yz + f2 yz) + f3 yz := funext fun ⟨y, z⟩ ↦ by
    simp only [d2pJoint_def, f1, f2, f3]; ring
  rw [heq, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  exact (h1.add h2).add h3

/-- Vanishing second parameter derivative integral:
`∫ yz : ℝ × ℝ, deriv (fun t ↦ deriv (fun s ↦ pJoint s yz) t) θ = 0`. -/
theorem integral_d2pJoint_eq_zero (θ : ℝ) :
    ∫ yz : ℝ × ℝ, deriv (fun t ↦ deriv (fun s ↦ pJoint s yz) t) θ = 0 := by
  rw [show (fun yz : ℝ × ℝ ↦ deriv (fun t ↦ deriv (fun s ↦ pJoint s yz) t) θ) = d2pJoint θ from
    funext fun yz ↦ (hasDerivAt_dpJoint θ yz).deriv]
  let f1 : ℝ × ℝ → ℝ := fun yz ↦ qY θ yz.1 * (((yz.2 - θ) ^ 2 - 1) * gaussianPDFReal θ 1 yz.2)
  let f2 : ℝ × ℝ → ℝ := fun yz ↦ ceDerivQ θ yz.1 * (2 * (yz.2 - θ) * gaussianPDFReal θ 1 yz.2)
  let f3 : ℝ × ℝ → ℝ := fun yz ↦ ceDeriv2Q θ yz.1 * gaussianPDFReal θ 1 yz.2
  have hz2 : Integrable (fun z : ℝ ↦ 2 * (z - θ) * gaussianPDFReal θ 1 z) volume := by
    simpa only [mul_assoc] using (integrable_sub_mul_gaussianPDFReal θ).const_mul 2
  have h1 : Integrable f1 (volume.prod volume) :=
    (integrable_qY θ).mul_prod (integrable_sub_sq_sub_one_mul_gaussianPDFReal θ)
  have h2 : Integrable f2 (volume.prod volume) :=
    (integrable_ceDerivQ θ).mul_prod hz2
  have h3 : Integrable f3 (volume.prod volume) :=
    (integrable_ceDeriv2Q θ).mul_prod (integrable_gaussianPDFReal θ 1)
  have h12 : Integrable (fun yz ↦ f1 yz + f2 yz) (volume.prod volume) := h1.add h2
  have heq : d2pJoint θ = fun yz ↦ (f1 yz + f2 yz) + f3 yz := funext fun ⟨y, z⟩ ↦ by
    simp only [d2pJoint_def, f1, f2, f3]; ring
  rw [heq]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_add h12 h3,
    integral_add h1 h2]
  dsimp only [f1, f2, f3]
  rw [integral_prod_mul (qY θ) (fun z ↦ ((z - θ) ^ 2 - 1) * gaussianPDFReal θ 1 z),
    integral_prod_mul (ceDerivQ θ) (fun z ↦ 2 * (z - θ) * gaussianPDFReal θ 1 z),
    integral_prod_mul (ceDeriv2Q θ) (gaussianPDFReal θ 1),
    integral_sub_sq_sub_one_mul_gaussianPDFReal_eq_zero θ,
    show (fun z : ℝ ↦ 2 * (z - θ) * gaussianPDFReal θ 1 z) =
      fun z ↦ 2 * ((z - θ) * gaussianPDFReal θ 1 z) from funext fun z ↦ by ring,
    integral_const_mul, integral_sub_mul_gaussianPDFReal_eq_zero θ,
    integral_ceDeriv2Q_eq_zero θ]
  ring

private lemma integral_dpJoint_eq_zero (θ : ℝ) : ∫ yz : ℝ × ℝ, dpJoint θ yz = 0 := by
  let f1 : ℝ × ℝ → ℝ := fun yz ↦ qY θ yz.1 * ((yz.2 - θ) * gaussianPDFReal θ 1 yz.2)
  let f2 : ℝ × ℝ → ℝ := fun yz ↦ ceDerivQ θ yz.1 * gaussianPDFReal θ 1 yz.2
  have h1 : Integrable f1 (volume.prod volume) :=
    (integrable_qY θ).mul_prod (integrable_sub_mul_gaussianPDFReal θ)
  have h2 : Integrable f2 (volume.prod volume) :=
    (integrable_ceDerivQ θ).mul_prod (integrable_gaussianPDFReal θ 1)
  have heq : dpJoint θ = fun yz ↦ f1 yz + f2 yz := funext fun ⟨y, z⟩ ↦ by
    simp only [dpJoint, f1, f2]; ring
  rw [heq]; dsimp only
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_add h1 h2]
  dsimp only [f1, f2]
  rw [integral_prod_mul (qY θ) (fun z ↦ (z - θ) * gaussianPDFReal θ 1 z),
    integral_prod_mul (ceDerivQ θ) (gaussianPDFReal θ 1),
    integral_sub_mul_gaussianPDFReal_eq_zero θ, integral_ceDerivQ_eq_zero θ]; ring

/-- Global differentiation under the integral sign for `qY`:
`(d/dθ) ∫ y, qY θ y = ∫ y, deriv (fun t ↦ qY t y) θ`. -/
theorem hasDerivAt_integral_qY (θ : ℝ) :
    HasDerivAt (fun θ' ↦ ∫ y : ℝ, qY θ' y) (∫ y : ℝ, deriv (fun t ↦ qY t y) θ) θ := by
  rw [show (fun y : ℝ ↦ deriv (fun t ↦ qY t y) θ) = ceDerivQ θ from
    funext fun y ↦ (hasDerivAt_qY θ y).deriv]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ zero_lt_one)
    (Eventually.of_forall fun t ↦ (measurable_qY t).aestronglyMeasurable) (integrable_qY θ)
    (measurable_ceDerivQ θ).aestronglyMeasurable
    (Eventually.of_forall fun y t _ ↦ by
      simpa [Real.norm_eq_abs] using abs_ceDerivQ_le_ceEnvY t y)
    integrable_ceEnvY (Eventually.of_forall fun y t _ ↦ hasDerivAt_qY t y)).2

private lemma abs_dpJoint_le (θ t : ℝ) (ht : t ∈ Metric.ball θ 1) (yz : ℝ × ℝ) :
    |dpJoint t yz| ≤ ceEnvY yz.1 *
      (4 * Real.exp (1 / 2) * Real.exp (-(yz.2 - θ) ^ 2 / 8) +
        Real.exp (1 / 2) * Real.exp (-(yz.2 - θ) ^ 2 / 4)) := by
  have hdist : |t - θ| < 1 := by simpa [Real.dist_eq] using ht
  have hz_bd : |yz.2 - t| ≤ 4 * Real.exp ((yz.2 - θ) ^ 2 / 8) := by
    have h := abs_add_le (yz.2 - θ) (θ - t)
    rw [show (yz.2 - θ) + (θ - t) = yz.2 - t by ring, abs_sub_comm θ t] at h
    exact (by linarith : |yz.2 - t| ≤ |yz.2 - θ| + 1).trans (abs_add_one_le_four_exp (yz.2 - θ))
  have hpdf := gaussianPDFReal_ball_le θ t yz.2 ht
  have hq : |qY t yz.1| ≤ ceEnvY yz.1 := by
    rw [abs_of_pos (qY_pos t yz.1)]; exact qY_le_ceEnvY t yz.1
  have h12 : |yz.2 - t| * gaussianPDFReal t 1 yz.2 ≤
      4 * Real.exp (1 / 2) * Real.exp (-(yz.2 - θ) ^ 2 / 8) := by
    calc |yz.2 - t| * gaussianPDFReal t 1 yz.2
        ≤ (4 * Real.exp ((yz.2 - θ) ^ 2 / 8)) *
            (Real.exp (1 / 2) * Real.exp (-(yz.2 - θ) ^ 2 / 4)) :=
          mul_le_mul hz_bd hpdf (gaussianPDFReal_nonneg t 1 yz.2) (by positivity)
      _ = 4 * Real.exp (1 / 2) * (Real.exp ((yz.2 - θ) ^ 2 / 8) *
            Real.exp (-(yz.2 - θ) ^ 2 / 4)) := by ring
      _ = 4 * Real.exp (1 / 2) * Real.exp (-(yz.2 - θ) ^ 2 / 8) := by
          rw [← Real.exp_add,
            show (yz.2 - θ) ^ 2 / 8 + -(yz.2 - θ) ^ 2 / 4 = -(yz.2 - θ) ^ 2 / 8 by ring]
  have hterm1 : |(yz.2 - t) * gaussianPDFReal t 1 yz.2 * qY t yz.1| ≤
      ceEnvY yz.1 * (4 * Real.exp (1 / 2) * Real.exp (-(yz.2 - θ) ^ 2 / 8)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg t 1 yz.2)]
    linarith [mul_le_mul h12 hq (abs_nonneg _) (by positivity)]
  have hterm2 : |gaussianPDFReal t 1 yz.2 * ceDerivQ t yz.1| ≤
      ceEnvY yz.1 * (Real.exp (1 / 2) * Real.exp (-(yz.2 - θ) ^ 2 / 4)) := by
    rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg t 1 yz.2)]
    linarith [mul_le_mul hpdf (abs_ceDerivQ_le_ceEnvY t yz.1) (abs_nonneg _) (by positivity)]
  rw [dpJoint]; exact (abs_add_le _ _).trans (by linarith)

/-- First equation of `\eqref{fisherconditions}` globally on `ℝ`:
`(d/dθ) ∫ pJoint θ = ∫ ∂_θ pJoint θ`. -/
theorem fisherconditions_first (θ : ℝ) :
    HasDerivAt (fun θ' ↦ ∫ yz : ℝ × ℝ, pJoint θ' yz)
      (∫ yz : ℝ × ℝ, deriv (fun t ↦ pJoint t yz) θ) θ := by
  rw [show (fun yz : ℝ × ℝ ↦ deriv (fun t ↦ pJoint t yz) θ) = dpJoint θ from
    funext fun yz ↦ deriv_pJoint_eq θ yz]
  let bound : ℝ × ℝ → ℝ := fun yz ↦ ceEnvY yz.1 *
    (4 * Real.exp (1 / 2) * Real.exp (-(yz.2 - θ) ^ 2 / 8) +
      Real.exp (1 / 2) * Real.exp (-(yz.2 - θ) ^ 2 / 4))
  have hz_int1 : Integrable
      (fun z : ℝ ↦ 4 * Real.exp (1 / 2) * Real.exp (-(z - θ) ^ 2 / 8)) volume := by
    simpa [div_eq_mul_inv] using
      integrable_exp_neg_div θ (4 * Real.exp (1 / 2)) (1 / 8) (by norm_num)
  have hz_int2 : Integrable
      (fun z : ℝ ↦ Real.exp (1 / 2) * Real.exp (-(z - θ) ^ 2 / 4)) volume := by
    simpa [div_eq_mul_inv] using integrable_exp_neg_div θ (Real.exp (1 / 2)) (1 / 4) (by norm_num)
  have hz_int : Integrable (fun z : ℝ ↦
      4 * Real.exp (1 / 2) * Real.exp (-(z - θ) ^ 2 / 8) +
        Real.exp (1 / 2) * Real.exp (-(z - θ) ^ 2 / 4)) volume :=
    hz_int1.add hz_int2
  have hdp_meas : Measurable (dpJoint θ) := by
    rw [show dpJoint θ = fun yz : ℝ × ℝ ↦
        (yz.2 - θ) * gaussianPDFReal θ 1 yz.2 * qY θ yz.1 +
          gaussianPDFReal θ 1 yz.2 * ceDerivQ θ yz.1 from funext fun _ ↦ rfl]
    exact (((((measurable_snd.sub measurable_const).mul
      ((measurable_gaussianPDFReal θ 1).comp measurable_snd)).mul
        ((measurable_qY θ).comp measurable_fst))).add
      (((measurable_gaussianPDFReal θ 1).comp measurable_snd).mul
        ((measurable_ceDerivQ θ).comp measurable_fst)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ zero_lt_one)
    (Eventually.of_forall fun t ↦ (measurable_pJoint t).aestronglyMeasurable)
    (integrable_pJoint θ) hdp_meas.aestronglyMeasurable
    (Eventually.of_forall fun yz t ht ↦ by
      simpa only [Real.norm_eq_abs, bound] using abs_dpJoint_le θ t ht yz)
    (integrable_ceEnvY.mul_prod hz_int)
    (Eventually.of_forall fun yz t _ ↦ hasDerivAt_pJoint t yz)).2

/-- Second equation of `\eqref{fisherconditions}` globally on `ℝ`, establishing both the intended
derivative-integral interchange `(d/dθ) ∫ ∂_θ pJoint = ∫ ∂²_θ pJoint` and the literal equality
with `(d²/dθ²) ∫ pJoint`. -/
theorem fisherconditions_second (θ : ℝ) :
    HasDerivAt (fun t ↦ ∫ yz : ℝ × ℝ, deriv (fun s ↦ pJoint s yz) t)
        (∫ yz : ℝ × ℝ, deriv (fun t ↦ deriv (fun s ↦ pJoint s yz) t) θ) θ ∧
      deriv (fun t ↦ deriv (fun s ↦ ∫ yz : ℝ × ℝ, pJoint s yz) t) θ =
        ∫ yz : ℝ × ℝ, deriv (fun t ↦ deriv (fun s ↦ pJoint s yz) t) θ ∧
      deriv (fun t ↦ deriv (fun s ↦ ∫ yz : ℝ × ℝ, pJoint s yz) t) θ =
        deriv (fun t ↦ ∫ yz : ℝ × ℝ, deriv (fun s ↦ pJoint s yz) t) θ := by
  have h0 : (fun t : ℝ ↦ ∫ yz : ℝ × ℝ, deriv (fun s ↦ pJoint s yz) t) = fun _ ↦ (0 : ℝ) := by
    ext t; simp_rw [deriv_pJoint_eq t]; exact integral_dpJoint_eq_zero t
  have h1 : (fun t : ℝ ↦ deriv (fun s ↦ ∫ yz : ℝ × ℝ, pJoint s yz) t) = fun _ ↦ (0 : ℝ) := by
    ext t; simp [integral_pJoint_eq_one]
  have hd2 : ∫ yz : ℝ × ℝ, deriv (fun t ↦ deriv (fun s ↦ pJoint s yz) t) θ = 0 :=
    integral_d2pJoint_eq_zero θ
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, hd2]; exact hasDerivAt_const θ 0
  · rw [h1, hd2, deriv_const]
  · rw [h0, h1]

end Papers.arxiv_2507_17697
