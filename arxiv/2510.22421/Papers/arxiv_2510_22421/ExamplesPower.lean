module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2510_22421.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2510_22421.EquivFormulation
import Papers.arxiv_2510_22421.SegmentIntegral
import Papers.arxiv_2510_22421.TechLemmas

/-!
# Examples 1, 2, and 4 of $(\alpha, L_0, L_1)$-Lipschitz Operators (`arXiv:2510.22421`)

Formalizes Examples 1, 2, and 4 from Section 2.2 and Appendix C of Sayantan Choudhury and
Nicolas Loizou, *Extragradient Method for
$(L_0, L_1)$-Lipschitz Root-finding Problems* (`arXiv:2510.22421`).

## Main declarations

- **Example 1**: `Papers.arxiv_2510_22421.logisticLoss`,
  `Papers.arxiv_2510_22421.logisticGrad`, `Papers.arxiv_2510_22421.hasGradientAt_logisticLoss`,
  `Papers.arxiv_2510_22421.isAlphaSymL0L1_logisticGrad`,
  `Papers.arxiv_2510_22421.lipschitz_logisticGrad`.
- **Example 2**: `Papers.arxiv_2510_22421.sqPairOp`,
  `Papers.arxiv_2510_22421.isAlphaSymL0L1_sqPairOp`,
  `Papers.arxiv_2510_22421.not_lipschitz_sqPairOp`.
- **Example 4**: `Papers.arxiv_2510_22421.powerDecoupledSaddleOp`,
  `Papers.arxiv_2510_22421.isAlphaSymL0L1_powerDecoupledSaddleOp`,
  `Papers.arxiv_2510_22421.not_lipschitz_powerDecoupledSaddleOp`.

## Source correspondence

- Section 2.2 & Appendix C, Example 1: `logisticLoss`, `logisticGrad`,
  `hasGradientAt_logisticLoss`, `isAlphaSymL0L1_logisticGrad`, `lipschitz_logisticGrad`.
- Section 2.2 & Appendix C, Example 2: `sqPairOp`, `isAlphaSymL0L1_sqPairOp`,
  `not_lipschitz_sqPairOp`.
- Appendix C, Example 4: `powerDecoupledSaddleOp`, `isAlphaSymL0L1_powerDecoupledSaddleOp`,
  `not_lipschitz_powerDecoupledSaddleOp`.

## Formalization Notes

None in this module (in Appendix C Example 4 line 1295, `(1/(p+1)) t^{p+1} / t` should read
`t^p / t = t^{p-1}` for `F(tw₁, 0) = (t^p w₁, 0)`; `not_lipschitz_powerDecoupledSaddleOp` proves the
exact bound `‖F x - F 0‖ / ‖x - 0‖ = t^{p-1}`).
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace

section ExamplesPower

/-! ### Example 1: Logistic Regression Loss -/

/-- Logistic regression loss `f(x) = log (1 + exp (-⟪a, x⟫_ℝ))` on a real inner product space. -/
noncomputable def logisticLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a x : E) : ℝ :=
  Real.log (1 + Real.exp (-⟪a, x⟫_ℝ))

theorem logisticLoss_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a x : E) : logisticLoss a x = Real.log (1 + Real.exp (-⟪a, x⟫_ℝ)) := rfl

/-- Gradient of `logisticLoss a` is `-(Real.exp (-⟪a, x⟫_ℝ) / (1 + Real.exp (-⟪a, x⟫_ℝ))) • a`. -/
noncomputable def logisticGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a x : E) : E :=
  -(Real.exp (-⟪a, x⟫_ℝ) / (1 + Real.exp (-⟪a, x⟫_ℝ))) • a

theorem logisticGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a x : E) :
    logisticGrad a x = -(Real.exp (-⟪a, x⟫_ℝ) / (1 + Real.exp (-⟪a, x⟫_ℝ))) • a := rfl

/-- Fréchet derivative / gradient identity for `logisticLoss a`. -/
theorem hasGradientAt_logisticLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a x : E) :
    HasGradientAt (logisticLoss a) (logisticGrad a x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun y : E ↦ -⟪a, y⟫_ℝ) (-(innerSL ℝ a)) x := by
    convert (innerSL ℝ a).hasFDerivAt.neg using 1
    ext y
    simp [coe_innerSL_apply]
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp (-⟪a, x⟫_ℝ)) (-⟪a, x⟫_ℝ) := by
    convert (hasDerivAt_const (-⟪a, x⟫_ℝ) (1 : ℝ)).add (Real.hasDerivAt_exp (-⟪a, x⟫_ℝ)) using 1
    simp
  have hpos : 1 + Real.exp (-⟪a, x⟫_ℝ) ≠ 0 := by positivity
  have hlog : HasDerivAt Real.log (1 + Real.exp (-⟪a, x⟫_ℝ))⁻¹ (1 + Real.exp (-⟪a, x⟫_ℝ)) :=
    Real.hasDerivAt_log hpos
  have hcomp := (hlog.comp (-⟪a, x⟫_ℝ) hexp).comp_hasFDerivAt x hlin
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply,
    Pi.neg_apply, coe_innerSL_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    logisticGrad_def, real_inner_smul_left]
  ring

/-- **Example 1 (`1`-symmetric `(0, ‖a‖)`-Lipschitz)**: the logistic regression gradient
`logisticGrad a` is `1`-symmetric `(0, ‖a‖)`-Lipschitz on any real inner product space. -/
theorem isAlphaSymL0L1_logisticGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) : IsAlphaSymL0L1 1 0 ‖a‖ (logisticGrad a) := by
  let σ : ℝ → ℝ := fun t ↦ Real.exp (-t) / (1 + Real.exp (-t))
  have hσ_deriv : ∀ t : ℝ, HasDerivAt σ (-(σ t * (1 - σ t))) t := fun t ↦ by
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have hden : 1 + Real.exp (-t) ≠ 0 := by positivity
    have hq := he.div ((hasDerivAt_const t (1 : ℝ)).add he) hden
    refine hq.congr_deriv ?_
    dsimp only [σ]
    have hadd_eval : ((fun _ : ℝ ↦ (1 : ℝ)) + fun s ↦ Real.exp (-s)) t = 1 + Real.exp (-t) := rfl
    have hzero_eval : (0 + -Real.exp (-t) : ℝ) = -Real.exp (-t) := by ring
    change (-Real.exp (-t) * ((fun _ : ℝ ↦ (1 : ℝ)) + fun s ↦ Real.exp (-s)) t -
        Real.exp (-t) * (0 + -Real.exp (-t))) /
        ((fun _ : ℝ ↦ (1 : ℝ)) + fun s ↦ Real.exp (-s)) t ^ 2 =
      -(Real.exp (-t) / (1 + Real.exp (-t)) * (1 - Real.exp (-t) / (1 + Real.exp (-t))))
    rw [hadd_eval, hzero_eval]
    field_simp [hden]
    ring
  have hcont_seg : ∀ x y : E,
      ContinuousOn (fun θ : ℝ ↦ logisticGrad a (θ • x + (1 - θ) • y)) (Icc 0 1) := fun x y ↦ by
    have hcont : Continuous (logisticGrad a) := by
      have h1 : Continuous (fun z : E ↦ ⟪a, z⟫_ℝ) := continuous_const.inner continuous_id
      have h2 : Continuous (fun z : E ↦ -(Real.exp (-⟪a, z⟫_ℝ) / (1 + Real.exp (-⟪a, z⟫_ℝ)))) :=
        ((Real.continuous_exp.comp h1.neg).div
          (continuous_const.add (Real.continuous_exp.comp h1.neg))
          fun z ↦ ne_of_gt (add_pos zero_lt_one (Real.exp_pos (-⟪a, z⟫_ℝ)))).neg
      exact h2.smul continuous_const
    exact (hcont.comp ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const))).continuousOn
  rw [isAlphaSymL0L1_iff_integral hcont_seg]
  refine ⟨zero_lt_one, le_rfl, le_rfl, norm_nonneg a, fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | _
  · simp
  · set tx : ℝ := ⟪a, x⟫_ℝ
    set ty : ℝ := ⟪a, y⟫_ℝ
    let γ : ℝ → ℝ := fun θ ↦ θ * tx + (1 - θ) * ty
    have hγ : ∀ θ : ℝ, HasDerivAt γ (tx - ty) θ := fun θ ↦ by
      have h1 := ((hasDerivAt_id θ).mul_const tx).add
        (((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul_const ty)
      refine h1.congr_deriv ?_
      ring
    have hcomp : ∀ θ : ℝ,
        HasDerivAt (fun t ↦ σ (γ t)) (-(σ (γ θ) * (1 - σ (γ θ))) * (tx - ty)) θ :=
      fun θ ↦ (hσ_deriv (γ θ)).comp θ (hγ θ)
    have hcont_der : Continuous (fun θ : ℝ ↦ -(σ (γ θ) * (1 - σ (γ θ))) * (tx - ty)) := by
      have hσ_cont : Continuous σ :=
        (Real.continuous_exp.comp continuous_neg).div
          (continuous_const.add (Real.continuous_exp.comp continuous_neg)) fun t ↦ by positivity
      have hγ_cont : Continuous γ :=
        (continuous_id.mul continuous_const).add
          ((continuous_const.sub continuous_id).mul continuous_const)
      exact ((hσ_cont.comp hγ_cont).mul (continuous_const.sub (hσ_cont.comp hγ_cont))).neg.mul
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hcomp θ) (hcont_der.intervalIntegrable 0 1)
    have hγ0 : γ 0 = ty := by simp [γ]
    have hγ1 : γ 1 = tx := by simp [γ]
    rw [hγ1, hγ0] at hftc
    have hgrad_diff : logisticGrad a x - logisticGrad a y = (-(σ tx - σ ty)) • a := by
      simp only [logisticGrad, σ, tx, ty]
      module
    rw [hgrad_diff, norm_smul, Real.norm_eq_abs, abs_neg, ← hftc]
    have habs_int : |∫ θ in (0 : ℝ)..1, -(σ (γ θ) * (1 - σ (γ θ))) * (tx - ty)| ≤
        ∫ θ in (0 : ℝ)..1, |-(σ (γ θ) * (1 - σ (γ θ))) * (tx - ty)| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm
          (f := fun θ ↦ -(σ (γ θ) * (1 - σ (γ θ))) * (tx - ty)) (μ := volume)
          (a := (0 : ℝ)) (b := 1) zero_le_one)
    have hterm_le : ∀ θ : ℝ,
        |-(σ (γ θ) * (1 - σ (γ θ))) * (tx - ty)| ≤
          σ (γ θ) * (‖a‖ * ‖x - y‖) := fun θ ↦ by
      have hσ_nn : 0 ≤ σ (γ θ) := by dsimp only [σ]; positivity
      have h1σ_nn : 0 ≤ 1 - σ (γ θ) := by
        dsimp only [σ]
        have hpos : 0 < 1 + Real.exp (-γ θ) := by positivity
        rw [sub_nonneg, div_le_one hpos]
        linarith [Real.exp_pos (-γ θ)]
      have h1σ_le1 : 1 - σ (γ θ) ≤ 1 := by linarith
      rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hσ_nn h1σ_nn)]
      have htx_ty : |tx - ty| ≤ ‖a‖ * ‖x - y‖ := by
        have hsub : tx - ty = ⟪a, x - y⟫_ℝ := by simp [tx, ty, inner_sub_right]
        rw [hsub]
        exact abs_real_inner_le_norm a (x - y)
      calc σ (γ θ) * (1 - σ (γ θ)) * |tx - ty|
          ≤ σ (γ θ) * 1 * (‖a‖ * ‖x - y‖) := by gcongr
        _ = σ (γ θ) * (‖a‖ * ‖x - y‖) := by ring
    have hint_rhs : IntervalIntegrable (fun θ : ℝ ↦ σ (γ θ) * (‖a‖ * ‖x - y‖)) volume 0 1 := by
      have hσ_cont : Continuous σ :=
        (Real.continuous_exp.comp continuous_neg).div
          (continuous_const.add (Real.continuous_exp.comp continuous_neg)) fun t ↦ by positivity
      have hγ_cont : Continuous γ :=
        (continuous_id.mul continuous_const).add
          ((continuous_const.sub continuous_id).mul continuous_const)
      exact ((hσ_cont.comp hγ_cont).mul continuous_const).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
      (hcont_der.abs.intervalIntegrable 0 1) hint_rhs (fun θ _ ↦ hterm_le θ)
    have hseg_norm : ∀ θ : ℝ, ‖logisticGrad a (θ • x + (1 - θ) • y)‖ ^ (1 : ℝ) =
        σ (γ θ) * ‖a‖ := fun θ ↦ by
      rw [Real.rpow_one]
      have hinner : ⟪a, θ • x + (1 - θ) • y⟫_ℝ = γ θ := by
        simp only [γ, inner_add_right, inner_smul_right, tx, ty]
      rw [logisticGrad_def, hinner]
      change ‖(-σ (γ θ)) • a‖ = σ (γ θ) * ‖a‖
      have hσ_nn : 0 ≤ σ (γ θ) := by dsimp only [σ]; positivity
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hσ_nn]
    calc |∫ θ in (0 : ℝ)..1, -(σ (γ θ) * (1 - σ (γ θ))) * (tx - ty)| * ‖a‖
        ≤ (∫ θ in (0 : ℝ)..1, σ (γ θ) * (‖a‖ * ‖x - y‖)) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (habs_int.trans hmono) (norm_nonneg a)
      _ = (0 + ‖a‖ * ∫ θ in (0 : ℝ)..1, ‖logisticGrad a (θ • x + (1 - θ) • y)‖ ^ (1 : ℝ)) *
            ‖x - y‖ := by
          simp_rw [hseg_norm]
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
            zero_add]
          ring

/-- **Example 1 (`‖a‖²`-Lipschitz)**: `logisticGrad a` is also globally `‖a‖²`-Lipschitz. -/
theorem lipschitz_logisticGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (x y : E) :
    ‖logisticGrad a x - logisticGrad a y‖ ≤ ‖a‖ ^ 2 * ‖x - y‖ := by
  have h1 := isAlphaSymL0L1_logisticGrad a
  obtain ⟨θ₀, _, _, hbound⟩ := h1.2.2.2.2 x y
  refine hbound.trans ?_
  have hnorm_le : ‖logisticGrad a (θ₀ • x + (1 - θ₀) • y)‖ ≤ ‖a‖ := by
    rw [logisticGrad_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have hfrac : Real.exp (-⟪a, θ₀ • x + (1 - θ₀) • y⟫_ℝ) /
        (1 + Real.exp (-⟪a, θ₀ • x + (1 - θ₀) • y⟫_ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Real.exp_pos (-⟪a, θ₀ • x + (1 - θ₀) • y⟫_ℝ)]
    exact mul_le_of_le_one_left (norm_nonneg a) hfrac
  calc (0 + ‖a‖ * ‖logisticGrad a (θ₀ • x + (1 - θ₀) • y)‖ ^ (1 : ℝ)) * ‖x - y‖
      = ‖a‖ * ‖logisticGrad a (θ₀ • x + (1 - θ₀) • y)‖ * ‖x - y‖ := by
        rw [zero_add, Real.rpow_one]
    _ ≤ ‖a‖ * ‖a‖ * ‖x - y‖ := by gcongr
    _ = ‖a‖ ^ 2 * ‖x - y‖ := by ring

/-! ### Example 2: Componentwise Quadratic Operator on `ℝ²` -/

/-- Componentwise quadratic operator `F(u₁, u₂) = (u₁², u₂²)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def sqPairOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0 ^ 2, x.ofLp 1 ^ 2]

theorem sqPairOp_def (x : EuclideanSpace ℝ (Fin 2)) :
    sqPairOp x = WithLp.toLp 2 ![x.ofLp 0 ^ 2, x.ofLp 1 ^ 2] := rfl

@[simp]
theorem sqPairOp_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (sqPairOp x).ofLp i = x.ofLp i ^ 2 := by
  fin_cases i <;> rfl

@[simp]
theorem sqPairOp_zero : sqPairOp 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- **Example 2**: `sqPairOp` is `(1/2)`-symmetric `(0, 2)`-Lipschitz on `ℝ²`. -/
theorem isAlphaSymL0L1_sqPairOp : IsAlphaSymL0L1 (1 / 2) 0 2 sqPairOp := by
  refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, fun x y ↦ ?_⟩
  have h01 : ContinuousOn
      (fun θ : ℝ ↦ ‖sqPairOp (θ • x + (1 - θ) • y)‖) (Icc 0 1) := by
    refine Continuous.continuousOn (continuous_norm.comp ?_)
    change Continuous (fun θ : ℝ ↦ WithLp.toLp 2
      ![(θ • x + (1 - θ) • y).ofLp 0 ^ 2, (θ • x + (1 - θ) • y).ofLp 1 ^ 2])
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (by fun_prop)
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ h01
  refine ⟨θ₀, hθ₀_mem, fun θ hθ ↦ hθ₀_max hθ, ?_⟩
  set u₁ := x.ofLp 0
  set u₂ := x.ofLp 1
  set v₁ := y.ofLp 0
  set v₂ := y.ofLp 1
  have hmid : ‖sqPairOp x - sqPairOp y‖ ≤
      2 * ‖sqPairOp ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y)‖ ^ (1 / 2 : ℝ) * ‖x - y‖ := by
    have hnorm_diff : ‖sqPairOp x - sqPairOp y‖ ^ 2 =
        (u₁ ^ 2 - v₁ ^ 2) ^ 2 + (u₂ ^ 2 - v₂ ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, sqPairOp_apply, u₁, u₂, v₁, v₂]
    have hcs : ((u₁ - v₁) ^ 2 * (u₁ + v₁) ^ 2 + (u₂ - v₂) ^ 2 * (u₂ + v₂) ^ 2) ^ 2 ≤
        ((u₁ - v₁) ^ 4 + (u₂ - v₂) ^ 4) * ((u₁ + v₁) ^ 4 + (u₂ + v₂) ^ 4) := by
      nlinarith [sq_nonneg ((u₁ - v₁) ^ 2 * (u₂ + v₂) ^ 2 - (u₂ - v₂) ^ 2 * (u₁ + v₁) ^ 2)]
    have h4_le_2 : (u₁ - v₁) ^ 4 + (u₂ - v₂) ^ 4 ≤ ((u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (u₁ - v₁), sq_nonneg (u₂ - v₂)]
    have hmid_val : ‖sqPairOp ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y)‖ ^ 2 =
        (((u₁ + v₁) / 2) ^ 2) ^ 2 + (((u₂ + v₂) / 2) ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, sqPairOp_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₁, u₂, v₁, v₂]
      ring
    have hmid_rpow : (2 * ‖sqPairOp ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y)‖ ^ (1 / 2 : ℝ) *
        ‖x - y‖) ^ 4 = 16 * ‖sqPairOp ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y)‖ ^ 2 *
          ‖x - y‖ ^ 4 := by
      rw [mul_pow, mul_pow]
      have h4 : (‖sqPairOp ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y)‖ ^ (1 / 2 : ℝ)) ^ 4 =
          ‖sqPairOp ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y)‖ ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      rw [h4]
      ring
    have hxy_sq : ‖x - y‖ ^ 2 = (u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, u₁, u₂, v₁, v₂]
    have hrhs4 : 16 * ‖sqPairOp ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y)‖ ^ 2 * ‖x - y‖ ^ 4 =
        ((u₁ + v₁) ^ 4 + (u₂ + v₂) ^ 4) * ((u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2) ^ 2 := by
      have hxy4 : ‖x - y‖ ^ 4 = ((u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2) ^ 2 := by
        rw [show ‖x - y‖ ^ 4 = (‖x - y‖ ^ 2) ^ 2 by ring, hxy_sq]
      rw [hmid_val, hxy4]
      ring
    have hlhs4 : ‖sqPairOp x - sqPairOp y‖ ^ 4 ≤
        (2 * ‖sqPairOp ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y)‖ ^ (1 / 2 : ℝ) * ‖x - y‖) ^ 4 := by
      rw [hmid_rpow, hrhs4]
      calc ‖sqPairOp x - sqPairOp y‖ ^ 4
          = (‖sqPairOp x - sqPairOp y‖ ^ 2) ^ 2 := by ring
        _ = ((u₁ - v₁) ^ 2 * (u₁ + v₁) ^ 2 + (u₂ - v₂) ^ 2 * (u₂ + v₂) ^ 2) ^ 2 := by
            rw [hnorm_diff]; ring_nf
        _ ≤ ((u₁ - v₁) ^ 4 + (u₂ - v₂) ^ 4) * ((u₁ + v₁) ^ 4 + (u₂ + v₂) ^ 4) := hcs
        _ ≤ ((u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2) ^ 2 * ((u₁ + v₁) ^ 4 + (u₂ + v₂) ^ 4) := by
            gcongr
        _ = ((u₁ + v₁) ^ 4 + (u₂ + v₂) ^ 4) * ((u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hlhs4
  have hmax : ‖sqPairOp ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y)‖ ^ (1 / 2 : ℝ) ≤
      ‖sqPairOp (θ₀ • x + (1 - θ₀) • y)‖ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _)
      (hθ₀_max ⟨by norm_num, by norm_num⟩) (by norm_num)
  calc ‖sqPairOp x - sqPairOp y‖
      ≤ 2 * ‖sqPairOp ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y)‖ ^ (1 / 2 : ℝ) * ‖x - y‖ := hmid
    _ ≤ (0 + 2 * ‖sqPairOp (θ₀ • x + (1 - θ₀) • y)‖ ^ (1 / 2 : ℝ)) * ‖x - y‖ := by
        rw [zero_add]
        gcongr

/-- **Example 2 (Non-Lipschitz)**: `sqPairOp` is not globally `L`-Lipschitz for any finite `L`. -/
theorem not_lipschitz_sqPairOp :
    ¬ ∃ L : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 2), ‖sqPairOp x - sqPairOp y‖ ≤ L * ‖x - y‖ := by
  rintro ⟨L, hL⟩
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let a : ℝ := max (|L| + 1) 2
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, a]
  have ha2 : 2 ≤ a := le_max_right _ _
  have haL : |L| + 1 ≤ a := le_max_left _ _
  have hbound := hL x y
  have hlhs : ‖sqPairOp x - sqPairOp y‖ = (a + 1) * ‖x - y‖ := by
    have hsq1 : ‖sqPairOp x - sqPairOp y‖ ^ 2 = 2 * (a ^ 2 - 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, sqPairOp_apply, x, y]; ring
    have hsq2 : ‖x - y‖ ^ 2 = 2 * (a - 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, x, y]; ring
    have hsq : ‖sqPairOp x - sqPairOp y‖ ^ 2 = ((a + 1) * ‖x - y‖) ^ 2 := by
      rw [mul_pow, hsq1, hsq2]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hxy_pos : 0 < ‖x - y‖ := by
    rw [norm_pos_iff]
    intro h0
    have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h0
    simp [x, y] at h0'
    linarith
  rw [hlhs] at hbound
  have h1 : a + 1 ≤ L := (mul_le_mul_iff_of_pos_right hxy_pos).mp hbound
  linarith [le_abs_self L]

/-! ### Example 4: Decoupled Power Min-Max Operator on Hilbert Spaces -/

/-- Decoupled power saddle operator `(w₁, w₂) ↦ (‖w₁‖^(p-1) w₁, ‖w₂‖^(p-1) w₂)` on
`WithLp 2 (U × V)` arising from `(p + 1)⁻¹ ‖w₁‖^(p+1) - (p + 1)⁻¹ ‖w₂‖^(p+1)`. -/
noncomputable def powerDecoupledSaddleOp {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : ℝ) : WithLp 2 (U × V) → WithLp 2 (U × V) :=
  MonotoneEquation.saddleOperator
    (fun u _ ↦ ‖u‖ ^ (p - 1) • u) (fun _ v ↦ -(‖v‖ ^ (p - 1) • v))

theorem powerDecoupledSaddleOp_def {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : ℝ) (z : WithLp 2 (U × V)) :
    powerDecoupledSaddleOp p z =
      WithLp.toLp 2 (‖z.fst‖ ^ (p - 1) • z.fst, ‖z.snd‖ ^ (p - 1) • z.snd) := by
  apply WithLp.ofLp_injective 2
  simp [powerDecoupledSaddleOp, MonotoneEquation.saddleOperator_def]

/-- **Example 4**: the decoupled power saddle operator `powerDecoupledSaddleOp p` is
`1`-symmetric `(2 * ((p - 1) / τ₁) ^ (p - 1), √2 * τ₁)`-Lipschitz for every `p > 1` and
`τ₁ > 0`. -/
theorem isAlphaSymL0L1_powerDecoupledSaddleOp {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {p τ₁ : ℝ} (hp : 1 < p) (hτ₁ : 0 < τ₁) :
    IsAlphaSymL0L1 1 (2 * ((p - 1) / τ₁) ^ (p - 1)) (Real.sqrt 2 * τ₁)
      (powerDecoupledSaddleOp (U := U) (V := V) p) := by
  set τ₀ : ℝ := ((p - 1) / τ₁) ^ (p - 1)
  have hτ₀_nn : 0 ≤ τ₀ := Real.rpow_nonneg (div_nonneg (by linarith) hτ₁.le) _
  let g₁ : U → U := fun u ↦ ‖u‖ ^ (p - 1) • u
  let g₂ : V → V := fun v ↦ ‖v‖ ^ (p - 1) • v
  have hg₁ : ContDiff ℝ 1 g₁ := contDiff_rpow_smul_self hp
  have hg₂ : ContDiff ℝ 1 g₂ := contDiff_rpow_smul_self hp
  let e : WithLp 2 (U × V) ≃L[ℝ] U × V := WithLp.prodContinuousLinearEquiv 2 ℝ U V
  have hdecomp : powerDecoupledSaddleOp (U := U) (V := V) p =
      e.symm ∘ Prod.map g₁ g₂ ∘ e := by
    funext z
    apply WithLp.ofLp_injective 2
    ext <;> simp [powerDecoupledSaddleOp_def, e, g₁, g₂]
  have hF_c1 : ContDiff ℝ 1 (powerDecoupledSaddleOp (U := U) (V := V) p) := by
    rw [hdecomp]
    exact e.symm.contDiff.comp ((hg₁.prodMap hg₂).comp e.contDiff)
  rw [isAlphaSymL0L1_iff_norm_fderiv_le hF_c1]
  refine ⟨zero_lt_one, le_rfl, by positivity, by positivity, fun z ↦ ?_⟩
  let u := z.fst
  let v := z.snd
  have h1 : HasFDerivAt g₁ (fderiv ℝ g₁ u) u := (hg₁.differentiable (by norm_num) u).hasFDerivAt
  have h2 : HasFDerivAt g₂ (fderiv ℝ g₂ v) v := (hg₂.differentiable (by norm_num) v).hasFDerivAt
  have hmap : HasFDerivAt (Prod.map g₁ g₂) ((fderiv ℝ g₁ u).prodMap (fderiv ℝ g₂ v)) (e z) :=
    HasFDerivAt.prodMap (e z) h1 h2
  have hcomp : HasFDerivAt (e.symm ∘ Prod.map g₁ g₂ ∘ e)
      (e.symm.toContinuousLinearMap.comp
        (((fderiv ℝ g₁ u).prodMap (fderiv ℝ g₂ v)).comp e.toContinuousLinearMap)) z :=
    e.symm.hasFDerivAt.comp z (hmap.comp z e.hasFDerivAt)
  rw [← hdecomp] at hcomp
  rw [hcomp.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dz ↦ ?_
  have hnorm_sq : ‖(e.symm.toContinuousLinearMap.comp
      (((fderiv ℝ g₁ u).prodMap (fderiv ℝ g₂ v)).comp e.toContinuousLinearMap)) dz‖ ^ 2 =
      ‖fderiv ℝ g₁ u dz.fst‖ ^ 2 + ‖fderiv ℝ g₂ v dz.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hb₁ := (norm_fderiv_grad_rpow_le hp hτ₁ u).2.2
  have hb₂ := (norm_fderiv_grad_rpow_le hp hτ₁ v).2.2
  have hd₁ : ‖fderiv ℝ g₁ u dz.fst‖ ≤ (τ₀ + τ₁ * ‖g₁ u‖) * ‖dz.fst‖ :=
    ((fderiv ℝ g₁ u).le_opNorm dz.fst).trans (mul_le_mul_of_nonneg_right hb₁ (norm_nonneg _))
  have hd₂ : ‖fderiv ℝ g₂ v dz.snd‖ ≤ (τ₀ + τ₁ * ‖g₂ v‖) * ‖dz.snd‖ :=
    ((fderiv ℝ g₂ v).le_opNorm dz.snd).trans (mul_le_mul_of_nonneg_right hb₂ (norm_nonneg _))
  have hdz_sq : ‖dz‖ ^ 2 = ‖dz.fst‖ ^ 2 + ‖dz.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 dz
  have hdz₁ : ‖dz.fst‖ ≤ ‖dz‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg dz)).mp (by linarith [sq_nonneg ‖dz.snd‖])
  have hdz₂ : ‖dz.snd‖ ≤ ‖dz‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg dz)).mp (by linarith [sq_nonneg ‖dz.fst‖])
  have hF_sq : ‖powerDecoupledSaddleOp p z‖ ^ 2 = ‖g₁ u‖ ^ 2 + ‖g₂ v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [powerDecoupledSaddleOp_def, g₁, g₂, u, v]
  have hamgm := add_le_sqrt_two_mul_sqrt_sq_add_sq ‖g₁ u‖ ‖g₂ v‖
  rw [← hF_sq, Real.sqrt_sq (norm_nonneg _)] at hamgm
  have hroot : Real.sqrt (‖fderiv ℝ g₁ u dz.fst‖ ^ 2 + ‖fderiv ℝ g₂ v dz.snd‖ ^ 2) ≤
      ‖fderiv ℝ g₁ u dz.fst‖ + ‖fderiv ℝ g₂ v dz.snd‖ := by
    have hsq : (Real.sqrt (‖fderiv ℝ g₁ u dz.fst‖ ^ 2 + ‖fderiv ℝ g₂ v dz.snd‖ ^ 2)) ^ 2 ≤
        (‖fderiv ℝ g₁ u dz.fst‖ + ‖fderiv ℝ g₂ v dz.snd‖) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [norm_nonneg (fderiv ℝ g₁ u dz.fst), norm_nonneg (fderiv ℝ g₂ v dz.snd)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hnorm_lhs :
      ‖(e.symm.toContinuousLinearMap.comp
        (((fderiv ℝ g₁ u).prodMap (fderiv ℝ g₂ v)).comp e.toContinuousLinearMap)) dz‖ =
        Real.sqrt (‖fderiv ℝ g₁ u dz.fst‖ ^ 2 + ‖fderiv ℝ g₂ v dz.snd‖ ^ 2) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm_lhs, Real.rpow_one]
  calc Real.sqrt (‖fderiv ℝ g₁ u dz.fst‖ ^ 2 + ‖fderiv ℝ g₂ v dz.snd‖ ^ 2)
      ≤ ‖fderiv ℝ g₁ u dz.fst‖ + ‖fderiv ℝ g₂ v dz.snd‖ := hroot
    _ ≤ (τ₀ + τ₁ * ‖g₁ u‖) * ‖dz.fst‖ + (τ₀ + τ₁ * ‖g₂ v‖) * ‖dz.snd‖ := add_le_add hd₁ hd₂
    _ ≤ (τ₀ + τ₁ * ‖g₁ u‖) * ‖dz‖ + (τ₀ + τ₁ * ‖g₂ v‖) * ‖dz‖ := by gcongr
    _ = (2 * τ₀ + τ₁ * (‖g₁ u‖ + ‖g₂ v‖)) * ‖dz‖ := by ring
    _ ≤ (2 * τ₀ + Real.sqrt 2 * τ₁ * ‖powerDecoupledSaddleOp p z‖) * ‖dz‖ := by
        have h2 : τ₁ * (‖g₁ u‖ + ‖g₂ v‖) ≤ Real.sqrt 2 * τ₁ * ‖powerDecoupledSaddleOp p z‖ := by
          nlinarith [hτ₁.le, hamgm]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- **Example 4 (Non-Lipschitz)**: `powerDecoupledSaddleOp p` is not globally Lipschitz for any
`p > 1` on any nontrivial Hilbert factor `U`. -/
theorem not_lipschitz_powerDecoupledSaddleOp {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Nontrivial U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ℝ} (hp : 1 < p) :
    ¬ ∃ L : ℝ, ∀ x y : WithLp 2 (U × V),
      ‖powerDecoupledSaddleOp p x - powerDecoupledSaddleOp p y‖ ≤ L * ‖x - y‖ := by
  rintro ⟨L, hL⟩
  obtain ⟨w, hw⟩ := exists_ne (0 : U)
  set w₁ : U := ‖w‖⁻¹ • w
  have hw₁ : ‖w₁‖ = 1 := by simp [w₁, norm_smul, hw]
  set t : ℝ := (max (|L| + 1) 2) ^ (1 / (p - 1))
  have hm_pos : 0 < max (|L| + 1) 2 := lt_of_lt_of_le zero_lt_two (le_max_right _ _)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hm_pos _
  let x : WithLp 2 (U × V) := WithLp.toLp 2 (t • w₁, (0 : V))
  have hx_norm : ‖x - 0‖ = t := by
    have hsq : ‖x - 0‖ ^ 2 = t ^ 2 := by
      rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]
      simp [x, norm_smul, hw₁, Real.norm_of_nonneg ht_pos.le]
    exact (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp hsq
  have hFx_norm : ‖powerDecoupledSaddleOp p x - powerDecoupledSaddleOp p 0‖ = t ^ p := by
    have h0 : powerDecoupledSaddleOp (U := U) (V := V) p 0 = 0 := by
      apply WithLp.ofLp_injective 2
      simp [powerDecoupledSaddleOp_def, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    rw [h0, sub_zero]
    have hsq : ‖powerDecoupledSaddleOp p x‖ ^ 2 = (t ^ p) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, powerDecoupledSaddleOp_def]
      have hf : ‖‖x.fst‖ ^ (p - 1) • x.fst‖ = t ^ p := by
        have hxf : ‖x.fst‖ = t := by
          simp [x, norm_smul, hw₁, Real.norm_of_nonneg ht_pos.le]
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hxf]
        calc t ^ (p - 1) * t
            = t ^ (p - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ ((p - 1) + 1) := (Real.rpow_add ht_pos _ _).symm
          _ = t ^ p := by ring_nf
      have hs : x.snd = 0 := rfl
      change ‖‖x.fst‖ ^ (p - 1) • x.fst‖ ^ 2 + ‖‖x.snd‖ ^ (p - 1) • x.snd‖ ^ 2 = (t ^ p) ^ 2
      rw [hs, smul_zero, norm_zero, zero_pow two_ne_zero, add_zero, hf]
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg ht_pos.le _)).mp hsq
  have hb := hL x 0
  rw [hFx_norm, hx_norm] at hb
  have htp_pow : t ^ (p - 1) = max (|L| + 1) 2 := by
    dsimp only [t]
    rw [← Real.rpow_mul hm_pos.le, one_div_mul_cancel (by linarith : p - 1 ≠ 0), Real.rpow_one]
  have ht_mul : t ^ p = max (|L| + 1) 2 * t := by
    calc t ^ p = t ^ (p - 1 + 1) := by ring_nf
      _ = t ^ (p - 1) * t ^ (1 : ℝ) := Real.rpow_add ht_pos (p - 1) 1
      _ = max (|L| + 1) 2 * t := by rw [Real.rpow_one, htp_pow]
  have hle : max (|L| + 1) 2 ≤ L := by
    rw [ht_mul] at hb
    exact (mul_le_mul_iff_of_pos_right ht_pos).mp hb
  linarith [le_max_left (|L| + 1) 2, le_abs_self L]

end ExamplesPower

end Papers.arxiv_2510_22421
