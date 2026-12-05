module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misir J. Mardanov, Telman K. Melikov, Samin
   T. Malik, "On sufficient conditions in the classical problem of the calculus of variations",
   arXiv:2512.21918, https://arxiv.org/abs/2512.21918. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_21918.SufficientConditions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Worked Examples 2.1, 5.1, and 5.2

This module formalizes Examples 2.1, 5.1, and 5.2 of Mardanov, Melikov, and Malik,
*"On sufficient conditions in the classical problem of the calculus of variations"*,
`arXiv:2512.21918v1` (Example 5.3, the weak-local-minimum corner counterexample to `(1.5)`, and
the coupled two-dimensional vector joint non-vacuity witness are formalized in
`Papers.arxiv_2512_21918.RiccatiAndCounterexamples`):

1. **Example 2.1 (`(2.5)`)**: `∫ t in 0..1, (deriv x t)^2` with `x(0) = 1`, `x(1) = 0`. Along
   `xbar(t) = 1 - t`, pointwise dominance `(2.3)` fails for `L* = L` (`x(t) = (1 - t)^2`), whereas
   `(2.4)` holds for the shifted integrand `totalDerivShift L (fun _ ↦ 2) xbar ∈ Z(L)`, yielding
   `IsAbsMin`.
2. **Example 5.1 (`(5.1)`--`(5.2)`)**: `∫ t in (-1)..1, (t^2 * (deriv x t)^2 + 12 * x(t)^2)`
   with `x(-1) = -1`, `x(1) = 1`. The extremal `xbar(t) = t^3` passes through `(0, 0)` (where
   central-field / Jacobi--Weierstrass field methods break down), yet Theorem 4.4 immediately
   establishes `IsAbsMin`.
3. **Example 5.2 (`(5.3)`--`(5.5)`)**: `∫ t in 0..(π / 2), ((deriv x t)^2 - x(t)^2)` with
   `x(0) = 1`, `x(π / 2) = 0`. Along `xbar(t) = cos t`, the Riccati solution
   `Q(t) = (2 * tan t) • id` on `[0, π / 2)` satisfies the singular terminal boundary-limit
   conditions `(3.2)`, and Theorem 4.2 establishes `IsAbsMin`.

## Source correspondence

Formalizes Example 2.1 (`(2.5)`) and Examples 5.1--5.2 (`(5.1)`--`(5.5)`) of
`elsarticle-template_09.tex` (`arXiv:2512.21918v1`).
-/

@[expose] public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2512_21918

section RealHelpers

/-- Helper: real inner product on `ℝ` is ordinary multiplication. -/
private theorem real_inner_eq_mul (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  simp [RCLike.inner_apply, mul_comm]

/-- Helper: on `E = ℝ`, `HasDerivAt` yields `gradX`. -/
private theorem gradX_real_of_hasDerivAt {L : ℝ → ℝ → ℝ → ℝ} {t x y d : ℝ}
    (hd : HasDerivAt (fun x' : ℝ ↦ L t x' y) d x) :
    gradX L t x y = d := by
  refine gradX_eq_of_hasFDerivAt ?_
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext
  simp

/-- Helper: on `E = ℝ`, `HasDerivAt` yields `gradY`. -/
private theorem gradY_real_of_hasDerivAt {L : ℝ → ℝ → ℝ → ℝ} {t x y d : ℝ}
    (hd : HasDerivAt (fun y' : ℝ ↦ L t x y') d y) :
    gradY L t x y = d := by
  refine gradY_eq_of_hasFDerivAt ?_
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext
  simp

/-- Helper: on `E = ℝ`, `HasDerivAt` of `gradX` yields `hessX = d • id`. -/
private theorem hessX_real_of_hasDerivAt {L : ℝ → ℝ → ℝ → ℝ} {t x y d : ℝ}
    (hd : HasDerivAt (fun x' : ℝ ↦ gradX L t x' y) d x) :
    hessX L t x y = d • ContinuousLinearMap.id ℝ ℝ := by
  refine hessX_eq_of_hasFDerivAt ?_
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext
  simp

/-- Helper: on `E = ℝ`, `HasDerivAt` of `gradY` yields `hessY = d • id`. -/
private theorem hessY_real_of_hasDerivAt {L : ℝ → ℝ → ℝ → ℝ} {t x y d : ℝ}
    (hd : HasDerivAt (fun y' : ℝ ↦ gradY L t x y') d y) :
    hessY L t x y = d • ContinuousLinearMap.id ℝ ℝ := by
  refine hessY_eq_of_hasFDerivAt ?_
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext
  simp

end RealHelpers

section Example21

/-- Pure-velocity quadratic integrand `L(t, x, y) = y^2`. -/
def example21L (_t _x y : ℝ) : ℝ :=
  y ^ 2

/-- Affine extremal `xbar(t) = 1 - t` on `[0, 1]`. -/
def example21Xbar (t : ℝ) : ℝ :=
  1 - t

/-- `example21L` is `C¹` on `[0, 1] × ℝ × ℝ`. -/
private theorem example21L_C1 : IsIntegrandC1On example21L 0 1 := by
  have hgx : ∀ t x y : ℝ, gradX example21L t x y = 0 := fun t x y ↦
    gradX_real_of_hasDerivAt (hasDerivAt_const x (y ^ 2))
  have hgy : ∀ t x y : ℝ, gradY example21L t x y = 2 * y := fun t x y ↦
    gradY_real_of_hasDerivAt (((hasDerivAt_id y).pow 2).congr_deriv (by simp))
  refine ⟨?_, ?_, ?_, fun t _ x y ↦ ?_, fun t _ x y ↦ ?_, fun t _ p ↦ ?_⟩
  · exact ((continuous_snd.comp continuous_snd).pow 2).continuousOn
  · refine (continuousOn_const (c := (0 : ℝ))).congr ?_
    rintro ⟨t, x, y⟩ _
    exact hgx t x y
  · refine ((continuous_const (y := (2 : ℝ))).mul
        (continuous_snd.comp continuous_snd)).continuousOn.congr ?_
    rintro ⟨t, x, y⟩ _
    dsimp only [Pi.mul_apply, Function.comp_apply]
    exact hgy t x y
  · exact (hasDerivAt_const x (y ^ 2)).differentiableAt
  · exact ((hasDerivAt_id y).pow 2).differentiableAt
  · exact (differentiableAt_snd.pow 2)

/-- `example21Xbar` is admissible on `[0, 1]` with `x(0) = 1, x(1) = 0`. -/
theorem example21Xbar_admissible : IsAdmissible 0 1 (1 : ℝ) (0 : ℝ) example21Xbar := by
  refine ⟨IsPiecewiseSmooth.of_contDiffOn ?_, by simp [example21Xbar], by simp [example21Xbar]⟩
  exact (contDiff_const.sub contDiff_id).contDiffOn

/-- `example21Xbar` is an extremal of `example21L` on `[0, 1]`. -/
theorem example21Xbar_extremal : IsExtremal example21L 0 1 (1 : ℝ) (0 : ℝ) example21Xbar := by
  refine ⟨example21Xbar_admissible, fun dx hdx ↦ ?_⟩
  have hgx : ∀ t x y : ℝ, gradX example21L t x y = 0 := fun t x y ↦
    gradX_real_of_hasDerivAt (hasDerivAt_const x (y ^ 2))
  have hgy : ∀ t x y : ℝ, gradY example21L t x y = 2 * y := fun t x y ↦
    gradY_real_of_hasDerivAt (((hasDerivAt_id y).pow 2).congr_deriv (by simp))
  have hdxbar : ∀ t : ℝ, deriv example21Xbar t = -1 := fun t ↦ by
    have hd : HasDerivAt example21Xbar (-1 : ℝ) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by simp)
    exact hd.deriv
  have hint_eq : ∫ t in (0 : ℝ)..1,
      (⟪gradX example21L t (example21Xbar t) (deriv example21Xbar t), dx t⟫_ℝ +
        ⟪gradY example21L t (example21Xbar t) (deriv example21Xbar t), deriv dx t⟫_ℝ) =
      ∫ t in (0 : ℝ)..1, ((-2 : ℝ) * deriv dx t) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ ?_)
    rw [hgx, hgy, hdxbar]
    simp only [real_inner_eq_mul]
    ring
  rw [firstVariation_def, hint_eq, intervalIntegral.integral_const_mul]
  have hftc : ∫ t in (0 : ℝ)..1, deriv dx t = dx 1 - dx 0 :=
    hdx.1.integral_deriv_eq_sub zero_lt_one (hab := zero_le_one) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
  rw [hftc, hdx.right_eq, hdx.left_eq]
  simp

/-- For `example21L`, the unshifted integrand `L ∈ Z(L)` violates almost-everywhere pointwise
dominance along `xbar(t) = 1 - t` (tested on `x(t) = (1 - t)^2`). -/
theorem example21_not_pointwise_unshifted :
    ¬ (∀ x : ℝ → ℝ, IsAdmissible 0 1 (1 : ℝ) (0 : ℝ) x →
      ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        example21L t (x t) (deriv x t) ≥
          example21L t (example21Xbar t) (deriv example21Xbar t)) := by
  intro hall
  let x : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
  have hx_adm : IsAdmissible 0 1 (1 : ℝ) (0 : ℝ) x := by
    refine ⟨IsPiecewiseSmooth.of_contDiffOn ?_, by simp [x], by simp [x]⟩
    exact ((contDiff_const.sub contDiff_id).pow 2).contDiffOn
  have hae := hall x hx_adm
  rw [ae_restrict_iff' measurableSet_Ioc] at hae
  have hlt : volume (Ioo ((1 / 2 : ℝ)) 1) ≠ 0 := by simp; norm_num
  have hex : ∃ t : ℝ, (t ∈ Ioc (0 : ℝ) 1 →
      example21L t (x t) (deriv x t) ≥
        example21L t (example21Xbar t) (deriv example21Xbar t)) ∧
      t ∈ Ioo (1 / 2 : ℝ) 1 := by
    by_contra! hnot
    have hnull : volume {t : ℝ | ¬(t ∈ Ioc (0 : ℝ) 1 →
        example21L t (x t) (deriv x t) ≥
          example21L t (example21Xbar t) (deriv example21Xbar t))} = 0 := ae_iff.1 hae
    have hzero : volume (Ioo (1 / 2 : ℝ) 1) = 0 :=
      measure_mono_null (s := Ioo (1 / 2 : ℝ) 1)
        (t := {t : ℝ | ¬(t ∈ Ioc (0 : ℝ) 1 →
          example21L t (x t) (deriv x t) ≥
            example21L t (example21Xbar t) (deriv example21Xbar t))})
        (fun t ht himp ↦ hnot t himp ht) hnull
    exact hlt hzero
  obtain ⟨t, ht_ge, ht_ioo⟩ := hex
  have hge := ht_ge ⟨by linarith [ht_ioo.1], ht_ioo.2.le⟩
  have hdx : deriv x t = -2 * (1 - t) := by
    have hd : HasDerivAt x (-2 * (1 - t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by simp)
      exact (h1.pow 2).congr_deriv (by simp)
    exact hd.deriv
  have hdxbar : deriv example21Xbar t = -1 := by
    have hd : HasDerivAt example21Xbar (-1 : ℝ) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by simp)
    exact hd.deriv
  simp only [example21L, hdx, hdxbar] at hge
  have h1mt_pos : 0 < 1 - t := by linarith [ht_ioo.2]
  have h1mt_lt : 1 - t < 1 / 2 := by linarith [ht_ioo.1]
  nlinarith

/-- Using the total-derivative shift `L* = totalDerivShift example21L (fun _ ↦ 2) example21Xbar`
in `setOfIntegrands example21L 0 1`, `isAbsMin_of_ae_ge_in_setOfIntegrands` establishes that
`xbar(t) = 1 - t` is an absolute minimum of `example21L`. -/
theorem example21_isAbsMin :
    IsAbsMin example21L 0 1 (1 : ℝ) (0 : ℝ) example21Xbar := by
  refine isAbsMin_of_ae_ge_in_setOfIntegrands zero_le_one example21L_C1
    example21Xbar_admissible ?_
  let q : ℝ → ℝ := fun _ ↦ 2
  let Lstar := totalDerivShift example21L q example21Xbar
  refine ⟨Lstar, totalDerivShift_mem_setOfIntegrands zero_lt_one example21L_C1
    contDiff_const (contDiff_const.sub contDiff_id) example21Xbar_admissible, fun x _ ↦ ?_⟩
  refine ae_of_all _ fun t ↦ ?_
  have hdq : deriv q t = 0 := deriv_const t (2 : ℝ)
  have hdxbar : deriv example21Xbar t = -1 := by
    have hd : HasDerivAt example21Xbar (-1 : ℝ) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by simp)
    exact hd.deriv
  simp only [Lstar, totalDerivShift_def, example21L, q, hdq, hdxbar, real_inner_eq_mul]
  have hsq : 0 ≤ (deriv x t + 1) ^ 2 := sq_nonneg (deriv x t + 1)
  linarith

end Example21

section Example51

/-- Degenerate-weight quadratic integrand `L(t, x, y) = t^2 * y^2 + 12 * x^2` on `[-1, 1]`. -/
def example51L (t x y : ℝ) : ℝ :=
  t ^ 2 * y ^ 2 + 12 * x ^ 2

/-- Cubic extremal `xbar(t) = t^3` on `[-1, 1]`. -/
def example51Xbar (t : ℝ) : ℝ :=
  t ^ 3

/-- `example51Xbar` is admissible on `[-1, 1]` with `x(-1) = -1, x(1) = 1`. -/
theorem example51Xbar_admissible : IsAdmissible (-1) 1 (-1 : ℝ) (1 : ℝ) example51Xbar := by
  refine ⟨IsPiecewiseSmooth.of_contDiffOn ?_, by norm_num [example51Xbar],
    by norm_num [example51Xbar]⟩
  exact (contDiff_id.pow 3).contDiffOn

/-- `example51Xbar` is an extremal of `example51L` on `[-1, 1]`. -/
theorem example51Xbar_extremal : IsExtremal example51L (-1) 1 (-1 : ℝ) (1 : ℝ) example51Xbar := by
  refine ⟨example51Xbar_admissible, fun dx hdx ↦ ?_⟩
  have hgx : ∀ t x y : ℝ, gradX example51L t x y = 24 * x := fun t x y ↦
    gradX_real_of_hasDerivAt
      ((((hasDerivAt_id x).pow 2).const_mul (12 : ℝ)).const_add (t ^ 2 * y ^ 2)
        |>.congr_deriv (by simp; ring))
  have hgy : ∀ t x y : ℝ, gradY example51L t x y = 2 * t ^ 2 * y := fun t x y ↦
    gradY_real_of_hasDerivAt
      ((((hasDerivAt_id y).pow 2).const_mul (t ^ 2)).add_const (12 * x ^ 2)
        |>.congr_deriv (by simp; ring))
  have hdxbar : ∀ t : ℝ, deriv example51Xbar t = 3 * t ^ 2 := fun t ↦
    (((hasDerivAt_id t).pow 3).congr_deriv (by simp)).deriv
  let m : ℝ → ℝ := fun t ↦ 6 * t ^ 4
  have hm : ∀ t : ℝ, HasDerivAt m (24 * t ^ 3) t := fun t ↦
    (((hasDerivAt_id t).pow 4).const_mul (6 : ℝ)).congr_deriv (by simp; ring)
  obtain ⟨τ, -, hC1, hdiff_dx, _⟩ := hdx.1.exists_corners (by norm_num : (-1 : ℝ) < 1)
  have hprod_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1 \ (τ : Set ℝ),
      HasDerivAt (fun s ↦ m s * dx s) (m t * deriv dx t + 24 * t ^ 3 * dx t) t := by
    intro t htmem
    have hmul := (hm t).mul (hdiff_dx t htmem).hasDerivAt
    convert hmul using 1
    ring
  have hcont_prod : ContinuousOn (fun s ↦ m s * dx s) (Icc (-1 : ℝ) 1) := by
    have hcont_m : Continuous m := continuous_const.mul (continuous_pow 4)
    have hcont_dx : ContinuousOn dx (Icc (-1 : ℝ) 1) := by
      simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hdx.1.continuousOn
    exact hcont_m.continuousOn.mul hcont_dx
  have hint_prod : IntervalIntegrable
      (fun t ↦ m t * deriv dx t + 24 * t ^ 3 * dx t) volume (-1) 1 := by
    have hint_ddx : IntervalIntegrable (deriv dx) volume (-1) 1 := hdx.1.intervalIntegrable_deriv
    have hcont_m : ContinuousOn m (uIcc (-1 : ℝ) 1) :=
      (continuous_const.mul (continuous_pow 4)).continuousOn
    have hterm1 : IntervalIntegrable (fun t ↦ m t * deriv dx t) volume (-1) 1 :=
      hint_ddx.continuousOn_mul hcont_m
    have hcont_dx : ContinuousOn dx (uIcc (-1 : ℝ) 1) := hdx.1.continuousOn
    have hterm2 : IntervalIntegrable (fun t ↦ 24 * t ^ 3 * dx t) volume (-1) 1 :=
      ((continuous_const.mul (continuous_pow 3)).continuousOn.mul hcont_dx).intervalIntegrable
    exact hterm1.add hterm2
  have hftc : ∫ t in (-1 : ℝ)..1, (m t * deriv dx t + 24 * t ^ 3 * dx t) =
      m 1 * dx 1 - m (-1) * dx (-1) := by
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τ)
      (Q := fun c d ↦ ∫ t in c..d, (m t * deriv dx t + 24 * t ^ 3 * dx t) =
        m d * dx d - m c * dx c)
      (fun c d hcd hsub hdisj ↦ ?_) (fun c k d hck hkd hsub h₁ h₂ ↦ ?_)
      (by norm_num : (-1 : ℝ) ≤ 1) Subset.rfl
    · rcases eq_or_lt_of_le hcd with rfl | _
      · simp
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd (hcont_prod.mono hsub)
        (fun t ht' ↦ hprod_deriv t ⟨⟨(hsub (left_mem_Icc.2 hcd)).1.trans_lt ht'.1,
          ht'.2.trans_le (hsub (right_mem_Icc.2 hcd)).2⟩,
          fun hmem ↦ Set.disjoint_left.1 hdisj (Finset.mem_coe.1 hmem) ht'⟩)
        (hint_prod.mono_set (by
          rw [uIcc_of_le hcd, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          exact hsub))
    · have hint1 := hint_prod.mono_set (by
        rw [uIcc_of_le hck, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact (Icc_subset_Icc_right hkd).trans hsub)
      have hint2 := hint_prod.mono_set (by
        rw [uIcc_of_le hkd, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact (Icc_subset_Icc_left hck).trans hsub)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h₁, h₂]
      abel
  have hint_fv : ∫ t in (-1 : ℝ)..1,
      (⟪gradX example51L t (example51Xbar t) (deriv example51Xbar t), dx t⟫_ℝ +
        ⟪gradY example51L t (example51Xbar t) (deriv example51Xbar t), deriv dx t⟫_ℝ) =
      ∫ t in (-1 : ℝ)..1, (m t * deriv dx t + 24 * t ^ 3 * dx t) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ ?_)
    rw [hgx, hgy, hdxbar]
    simp only [example51Xbar, real_inner_eq_mul, m]
    ring
  rw [firstVariation_def, hint_fv, hftc, hdx.left_eq, hdx.right_eq]
  simp

/-- Helper: `example51L` is `C¹` on `[-1, 1] × ℝ × ℝ`. -/
private theorem example51L_C1 : IsIntegrandC1On example51L (-1) 1 := by
  have hgx : ∀ t x y : ℝ, gradX example51L t x y = 24 * x := fun t x y ↦
    gradX_real_of_hasDerivAt
      ((((hasDerivAt_id x).pow 2).const_mul (12 : ℝ)).const_add (t ^ 2 * y ^ 2)
        |>.congr_deriv (by simp; ring))
  have hgy : ∀ t x y : ℝ, gradY example51L t x y = 2 * t ^ 2 * y := fun t x y ↦
    gradY_real_of_hasDerivAt
      ((((hasDerivAt_id y).pow 2).const_mul (t ^ 2)).add_const (12 * x ^ 2)
        |>.congr_deriv (by simp; ring))
  refine ⟨?_, ?_, ?_, fun t _ x y ↦ ?_, fun t _ x y ↦ ?_, fun t _ p ↦ ?_⟩
  · exact ((((continuous_fst.pow 2).mul ((continuous_snd.comp continuous_snd).pow 2)).add
      (continuous_const.mul ((continuous_fst.comp continuous_snd).pow 2)))).continuousOn
  · refine ((continuous_const (y := (24 : ℝ))).mul
        (continuous_fst.comp continuous_snd)).continuousOn.congr ?_
    rintro ⟨t, x, y⟩ _
    dsimp only [Pi.mul_apply, Function.comp_apply]
    exact hgx t x y
  · refine (((continuous_const (y := (2 : ℝ))).mul (continuous_fst.pow 2)).mul
        (continuous_snd.comp continuous_snd)).continuousOn.congr ?_
    rintro ⟨t, x, y⟩ _
    dsimp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
    exact hgy t x y
  · exact ((((hasDerivAt_id x).pow 2).const_mul (12 : ℝ)).const_add
      (t ^ 2 * y ^ 2)).differentiableAt
  · exact ((((hasDerivAt_id y).pow 2).const_mul (t ^ 2)).add_const (12 * x ^ 2)).differentiableAt
  · exact ((differentiableAt_snd.pow 2).const_mul (t ^ 2)).add
      ((differentiableAt_fst.pow 2).const_mul (12 : ℝ))

/-- Euler second-order differential equation for `C²` extremals of `example51L`: every `C²`
curve `x` satisfying `IsExtremal example51L (-1) 1 x₀ x₁ x` satisfies
`t^2 * deriv (deriv x) t + 2 * t * deriv x t - 12 * x t = 0` for all `t ∈ [-1, 1]`. -/
theorem example51_eulerODE {x₀ x₁ : ℝ} {x : ℝ → ℝ}
    (hx_c2 : ContDiff ℝ 2 x) (hext : IsExtremal example51L (-1) 1 x₀ x₁ x) :
    ∀ t ∈ Icc (-1 : ℝ) 1,
      t ^ 2 * deriv (deriv x) t + 2 * t * deriv x t - 12 * x t = 0 := by
  have hlt : (-1 : ℝ) < 1 := by norm_num
  obtain ⟨τ, _, _, _, c, hc, _, _⟩ :=
    (isExtremal_iff_exists_const_integral_euler hlt example51L_C1 hext.1).1 hext
  have hgx : ∀ t u v : ℝ, gradX example51L t u v = 24 * u := fun t u v ↦
    gradX_real_of_hasDerivAt
      ((((hasDerivAt_id u).pow 2).const_mul (12 : ℝ)).const_add (t ^ 2 * v ^ 2)
        |>.congr_deriv (by simp; ring))
  have hgy : ∀ t u v : ℝ, gradY example51L t u v = 2 * t ^ 2 * v := fun t u v ↦
    gradY_real_of_hasDerivAt
      ((((hasDerivAt_id v).pow 2).const_mul (t ^ 2)).add_const (12 * u ^ 2)
        |>.congr_deriv (by simp; ring))
  have hcont_24x : Continuous (fun ν : ℝ ↦ 24 * x ν) := continuous_const.mul hx_c2.continuous
  have hdx_c1 : ContDiff ℝ 1 (deriv x) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ ((1 : ℕ) + 1) x from hx_c2)).2.2
  have hdiff_dx : Differentiable ℝ (deriv x) := hdx_c1.differentiable one_ne_zero
  let F : ℝ → ℝ := fun s ↦ 2 * s ^ 2 * deriv x s - ∫ ν in (-1 : ℝ)..s, 24 * x ν
  have hF_deriv : ∀ s : ℝ,
      HasDerivAt F (2 * (s ^ 2 * deriv (deriv x) s + 2 * s * deriv x s - 12 * x s)) s := fun s ↦ by
    have ht2 : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 2) (4 * s) s :=
      (((hasDerivAt_id s).pow 2).const_mul (2 : ℝ)).congr_deriv (by simp; ring)
    have hprod : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 2 * deriv x r)
        (4 * s * deriv x s + 2 * s ^ 2 * deriv (deriv x) s) s :=
      ht2.mul (hdiff_dx s).hasDerivAt
    have hint : HasDerivAt (fun r : ℝ ↦ ∫ ν in (-1 : ℝ)..r, 24 * x ν) (24 * x s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hcont_24x.intervalIntegrable (-1) s)
        (hcont_24x.stronglyMeasurableAtFilter volume (𝓝 s))
        hcont_24x.continuousAt
    exact (hprod.sub hint).congr_deriv (by ring)
  have hF_const_sdiff : ∀ s ∈ Ioo (-1 : ℝ) 1 \ (τ : Set ℝ), F s = c := fun s hs ↦ by
    have hcs := hc s hs
    rw [hgy] at hcs
    have hint_eq : (∫ ν in (-1 : ℝ)..s, gradX example51L ν (x ν) (deriv x ν)) =
        ∫ ν in (-1 : ℝ)..s, 24 * x ν :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ν _ ↦ hgx ν _ _)
    rw [hint_eq] at hcs
    exact hcs
  have hF_cont : Continuous F := by
    refine ((continuous_const.mul (continuous_pow 2)).mul hdx_c1.continuous).sub ?_
    exact continuous_iff_continuousAt.2 fun s ↦
      (intervalIntegral.integral_hasDerivAt_right
        (hcont_24x.intervalIntegrable (-1) s)
        (hcont_24x.stronglyMeasurableAtFilter volume (𝓝 s))
        hcont_24x.continuousAt).continuousAt
  have hF_icc : ∀ s ∈ Icc (-1 : ℝ) 1, F s = c := by
    have hclos : Icc (-1 : ℝ) 1 ⊆ closure (Ioo (-1 : ℝ) 1 \ (τ : Set ℝ)) := by
      have h1 : Ioo (-1 : ℝ) 1 ⊆ closure (Ioo (-1 : ℝ) 1 \ (τ : Set ℝ)) := by
        intro s hs
        rw [mem_closure_iff_nhds]
        intro U hU
        have hs_not : ((τ.erase s : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 s :=
          (τ.erase s).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
        obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.1
          (Filter.inter_mem (Filter.inter_mem hU (Ioo_mem_nhds hs.1 hs.2)) hs_not)
        have hz_ball : s + ε / 2 ∈ Metric.ball s ε := by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hεpos)]
          linarith
        have hz := hball hz_ball
        refine ⟨s + ε / 2, hz.1.1, hz.1.2, fun hmem ↦ hz.2 ?_⟩
        exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨by linarith, hmem⟩)
      calc
        Icc (-1 : ℝ) 1 = closure (Ioo (-1 : ℝ) 1) := (closure_Ioo hlt.ne).symm
        _ ⊆ closure (closure (Ioo (-1 : ℝ) 1 \ (τ : Set ℝ))) := closure_mono h1
        _ = closure (Ioo (-1 : ℝ) 1 \ (τ : Set ℝ)) := closure_closure
    have heq_on : Set.EqOn F (fun _ ↦ c) (closure (Ioo (-1 : ℝ) 1 \ (τ : Set ℝ))) :=
      Set.EqOn.closure hF_const_sdiff hF_cont continuous_const
    exact fun s hs ↦ heq_on (hclos hs)
  have hode_ioo : ∀ s ∈ Ioo (-1 : ℝ) 1,
      s ^ 2 * deriv (deriv x) s + 2 * s * deriv x s - 12 * x s = 0 := fun s hs ↦ by
    have hev : F =ᶠ[𝓝 s] fun _ : ℝ ↦ c :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2) fun r hr ↦ hF_icc r hr
    have hd0 : HasDerivAt F 0 s := (hasDerivAt_const s c).congr_of_eventuallyEq hev
    have h20 := (hF_deriv s).unique hd0
    linarith
  have hlhs_cont : Continuous (fun s : ℝ ↦
      s ^ 2 * deriv (deriv x) s + 2 * s * deriv x s - 12 * x s) := by
    have hddx_cont : Continuous (deriv (deriv x)) :=
      (hdx_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (((continuous_pow 2).mul hddx_cont).add
      ((continuous_const.mul continuous_id).mul hdx_c1.continuous)).sub
      (continuous_const.mul hx_c2.continuous)
  have heq_clos : Set.EqOn
      (fun s : ℝ ↦ s ^ 2 * deriv (deriv x) s + 2 * s * deriv x s - 12 * x s)
      (fun _ : ℝ ↦ (0 : ℝ)) (closure (Ioo (-1 : ℝ) 1)) :=
    Set.EqOn.closure hode_ioo hlhs_cont continuous_const
  rw [closure_Ioo hlt.ne] at heq_clos
  exact fun t ht ↦ heq_clos ht

/-- General solution of the Euler differential equation
`t^2 * x''(t) + 2 * t * x'(t) - 12 * x(t) = 0` on `(0, ∞)` and `(-∞, 0)`:
(1) for all `c₁, c₂ : ℝ` and `t ≠ 0`, `x(t) = c₁ * t^3 + c₂ / t^4` solves the equation; and
(2) conversely, every `C²` solution on `(0, ∞)` (respectively on `(-∞, 0)`) has the form
`x(t) = c₁ * t^3 + c₂ / t^4` for unique constants `c₁, c₂ : ℝ`. -/
theorem example51_eulerODE_general_solution :
    (∀ (c₁ c₂ t : ℝ), t ≠ 0 →
      let x : ℝ → ℝ := fun s ↦ c₁ * s ^ 3 + c₂ / s ^ 4
      t ^ 2 * deriv (deriv x) t + 2 * t * deriv x t - 12 * x t = 0) ∧
    (∀ x : ℝ → ℝ, ContDiffOn ℝ 2 x (Ioi 0) →
      (∀ t > 0, t ^ 2 * deriv (deriv x) t + 2 * t * deriv x t - 12 * x t = 0) →
      ∃ c₁ c₂ : ℝ, ∀ t > 0, x t = c₁ * t ^ 3 + c₂ / t ^ 4) ∧
    (∀ x : ℝ → ℝ, ContDiffOn ℝ 2 x (Iio 0) →
      (∀ t < 0, t ^ 2 * deriv (deriv x) t + 2 * t * deriv x t - 12 * x t = 0) →
      ∃ c₁ c₂ : ℝ, ∀ t < 0, x t = c₁ * t ^ 3 + c₂ / t ^ 4) := by
  have hd_ansatz : ∀ (c₁ c₂ s : ℝ), s ≠ 0 →
      HasDerivAt (fun r : ℝ ↦ c₁ * r ^ 3 + c₂ / r ^ 4)
        (3 * c₁ * s ^ 2 - 4 * c₂ / s ^ 5) s := fun c₁ c₂ s hs ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ c₁ * r ^ 3) (3 * c₁ * s ^ 2) s :=
      (((hasDerivAt_id s).pow 3).const_mul c₁).congr_deriv (by simp; ring)
    have hpow4 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs
    have h2 : HasDerivAt (fun r : ℝ ↦ c₂ / r ^ 4) (-4 * c₂ / s ^ 5) s := by
      refine ((hasDerivAt_const s c₂).div ((hasDerivAt_id s).pow 4) hpow4).congr_deriv ?_
      simp only [Pi.pow_apply, id_eq]
      field_simp [hs]
      ring
    exact (h1.add h2).congr_deriv (by ring)
  have hdd_ansatz : ∀ (c₁ c₂ t : ℝ), t ≠ 0 →
      HasDerivAt (fun s : ℝ ↦ 3 * c₁ * s ^ 2 - 4 * c₂ / s ^ 5)
        (6 * c₁ * t + 20 * c₂ / t ^ 6) t := fun c₁ c₂ t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 3 * c₁ * s ^ 2) (6 * c₁ * t) t :=
      (((hasDerivAt_id t).pow 2).const_mul (3 * c₁)).congr_deriv (by simp; ring)
    have hpow5 : t ^ 5 ≠ 0 := pow_ne_zero 5 ht
    have h2 : HasDerivAt (fun s : ℝ ↦ 4 * c₂ / s ^ 5) (-20 * c₂ / t ^ 6) t := by
      refine ((hasDerivAt_const t (4 * c₂)).div ((hasDerivAt_id t).pow 5) hpow5).congr_deriv ?_
      simp only [Pi.pow_apply, id_eq]
      field_simp [ht]
      ring
    exact (h1.sub h2).congr_deriv (by ring)
  have hconverse_ray : ∀ {S : Set ℝ}, IsOpen S → OrdConnected S → (∀ t ∈ S, t ≠ 0) →
      ∀ x : ℝ → ℝ, ContDiffOn ℝ 2 x S →
      (∀ t ∈ S, t ^ 2 * deriv (deriv x) t + 2 * t * deriv x t - 12 * x t = 0) →
      ∃ c₁ c₂ : ℝ, ∀ t ∈ S, x t = c₁ * t ^ 3 + c₂ / t ^ 4 := by
    intro S hSopen hSord hSne x hx_c2 hode
    by_cases hSemp : S = ∅
    · exact ⟨0, 0, fun t ht ↦ False.elim (by simp [hSemp] at ht)⟩
    obtain ⟨t₀, ht₀⟩ := Set.nonempty_iff_ne_empty.2 hSemp
    have hdiff_x : ∀ t ∈ S, DifferentiableAt ℝ x t := fun t ht ↦
      (hx_c2.differentiableOn (by norm_num)).differentiableAt (hSopen.mem_nhds ht)
    have hdiff_dx : ∀ t ∈ S, DifferentiableAt ℝ (deriv x) t := fun t ht ↦ by
      have hc1_dx : ContDiffOn ℝ 1 (derivWithin x S) S :=
        hx_c2.derivWithin hSopen.uniqueDiffOn (by norm_num)
      have hev : derivWithin x S =ᶠ[𝓝 t] deriv x :=
        Filter.eventuallyEq_of_mem (hSopen.mem_nhds ht) fun s hs ↦
          derivWithin_of_mem_nhds (hSopen.mem_nhds hs)
      exact ((hc1_dx.differentiableOn one_ne_zero).differentiableAt
        (hSopen.mem_nhds ht)).congr_of_eventuallyEq hev.symm
    let g₁ : ℝ → ℝ := fun t ↦ t ^ 5 * deriv x t - 3 * t ^ 4 * x t
    let g₂ : ℝ → ℝ := fun t ↦ (t * deriv x t + 4 * x t) / t ^ 3
    have hg₁_d : ∀ t ∈ S, HasDerivAt g₁ 0 t := fun t ht ↦ by
      have hp5 : HasDerivAt (fun s : ℝ ↦ s ^ 5) (5 * t ^ 4) t :=
        ((hasDerivAt_id t).pow 5).congr_deriv (by simp)
      have hp4 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 4) (12 * t ^ 3) t :=
        (((hasDerivAt_id t).pow 4).const_mul (3 : ℝ)).congr_deriv (by simp; ring)
      have hd := (hp5.mul (hdiff_dx t ht).hasDerivAt).sub (hp4.mul (hdiff_x t ht).hasDerivAt)
      refine hd.congr_deriv ?_
      have ho := hode t ht
      calc
        5 * t ^ 4 * deriv x t + t ^ 5 * deriv (deriv x) t -
            (12 * t ^ 3 * x t + 3 * t ^ 4 * deriv x t) =
          t ^ 3 * (t ^ 2 * deriv (deriv x) t + 2 * t * deriv x t - 12 * x t) := by ring
        _ = 0 := by rw [ho, mul_zero]
    have hg₂_d : ∀ t ∈ S, HasDerivAt g₂ 0 t := fun t ht ↦ by
      have htne : t ≠ 0 := hSne t ht
      have hnum : HasDerivAt (fun s : ℝ ↦ s * deriv x s + 4 * x s)
          (t * deriv (deriv x) t + 5 * deriv x t) t := by
        have h1 := (hasDerivAt_id t).mul (hdiff_dx t ht).hasDerivAt
        have h2 := (hdiff_x t ht).hasDerivAt.const_mul (4 : ℝ)
        exact (h1.add h2).congr_deriv (by simp; ring)
      have hden : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t :=
        ((hasDerivAt_id t).pow 3).congr_deriv (by simp)
      refine (hnum.div hden (pow_ne_zero 3 htne)).congr_deriv ?_
      have ho := hode t ht
      have hnum0 : (t * deriv (deriv x) t + 5 * deriv x t) * t ^ 3 -
          (t * deriv x t + 4 * x t) * (3 * t ^ 2) =
          t ^ 2 * (t ^ 2 * deriv (deriv x) t + 2 * t * deriv x t - 12 * x t) := by ring
      rw [hnum0, ho, mul_zero, zero_div]
    have hisConst : ∀ {g : ℝ → ℝ}, (∀ t ∈ S, HasDerivAt g 0 t) → ∀ t ∈ S, g t = g t₀ := by
      intro g hg t ht
      rcases lt_trichotomy t t₀ with hlt | rfl | hgt
      · have hsub : Icc t t₀ ⊆ S := hSord.out ht ht₀
        obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt
          (fun u hu ↦ (hg u (hsub hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦ hg u (hsub (Ioo_subset_Icc_self hu)))
        have hne : t₀ - t ≠ 0 := sub_ne_zero.2 hlt.ne'
        linarith [(div_eq_zero_iff.1 hslope.symm).resolve_right hne]
      · rfl
      · have hsub : Icc t₀ t ⊆ S := hSord.out ht₀ ht
        obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hgt
          (fun u hu ↦ (hg u (hsub hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦ hg u (hsub (Ioo_subset_Icc_self hu)))
        have hne : t - t₀ ≠ 0 := sub_ne_zero.2 hgt.ne'
        linarith [(div_eq_zero_iff.1 hslope.symm).resolve_right hne]
    refine ⟨g₂ t₀ / 7, -g₁ t₀ / 7, fun t ht ↦ ?_⟩
    have htne : t ≠ 0 := hSne t ht
    have h1 := hisConst hg₁_d t ht
    have h2 := hisConst hg₂_d t ht
    dsimp only [g₁, g₂] at h1 h2
    have h2' : t * deriv x t + 4 * x t = g₂ t₀ * t ^ 3 :=
      (div_eq_iff (pow_ne_zero 3 htne)).1 h2
    have h7 : 7 * t ^ 4 * x t = g₂ t₀ * t ^ 7 - g₁ t₀ := by
      calc
        7 * t ^ 4 * x t = t ^ 4 * (t * deriv x t + 4 * x t) -
            (t ^ 5 * deriv x t - 3 * t ^ 4 * x t) := by ring
        _ = t ^ 4 * (g₂ t₀ * t ^ 3) - g₁ t₀ := by rw [h2', h1]
        _ = g₂ t₀ * t ^ 7 - g₁ t₀ := by ring
    have hpow4 : t ^ 4 ≠ 0 := pow_ne_zero 4 htne
    field_simp [hpow4]
    linarith [h7]
  refine ⟨fun c₁ c₂ t ht ↦ ?_, fun x hx hode ↦ ?_, fun x hx hode ↦ ?_⟩
  · intro x
    have hev : deriv x =ᶠ[𝓝 t] fun s : ℝ ↦ 3 * c₁ * s ^ 2 - 4 * c₂ / s ^ 5 := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      exact (hd_ansatz c₁ c₂ s hs).deriv
    have hdx : deriv x t = 3 * c₁ * t ^ 2 - 4 * c₂ / t ^ 5 := (hd_ansatz c₁ c₂ t ht).deriv
    have hddx : deriv (deriv x) t = 6 * c₁ * t + 20 * c₂ / t ^ 6 :=
      ((hdd_ansatz c₁ c₂ t ht).congr_of_eventuallyEq hev).deriv
    dsimp only [x]
    rw [hdx, hddx]
    field_simp [ht]
    ring
  · exact hconverse_ray isOpen_Ioi Set.ordConnected_Ioi (fun _ ht ↦ ht.ne') x hx hode
  · exact hconverse_ray isOpen_Iio Set.ordConnected_Iio (fun _ ht ↦ ht.ne) x hx hode

/-- Central-field obstruction at `t = 0` for `example51L`:
(1) every function `x` satisfying `t^2 * deriv (deriv x) t + 2 * t * deriv x t - 12 * x t = 0` at
`t = 0` necessarily satisfies `x 0 = 0`; and
(2) for every nonzero state `m ≠ 0`, no member of the smooth extremal family `x_c(t) = c * t^3`
passes through `(0, m)` (so `xbar(t) = t^3` cannot be embedded in a central extremal field covering
any neighborhood of `(0, 0)`). -/
theorem example51_no_extremal_field_at_zero :
    (∀ x : ℝ → ℝ,
      (0 : ℝ) ^ 2 * deriv (deriv x) 0 + 2 * (0 : ℝ) * deriv x 0 - 12 * x 0 = 0 → x 0 = 0) ∧
    (∀ m : ℝ, m ≠ 0 → ¬ ∃ c : ℝ, c * (0 : ℝ) ^ 3 = m) := by
  refine ⟨fun x h0 ↦ by linarith, fun m hm ⟨c, hc⟩ ↦ hm ?_⟩
  linarith

/-- Via separable Weierstrass and state-convexity sufficiency
(`isAbsMin_of_separable_weierstrass_convex`), `xbar(t) = t^3` is an absolute minimum of
`example51L` on `[-1, 1]` despite passing through `(0, 0)` where central-field methods break
down. -/
theorem example51_isAbsMin :
    IsAbsMin example51L (-1) 1 (-1 : ℝ) (1 : ℝ) example51Xbar := by
  let L₀ : ℝ → ℝ → ℝ := fun t y ↦ t ^ 2 * y ^ 2
  let L₁ : ℝ → ℝ → ℝ := fun _ x ↦ 12 * x ^ 2
  have hL_eq : (fun t x y ↦ L₀ t y + L₁ t x) = example51L := by
    funext t x y
    rfl
  rw [← hL_eq]
  refine isAbsMin_of_separable_weierstrass_convex (by norm_num : (-1 : ℝ) < 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hL_eq ▸ example51Xbar_extremal) ∅ ?_ ?_
  · exact ((continuous_fst.pow 2).mul (continuous_snd.pow 2)).continuousOn
  · have hfd : ∀ p : ℝ × ℝ,
        (InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ (fun y' : ℝ ↦ L₀ p.1 y') p.2) =
          2 * p.1 ^ 2 * p.2 := fun p ↦ by
      have hd : HasDerivAt (fun y' : ℝ ↦ L₀ p.1 y') (2 * p.1 ^ 2 * p.2) p.2 :=
        (((hasDerivAt_id p.2).pow 2).const_mul (p.1 ^ 2)).congr_deriv (by simp; ring)
      have hfd' : fderiv ℝ (fun y' : ℝ ↦ L₀ p.1 y') p.2 = innerSL ℝ (2 * p.1 ^ 2 * p.2) := by
        refine hd.hasFDerivAt.fderiv.trans ?_
        ext
        simp
      rw [hfd']
      exact (InnerProductSpace.toDual ℝ ℝ).symm_apply_apply _
    refine (((continuous_const (y := (2 : ℝ))).mul (continuous_fst.pow 2)).mul
      continuous_snd).continuousOn.congr ?_
    intro p _
    dsimp only
    rw [hfd p]
    simp [Pi.mul_apply, Pi.pow_apply]
  · intro t _ y
    exact (((hasDerivAt_id y).pow 2).const_mul (t ^ 2)).differentiableAt
  · exact (continuous_const.mul (continuous_snd.pow 2)).continuousOn
  · have hfd : ∀ p : ℝ × ℝ,
        (InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ (fun x' : ℝ ↦ L₁ p.1 x') p.2) =
          24 * p.2 := fun p ↦ by
      have hd : HasDerivAt (fun x' : ℝ ↦ L₁ p.1 x') (24 * p.2) p.2 :=
        (((hasDerivAt_id p.2).pow 2).const_mul (12 : ℝ)).congr_deriv (by simp; ring)
      have hfd' : fderiv ℝ (fun x' : ℝ ↦ L₁ p.1 x') p.2 = innerSL ℝ (24 * p.2) := by
        refine hd.hasFDerivAt.fderiv.trans ?_
        ext
        simp
      rw [hfd']
      exact (InnerProductSpace.toDual ℝ ℝ).symm_apply_apply _
    refine ((continuous_const (y := (24 : ℝ))).mul continuous_snd).continuousOn.congr ?_
    intro p _
    dsimp only [Pi.mul_apply]
    exact hfd p
  · intro t _ x
    exact (((hasDerivAt_id x).pow 2).const_mul (12 : ℝ)).differentiableAt
  · have hfd2 : ∀ p : ℝ × ℝ,
        fderiv ℝ (fun x' : ℝ ↦
          (InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ (fun z : ℝ ↦ L₁ p.1 z) x')) p.2 =
          (24 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun p ↦ by
      have hfun : (fun x' : ℝ ↦
          (InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ (fun z : ℝ ↦ L₁ p.1 z) x')) =
          fun x' : ℝ ↦ 24 * x' := by
        funext x'
        have hd : HasDerivAt (fun z : ℝ ↦ L₁ p.1 z) (24 * x') x' :=
          (((hasDerivAt_id x').pow 2).const_mul (12 : ℝ)).congr_deriv (by simp; ring)
        have hfd' : fderiv ℝ (fun z : ℝ ↦ L₁ p.1 z) x' = innerSL ℝ (24 * x') := by
          refine hd.hasFDerivAt.fderiv.trans ?_
          ext
          simp
        rw [hfd']
        exact (InnerProductSpace.toDual ℝ ℝ).symm_apply_apply _
      rw [hfun]
      have hd2 : HasDerivAt (fun x' : ℝ ↦ 24 * x') (24 : ℝ) p.2 := by
        simpa using (hasDerivAt_id p.2).const_mul (24 : ℝ)
      refine hd2.hasFDerivAt.fderiv.trans ?_
      ext
      simp
    refine (continuousOn_const (c := (24 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).congr ?_
    intro p _
    exact hfd2 p
  · intro t _ x
    have hfun : (fun x' : ℝ ↦
        (InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ (fun z : ℝ ↦ L₁ t z) x')) =
        fun x' : ℝ ↦ 24 * x' := by
      funext x'
      have hd : HasDerivAt (fun z : ℝ ↦ L₁ t z) (24 * x') x' :=
        (((hasDerivAt_id x').pow 2).const_mul (12 : ℝ)).congr_deriv (by simp; ring)
      have hfd' : fderiv ℝ (fun z : ℝ ↦ L₁ t z) x' = innerSL ℝ (24 * x') := by
        refine hd.hasFDerivAt.fderiv.trans ?_
        ext
        simp
      rw [hfd']
      exact (InnerProductSpace.toDual ℝ ℝ).symm_apply_apply _
    rw [hfun]
    exact ((hasDerivAt_id x).const_mul (24 : ℝ)).differentiableAt
  · intro t _ ξ
    have hgy0 : gradY (fun t (_ : ℝ) y ↦ L₀ t y) t (example51Xbar t) (deriv example51Xbar t) =
        2 * t ^ 2 * deriv example51Xbar t :=
      gradY_real_of_hasDerivAt
        ((((hasDerivAt_id (deriv example51Xbar t)).pow 2).const_mul (t ^ 2)).congr_deriv
          (by simp; ring))
    rw [weierstrassAlong_def, hgy0, real_inner_eq_mul]
    have hsq : 0 ≤ t ^ 2 * ξ ^ 2 := mul_nonneg (sq_nonneg t) (sq_nonneg ξ)
    dsimp [L₀]
    linarith
  · intro t _ θ hθmem η
    have hgx1 : ∀ x' : ℝ, gradX (fun s x (_ : ℝ) ↦ L₁ s x) t x' 0 = 24 * x' := fun x' ↦
      gradX_real_of_hasDerivAt
        ((((hasDerivAt_id x').pow 2).const_mul (12 : ℝ)).congr_deriv (by simp; ring))
    have hfun : (fun x' : ℝ ↦ gradX (fun s x (_ : ℝ) ↦ L₁ s x) t x' 0) =
        fun x' : ℝ ↦ 24 * x' := funext hgx1
    rw [hfun]
    have hd2 : HasDerivAt (fun x' : ℝ ↦ 24 * x') (24 : ℝ) (example51Xbar t + θ • η) := by
      simpa using (hasDerivAt_id (example51Xbar t + θ • η)).const_mul (24 : ℝ)
    have hfd2 : fderiv ℝ (fun x' : ℝ ↦ 24 * x') (example51Xbar t + θ • η) =
        (24 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
      refine hd2.hasFDerivAt.fderiv.trans ?_
      ext
      simp
    rw [hfd2]
    simp only [smul_apply, id_apply, smul_eq_mul, real_inner_eq_mul]
    nlinarith [hθmem.1, sq_nonneg η]

end Example51

section Example52

/-- Harmonic-oscillator integrand `L(t, x, y) = y^2 - x^2` on `[0, π / 2] × ℝ × ℝ`. -/
def example52L (_t x y : ℝ) : ℝ :=
  y ^ 2 - x ^ 2

/-- Cosine extremal `xbar(t) = cos t` on `[0, π / 2]`. -/
noncomputable def example52Xbar (t : ℝ) : ℝ :=
  Real.cos t

/-- Singular Riccati operator family `Q(t) = (2 * tan t) • id` on `[0, π / 2)`. -/
noncomputable def example52Q (t : ℝ) : ℝ →L[ℝ] ℝ :=
  (2 * Real.tan t) • ContinuousLinearMap.id ℝ ℝ

/-- `example52L` is `C²` in `x` (and `C¹` jointly) on `[0, π / 2] × ℝ × ℝ`. -/
private theorem example52L_C2X : IsIntegrandC2XOn example52L 0 (Real.pi / 2) := by
  have hgx : ∀ t x y : ℝ, gradX example52L t x y = -2 * x := fun t x y ↦
    gradX_real_of_hasDerivAt
      (((hasDerivAt_const x (y ^ 2)).sub ((hasDerivAt_id x).pow 2)).congr_deriv (by simp))
  have hgy : ∀ t x y : ℝ, gradY example52L t x y = 2 * y := fun t x y ↦
    gradY_real_of_hasDerivAt
      ((((hasDerivAt_id y).pow 2).sub_const (x ^ 2)).congr_deriv (by simp))
  have hhx : ∀ t x y : ℝ, hessX example52L t x y = (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
    fun t x y ↦ hessX_real_of_hasDerivAt (by
      have hfun : (fun x' : ℝ ↦ gradX example52L t x' y) = fun x' : ℝ ↦ -2 * x' :=
        funext fun x' ↦ hgx t x' y
      rw [hfun]
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ))
  have hC1 : IsIntegrandC1On example52L 0 (Real.pi / 2) := by
    refine ⟨?_, ?_, ?_, fun t _ x y ↦ ?_, fun t _ x y ↦ ?_, fun t _ p ↦ ?_⟩
    · exact (((continuous_snd.comp continuous_snd).pow 2).sub
        ((continuous_fst.comp continuous_snd).pow 2)).continuousOn
    · refine ((continuous_const (y := (-2 : ℝ))).mul
        (continuous_fst.comp continuous_snd)).continuousOn.congr ?_
      rintro ⟨t, x, y⟩ _
      dsimp only [Pi.mul_apply, Function.comp_apply]
      exact hgx t x y
    · refine ((continuous_const (y := (2 : ℝ))).mul
        (continuous_snd.comp continuous_snd)).continuousOn.congr ?_
      rintro ⟨t, x, y⟩ _
      dsimp only [Pi.mul_apply, Function.comp_apply]
      exact hgy t x y
    · exact ((hasDerivAt_const x (y ^ 2)).sub ((hasDerivAt_id x).pow 2)).differentiableAt
    · exact (((hasDerivAt_id y).pow 2).sub_const (x ^ 2)).differentiableAt
    · exact (differentiableAt_snd.pow 2).sub (differentiableAt_fst.pow 2)
  refine ⟨hC1, ?_, fun t _ x y ↦ ?_⟩
  · refine (continuousOn_const (c := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).congr ?_
    rintro ⟨t, x, y⟩ _
    exact hhx t x y
  · have hfun : (fun x' : ℝ ↦ gradX example52L t x' y) = fun x' : ℝ ↦ -2 * x' :=
      funext fun x' ↦ hgx t x' y
    rw [hfun]
    exact ((hasDerivAt_id x).const_mul (-2 : ℝ)).differentiableAt

/-- `example52Xbar` is admissible on `[0, π / 2]` with `x(0) = 1, x(π / 2) = 0`. -/
theorem example52Xbar_admissible :
    IsAdmissible 0 (Real.pi / 2) (1 : ℝ) (0 : ℝ) example52Xbar := by
  refine ⟨IsPiecewiseSmooth.of_contDiffOn Real.contDiff_cos.contDiffOn, ?_, ?_⟩
  · simp [example52Xbar]
  · simp [example52Xbar]

/-- `example52Xbar` is an extremal of `example52L` on `[0, π / 2]`. -/
theorem example52Xbar_extremal :
    IsExtremal example52L 0 (Real.pi / 2) (1 : ℝ) (0 : ℝ) example52Xbar := by
  refine ⟨example52Xbar_admissible, fun dx hdx ↦ ?_⟩
  have hgx : ∀ t x y : ℝ, gradX example52L t x y = -2 * x := fun t x y ↦
    gradX_real_of_hasDerivAt
      (((hasDerivAt_const x (y ^ 2)).sub ((hasDerivAt_id x).pow 2)).congr_deriv (by simp))
  have hgy : ∀ t x y : ℝ, gradY example52L t x y = 2 * y := fun t x y ↦
    gradY_real_of_hasDerivAt
      ((((hasDerivAt_id y).pow 2).sub_const (x ^ 2)).congr_deriv (by simp))
  have hdxbar : ∀ t : ℝ, deriv example52Xbar t = -Real.sin t := fun t ↦
    (Real.hasDerivAt_cos t).deriv
  let m : ℝ → ℝ := fun t ↦ -2 * Real.sin t
  have hm : ∀ t : ℝ, HasDerivAt m (-2 * Real.cos t) t := fun t ↦
    ((Real.hasDerivAt_sin t).const_mul (-2 : ℝ)).congr_deriv (by ring)
  obtain ⟨τ, -, -, hdiff_dx, _⟩ := hdx.1.exists_corners Real.pi_div_two_pos
  have hprod_deriv : ∀ t ∈ Ioo 0 (Real.pi / 2) \ (τ : Set ℝ),
      HasDerivAt (fun s ↦ m s * dx s) (m t * deriv dx t + (-2 * Real.cos t) * dx t) t := by
    intro t htmem
    have hmul := (hm t).mul (hdiff_dx t htmem).hasDerivAt
    convert hmul using 1
    ring
  have hcont_prod : ContinuousOn (fun s ↦ m s * dx s) (Icc 0 (Real.pi / 2)) :=
    (continuous_const.mul Real.continuous_sin).continuousOn.mul
      (uIcc_of_le Real.pi_div_two_pos.le ▸ hdx.1.continuousOn)
  have hint_prod : IntervalIntegrable
      (fun t ↦ m t * deriv dx t + (-2 * Real.cos t) * dx t) volume 0 (Real.pi / 2) := by
    have hint_ddx : IntervalIntegrable (deriv dx) volume 0 (Real.pi / 2) :=
      hdx.1.intervalIntegrable_deriv
    have hterm1 : IntervalIntegrable (fun t ↦ m t * deriv dx t) volume 0 (Real.pi / 2) :=
      hint_ddx.continuousOn_mul (continuous_const.mul Real.continuous_sin).continuousOn
    have hterm2 : IntervalIntegrable (fun t ↦ (-2 * Real.cos t) * dx t) volume 0 (Real.pi / 2) :=
      ((continuous_const.mul Real.continuous_cos).continuousOn.mul
        hdx.1.continuousOn).intervalIntegrable
    exact hterm1.add hterm2
  have hftc : ∫ t in (0 : ℝ)..(Real.pi / 2), (m t * deriv dx t + (-2 * Real.cos t) * dx t) =
      m (Real.pi / 2) * dx (Real.pi / 2) - m 0 * dx 0 := by
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τ)
      (Q := fun c d ↦ ∫ t in c..d, (m t * deriv dx t + (-2 * Real.cos t) * dx t) =
        m d * dx d - m c * dx c)
      (fun c d hcd hsub hdisj ↦ ?_) (fun c k d hck hkd hsub h₁ h₂ ↦ ?_)
      Real.pi_div_two_pos.le Subset.rfl
    · rcases eq_or_lt_of_le hcd with rfl | _
      · simp
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd (hcont_prod.mono hsub)
        (fun t ht' ↦ hprod_deriv t ⟨⟨(hsub (left_mem_Icc.2 hcd)).1.trans_lt ht'.1,
          ht'.2.trans_le (hsub (right_mem_Icc.2 hcd)).2⟩,
          fun hmem ↦ Set.disjoint_left.1 hdisj (Finset.mem_coe.1 hmem) ht'⟩)
        (hint_prod.mono_set (by
          rw [uIcc_of_le hcd, uIcc_of_le Real.pi_div_two_pos.le]
          exact hsub))
    · have hint1 := hint_prod.mono_set (by
        rw [uIcc_of_le hck, uIcc_of_le Real.pi_div_two_pos.le]
        exact (Icc_subset_Icc_right hkd).trans hsub)
      have hint2 := hint_prod.mono_set (by
        rw [uIcc_of_le hkd, uIcc_of_le Real.pi_div_two_pos.le]
        exact (Icc_subset_Icc_left hck).trans hsub)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h₁, h₂]
      abel
  have hint_fv : ∫ t in (0 : ℝ)..(Real.pi / 2),
      (⟪gradX example52L t (example52Xbar t) (deriv example52Xbar t), dx t⟫_ℝ +
        ⟪gradY example52L t (example52Xbar t) (deriv example52Xbar t), deriv dx t⟫_ℝ) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), (m t * deriv dx t + (-2 * Real.cos t) * dx t) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ ?_)
    rw [hgx, hgy, hdxbar]
    simp only [example52Xbar, real_inner_eq_mul, m]
    ring
  rw [firstVariation_def, hint_fv, hftc, hdx.left_eq, hdx.right_eq]
  simp

/-- Helper: `Real.cos t ≠ 0` for all `t ∈ Ico 0 (Real.pi / 2)`. -/
private theorem cos_ne_zero_of_mem_Ico {t : ℝ} (ht : t ∈ Ico 0 (Real.pi / 2)) :
    Real.cos t ≠ 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  exact (Real.cos_pos_of_mem_Ioo ⟨ht_pos.trans' (neg_lt_zero.2 Real.pi_div_two_pos), ht.2⟩).ne'

/-- Helper: derivative of `Real.tan` at `t` when `Real.cos t ≠ 0`. -/
private theorem hasDerivAt_tan_of_cos_ne_zero {t : ℝ} (hcos : Real.cos t ≠ 0) :
    HasDerivAt Real.tan (1 / Real.cos t ^ 2) t := by
  have hfun : Real.tan = fun s : ℝ ↦ Real.sin s / Real.cos s := funext Real.tan_eq_sin_div_cos
  rw [hfun]
  convert (Real.hasDerivAt_sin t).div (Real.hasDerivAt_cos t) hcos using 1
  have hid : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  field_simp
  linarith

/-- Helper: derivative of `example52Q` at any `t ∈ Ico 0 (Real.pi / 2)`. -/
private theorem hasDerivAt_example52Q {t : ℝ} (ht : t ∈ Ico 0 (Real.pi / 2)) :
    HasDerivAt example52Q
      ((2 / Real.cos t ^ 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) t := by
  have hcos : Real.cos t ≠ 0 := cos_ne_zero_of_mem_Ico ht
  have htan : HasDerivAt (fun s : ℝ ↦ 2 * Real.tan s) (2 / Real.cos t ^ 2) t := by
    convert (hasDerivAt_tan_of_cos_ne_zero hcos).const_mul (2 : ℝ) using 1
    ring
  exact htan.smul_const (ContinuousLinearMap.id ℝ ℝ)

/-- Scalar Riccati differential equation satisfied by `q(t) = 2 * tan t` on `[0, π / 2)`:
`2 * deriv (fun s ↦ 2 * Real.tan s) t = 4 + (2 * Real.tan t)^2`. -/
theorem example52_riccati_ode {t : ℝ} (ht : t ∈ Ico 0 (Real.pi / 2)) :
    2 * deriv (fun s : ℝ ↦ 2 * Real.tan s) t = 4 + (2 * Real.tan t) ^ 2 := by
  have hcos : Real.cos t ≠ 0 := cos_ne_zero_of_mem_Ico ht
  have htan : HasDerivAt (fun s : ℝ ↦ 2 * Real.tan s) (2 / Real.cos t ^ 2) t := by
    convert (hasDerivAt_tan_of_cos_ne_zero hcos).const_mul (2 : ℝ) using 1
    ring
  rw [htan.deriv, Real.tan_eq_sin_div_cos]
  have hid : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  field_simp
  linarith

/-- Exact quadratic-form evaluation and nonnegativity of `secondOrderSufficientExpr` for
`example52L`, `example52Q`, and `example52Xbar` on `[0, π / 2)`:
`secondOrderSufficientExpr example52L example52Q example52Xbar t θ ξ η =
  ξ^2 + (2 * tan t) * ξ * η + (1 / 2) * (deriv (fun s ↦ 2 * tan s) t - 2) * η^2 =
  (ξ + tan t * η)^2 ≥ 0`. -/
theorem example52_secondOrderSufficientExpr {t : ℝ} (ht : t ∈ Ico 0 (Real.pi / 2))
    (θ ξ η : ℝ) :
    secondOrderSufficientExpr example52L example52Q example52Xbar t θ ξ η =
      ξ ^ 2 + (2 * Real.tan t) * ξ * η +
        (1 / 2 : ℝ) * (deriv (fun s : ℝ ↦ 2 * Real.tan s) t - 2) * η ^ 2 ∧
    0 ≤ secondOrderSufficientExpr example52L example52Q example52Xbar t θ ξ η := by
  have hcos : Real.cos t ≠ 0 := cos_ne_zero_of_mem_Ico ht
  have hgx : ∀ x y : ℝ, gradX example52L t x y = -2 * x := fun x y ↦
    gradX_real_of_hasDerivAt
      (((hasDerivAt_const x (y ^ 2)).sub ((hasDerivAt_id x).pow 2)).congr_deriv (by simp))
  have hgy : ∀ x y : ℝ, gradY example52L t x y = 2 * y := fun x y ↦
    gradY_real_of_hasDerivAt
      ((((hasDerivAt_id y).pow 2).sub_const (x ^ 2)).congr_deriv (by simp))
  have hhx : ∀ x y : ℝ, hessX example52L t x y = (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
    fun x y ↦ hessX_real_of_hasDerivAt (by
      have hfun : (fun x' : ℝ ↦ gradX example52L t x' y) = fun x' : ℝ ↦ -2 * x' :=
        funext fun x' ↦ hgx x' y
      rw [hfun]
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ))
  have htan : HasDerivAt (fun s : ℝ ↦ 2 * Real.tan s) (2 / Real.cos t ^ 2) t := by
    convert (hasDerivAt_tan_of_cos_ne_zero hcos).const_mul (2 : ℝ) using 1
    ring
  have hdQ : deriv example52Q t = (2 / Real.cos t ^ 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
    (hasDerivAt_example52Q ht).deriv
  have hw_eq : weierstrassAlong example52L example52Xbar t ξ = ξ ^ 2 := by
    rw [weierstrassAlong_def, hgy, real_inner_eq_mul]
    simp only [example52L]
    ring
  have hexpr : secondOrderSufficientExpr example52L example52Q example52Xbar t θ ξ η =
      ξ ^ 2 + (2 * Real.tan t) * ξ * η +
        (1 / 2 : ℝ) * (2 / Real.cos t ^ 2 - 2) * η ^ 2 := by
    rw [secondOrderSufficientExpr_def, hw_eq, hgx, hgx, sub_self, inner_zero_left, add_zero,
      hhx, hdQ]
    simp only [example52Q, add_apply, smul_apply, id_apply, smul_eq_mul, real_inner_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [hexpr, htan.deriv]
  · rw [hexpr]
    have hsec : 1 / Real.cos t ^ 2 - 1 = Real.tan t ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]
      have hid : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
      field_simp
      linarith
    calc
      0 ≤ (ξ + Real.tan t * η) ^ 2 := sq_nonneg (ξ + Real.tan t * η)
      _ = ξ ^ 2 + (2 * Real.tan t) * ξ * η + Real.tan t ^ 2 * η ^ 2 := by ring
      _ = ξ ^ 2 + (2 * Real.tan t) * ξ * η + (1 / Real.cos t ^ 2 - 1) * η ^ 2 := by rw [hsec]
      _ = ξ ^ 2 + (2 * Real.tan t) * ξ * η +
          (1 / 2 : ℝ) * (2 / Real.cos t ^ 2 - 2) * η ^ 2 := by ring

/-- Helper: `Real.tan t * (Real.pi / 2 - t) → 1` as `t → (Real.pi / 2)⁻`. -/
private theorem tendsto_tan_mul_pi_div_two_sub :
    Tendsto (fun t : ℝ ↦ Real.tan t * (Real.pi / 2 - t)) (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
  have hsin_div : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hd := Real.hasDerivAt_sin 0
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd
    simp only [zero_add, Real.sin_zero, Real.cos_zero, sub_zero, smul_eq_mul] at hd
    refine hd.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t _ ↦ ?_)
    simp [div_eq_inv_mul]
  have hmap : Tendsto (fun t : ℝ ↦ Real.pi / 2 - t) (𝓝[<] (Real.pi / 2)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hsub : Tendsto (fun t : ℝ ↦ Real.pi / 2 - t) (𝓝 (Real.pi / 2)) (𝓝 0) := by
        simpa using (tendsto_const_nhds.sub tendsto_id :
          Tendsto (fun t : ℝ ↦ Real.pi / 2 - t) (𝓝 (Real.pi / 2))
            (𝓝 (Real.pi / 2 - Real.pi / 2)))
      exact hsub.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < Real.pi / 2)
      exact sub_ne_zero.2 ht.ne'
  have h1 : Tendsto (fun t : ℝ ↦ Real.sin (Real.pi / 2 - t) / (Real.pi / 2 - t))
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := hsin_div.comp hmap
  have hinv : Tendsto (fun t : ℝ ↦ (Real.pi / 2 - t) / Real.sin (Real.pi / 2 - t))
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    simpa using h1.inv₀ one_ne_zero
  have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    simpa [Real.sin_pi_div_two] using
      (Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 (Real.sin (Real.pi / 2))))
  have hprod : Tendsto
      (fun t : ℝ ↦ Real.sin t * ((Real.pi / 2 - t) / Real.sin (Real.pi / 2 - t)))
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    simpa using hsin.mul hinv
  refine hprod.congr' ?_
  have hmem : Ioi (0 : ℝ) ∈ 𝓝[<] (Real.pi / 2) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds Real.pi_div_two_pos)
  filter_upwards [self_mem_nhdsWithin, hmem] with t (_ : t < Real.pi / 2) (_ : 0 < t)
  rw [Real.tan_eq_sin_div_cos, ← Real.sin_pi_div_two_sub t]
  ring

/-- Helper: `(Real.pi / 2 - t) / Real.cos t → 1` as `t → (Real.pi / 2)⁻`. -/
private theorem tendsto_pi_div_two_sub_div_cos :
    Tendsto (fun t : ℝ ↦ (Real.pi / 2 - t) / Real.cos t) (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
  have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    simpa [Real.sin_pi_div_two] using
      (Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 (Real.sin (Real.pi / 2))))
  have hdiv := tendsto_tan_mul_pi_div_two_sub.div hsin one_ne_zero
  simp only [div_one] at hdiv
  refine hdiv.congr' ?_
  have hmem : Ioo (0 : ℝ) (Real.pi / 2) ∈ 𝓝[<] (Real.pi / 2) :=
    mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, Real.pi_div_two_pos, fun _ hs ↦ ⟨hs.1, hs.2⟩⟩
  filter_upwards [hmem] with t ht
  have hsin_ne : Real.sin t ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (half_lt_self Real.pi_pos))).ne'
  dsimp only [Pi.div_apply]
  rw [Real.tan_eq_sin_div_cos]
  field_simp

/-- The Riccati operator family `Q(t) = (2 * tan t) • id` satisfies the singular terminal
boundary-limit condition `HasBoundaryLimitCondition` on `[0, π / 2)` for every zero-boundary
piecewise smooth curve `dx`. -/
theorem example52Q_boundaryLimitCondition :
    HasBoundaryLimitCondition 0 (Real.pi / 2) example52Q := by
  refine ⟨?_, ⟨?_, fun b hb ↦ ?_⟩, fun dx hdx ↦ ?_⟩
  · intro t _ u v
    simp [example52Q]
    ring
  · refine ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 : ℝ)) _).mul
        fun t ht ↦
          (hasDerivAt_tan_of_cos_ne_zero
            (cos_ne_zero_of_mem_Ico ht)).differentiableAt.continuousAt.continuousWithinAt).smul
      continuousOn_const
  · refine TauCeti.IsPiecewiseC1On.of_contDiffOn ?_
    rw [uIcc_of_le hb.1.le]
    have htan_fun : Real.tan = fun t : ℝ ↦ Real.sin t / Real.cos t :=
      funext Real.tan_eq_sin_div_cos
    have htan_c1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ 2 * Real.tan t) (Icc 0 b) := by
      rw [htan_fun]
      exact contDiffOn_const.mul (Real.contDiff_sin.contDiffOn.div Real.contDiff_cos.contDiffOn
        fun t ht ↦ cos_ne_zero_of_mem_Ico ⟨ht.1, ht.2.trans_lt hb.2⟩)
    exact htan_c1.smul contDiffOn_const
  · obtain ⟨τ, hτsub, hC1, _, _⟩ := hdx.1.exists_corners Real.pi_div_two_pos
    let a : ℝ := if h : τ.Nonempty then τ.max' h else 0
    have ha_nonneg : 0 ≤ a := by
      dsimp [a]
      split_ifs with h
      · exact (hτsub (τ.max'_mem h)).1.le
      · exact le_rfl
    have ha_lt : a < Real.pi / 2 := by
      dsimp [a]
      split_ifs with h
      · exact (hτsub (τ.max'_mem h)).2
      · exact Real.pi_div_two_pos
    have hdisj : Disjoint (τ : Set ℝ) (Ioo a (Real.pi / 2)) := by
      rw [Set.disjoint_left]
      intro t htτ htioo
      have hne : τ.Nonempty := ⟨t, htτ⟩
      have hle : t ≤ a := by
        simp only [a, hne, dite_true]
        exact τ.le_max' t htτ
      linarith [htioo.1]
    have hC1_end : ContDiffOn ℝ 1 dx (Icc a (Real.pi / 2)) :=
      hC1 a (Real.pi / 2) (Icc_subset_Icc ha_nonneg le_rfl) hdisj
    let g : ℝ → ℝ := derivWithin dx (Icc a (Real.pi / 2))
    have hcont_g : ContinuousOn g (Icc a (Real.pi / 2)) :=
      hC1_end.continuousOn_derivWithin (uniqueDiffOn_Icc ha_lt) le_rfl
    let v₁ : ℝ := g (Real.pi / 2)
    have htend_deriv : Tendsto (deriv dx) (𝓝[<] (Real.pi / 2)) (𝓝 v₁) := by
      have hg_tend : Tendsto g (𝓝[<] (Real.pi / 2)) (𝓝 v₁) := by
        have hcat := hcont_g.continuousWithinAt (right_mem_Icc.2 ha_lt.le)
        refine hcat.mono_left ?_
        intro s hs
        rw [mem_nhdsWithin] at hs ⊢
        obtain ⟨U, hUopen, hUmem, hUsub⟩ := hs
        refine ⟨U ∩ Ioi a, hUopen.inter isOpen_Ioi, ⟨hUmem, ha_lt⟩, fun t ht ↦ ?_⟩
        exact hUsub ⟨ht.1.1, ⟨ht.1.2.le, ht.2.le⟩⟩
      refine hg_tend.congr' ?_
      have hmem : Ioo a (Real.pi / 2) ∈ 𝓝[<] (Real.pi / 2) :=
        mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, ha_lt, fun _ hs ↦ ⟨hs.1, hs.2⟩⟩
      filter_upwards [hmem] with t ht
      dsimp [g]
      exact derivWithin_of_mem_nhds (f := dx) (Icc_mem_nhds ht.1 ht.2)
    have htend_dx : Tendsto dx (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
      have hcont_dx : ContinuousOn dx (Icc 0 (Real.pi / 2)) :=
        uIcc_of_le Real.pi_div_two_pos.le ▸ hdx.1.continuousOn
      have hcat := hcont_dx.continuousWithinAt (right_mem_Icc.2 Real.pi_div_two_pos.le)
      rw [ContinuousWithinAt, hdx.right_eq] at hcat
      have hmem : Icc 0 (Real.pi / 2) ∈ 𝓝[<] (Real.pi / 2) :=
        mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, Real.pi_div_two_pos, fun _ hs ↦ ⟨hs.1.le, hs.2.le⟩⟩
      exact hcat.mono_left (nhdsWithin_le_of_mem hmem)
    have htend_ratio : Tendsto (fun t : ℝ ↦ dx t / (Real.pi / 2 - t))
        (𝓝[<] (Real.pi / 2)) (𝓝 (-v₁)) := by
      have hdiff_dx : ∀ t ∈ Ioo a (Real.pi / 2), DifferentiableAt ℝ dx t := fun t ht ↦
        (hC1_end.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)
      have hslope : ∀ t ∈ Ioo a (Real.pi / 2),
          ∃ θ ∈ Ioo t (Real.pi / 2), dx t / (Real.pi / 2 - t) = -g θ := by
        intro t ht
        have hcont_tb : ContinuousOn dx (Icc t (Real.pi / 2)) :=
          (uIcc_of_le Real.pi_div_two_pos.le ▸ hdx.1.continuousOn).mono
            (Icc_subset_Icc (ha_nonneg.trans ht.1.le) le_rfl)
        have hderiv_tb : ∀ s ∈ Ioo t (Real.pi / 2), HasDerivAt dx (g s) s := by
          intro s hs
          have hs' : s ∈ Ioo a (Real.pi / 2) := ⟨ht.1.trans hs.1, hs.2⟩
          dsimp [g]
          rw [derivWithin_of_mem_nhds (f := dx) (Icc_mem_nhds hs'.1 hs'.2)]
          exact (hdiff_dx s hs').hasDerivAt
        obtain ⟨θ, hθmem, hrat⟩ :=
          exists_hasDerivAt_eq_slope dx g ht.2 hcont_tb hderiv_tb
        refine ⟨θ, hθmem, ?_⟩
        rw [hdx.right_eq, zero_sub] at hrat
        have hne : Real.pi / 2 - t ≠ 0 := sub_ne_zero.2 ht.2.ne'
        rw [hrat]
        field_simp
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hcat_g : ContinuousWithinAt g (Icc a (Real.pi / 2)) (Real.pi / 2) :=
        hcont_g.continuousWithinAt (right_mem_Icc.2 ha_lt.le)
      obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.continuousWithinAt_iff.1 hcat_g ε hε
      refine ⟨min δ₁ (Real.pi / 2 - a), lt_min hδ₁pos (sub_pos.2 ha_lt), fun t ht_lt ht_dist ↦ ?_⟩
      have ht_ioo : t ∈ Ioo a (Real.pi / 2) := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 ht_lt)] at ht_dist
        have hlt2 : Real.pi / 2 - t < Real.pi / 2 - a :=
          by linarith [ht_dist.trans_le (min_le_right _ _)]
        exact ⟨by linarith, ht_lt⟩
      obtain ⟨θ, hθmem, hrat⟩ := hslope t ht_ioo
      have hθ_icc : θ ∈ Icc a (Real.pi / 2) :=
        ⟨ht_ioo.1.le.trans hθmem.1.le, hθmem.2.le⟩
      have hθ_dist : dist θ (Real.pi / 2) < δ₁ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hθmem.2)]
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 ht_lt)] at ht_dist
        linarith [hθmem.1, ht_dist.trans_le (min_le_left _ _)]
      have hclose := hδ₁ hθ_icc hθ_dist
      rw [hrat, Real.dist_eq]
      rw [Real.dist_eq, abs_sub_comm] at hclose
      dsimp only [v₁]
      rw [neg_sub_neg]
      exact hclose
    have htend_tan_dx : Tendsto (fun t : ℝ ↦ Real.tan t * dx t)
        (𝓝[<] (Real.pi / 2)) (𝓝 (-v₁)) := by
      have hprod := tendsto_tan_mul_pi_div_two_sub.mul htend_ratio
      simp only [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < Real.pi / 2)
      have hne : Real.pi / 2 - t ≠ 0 := sub_ne_zero.2 ht.ne'
      rw [mul_assoc, mul_div_cancel₀ _ hne]
    have hinner1 : (fun t : ℝ ↦ ⟪dx t, example52Q t (dx t)⟫_ℝ) =
        fun t : ℝ ↦ 2 * (dx t * (Real.tan t * dx t)) := by
      funext t
      simp [example52Q]
      ring
    have hinner2 : (fun t : ℝ ↦ ⟪deriv dx t, example52Q t (dx t)⟫_ℝ) =
        fun t : ℝ ↦ 2 * (deriv dx t * (Real.tan t * dx t)) := by
      funext t
      simp [example52Q]
      ring
    refine ⟨?_, ⟨2 * (v₁ * (-v₁)), ?_⟩, ⟨2 * v₁ ^ 2, ?_⟩⟩
    · rw [hinner1]
      simpa using (tendsto_const_nhds.mul (htend_dx.mul htend_tan_dx) :
        Tendsto (fun t : ℝ ↦ 2 * (dx t * (Real.tan t * dx t))) (𝓝[<] (Real.pi / 2))
          (𝓝 (2 * (0 * (-v₁)))))
    · rw [hinner2]
      exact tendsto_const_nhds.mul (htend_deriv.mul htend_tan_dx)
    · have htend_quot : Tendsto (fun t : ℝ ↦ dx t / Real.cos t)
          (𝓝[<] (Real.pi / 2)) (𝓝 (-v₁)) := by
        have hprod := htend_ratio.mul tendsto_pi_div_two_sub_div_cos
        simp only [mul_one] at hprod
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < Real.pi / 2)
        have hne : Real.pi / 2 - t ≠ 0 := sub_ne_zero.2 ht.ne'
        exact div_mul_div_cancel₀ hne
      have htend_q : Tendsto (fun t : ℝ ↦ 2 * (dx t / Real.cos t) ^ 2)
          (𝓝[<] (Real.pi / 2)) (𝓝 (2 * v₁ ^ 2)) := by
        convert tendsto_const_nhds.mul (htend_quot.pow 2) using 2
        ring
      refine htend_q.congr' ?_
      have hmem : Ioo 0 (Real.pi / 2) ∈ 𝓝[<] (Real.pi / 2) :=
        mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, Real.pi_div_two_pos, fun _ hs ↦ ⟨hs.1, hs.2⟩⟩
      filter_upwards [hmem] with t ht
      have hcos : Real.cos t ≠ 0 := cos_ne_zero_of_mem_Ico (Ioo_subset_Ico_self ht)
      rw [(hasDerivAt_example52Q (Ioo_subset_Ico_self ht)).deriv]
      simp only [smul_apply, id_apply, smul_eq_mul, real_inner_eq_mul]
      field_simp

/-- Via second-order Riccati-inequality sufficiency (`isAbsMin_of_secondOrder_riccati_ineq`) with
`Q(t) = (2 * tan t) • id`, `xbar(t) = cos t` is an absolute minimum of `example52L` on
`[0, π / 2]`. -/
theorem example52_isAbsMin :
    IsAbsMin example52L 0 (Real.pi / 2) (1 : ℝ) (0 : ℝ) example52Xbar := by
  refine isAbsMin_of_secondOrder_riccati_ineq Real.pi_div_two_pos example52L_C2X
    example52Xbar_extremal example52Q_boundaryLimitCondition ∅ fun t htmem θ _ ξ η ↦
      (example52_secondOrderSufficientExpr (Ioo_subset_Ico_self htmem.1) θ ξ η).2

end Example52

end Papers.arxiv_2512_21918
