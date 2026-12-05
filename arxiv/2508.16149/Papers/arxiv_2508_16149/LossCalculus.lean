module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sungkyu Jung, "General
   M-estimators of location on Riemannian manifolds: existence and uniqueness",
   arXiv:2508.16149, https://arxiv.org/abs/2508.16149, DOI:
   https://doi.org/10.1016/j.spl.2026.110670. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Loss Function Conditions `(C1)`–`(C3)` and Radial Calculus

Formalizes in Lean with standard axioms the loss regularity conditions `(C1)`, `(C2)`, and `(C3)`,
the differential inequality `ρ'(t) ≤ t ρ''(t)` (Lemma 1), the implication `(C3) → (C2)`,
(strict) monotonicity and convexity on `[0, ∞)` and `ℝ`, `C^2` regularity of `v ↦ ρ ‖v‖`, and
benchmark Huber and `L_p` loss functions from Jongmin Lee and Sungkyu Jung, *General M-estimators
of location on Riemannian manifolds: existence and uniqueness* (`arXiv:2508.16149`).

## Main declarations

- `Papers.arxiv_2508_16149.IsLossC1`, `Papers.arxiv_2508_16149.IsLossC2`,
  `Papers.arxiv_2508_16149.IsLossC3`, `Papers.arxiv_2508_16149.exists_ne_zero_iff`:
  loss regularity and convexity conditions `(C1)`, `(C2)`, and `(C3)`.
- `Papers.arxiv_2508_16149.IsLossC3.strictMonoOn_derivWithin`,
  `Papers.arxiv_2508_16149.IsLossC3.derivWithin_le_mul_iteratedDerivWithin`,
  `Papers.arxiv_2508_16149.strictMonoOn_and_derivWithin_le_of_isLossC3`:
  strict monotonicity of `ρ'` and the differential inequality `ρ'(t) ≤ t ρ''(t)`.
- `Papers.arxiv_2508_16149.IsLossC3.toIsLossC2`,
  `Papers.arxiv_2508_16149.IsLossC2.strictMonoOn`, `Papers.arxiv_2508_16149.IsLossC2.convexOn`,
  `Papers.arxiv_2508_16149.IsLossC3.strictMonoOn`,
  `Papers.arxiv_2508_16149.IsLossC3.strictConvexOn`,
  `Papers.arxiv_2508_16149.IsLossC3.strictConvexOn_abs`:
  implication `(C3) → (C2)`, strict monotonicity, and (strict) convexity.
- `Papers.arxiv_2508_16149.IsLossC3.contDiff_comp_norm`,
  `Papers.arxiv_2508_16149.IsLossC3.fderiv_comp_norm_zero`,
  `Papers.arxiv_2508_16149.IsLossC3.fderiv_comp_norm_of_ne_zero`,
  `Papers.arxiv_2508_16149.IsLossC3.fderiv_fderiv_comp_norm_zero`:
  twice continuous differentiability and Fréchet derivatives of `v ↦ ρ ‖v‖`.
- `Papers.arxiv_2508_16149.huberLoss`, `Papers.arxiv_2508_16149.isLossC1_huberLoss`,
  `Papers.arxiv_2508_16149.isLossC2_huberLoss`, `Papers.arxiv_2508_16149.lpLoss`,
  `Papers.arxiv_2508_16149.isLossC1_lpLoss`, `Papers.arxiv_2508_16149.isLossC3_lpLoss`:
  concrete Huber and `L_p` loss functions satisfying `(C1)`–`(C3)`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Conditions `(C1)`, `(C2)`, `(C3)` and benchmark losses: `IsLossC1`, `IsLossC2`,
  `IsLossC3`, `huberLoss`, `lpLoss`.
- Section 3, Lemma 1: `IsLossC3.strictMonoOn_derivWithin`,
  `IsLossC3.derivWithin_le_mul_iteratedDerivWithin`,
  `strictMonoOn_and_derivWithin_le_of_isLossC3`.
- Section 3, radial norm composition (`\label{thm:unique:pop}` proof):
  `IsLossC3.contDiff_comp_norm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16149

open Filter Function Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Loss Conditions `(C1)`, `(C2)`, and `(C3)` -/

/-- Baseline regularity condition on a loss function `ρ : ℝ → ℝ` on `[0, ∞)`: `ρ` is nonnegative,
nondecreasing, and continuous on `[0, ∞)`, vanishes at `0`, and is not identically zero on
`[0, ∞)`. -/
structure IsLossC1 (ρ : ℝ → ℝ) : Prop where
  /-- Nonnegativity of `ρ` on `[0, ∞)`. -/
  nonneg : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ ρ t
  /-- Monotonicity of `ρ` on `[0, ∞)`. -/
  monotoneOn : MonotoneOn ρ (Ici 0)
  /-- Continuity of `ρ` on `[0, ∞)`. -/
  continuousOn : ContinuousOn ρ (Ici 0)
  /-- Vanishing of `ρ` at the origin. -/
  map_zero : ρ 0 = 0
  /-- Strict positivity of `ρ` at some positive argument. -/
  exists_pos : ∃ t : ℝ, 0 < t ∧ 0 < ρ t

/-- For a function `ρ : ℝ → ℝ` that is nonnegative on `[0, ∞)` and vanishes at `0`, taking a
strictly positive value on `(0, ∞)` is equivalent to not vanishing identically on `[0, ∞)`. -/
theorem exists_ne_zero_iff {ρ : ℝ → ℝ} (hnonneg : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ ρ t)
    (hzero : ρ 0 = 0) :
    (∃ t : ℝ, 0 < t ∧ 0 < ρ t) ↔ ∃ t ∈ Ici (0 : ℝ), ρ t ≠ 0 := by
  constructor
  · rintro ⟨t, ht, hρt⟩
    exact ⟨t, ht.le, hρt.ne'⟩
  · rintro ⟨t, ht, hne⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hne hzero
    exact ⟨t, lt_of_le_of_ne ht ht0.symm, lt_of_le_of_ne (hnonneg ht) hne.symm⟩

/-- First convexity condition on a loss function `ρ : ℝ → ℝ`: `ρ` is differentiable on `(0, ∞)`
with positive, nondecreasing derivative, and its second derivative within `[0, ∞)` exists and is
nonnegative outside a countable subset. -/
structure IsLossC2 (ρ : ℝ → ℝ) : Prop where
  /-- Differentiability of `ρ` on `(0, ∞)`. -/
  differentiableOn_Ioi : DifferentiableOn ℝ ρ (Ioi 0)
  /-- Strict positivity of the right-sided derivative on `(0, ∞)`. -/
  deriv_pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < derivWithin ρ (Ici 0) t
  /-- Monotonicity of the right-sided derivative on `(0, ∞)`. -/
  monotoneOn_deriv : MonotoneOn (derivWithin ρ (Ici 0)) (Ioi 0)
  /-- Existence and nonnegativity of the second derivative on `[0, ∞)` away from a countable
  exceptional set. -/
  exists_countable_secondDeriv_nonneg :
    ∃ S : Set ℝ, S.Countable ∧ ∀ t ∈ Ici (0 : ℝ) \ S,
      DifferentiableWithinAt ℝ (derivWithin ρ (Ici 0)) (Ici 0) t ∧
        0 ≤ derivWithin (derivWithin ρ (Ici 0)) (Ici 0) t

/-- Smooth strict-convexity condition on a loss function `ρ : ℝ → ℝ`: `ρ` has vanishing right
derivative at `0`, is `C^2` on `[0, ∞)`, and has strictly positive, nondecreasing second
derivative on `(0, ∞)`. -/
structure IsLossC3 (ρ : ℝ → ℝ) : Prop where
  /-- Vanishing of the right derivative of `ρ` at `0`. -/
  hasDerivWithinAt_zero : HasDerivWithinAt ρ 0 (Ici 0) 0
  /-- Twice continuous differentiability of `ρ` on `[0, ∞)`. -/
  contDiffOn : ContDiffOn ℝ 2 ρ (Ici 0)
  /-- Strict positivity of the second derivative on `(0, ∞)`. -/
  secondDeriv_pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < iteratedDerivWithin 2 ρ (Ici 0) t
  /-- Monotonicity of the second derivative on `(0, ∞)`. -/
  monotoneOn_secondDeriv : MonotoneOn (iteratedDerivWithin 2 ρ (Ici 0)) (Ioi 0)

/-! ### 2. Loss Calculus, Differential Inequality, and Smooth Norm Composition -/

/-- At any strictly positive argument `t > 0`, `derivWithin ρ (Ici 0) t` coincides with the
two-sided derivative `deriv ρ t`. -/
theorem derivWithin_Ici_eq_deriv {ρ : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    derivWithin ρ (Ici 0) t = deriv ρ t :=
  derivWithin_of_mem_nhds (Ici_mem_nhds ht)

/-- Under `IsLossC3`, the right derivative `derivWithin ρ (Ici 0) 0` vanishes. -/
theorem IsLossC3.derivWithin_zero {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) :
    derivWithin ρ (Ici 0) 0 = 0 :=
  hC3.hasDerivWithinAt_zero.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)

/-- Under `IsLossC3`, `ρ` is differentiable within `[0, ∞)` at every point of `[0, ∞)`. -/
theorem IsLossC3.differentiableOn {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) :
    DifferentiableOn ℝ ρ (Ici 0) := by
  simpa only [iteratedDerivWithin_zero] using
    hC3.contDiffOn.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num) (uniqueDiffOn_Ici 0)

/-- Under `IsLossC3`, `derivWithin ρ (Ici 0)` is continuous on `[0, ∞)`. -/
theorem IsLossC3.continuousOn_derivWithin {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) :
    ContinuousOn (derivWithin ρ (Ici 0)) (Ici 0) := by
  simpa only [iteratedDerivWithin_one] using
    hC3.contDiffOn.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) (uniqueDiffOn_Ici 0)

/-- Under `IsLossC3`, `derivWithin ρ (Ici 0)` is `C^1` on `[0, ∞)`. -/
theorem IsLossC3.contDiffOn_derivWithin {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) :
    ContDiffOn ℝ 1 (derivWithin ρ (Ici 0)) (Ici 0) := by
  have h := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 1)
    (uniqueDiffOn_Ici 0)).mp hC3.contDiffOn
  simpa only [iteratedDerivWithin_one] using h.2

/-- Under `IsLossC3`, `derivWithin ρ (Ici 0)` is differentiable within `[0, ∞)` at every point of
`[0, ∞)`. -/
theorem IsLossC3.differentiableOn_derivWithin {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) :
    DifferentiableOn ℝ (derivWithin ρ (Ici 0)) (Ici 0) := by
  simpa only [iteratedDerivWithin_one] using
    hC3.contDiffOn.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) (uniqueDiffOn_Ici 0)

/-- Under `IsLossC3`, `iteratedDerivWithin 2 ρ (Ici 0)` is continuous on `[0, ∞)`. -/
theorem IsLossC3.continuousOn_iteratedDerivWithin_two {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) :
    ContinuousOn (iteratedDerivWithin 2 ρ (Ici 0)) (Ici 0) :=
  hC3.contDiffOn.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) (uniqueDiffOn_Ici 0)

private theorem iteratedDerivWithin_two_eq {ρ : ℝ → ℝ} :
    iteratedDerivWithin 2 ρ (Ici 0) = derivWithin (derivWithin ρ (Ici 0)) (Ici 0) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]

/-- Under `IsLossC3`, the second derivative `iteratedDerivWithin 2 ρ (Ici 0) t` is nonnegative for
all `t ≥ 0`, including at the boundary `t = 0` by right-continuity. -/
theorem IsLossC3.iteratedDerivWithin_two_nonneg {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) ⦃t : ℝ⦄
    (ht : 0 ≤ t) : 0 ≤ iteratedDerivWithin 2 ρ (Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hcont : ContinuousWithinAt (iteratedDerivWithin 2 ρ (Ici 0)) (Ici 0) 0 :=
      hC3.continuousOn_iteratedDerivWithin_two 0 self_mem_Ici
    have htend : Tendsto (iteratedDerivWithin 2 ρ (Ici 0)) (𝓝[>] 0)
        (𝓝 (iteratedDerivWithin 2 ρ (Ici 0) 0)) :=
      hcont.mono Ioi_subset_Ici_self
    exact ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr <|
      Eventually.of_forall fun s hs ↦ (hC3.secondDeriv_pos hs).le)
  · exact (hC3.secondDeriv_pos hpos).le

/-- Under `IsLossC3`, the right derivative `derivWithin ρ (Ici 0)` is strictly increasing on
`[0, ∞)`. -/
theorem IsLossC3.strictMonoOn_derivWithin {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) :
    StrictMonoOn (derivWithin ρ (Ici 0)) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hC3.continuousOn_derivWithin fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [← derivWithin_Ici_eq_deriv ht, ← iteratedDerivWithin_two_eq]
  exact hC3.secondDeriv_pos ht

/-- Under `IsLossC3`, the right derivative `derivWithin ρ (Ici 0) t` is strictly positive for all
`t > 0`. -/
theorem IsLossC3.derivWithin_pos {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) {t : ℝ} (ht : 0 < t) :
    0 < derivWithin ρ (Ici 0) t := by
  simpa only [hC3.derivWithin_zero] using hC3.strictMonoOn_derivWithin self_mem_Ici ht.le ht

/-- Under `IsLossC3`, `derivWithin ρ (Ici 0) t ≤ t * iteratedDerivWithin 2 ρ (Ici 0) t` for every
`t ≥ 0`. -/
theorem IsLossC3.derivWithin_le_mul_iteratedDerivWithin {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) {t : ℝ}
    (ht : 0 ≤ t) : derivWithin ρ (Ici 0) t ≤ t * iteratedDerivWithin 2 ρ (Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [hC3.derivWithin_zero]
  · have hcont : ContinuousOn (derivWithin ρ (Ici 0)) (Icc 0 t) :=
      hC3.continuousOn_derivWithin.mono (Icc_subset_Ici_self)
    have hdiff : DifferentiableOn ℝ (derivWithin ρ (Ici 0)) (Ioo 0 t) := fun s hs ↦ by
      have hs_diff : DifferentiableWithinAt ℝ (derivWithin ρ (Ici 0)) (Ici 0) s :=
        hC3.differentiableOn_derivWithin s hs.1.le
      exact (hs_diff.differentiableAt (Ici_mem_nhds hs.1)).differentiableWithinAt
    obtain ⟨c, ⟨hc0, hct⟩, hc_eq⟩ := exists_deriv_eq_slope (derivWithin ρ (Ici 0)) hpos hcont hdiff
    rw [hC3.derivWithin_zero, sub_zero, sub_zero, ← derivWithin_Ici_eq_deriv hc0,
      ← iteratedDerivWithin_two_eq, eq_div_iff hpos.ne'] at hc_eq
    rw [← hc_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left (hC3.monotoneOn_secondDeriv hc0 hpos hct.le) hpos.le

/-- Combined form of the `IsLossC3` derivative comparison: `derivWithin ρ (Ici 0)` is strictly
increasing on `[0, ∞)` and satisfies `ρ'(t) ≤ t ρ''(t)` for all `t ≥ 0`. -/
theorem strictMonoOn_and_derivWithin_le_of_isLossC3 {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) :
    StrictMonoOn (derivWithin ρ (Ici 0)) (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ), derivWithin ρ (Ici 0) t ≤ t * iteratedDerivWithin 2 ρ (Ici 0) t :=
  ⟨hC3.strictMonoOn_derivWithin, fun _ ht ↦ hC3.derivWithin_le_mul_iteratedDerivWithin ht⟩

/-- Every loss function satisfying `IsLossC3` also satisfies `IsLossC2`. -/
theorem IsLossC3.toIsLossC2 {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) : IsLossC2 ρ where
  differentiableOn_Ioi := fun t ht ↦
    ((hC3.differentiableOn t ht.le).differentiableAt (Ici_mem_nhds ht)).differentiableWithinAt
  deriv_pos := fun _ ht ↦ hC3.derivWithin_pos ht
  monotoneOn_deriv := (hC3.strictMonoOn_derivWithin.mono Ioi_subset_Ici_self).monotoneOn
  exists_countable_secondDeriv_nonneg := by
    refine ⟨∅, countable_empty, fun t ht ↦ ⟨hC3.differentiableOn_derivWithin t ht.1, ?_⟩⟩
    rw [← iteratedDerivWithin_two_eq]
    exact hC3.iteratedDerivWithin_two_nonneg ht.1

/-- Under `IsLossC1` and `IsLossC2`, the loss function `ρ` is strictly increasing on `[0, ∞)`. -/
theorem IsLossC2.strictMonoOn {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC2 : IsLossC2 ρ) :
    StrictMonoOn ρ (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hC1.continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [← derivWithin_Ici_eq_deriv ht]
  exact hC2.deriv_pos ht

/-- Under `IsLossC1` and `IsLossC2`, the loss function `ρ` is convex on `[0, ∞)`. -/
theorem IsLossC2.convexOn {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC2 : IsLossC2 ρ) :
    ConvexOn ℝ (Ici 0) ρ := by
  have hmono : MonotoneOn (deriv ρ) (interior (Ici 0)) := by
    rw [interior_Ici]
    exact hC2.monotoneOn_deriv.congr fun t ht ↦ derivWithin_Ici_eq_deriv ht
  refine hmono.convexOn_of_deriv (convex_Ici 0) hC1.continuousOn ?_
  rw [interior_Ici]
  exact hC2.differentiableOn_Ioi

/-- Under `IsLossC1` and `IsLossC3`, the loss function `ρ` is strictly increasing on `[0, ∞)`. -/
theorem IsLossC3.strictMonoOn {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ) :
    StrictMonoOn ρ (Ici 0) :=
  hC3.toIsLossC2.strictMonoOn hC1

/-- Under `IsLossC1` and `IsLossC3`, the loss function `ρ` is strictly convex on `[0, ∞)`. -/
theorem IsLossC3.strictConvexOn {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ) :
    StrictConvexOn ℝ (Ici 0) ρ := by
  have hstrict : StrictMonoOn (deriv ρ) (interior (Ici 0)) := by
    rw [interior_Ici]
    intro a ha b hb hab
    rw [← derivWithin_Ici_eq_deriv ha, ← derivWithin_Ici_eq_deriv hb]
    exact hC3.strictMonoOn_derivWithin ha.le hb.le hab
  exact hstrict.strictConvexOn_of_deriv (convex_Ici 0) hC1.continuousOn

/-- Under `IsLossC3`, the even extension `t ↦ ρ |t|` is strictly convex on all of `ℝ`. -/
theorem IsLossC3.strictConvexOn_abs {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) :
    StrictConvexOn ℝ univ (fun t : ℝ ↦ ρ |t|) := by
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ ρ |t|) := fun t ↦ by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hneg : 0 < -t := neg_pos.mpr hlt
      have hd := ((hC3.differentiableOn (-t) hneg.le).differentiableAt (Ici_mem_nhds hneg)).comp
        t (hasDerivAt_neg t).differentiableAt
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp [abs_of_neg hs]
    · have hright : HasDerivWithinAt (fun s : ℝ ↦ ρ |s|) 0 (Ici 0) 0 := by
        refine hC3.hasDerivWithinAt_zero.congr (fun s hs ↦ ?_) (by simp)
        simp [abs_of_nonneg (mem_Ici.mp hs)]
      have hleft : HasDerivWithinAt (fun s : ℝ ↦ ρ |s|) 0 (Iic 0) 0 := by
        have hρ0 : HasDerivWithinAt ρ 0 (Ici 0) (-0) := by
          simpa only [neg_zero] using hC3.hasDerivWithinAt_zero
        have hcomp : HasDerivWithinAt (fun s : ℝ ↦ ρ (-s)) ((-1 : ℝ) • (0 : ℝ)) (Iic 0) 0 :=
          hρ0.scomp (0 : ℝ) (hasDerivWithinAt_neg (0 : ℝ) (Iic 0))
            (fun s hs ↦ by simp [mem_Iic.mp hs])
        rw [smul_zero] at hcomp
        refine hcomp.congr (fun s hs ↦ ?_) (by simp)
        simp [abs_of_nonpos (mem_Iic.mp hs)]
      have hunion := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      exact hunion.differentiableAt
    · have hd := ((hC3.differentiableOn t hgt.le).differentiableAt (Ici_mem_nhds hgt))
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp [abs_of_pos hs]
  have hderiv_of_pos : ∀ {t : ℝ}, 0 < t →
      deriv (fun s : ℝ ↦ ρ |s|) t = derivWithin ρ (Ici 0) t := by
    intro t ht
    have hev : (fun s : ℝ ↦ ρ |s|) =ᶠ[𝓝 t] ρ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [abs_of_pos hs]
    rw [hev.deriv_eq, derivWithin_Ici_eq_deriv ht]
  have hderiv_zero : deriv (fun s : ℝ ↦ ρ |s|) 0 = 0 := by
    have hright : HasDerivWithinAt (fun s : ℝ ↦ ρ |s|) 0 (Ici 0) 0 := by
      refine hC3.hasDerivWithinAt_zero.congr (fun s hs ↦ ?_) (by simp)
      simp [abs_of_nonneg (mem_Ici.mp hs)]
    have hleft : HasDerivWithinAt (fun s : ℝ ↦ ρ |s|) 0 (Iic 0) 0 := by
      have hρ0 : HasDerivWithinAt ρ 0 (Ici 0) (-0) := by
        simpa only [neg_zero] using hC3.hasDerivWithinAt_zero
      have hcomp : HasDerivWithinAt (fun s : ℝ ↦ ρ (-s)) ((-1 : ℝ) • (0 : ℝ)) (Iic 0) 0 :=
        hρ0.scomp (0 : ℝ) (hasDerivWithinAt_neg (0 : ℝ) (Iic 0))
          (fun s hs ↦ by simp [mem_Iic.mp hs])
      rw [smul_zero] at hcomp
      refine hcomp.congr (fun s hs ↦ ?_) (by simp)
      simp [abs_of_nonpos (mem_Iic.mp hs)]
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion.deriv
  have hderiv_of_neg : ∀ {t : ℝ}, t < 0 →
      deriv (fun s : ℝ ↦ ρ |s|) t = -derivWithin ρ (Ici 0) (-t) := by
    intro t ht
    have hneg : 0 < -t := neg_pos.mpr ht
    have hev : (fun s : ℝ ↦ ρ |s|) =ᶠ[𝓝 t] fun s : ℝ ↦ ρ (-s) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [abs_of_neg hs]
    have hd := ((hC3.differentiableOn (-t) hneg.le).differentiableAt (Ici_mem_nhds hneg)).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ ρ (-s)) (-deriv ρ (-t)) t :=
      (HasDerivAt.comp t (h₂ := ρ) (h := fun s : ℝ ↦ -s) hd (hasDerivAt_neg t)).congr_deriv
        (by ring)
    rw [hev.deriv_eq, hcomp.deriv, derivWithin_Ici_eq_deriv hneg]
  have hstrict : StrictMonoOn (deriv (fun s : ℝ ↦ ρ |s|)) (interior univ) := by
    rw [interior_univ]
    intro a _ b _ hab
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rcases lt_trichotomy b 0 with hb | rfl | hb
      · rw [hderiv_of_neg ha, hderiv_of_neg hb, neg_lt_neg_iff]
        exact hC3.strictMonoOn_derivWithin (neg_pos.mpr hb).le (neg_pos.mpr ha).le (neg_lt_neg hab)
      · rw [hderiv_of_neg ha, hderiv_zero, neg_lt_zero]
        exact hC3.derivWithin_pos (neg_pos.mpr ha)
      · rw [hderiv_of_neg ha, hderiv_of_pos hb]
        exact (neg_lt_zero.mpr (hC3.derivWithin_pos (neg_pos.mpr ha))).trans
          (hC3.derivWithin_pos hb)
    · rw [hderiv_zero, hderiv_of_pos hab]
      exact hC3.derivWithin_pos hab
    · rw [hderiv_of_pos ha, hderiv_of_pos (ha.trans hab)]
      exact hC3.strictMonoOn_derivWithin ha.le (ha.trans hab).le hab
  exact hstrict.strictConvexOn_of_deriv convex_univ hdiff.continuous.continuousOn

section NormComposition

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def realInnerCLM : V →L[ℝ] V →L[ℝ] ℝ :=
  innerSL ℝ

private def lossRadialSlope (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then iteratedDerivWithin 2 ρ (Ici 0) 0 else derivWithin ρ (Ici 0) t / t

private theorem hasFDerivAt_norm_of_ne_zero {v : V} (hv : v ≠ 0) :
    HasFDerivAt (fun w : V ↦ ‖w‖) (‖v‖⁻¹ • realInnerCLM v) v := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsq : HasFDerivAt (fun w : V ↦ ‖w‖ ^ 2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √(‖v‖ ^ 2))) (‖v‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')
  have hcomp := hsqrt.comp_hasFDerivAt v hsq
  have heq : (Real.sqrt ∘ fun w : V ↦ ‖w‖ ^ 2) = fun w : V ↦ ‖w‖ := by
    ext w
    exact Real.sqrt_sq (norm_nonneg w)
  rw [heq, Real.sqrt_sq hpos.le] at hcomp
  refine hcomp.congr_fderiv ?_
  ext u
  simp only [realInnerCLM, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply ℝ,
    smul_eq_mul]
  have hne : ‖v‖ ≠ 0 := hpos.ne'
  field_simp [hne]

private theorem tendsto_nhdsWithin_Ici_zero_of_slope {q : ℝ → ℝ} {L : ℝ} (hq0 : q 0 = L)
    (h : Tendsto q (𝓝[Ici 0 \ {0}] 0) (𝓝 L)) :
    Tendsto q (𝓝[≥] 0) (𝓝 L) := by
  rw [← Set.insert_sdiff_self_of_mem self_mem_Ici, nhdsWithin_insert, tendsto_sup]
  exact ⟨hq0 ▸ tendsto_pure_nhds q 0, h⟩

private theorem continuousWithinAt_lossRadialSlope_zero {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) :
    ContinuousWithinAt (lossRadialSlope ρ) (Ici 0) 0 := by
  have hd : HasDerivWithinAt (derivWithin ρ (Ici 0))
      (iteratedDerivWithin 2 ρ (Ici 0) 0) (Ici 0) 0 := by
    rw [iteratedDerivWithin_two_eq]
    exact (hC3.differentiableOn_derivWithin 0 self_mem_Ici).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  rw [ContinuousWithinAt]
  have h0 : lossRadialSlope ρ 0 = iteratedDerivWithin 2 ρ (Ici 0) 0 := by simp [lossRadialSlope]
  rw [h0]
  refine tendsto_nhdsWithin_Ici_zero_of_slope h0 (hd.congr' ?_)
  rw [eventuallyEq_nhdsWithin_iff]
  refine Eventually.of_forall fun t ht ↦ ?_
  have ht_ne : t ≠ 0 := ht.2
  simp [slope_def_field, hC3.derivWithin_zero, lossRadialSlope, ht_ne]

private theorem hasFDerivAt_comp_norm_zero_aux {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) :
    HasFDerivAt (fun v : V ↦ ρ ‖v‖) (0 : V →L[ℝ] ℝ) 0 := by
  have hd : Tendsto (slope (k := ℝ) ρ 0) (𝓝[Ici 0 \ {0}] 0) (𝓝 0) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hC3.hasDerivWithinAt_zero
  let q₀ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else (ρ t - ρ 0) / t
  have hq₀ : Tendsto q₀ (𝓝[≥] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_Ici_zero_of_slope (by simp [q₀]) (hd.congr' ?_)
    rw [eventuallyEq_nhdsWithin_iff]
    refine Eventually.of_forall fun t ht ↦ ?_
    have ht_ne : t ≠ 0 := ht.2
    simp [q₀, slope_def_field, ht_ne]
  have hnorm_tend : Tendsto (fun v : V ↦ ‖v‖) (𝓝 0) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_norm.tendsto' 0 0 norm_zero) (Eventually.of_forall norm_nonneg)
  have hmaj : Tendsto (fun v : V ↦ |q₀ ‖v‖|) (𝓝 0) (𝓝 0) := by
    have hcomp : Tendsto (fun v : V ↦ q₀ ‖v‖) (𝓝 0) (𝓝 0) := hq₀.comp hnorm_tend
    simpa only [abs_zero] using hcomp.abs
  rw [hasFDerivAt_iff_tendsto]
  refine hmaj.congr fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv
    simp [q₀]
  · have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    simp [q₀, hne, div_eq_inv_mul]

private theorem hasFDerivAt_comp_norm_of_ne_zero_aux {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) {v : V}
    (hv : v ≠ 0) :
    HasFDerivAt (fun w : V ↦ ρ ‖w‖) (lossRadialSlope ρ ‖v‖ • realInnerCLM v) v := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hρ : HasDerivAt ρ (derivWithin ρ (Ici 0) ‖v‖) ‖v‖ := by
    have hdiff := (hC3.differentiableOn ‖v‖ hpos.le).differentiableAt (Ici_mem_nhds hpos)
    rw [derivWithin_Ici_eq_deriv hpos]
    exact hdiff.hasDerivAt
  have hcomp : HasFDerivAt (fun w : V ↦ ρ ‖w‖)
      (derivWithin ρ (Ici 0) ‖v‖ • (‖v‖⁻¹ • realInnerCLM v)) v :=
    hρ.comp_hasFDerivAt v (hasFDerivAt_norm_of_ne_zero hv)
  refine hcomp.congr_fderiv ?_
  ext u
  simp [lossRadialSlope, hpos.ne', div_eq_mul_inv, mul_assoc]

private theorem fderiv_comp_norm_eq {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) (v : V) :
    fderiv ℝ (fun w : V ↦ ρ ‖w‖) v = lossRadialSlope ρ ‖v‖ • realInnerCLM v := by
  by_cases hv : v = 0
  · subst hv
    simpa only [map_zero, smul_zero] using (hasFDerivAt_comp_norm_zero_aux (V := V) hC3).fderiv
  · exact (hasFDerivAt_comp_norm_of_ne_zero_aux hC3 hv).fderiv

/-- Under `IsLossC3`, the Fréchet derivative of `v ↦ ρ ‖v‖` at `0` is `0`. -/
theorem IsLossC3.fderiv_comp_norm_zero {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) :
    fderiv ℝ (fun v : V ↦ ρ ‖v‖) 0 = 0 :=
  (hasFDerivAt_comp_norm_zero_aux hC3).fderiv

/-- Under `IsLossC3`, at any `v ≠ 0` the Fréchet derivative of `w ↦ ρ ‖w‖` evaluates on `u` to
`derivWithin ρ (Ici 0) ‖v‖ * ⟪‖v‖⁻¹ • v, u⟫`. -/
theorem IsLossC3.fderiv_comp_norm_of_ne_zero {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) {v : V}
    (hv : v ≠ 0) (u : V) :
    fderiv ℝ (fun w : V ↦ ρ ‖w‖) v u =
      derivWithin ρ (Ici 0) ‖v‖ * inner ℝ (‖v‖⁻¹ • v) u := by
  rw [fderiv_comp_norm_eq hC3 v]
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  simp only [realInnerCLM, lossRadialSlope, hpos.ne', ↓reduceIte, smul_apply,
    innerSL_apply_apply ℝ, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  ring

private theorem hasFDerivAt_fderiv_comp_norm_zero_aux {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) :
    HasFDerivAt (fun v : V ↦ lossRadialSlope ρ ‖v‖ • realInnerCLM v)
      (iteratedDerivWithin 2 ρ (Ici 0) 0 • realInnerCLM) 0 := by
  let d₂₀ := iteratedDerivWithin 2 ρ (Ici 0) 0
  have hq_abs : Tendsto (fun v : V ↦ |lossRadialSlope ρ ‖v‖ - d₂₀|) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (lossRadialSlope ρ) (𝓝[≥] 0) (𝓝 d₂₀) := by
      simpa only [ContinuousWithinAt, lossRadialSlope, ↓reduceIte] using
        continuousWithinAt_lossRadialSlope_zero hC3
    have h2 : Tendsto (fun v : V ↦ ‖v‖) (𝓝 0) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_norm.tendsto' 0 0 norm_zero) (Eventually.of_forall norm_nonneg)
    have hcomp : Tendsto (fun v : V ↦ lossRadialSlope ρ ‖v‖) (𝓝 0) (𝓝 d₂₀) := h1.comp h2
    have hsub : Tendsto (fun v : V ↦ lossRadialSlope ρ ‖v‖ - d₂₀) (𝓝 0) (𝓝 0) := by
      simpa only [sub_self] using hcomp.sub_const d₂₀
    simpa only [abs_zero] using hsub.abs
  rw [hasFDerivAt_iff_tendsto]
  have hbound : ∀ v : V,
      ‖v - 0‖⁻¹ *
        ‖lossRadialSlope ρ ‖v‖ • realInnerCLM v - lossRadialSlope ρ ‖(0 : V)‖ • realInnerCLM 0 -
          (d₂₀ • realInnerCLM) (v - 0)‖ ≤ |lossRadialSlope ρ ‖v‖ - d₂₀| := by
    intro v
    have hBv : ‖realInnerCLM v‖ = ‖v‖ := innerSL_apply_norm ℝ v
    simp only [map_zero, smul_zero, sub_zero, smul_apply, ← sub_smul, norm_smul,
      Real.norm_eq_abs, hBv]
    by_cases hv : v = 0
    · subst hv
      simp
    · rw [← mul_assoc, mul_comm ‖v‖⁻¹, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),
        mul_one]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq_abs
    (fun _ ↦ by positivity) hbound

/-- Under `IsLossC3`, the second Fréchet derivative of `v ↦ ρ ‖v‖` at `0` evaluates on `(w, u)`
to `iteratedDerivWithin 2 ρ (Ici 0) 0 * ⟪w, u⟫`. -/
theorem IsLossC3.fderiv_fderiv_comp_norm_zero {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) (w u : V) :
    fderiv ℝ (fderiv ℝ (fun v : V ↦ ρ ‖v‖)) 0 w u =
      iteratedDerivWithin 2 ρ (Ici 0) 0 * inner ℝ w u := by
  have hfun : fderiv ℝ (fun v : V ↦ ρ ‖v‖) = fun v : V ↦ lossRadialSlope ρ ‖v‖ • realInnerCLM v :=
    funext (fderiv_comp_norm_eq hC3)
  rw [hfun, (hasFDerivAt_fderiv_comp_norm_zero_aux hC3).fderiv]
  simp [realInnerCLM, innerSL_apply_apply ℝ]

private theorem hasFDerivAt_fderiv_comp_norm_of_ne_zero {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) {v : V}
    (hv : v ≠ 0) :
    HasFDerivAt (fun w : V ↦ lossRadialSlope ρ ‖w‖ • realInnerCLM w)
      (lossRadialSlope ρ ‖v‖ • realInnerCLM +
        (iteratedDerivWithin 2 ρ (Ici 0) ‖v‖ - lossRadialSlope ρ ‖v‖) •
          (realInnerCLM (‖v‖⁻¹ • v)).smulRight (realInnerCLM (‖v‖⁻¹ • v))) v := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hd₁ : HasDerivAt (derivWithin ρ (Ici 0)) (iteratedDerivWithin 2 ρ (Ici 0) ‖v‖) ‖v‖ := by
    have hdiff :=
      (hC3.differentiableOn_derivWithin ‖v‖ hpos.le).differentiableAt (Ici_mem_nhds hpos)
    rw [iteratedDerivWithin_two_eq, derivWithin_Ici_eq_deriv hpos]
    exact hdiff.hasDerivAt
  have hinv : HasDerivAt Inv.inv (-(‖v‖ ^ 2)⁻¹) ‖v‖ := hasDerivAt_inv hpos.ne'
  have hquo_1d : HasDerivAt (fun t : ℝ ↦ derivWithin ρ (Ici 0) t * t⁻¹)
      ((iteratedDerivWithin 2 ρ (Ici 0) ‖v‖ - lossRadialSlope ρ ‖v‖) * ‖v‖⁻¹) ‖v‖ := by
    convert hd₁.mul hinv using 1
    simp only [lossRadialSlope, hpos.ne', ↓reduceIte]
    field_simp [hpos.ne']
    ring
  have hquo : HasFDerivAt (fun w : V ↦ lossRadialSlope ρ ‖w‖)
      (((iteratedDerivWithin 2 ρ (Ici 0) ‖v‖ - lossRadialSlope ρ ‖v‖) * ‖v‖⁻¹) •
        (‖v‖⁻¹ • realInnerCLM v)) v := by
    have hcomp : HasFDerivAt (fun w : V ↦ derivWithin ρ (Ici 0) ‖w‖ * ‖w‖⁻¹)
        (((iteratedDerivWithin 2 ρ (Ici 0) ‖v‖ - lossRadialSlope ρ ‖v‖) * ‖v‖⁻¹) •
          (‖v‖⁻¹ • realInnerCLM v)) v :=
      hquo_1d.comp_hasFDerivAt v (hasFDerivAt_norm_of_ne_zero hv)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hv] with w hw
    have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    simp [lossRadialSlope, hw_ne, div_eq_mul_inv]
  have hprod := hquo.smul (realInnerCLM (V := V)).hasFDerivAt
  convert hprod using 1
  ext w u
  simp only [realInnerCLM, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply ℝ, smul_eq_mul,
    inner_smul_left, RCLike.conj_to_real]
  have hne : ‖v‖ ≠ 0 := hpos.ne'
  field_simp [hne]

/-- On any real inner product space `V`, if `ρ` satisfies `IsLossC1` and `IsLossC3`, then the
radial composition `v ↦ ρ ‖v‖` is twice continuously differentiable on all of `V`. -/
theorem IsLossC3.contDiff_comp_norm {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ) :
    ContDiff ℝ 2 (fun v : V ↦ ρ ‖v‖) := by
  have hdiff_g : Differentiable ℝ (fun v : V ↦ ρ ‖v‖) := by
    intro v
    by_cases hv : v = 0
    · subst hv
      have hd : Tendsto (slope (k := ℝ) ρ 0) (𝓝[Ici 0 \ {0}] 0) (𝓝 0) :=
        hasDerivWithinAt_iff_tendsto_slope.mp hC3.hasDerivWithinAt_zero
      let q₀ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else ρ t / t
      have hq₀ : Tendsto q₀ (𝓝[≥] 0) (𝓝 0) := by
        refine tendsto_nhdsWithin_Ici_zero_of_slope (by simp [q₀]) (hd.congr' ?_)
        rw [eventuallyEq_nhdsWithin_iff]
        refine Eventually.of_forall fun t ht ↦ ?_
        have ht_ne : t ≠ 0 := ht.2
        simp [q₀, slope_def_field, hC1.map_zero, ht_ne]
      have hnorm_tend : Tendsto (fun w : V ↦ ‖w‖) (𝓝 0) (𝓝[≥] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_norm.tendsto' 0 0 norm_zero) (Eventually.of_forall norm_nonneg)
      have hmaj : Tendsto (fun w : V ↦ |q₀ ‖w‖|) (𝓝 0) (𝓝 0) := by
        have hcomp : Tendsto (fun w : V ↦ q₀ ‖w‖) (𝓝 0) (𝓝 0) := hq₀.comp hnorm_tend
        simpa only [abs_zero] using hcomp.abs
      have h0 : HasFDerivAt (fun w : V ↦ ρ ‖w‖) (0 : V →L[ℝ] ℝ) 0 := by
        rw [hasFDerivAt_iff_tendsto]
        refine hmaj.congr fun w ↦ ?_
        by_cases hw : w = 0
        · subst hw
          simp [q₀]
        · have hne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
          simp [q₀, hC1.map_zero, hne, div_eq_inv_mul]
      exact h0.differentiableAt
    · exact (hasFDerivAt_comp_norm_of_ne_zero_aux hC3 hv).differentiableAt
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨hdiff_g, by simp, ?_⟩
  have hfderiv_eq :
      fderiv ℝ (fun v : V ↦ ρ ‖v‖) = fun v : V ↦ lossRadialSlope ρ ‖v‖ • realInnerCLM v :=
    funext (fderiv_comp_norm_eq hC3)
  rw [hfderiv_eq, contDiff_one_iff_fderiv]
  let L₁ : V → (V →L[ℝ] ℝ) := fun v ↦ lossRadialSlope ρ ‖v‖ • realInnerCLM v
  have hdiff_L₁ : Differentiable ℝ L₁ := fun v ↦ by
    by_cases hv : v = 0
    · subst hv
      exact (hasFDerivAt_fderiv_comp_norm_zero_aux hC3).differentiableAt
    · exact (hasFDerivAt_fderiv_comp_norm_of_ne_zero hC3 hv).differentiableAt
  refine ⟨hdiff_L₁, continuous_iff_continuousAt.mpr fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv
    rw [ContinuousAt, (hasFDerivAt_fderiv_comp_norm_zero_aux hC3).fderiv,
      tendsto_iff_norm_sub_tendsto_zero]
    let d₂ := iteratedDerivWithin 2 ρ (Ici 0)
    have hnorm_tend : Tendsto (fun w : V ↦ ‖w‖) (𝓝 0) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_norm.tendsto' 0 0 norm_zero) (Eventually.of_forall norm_nonneg)
    have hq_tend : Tendsto (fun w : V ↦ lossRadialSlope ρ ‖w‖) (𝓝 0) (𝓝 (d₂ 0)) := by
      have h1 : Tendsto (lossRadialSlope ρ) (𝓝[≥] 0) (𝓝 (d₂ 0)) := by
        simpa only [ContinuousWithinAt, lossRadialSlope, ↓reduceIte] using
          continuousWithinAt_lossRadialSlope_zero hC3
      exact h1.comp hnorm_tend
    have hd₂_tend : Tendsto (fun w : V ↦ d₂ ‖w‖) (𝓝 0) (𝓝 (d₂ 0)) :=
      (hC3.continuousOn_iteratedDerivWithin_two 0 self_mem_Ici).tendsto.comp hnorm_tend
    have hmaj : Tendsto
        (fun w : V ↦ |lossRadialSlope ρ ‖w‖ - d₂ 0| * ‖realInnerCLM (V := V)‖ +
          |d₂ ‖w‖ - lossRadialSlope ρ ‖w‖|)
        (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun w : V ↦ |lossRadialSlope ρ ‖w‖ - d₂ 0| * ‖realInnerCLM (V := V)‖)
          (𝓝 0) (𝓝 0) := by
        have hsub : Tendsto (fun w : V ↦ lossRadialSlope ρ ‖w‖ - d₂ 0) (𝓝 0) (𝓝 (d₂ 0 - d₂ 0)) :=
          hq_tend.sub_const (d₂ 0)
        simpa only [sub_self, abs_zero, zero_mul] using
          hsub.abs.mul_const ‖realInnerCLM (V := V)‖
      have h2 : Tendsto (fun w : V ↦ |d₂ ‖w‖ - lossRadialSlope ρ ‖w‖|) (𝓝 0) (𝓝 0) := by
        have hsub : Tendsto (fun w : V ↦ d₂ ‖w‖ - lossRadialSlope ρ ‖w‖)
            (𝓝 0) (𝓝 (d₂ 0 - d₂ 0)) := hd₂_tend.sub hq_tend
        simpa only [sub_self, abs_zero] using hsub.abs
      simpa only [add_zero] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (fun _ ↦ norm_nonneg _) fun w ↦ ?_
    by_cases hw : w = 0
    · subst hw
      rw [(hasFDerivAt_fderiv_comp_norm_zero_aux hC3).fderiv, sub_self, norm_zero]
      positivity
    · rw [(hasFDerivAt_fderiv_comp_norm_of_ne_zero hC3 hw).fderiv]
      have hsub :
          lossRadialSlope ρ ‖w‖ • realInnerCLM +
            (d₂ ‖w‖ - lossRadialSlope ρ ‖w‖) •
              (realInnerCLM (‖w‖⁻¹ • w)).smulRight (realInnerCLM (‖w‖⁻¹ • w)) -
            d₂ 0 • realInnerCLM =
          (lossRadialSlope ρ ‖w‖ - d₂ 0) • realInnerCLM +
            (d₂ ‖w‖ - lossRadialSlope ρ ‖w‖) •
              (realInnerCLM (‖w‖⁻¹ • w)).smulRight (realInnerCLM (‖w‖⁻¹ • w)) := by
        ext u z
        simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
        ring
      rw [hsub]
      have hunit : ‖‖w‖⁻¹ • w‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      have hnorm_unit : ‖realInnerCLM (‖w‖⁻¹ • w)‖ = 1 := by
        rw [realInnerCLM, innerSL_apply_norm, hunit]
      calc
        ‖(lossRadialSlope ρ ‖w‖ - d₂ 0) • realInnerCLM +
            (d₂ ‖w‖ - lossRadialSlope ρ ‖w‖) •
              (realInnerCLM (‖w‖⁻¹ • w)).smulRight (realInnerCLM (‖w‖⁻¹ • w))‖
          ≤ ‖(lossRadialSlope ρ ‖w‖ - d₂ 0) • realInnerCLM (V := V)‖ +
              ‖(d₂ ‖w‖ - lossRadialSlope ρ ‖w‖) •
                (realInnerCLM (‖w‖⁻¹ • w)).smulRight (realInnerCLM (‖w‖⁻¹ • w))‖ :=
          norm_add_le _ _
        _ = |lossRadialSlope ρ ‖w‖ - d₂ 0| * ‖realInnerCLM (V := V)‖ +
              |d₂ ‖w‖ - lossRadialSlope ρ ‖w‖| * 1 := by
          simp only [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply,
            hnorm_unit, mul_one]
        _ = |lossRadialSlope ρ ‖w‖ - d₂ 0| * ‖realInnerCLM (V := V)‖ +
              |d₂ ‖w‖ - lossRadialSlope ρ ‖w‖| := by ring
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hd₁_at : ContDiffAt ℝ 1 (derivWithin ρ (Ici 0)) ‖v‖ :=
      hC3.contDiffOn_derivWithin.contDiffAt (Ici_mem_nhds hpos)
    have hnorm_at : ContDiffAt ℝ 1 (fun w : V ↦ ‖w‖) v := contDiffAt_norm ℝ hv
    have hq_at : ContDiffAt ℝ 1 (fun w : V ↦ derivWithin ρ (Ici 0) ‖w‖ / ‖w‖) v :=
      (hd₁_at.comp v hnorm_at).div hnorm_at hpos.ne'
    have hL_at : ContDiffAt ℝ 1
        (fun w : V ↦ (derivWithin ρ (Ici 0) ‖w‖ / ‖w‖) • realInnerCLM w) v :=
      hq_at.smul (realInnerCLM (V := V)).contDiff.contDiffAt
    have hL₁_at : ContDiffAt ℝ 1 L₁ v := by
      refine hL_at.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hv] with w hw
      simp [L₁, lossRadialSlope, norm_ne_zero_iff.mpr hw]
    exact hL₁_at.continuousAt_fderiv one_ne_zero

end NormComposition

/-! ### 3. Concrete Benchmark Loss Functions -/

/-- The Huber loss with cutoff `c`, clamped to `max t 0` so its behavior on `(-∞, 0)` agrees with
its value at `0`. -/
@[expose] def huberLoss (c t : ℝ) : ℝ :=
  if max t 0 ≤ c then (max t 0) ^ 2 else c * (2 * max t 0 - c)

/-- Definitional formula for `huberLoss`. -/
theorem huberLoss_def (c t : ℝ) :
    huberLoss c t = if max t 0 ≤ c then (max t 0) ^ 2 else c * (2 * max t 0 - c) :=
  rfl

/-- For `c ≥ 0`, `huberLoss c` vanishes at `0`. -/
@[simp]
theorem huberLoss_zero {c : ℝ} (hc : 0 ≤ c) : huberLoss c 0 = 0 := by
  simp [huberLoss, hc]

/-- On `[0, c]`, `huberLoss c t` equals `t ^ 2`. -/
theorem huberLoss_of_nonneg_le {c t : ℝ} (ht : 0 ≤ t) (htc : t ≤ c) :
    huberLoss c t = t ^ 2 := by
  simp [huberLoss, max_eq_left ht, htc]

/-- Above a nonnegative cutoff `c ≥ 0`, `huberLoss c t` equals `c * (2 * t - c)`. -/
theorem huberLoss_of_gt {c t : ℝ} (hc : 0 ≤ c) (htc : c < t) :
    huberLoss c t = c * (2 * t - c) := by
  have ht : 0 ≤ t := hc.trans htc.le
  simp [huberLoss, max_eq_left ht, not_le.mpr htc]

private theorem hasDerivAt_c_two_mul_sub (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * (2 * s - c)) (2 * c) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s - c) 2 t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const c
  exact (h1.const_mul c).congr_deriv (mul_comm c 2)

private theorem hasDerivWithinAt_huberLoss {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (huberLoss c) (2 * min t c) (Ici 0) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
    (hasDerivAt_pow 2 t).congr_deriv (by ring)
  rcases lt_trichotomy t c with hlt | hteq | hgt
  · rw [min_eq_left hlt.le]
    refine hpow.hasDerivWithinAt.congr_of_eventuallyEq (eventuallyEq_nhdsWithin_iff.mpr ?_)
      (huberLoss_of_nonneg_le ht hlt.le)
    filter_upwards [Iio_mem_nhds hlt] with s hs hs0
    exact huberLoss_of_nonneg_le hs0 (le_of_lt hs)
  · subst hteq
    rw [min_self]
    have hleft : HasDerivWithinAt (huberLoss t) (2 * t) (Iic t) t := by
      refine hpow.hasDerivWithinAt.congr_of_eventuallyEq (eventuallyEq_nhdsWithin_iff.mpr ?_)
        (huberLoss_of_nonneg_le hc.le le_rfl)
      filter_upwards [Ioi_mem_nhds hc] with s hs hst
      exact huberLoss_of_nonneg_le (le_of_lt hs) hst
    have hright : HasDerivWithinAt (huberLoss t) (2 * t) (Ici t) t := by
      refine (hasDerivAt_c_two_mul_sub t t).hasDerivWithinAt.congr_of_eventuallyEq
        (eventuallyEq_nhdsWithin_iff.mpr ?_) (by rw [huberLoss_of_nonneg_le hc.le le_rfl]; ring)
      refine Eventually.of_forall fun s hs ↦ ?_
      rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
      · rw [huberLoss_of_nonneg_le hc.le le_rfl]; ring
      · exact huberLoss_of_gt hc.le hgt
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion.hasDerivWithinAt
  · rw [min_eq_right hgt.le]
    have hev : huberLoss c =ᶠ[𝓝 t] fun s : ℝ ↦ c * (2 * s - c) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact huberLoss_of_gt hc.le hs
    exact ((hasDerivAt_c_two_mul_sub c t).congr_of_eventuallyEq hev).hasDerivWithinAt

/-- For every positive cutoff `c > 0`, `huberLoss c` satisfies `IsLossC1`. -/
theorem isLossC1_huberLoss {c : ℝ} (hc : 0 < c) : IsLossC1 (huberLoss c) where
  nonneg := fun t _ ↦ by
    dsimp only [huberLoss]
    split_ifs with h
    · exact sq_nonneg _
    · push Not at h
      have : 0 ≤ 2 * max t 0 - c := by linarith
      exact mul_nonneg hc.le this
  monotoneOn := fun a ha b hb hab ↦ by
    simp only [mem_Ici] at ha hb
    by_cases hbc : b ≤ c
    · rw [huberLoss_of_nonneg_le ha (hab.trans hbc), huberLoss_of_nonneg_le hb hbc]
      exact pow_le_pow_left₀ ha hab 2
    · push Not at hbc
      rw [huberLoss_of_gt hc.le hbc]
      by_cases hac : a ≤ c
      · rw [huberLoss_of_nonneg_le ha hac]
        have h1 : a ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ha hac 2
        have h2 : c ^ 2 ≤ c * (2 * b - c) := by nlinarith
        exact h1.trans h2
      · push Not at hac
        rw [huberLoss_of_gt hc.le hac]
        nlinarith
  continuousOn := fun t ht ↦
    (hasDerivWithinAt_huberLoss hc ht).continuousWithinAt
  map_zero := huberLoss_zero hc.le
  exists_pos := ⟨c, hc, by rw [huberLoss_of_nonneg_le hc.le le_rfl]; positivity⟩

/-- For every positive cutoff `c > 0`, `huberLoss c` satisfies `IsLossC2`. -/
theorem isLossC2_huberLoss {c : ℝ} (hc : 0 < c) : IsLossC2 (huberLoss c) where
  differentiableOn_Ioi := fun t ht ↦ by
    have hd := (hasDerivWithinAt_huberLoss hc ht.le).hasDerivAt (Ici_mem_nhds ht)
    exact hd.differentiableAt.differentiableWithinAt
  deriv_pos := fun t ht ↦ by
    rw [(hasDerivWithinAt_huberLoss hc ht.le).derivWithin (uniqueDiffOn_Ici 0 t ht.le)]
    exact mul_pos zero_lt_two (lt_min ht hc)
  monotoneOn_deriv := fun a ha b hb hab ↦ by
    rw [(hasDerivWithinAt_huberLoss hc ha.le).derivWithin (uniqueDiffOn_Ici 0 a ha.le),
      (hasDerivWithinAt_huberLoss hc hb.le).derivWithin (uniqueDiffOn_Ici 0 b hb.le)]
    exact mul_le_mul_of_nonneg_left (min_le_min_right c hab) zero_le_two
  exists_countable_secondDeriv_nonneg := by
    have hderiv_eq : EqOn (derivWithin (huberLoss c) (Ici 0)) (fun s : ℝ ↦ 2 * min s c) (Ici 0) :=
      fun s hs ↦ (hasDerivWithinAt_huberLoss hc hs).derivWithin (uniqueDiffOn_Ici 0 s hs)
    refine ⟨{c}, countable_singleton c, fun t ⟨ht0, htc⟩ ↦ ?_⟩
    have hne : t ≠ c := htc
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : HasDerivWithinAt (derivWithin (huberLoss c) (Ici 0)) 2 (Ici 0) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 : ℝ)
        refine hlin.hasDerivWithinAt.congr_of_eventuallyEq (eventuallyEq_nhdsWithin_iff.mpr ?_) (by
          rw [hderiv_eq ht0]; dsimp only; rw [min_eq_left hlt.le])
        filter_upwards [Iio_mem_nhds hlt] with s hs hs0
        rw [hderiv_eq hs0]; dsimp only; rw [min_eq_left (le_of_lt hs)]
      exact ⟨hd.differentiableWithinAt,
        by rw [hd.derivWithin (uniqueDiffOn_Ici 0 t ht0)]; exact zero_le_two⟩
    · have hd : HasDerivWithinAt (derivWithin (huberLoss c) (Ici 0)) 0 (Ici 0) t := by
        have hconst : HasDerivWithinAt (fun _ : ℝ ↦ 2 * c) 0 (Ici 0) t :=
          hasDerivWithinAt_const t (Ici 0) (2 * c)
        refine hconst.congr_of_eventuallyEq (eventuallyEq_nhdsWithin_iff.mpr ?_) (by
          rw [hderiv_eq ht0]; dsimp only; rw [min_eq_right hgt.le])
        filter_upwards [Ioi_mem_nhds hgt] with s hs hs0
        rw [hderiv_eq hs0]; dsimp only; rw [min_eq_right (le_of_lt hs)]
      exact ⟨hd.differentiableWithinAt,
        by rw [hd.derivWithin (uniqueDiffOn_Ici 0 t ht0)]⟩

/-- The `L_p` power loss `t ↦ (max t 0) ^ p` for real exponent `p`. -/
@[expose] def lpLoss (p t : ℝ) : ℝ :=
  (max t 0) ^ p

/-- Definitional formula for `lpLoss`. -/
theorem lpLoss_def (p t : ℝ) : lpLoss p t = (max t 0) ^ p :=
  rfl

/-- For `t ≥ 0`, `lpLoss p t` equals `t ^ p`. -/
@[simp]
theorem lpLoss_of_nonneg {p t : ℝ} (ht : 0 ≤ t) : lpLoss p t = t ^ p := by
  simp [lpLoss, max_eq_left ht]

/-- For `p ≠ 0`, `lpLoss p` vanishes at `0`. -/
theorem lpLoss_zero {p : ℝ} (hp : p ≠ 0) : lpLoss p 0 = 0 := by
  simp [lpLoss, Real.zero_rpow hp]

/-- For every positive exponent `p > 0`, `lpLoss p` satisfies `IsLossC1`. -/
theorem isLossC1_lpLoss {p : ℝ} (hp : 0 < p) : IsLossC1 (lpLoss p) where
  nonneg := fun t _ ↦ Real.rpow_nonneg (le_max_right t 0) p
  monotoneOn := fun a ha b hb hab ↦ by
    rw [lpLoss_of_nonneg ha, lpLoss_of_nonneg hb]
    exact Real.rpow_le_rpow ha hab hp.le
  continuousOn :=
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp.le).continuousOn
  map_zero := lpLoss_zero hp.ne'
  exists_pos := ⟨1, zero_lt_one, by simp [lpLoss]⟩

/-- For every exponent `p ≥ 2`, `lpLoss p` satisfies `IsLossC3`. -/
theorem isLossC3_lpLoss {p : ℝ} (hp : 2 ≤ p) : IsLossC3 (lpLoss p) := by
  have heq : EqOn (lpLoss p) (fun t : ℝ ↦ t ^ p) (Ici 0) := fun t ht ↦ lpLoss_of_nonneg ht
  have hp1 : 1 ≤ p := by linarith
  have hc2_global : ContDiff ℝ (2 : ℕ) (fun t : ℝ ↦ t ^ p) :=
    Real.contDiff_rpow_const_of_le (by exact_mod_cast hp)
  have hsecond : ∀ t ∈ Ici (0 : ℝ),
      iteratedDerivWithin 2 (lpLoss p) (Ici 0) t = p * (p - 1) * t ^ (p - 2) := by
    intro t ht
    rw [iteratedDerivWithin_congr heq ht,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hc2_global.contDiffAt ht,
      iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
    simp [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X]
  refine
    { hasDerivWithinAt_zero := ?_
      contDiffOn := hc2_global.contDiffOn.congr heq
      secondDeriv_pos := fun t ht ↦ ?_
      monotoneOn_secondDeriv := fun a ha b hb hab ↦ ?_ }
  · have hd0 : HasDerivAt (fun t : ℝ ↦ t ^ p) 0 0 := by
      have hp1' : p - 1 ≠ 0 := by linarith
      simpa [Real.zero_rpow hp1'] using (Real.hasDerivAt_rpow_const (p := p) (x := 0) (Or.inr hp1))
    exact hd0.hasDerivWithinAt.congr heq (lpLoss_of_nonneg le_rfl)
  · rw [hsecond t ht.le]
    have hp_pos : 0 < p * (p - 1) := by nlinarith
    exact mul_pos hp_pos (Real.rpow_pos_of_pos ht (p - 2))
  · rw [hsecond a ha.le, hsecond b hb.le]
    have hp_nonneg : 0 ≤ p * (p - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hab (by linarith)) hp_nonneg

end

end Papers.arxiv_2508_16149
