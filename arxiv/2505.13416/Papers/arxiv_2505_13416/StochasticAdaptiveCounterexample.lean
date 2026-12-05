module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Riabinin, Egor Shulgin, Kaja
   Gruntkowska, Peter Richtárik, "Gluon: Making Muon & Scion Great Again! (Bridging Theory and
   Practice of LMO-based Optimizers for LLMs)", arXiv:2505.13416 (v1),
   https://arxiv.org/abs/2505.13416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13416.AuxiliaryLemmas

import all Papers.arxiv_2505_13416.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Uniform

/-!
# Counterexample to Expectation-Free Part 2 of Theorem 7 (Errata 3)

This module formalizes the counterexample demonstrating that the literal expectation-free Part 2
claim of Theorem 7 (`\label{theorem:2}`, `arXiv:2505.13416v1`, lines 949–958 and 1092) fails both
pointwise and `P`-almost surely even on a smooth (`C^∞`) convex single-layer (`p = 1`) objective
with non-negative `L⁰, L¹ > 0`, bounded-relative-variance unbiased stochastic gradients
(`ζ = 4/5`), and an i.i.d. uniform Bernoulli sample sequence:

1. **Primal `ℓ₁` / dual `ℓ_∞` layer geometry**: `l1Seminorm2` on `EuclideanSpace ℝ (Fin 2)`,
   `isDefinite_l1Seminorm2`, and `dualNorm_l1Seminorm2`.
2. **Smooth convex objective**: `ceObjective` (`f(x, y) = x^2 / 2 + (√(1 + y^2) - 1) / 7`),
   convexity (`convexOn_ceObjective`), smoothness (`contDiff_ceObjective`), exact gradient
   (`hasGradientAt_ceObjective`, `layerGrad_ceObjective`), global minimum `0`, and Assumption 1
   (`isLayerwiseL0L1Smooth_ceObjective` with `L⁰ = ![1]`, `L¹ = ![1 / 1000]`).
3. **Stochastic gradient oracle**: `ceNoiseMeasure`, `ceSampleMeasure`,
   `isIIDSample_ceSampleMeasure`, `ceStochGrad`, measurability (`measurable_ceStochGrad`), and
   Assumption 4 (`isUnbiasedBoundedRelVar_ceStochGrad` with `ζ = 4 / 5`).
4. **Refutation of expectation-free Part 2**: for `X⁰ = (1, 200)` and `ε = 99 / 100`, we show
   `1 ≤ ceK2 ≤ 1540` (`ce_K2_bounds`), prove by induction on `k ≤ ceK2` that on the event
   `ceAllTruePrefix ceK2` of positive probability `(1 / 2) ^ ceK2` every `IsStochGluonTrajectory`
   preserves `X k ω 0 0 = 1` and `200 - (3 / 25) * k ≤ X k ω 0 1`, and deduce both pointwise and
   `¬ ∀ᵐ` failure (`forall_traj_stochAdaptive_part2_counterexample`,
   `stochAdaptive_part2_counterexample`).

## Main declarations

* `Papers.arxiv_2505_13416.l1Seminorm2`, `Papers.arxiv_2505_13416.dualNorm_l1Seminorm2`
* `Papers.arxiv_2505_13416.ceObjective`, `Papers.arxiv_2505_13416.convexOn_ceObjective`,
  `Papers.arxiv_2505_13416.contDiff_ceObjective`,
  `Papers.arxiv_2505_13416.isLayerwiseL0L1Smooth_ceObjective`
* `Papers.arxiv_2505_13416.ceNoiseMeasure`, `Papers.arxiv_2505_13416.ceSampleMeasure`,
  `Papers.arxiv_2505_13416.ceStochGrad`,
  `Papers.arxiv_2505_13416.isUnbiasedBoundedRelVar_ceStochGrad`
* `Papers.arxiv_2505_13416.forall_traj_stochAdaptive_part2_counterexample`,
  `Papers.arxiv_2505_13416.stochAdaptive_part2_counterexample`

## Source correspondence

* `arxiv.tex` (`arXiv:2505.13416v1`), lines 935–961 & 1074–1101.

## Formalization Notes

* Line 951 (and 1092) of `arXiv:2505.13416v1` omits `𝔼[·]` around `‖∇_i f(X^k)‖_{(i)⋆}` in Part 2
  of Theorem 7. This module constructs an explicit trajectory counterexample
  refuting both the pointwise and `P`-almost-sure unaveraged statements.
-/

public section

namespace Papers.arxiv_2505_13416

open MeasureTheory ProbabilityTheory Optimization Set
open scoped InnerProductSpace NNReal ENNReal

/-! ### 1. Two-Dimensional `ℓ₁` Layer Norm and `ℓ_∞` Dual Norm -/

section LayerNormSetup

/-- Primal `ℓ₁` seminorm `‖z‖₁ = |z 0| + |z 1|` on `EuclideanSpace ℝ (Fin 2)`. -/
def l1Seminorm2 : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun z := |z 0| + |z 1|
  map_zero' := by simp
  add_le' x y := by
    simp only [PiLp.add_apply]
    linarith [abs_add_le (x 0) (y 0), abs_add_le (x 1) (y 1)]
  neg' x := by simp
  smul' r x := by simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]; ring

@[simp, grind =]
lemma l1Seminorm2_apply (z : EuclideanSpace ℝ (Fin 2)) : l1Seminorm2 z = |z 0| + |z 1| := by
  rfl

/-- Definiteness of `l1Seminorm2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isDefinite_l1Seminorm2 : l1Seminorm2.IsDefinite := by
  rw [Seminorm.isDefinite_iff]
  intro z hz
  rw [l1Seminorm2_apply] at hz
  have h0 : |z 0| = 0 := by linarith [abs_nonneg (z 0), abs_nonneg (z 1)]
  have h1 : |z 1| = 0 := by linarith [abs_nonneg (z 0), abs_nonneg (z 1)]
  ext i; fin_cases i <;> [exact abs_eq_zero.mp h0; exact abs_eq_zero.mp h1]

/-- Exact dual-norm formula `dualNorm l1Seminorm2 g = max |g 0| |g 1|`. -/
@[simp]
theorem dualNorm_l1Seminorm2 (g : EuclideanSpace ℝ (Fin 2)) :
    dualNorm l1Seminorm2 g = max |g 0| |g 1| := by
  classical
  apply le_antisymm
  · rw [dualNorm_le_iff isDefinite_l1Seminorm2]
    intro z hz
    rw [mem_seminormBall_zero_iff, l1Seminorm2_apply] at hz
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    have h0 : z 0 * g 0 ≤ |g 0| * |z 0| := by
      rw [mul_comm (z 0) (g 0), ← abs_mul]; exact le_abs_self _
    have h1 : z 1 * g 1 ≤ |g 1| * |z 1| := by
      rw [mul_comm (z 1) (g 1), ← abs_mul]; exact le_abs_self _
    have hm0 : |g 0| * |z 0| ≤ max |g 0| |g 1| * |z 0| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have hm1 : |g 1| * |z 1| ≤ max |g 0| |g 1| * |z 1| :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    nlinarith [le_trans (abs_nonneg (g 0)) (le_max_left |g 0| |g 1|)]
  · have hcoord : ∀ j : Fin 2, |g j| ≤ dualNorm l1Seminorm2 g := fun j ↦ by
      let s : ℝ := if 0 ≤ g j then 1 else -1
      let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single j s)
      have hz : z ∈ seminormBall l1Seminorm2 0 1 := by
        rw [mem_seminormBall_zero_iff, l1Seminorm2_apply]
        fin_cases j <;> simp [z, s] <;> split_ifs <;> norm_num
      have hle := inner_le_dualNorm_of_mem_unitBall isDefinite_l1Seminorm2 g hz
      rw [PiLp.inner_apply, Finset.sum_eq_single j (fun k _ hk ↦ by simp [z, hk])
        (fun h ↦ absurd (Finset.mem_univ j) h)] at hle
      simp only [z, Pi.single_eq_same, RCLike.inner_apply, conj_trivial] at hle
      dsimp [s] at hle
      split_ifs at hle with hgj
      · rw [one_mul] at hle; rwa [abs_of_nonneg hgj]
      · rw [abs_of_neg (not_le.mp hgj)]; linarith
    exact max_le (hcoord 0) (hcoord 1)

end LayerNormSetup

/-! ### 2. Smooth Convex Single-Layer Objective -/

section ObjectiveSetup

/-- Smooth convex single-layer objective
`f(X) = (1 / 2) (X 0 0)^2 + (1 / 7) (√(1 + (X 0 1)^2) - 1)`. -/
noncomputable def ceObjective (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (1 / 2 : ℝ) * (X 0 0) ^ 2 + (1 / 7 : ℝ) * (Real.sqrt (1 + (X 0 1) ^ 2) - 1)

lemma ceObjective_def (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))) :
    ceObjective X =
      (1 / 2 : ℝ) * (X 0 0) ^ 2 + (1 / 7 : ℝ) * (Real.sqrt (1 + (X 0 1) ^ 2) - 1) := by
  rfl

@[simp, grind =]
lemma ceObjective_apply (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))) :
    ceObjective X =
      (1 / 2 : ℝ) * (X 0 0) ^ 2 + (1 / 7 : ℝ) * (Real.sqrt (1 + (X 0 1) ^ 2) - 1) := by
  rfl

/-- `ceObjective` is globally convex on `PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))`. -/
theorem convexOn_ceObjective : ConvexOn ℝ Set.univ ceObjective := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  simp only [ceObjective_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hx : (a * X 0 0 + b * Y 0 0) ^ 2 ≤ a * (X 0 0) ^ 2 + b * (Y 0 0) ^ 2 := by
    have hsq : 0 ≤ a * b * (X 0 0 - Y 0 0) ^ 2 := by positivity
    have hid : (a + b) * (a * (X 0 0) ^ 2 + b * (Y 0 0) ^ 2) - (a * X 0 0 + b * Y 0 0) ^ 2 =
        a * b * (X 0 0 - Y 0 0) ^ 2 := by ring
    rw [hab, one_mul] at hid; linarith
  have hy : Real.sqrt (1 + (a * X 0 1 + b * Y 0 1) ^ 2) ≤
      a * Real.sqrt (1 + (X 0 1) ^ 2) + b * Real.sqrt (1 + (Y 0 1) ^ 2) := by
    have hcs : 1 + X 0 1 * Y 0 1 ≤
        Real.sqrt (1 + (X 0 1) ^ 2) * Real.sqrt (1 + (Y 0 1) ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (X 0 1 - Y 0 1)])
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : Real.sqrt (1 + (X 0 1) ^ 2) ^ 2 = 1 + (X 0 1) ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (1 + (Y 0 1) ^ 2) ^ 2 = 1 + (Y 0 1) ^ 2 := Real.sq_sqrt (by positivity)
    have hpoly :
        (a * Real.sqrt (1 + (X 0 1) ^ 2) + b * Real.sqrt (1 + (Y 0 1) ^ 2)) ^ 2 -
          (1 + (a * X 0 1 + b * Y 0 1) ^ 2) =
          (a + b) ^ 2 - 1 + 2 * a * b *
            (Real.sqrt (1 + (X 0 1) ^ 2) * Real.sqrt (1 + (Y 0 1) ^ 2) - (1 + X 0 1 * Y 0 1)) +
            a ^ 2 * (Real.sqrt (1 + (X 0 1) ^ 2) ^ 2 - (1 + (X 0 1) ^ 2)) +
            b ^ 2 * (Real.sqrt (1 + (Y 0 1) ^ 2) ^ 2 - (1 + (Y 0 1) ^ 2)) := by ring
    rw [hab, h1, h2] at hpoly
    have hnonneg : 0 ≤ 2 * a * b *
        (Real.sqrt (1 + (X 0 1) ^ 2) * Real.sqrt (1 + (Y 0 1) ^ 2) - (1 + X 0 1 * Y 0 1)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hcs)
    linarith
  have hsub : a * (Real.sqrt (1 + (X 0 1) ^ 2) - 1) + b * (Real.sqrt (1 + (Y 0 1) ^ 2) - 1) =
      (a * Real.sqrt (1 + (X 0 1) ^ 2) + b * Real.sqrt (1 + (Y 0 1) ^ 2)) - 1 := by
    linear_combination -hab
  linarith

private noncomputable def ceCoord0 :
    PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).comp
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) 0)

private noncomputable def ceCoord1 :
    PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).comp
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) 0)

/-- `ceObjective` is `C^∞` smooth everywhere. -/
theorem contDiff_ceObjective : ContDiff ℝ (⊤ : ℕ∞) ceObjective := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun X ↦ (1 / 2 : ℝ) * (ceCoord0 X) ^ 2) :=
    contDiff_const.mul ((ceCoord0.contDiff).pow 2)
  have hrad : ContDiff ℝ (⊤ : ℕ∞) (fun X ↦ 1 + (ceCoord1 X) ^ 2) :=
    contDiff_const.add ((ceCoord1.contDiff).pow 2)
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun X ↦ (1 / 7 : ℝ) * (Real.sqrt (1 + (ceCoord1 X) ^ 2) - 1)) :=
    contDiff_const.mul ((ContDiff.sqrt hrad fun X ↦ by positivity).sub contDiff_const)
  have hf_eq : (fun X ↦ (1 / 2 : ℝ) * (ceCoord0 X) ^ 2) +
      (fun X ↦ (1 / 7 : ℝ) * (Real.sqrt (1 + (ceCoord1 X) ^ 2) - 1)) = ceObjective := by
    ext X; simp [ceObjective, ceCoord0, ceCoord1]
  rw [← hf_eq]; exact h0.add h1

/-- Exact Riesz gradient of `ceObjective`. -/
theorem hasGradientAt_ceObjective (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))) :
    HasGradientAt ceObjective
      (WithLp.toLp 2 ![WithLp.toLp 2 ![X 0 0, X 0 1 / (7 * Real.sqrt (1 + (X 0 1) ^ 2))]])
      X := by
  have h0 : HasFDerivAt (fun Z ↦ (1 / 2 : ℝ) * (ceCoord0 Z) ^ 2) (X 0 0 • ceCoord0) X := by
    have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (X 0 0) (ceCoord0 X) := by
      refine ((hasDerivAt_pow 2 (ceCoord0 X)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      simp [ceCoord0]
    exact hd.comp_hasFDerivAt X ceCoord0.hasFDerivAt
  have h1 : HasFDerivAt (fun Z ↦ (1 / 7 : ℝ) * (Real.sqrt (1 + (ceCoord1 Z) ^ 2) - 1))
      ((X 0 1 / (7 * Real.sqrt (1 + (X 0 1) ^ 2))) • ceCoord1) X := by
    have hinner : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * ceCoord1 X) (ceCoord1 X) :=
      ((hasDerivAt_pow 2 (ceCoord1 X)).const_add 1).congr_deriv (by ring)
    have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2))
        ((2 * ceCoord1 X) / (2 * Real.sqrt (1 + (ceCoord1 X) ^ 2))) (ceCoord1 X) :=
      HasDerivAt.sqrt hinner (by positivity)
    have hψ : HasDerivAt (fun y : ℝ ↦ (1 / 7 : ℝ) * (Real.sqrt (1 + y ^ 2) - 1))
        (X 0 1 / (7 * Real.sqrt (1 + (X 0 1) ^ 2))) (ceCoord1 X) := by
      refine ((hsqrt.sub_const 1).const_mul (1 / 7 : ℝ)).congr_deriv ?_
      have hpos : Real.sqrt (1 + (ceCoord1 X) ^ 2) ≠ 0 := by positivity
      simp only [ceCoord1, ContinuousLinearMap.comp_apply, PiLp.proj_apply] at hpos ⊢
      field_simp
    exact hψ.comp_hasFDerivAt X ceCoord1.hasFDerivAt
  have hf_eq : (fun Z ↦ (1 / 2 : ℝ) * (ceCoord0 Z) ^ 2) +
      (fun Z ↦ (1 / 7 : ℝ) * (Real.sqrt (1 + (ceCoord1 Z) ^ 2) - 1)) = ceObjective := by
    ext Z; simp [ceObjective, ceCoord0, ceCoord1]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf_eq ▸ h0.add h1).congr_fderiv ?_
  ext Z
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp [ceCoord0, ceCoord1, RCLike.inner_apply]; ring

/-- Exact layer-`0` gradient of `ceObjective`. -/
theorem layerGrad_ceObjective (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))) :
    layerGrad ceObjective X 0 =
      WithLp.toLp 2 ![X 0 0, X 0 1 / (7 * Real.sqrt (1 + (X 0 1) ^ 2))] := by
  rw [layerGrad_apply, (hasGradientAt_ceObjective X).gradient]; simp

/-- `ceObjective` is bounded below by `0`. -/
theorem bddBelow_range_ceObjective : BddBelow (Set.range ceObjective) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨X, rfl⟩
  rw [ceObjective_apply]
  have hsqrt : 1 ≤ Real.sqrt (1 + (X 0 1) ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (X 0 1)])
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * (X 0 0) ^ 2 by positivity]

/-- The global infimum of `ceObjective` is `0`. -/
@[simp]
theorem sInf_range_ceObjective : sInf (Set.range ceObjective) = 0 := by
  refine le_antisymm (csInf_le bddBelow_range_ceObjective ⟨0, by simp [ceObjective]⟩)
    (le_csInf (Set.range_nonempty ceObjective) ?_)
  rintro _ ⟨X, rfl⟩
  rw [ceObjective_apply]
  have hsqrt : 1 ≤ Real.sqrt (1 + (X 0 1) ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (X 0 1)])
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * (X 0 0) ^ 2 by positivity]

private lemma abs_div_sqrt_one_add_sq_sub_le (y₁ y₂ : ℝ) :
    |y₁ / Real.sqrt (1 + y₁ ^ 2) - y₂ / Real.sqrt (1 + y₂ ^ 2)| ≤ |y₁ - y₂| := by
  wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
  · rw [abs_sub_comm, abs_sub_comm y₁ y₂]; exact this y₂ y₁ (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · let φ : ℝ → ℝ := fun y ↦ y / Real.sqrt (1 + y ^ 2)
    let φ' : ℝ → ℝ := fun y ↦ 1 / ((1 + y ^ 2) * Real.sqrt (1 + y ^ 2))
    have hderiv : ∀ y : ℝ, HasDerivAt φ (φ' y) y := fun y ↦ by
      have hs : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2))
          (y / Real.sqrt (1 + y ^ 2)) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * y) y :=
          ((hasDerivAt_pow 2 y).const_add 1).congr_deriv (by ring)
        refine (HasDerivAt.sqrt h1 (by positivity)).congr_deriv ?_
        have hsq : Real.sqrt (1 + y ^ 2) ≠ 0 := by positivity
        field_simp
      refine ((hasDerivAt_id y).div hs (by positivity : Real.sqrt (1 + y ^ 2) ≠ 0)).congr_deriv ?_
      have hsq : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
      have hne : Real.sqrt (1 + y ^ 2) ≠ 0 := by positivity
      have hne2 : 1 + y ^ 2 ≠ 0 := by positivity
      dsimp [φ']
      calc
        (1 * Real.sqrt (1 + y ^ 2) - y * (y / Real.sqrt (1 + y ^ 2))) /
            Real.sqrt (1 + y ^ 2) ^ 2
            = (Real.sqrt (1 + y ^ 2) ^ 2 - y ^ 2) /
                (Real.sqrt (1 + y ^ 2) * Real.sqrt (1 + y ^ 2) ^ 2) := by field_simp
        _ = 1 / ((1 + y ^ 2) * Real.sqrt (1 + y ^ 2)) := by rw [hsq]; field_simp; ring
    have hcont : ContinuousOn φ (Icc y₁ y₂) :=
      fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont (fun y _ ↦ hderiv y)
    have hφ' : |φ' c| ≤ 1 := by
      have h1 : 1 ≤ 1 + c ^ 2 := by linarith [sq_nonneg c]
      have h2 : 1 ≤ Real.sqrt (1 + c ^ 2) := Real.one_le_sqrt.mpr h1
      have hpos : 0 < (1 + c ^ 2) * Real.sqrt (1 + c ^ 2) := by positivity
      dsimp [φ']
      rw [abs_of_nonneg (by positivity), one_div, inv_le_one_iff₀]
      right; nlinarith
    have hsub : φ y₂ - φ y₁ = φ' c * (y₂ - y₁) :=
      ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hc).symm
    change |φ y₁ - φ y₂| ≤ |y₁ - y₂|
    rw [abs_sub_comm, hsub, abs_mul, abs_sub_comm y₂ y₁]
    exact mul_le_of_le_one_left (abs_nonneg _) hφ'

/-- `ceObjective` satisfies Assumption 1 (`IsLayerwiseL0L1Smooth`) with `L⁰ = ![1]` and
`L¹ = ![1 / 1000]` under `l1Seminorm2`. -/
theorem isLayerwiseL0L1Smooth_ceObjective :
    IsLayerwiseL0L1Smooth (fun _ : Fin 1 ↦ l1Seminorm2) ![1] ![1 / 1000] ceObjective := by
  rw [isLayerwiseL0L1Smooth_def]
  refine ⟨fun X ↦ (hasGradientAt_ceObjective X).differentiableAt,
    fun i ↦ by fin_cases i; norm_num, fun i X Y ↦ ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  rw [layerGrad_ceObjective, layerGrad_ceObjective]
  simp only [dualNorm_l1Seminorm2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    l1Seminorm2_apply, Matrix.cons_val_fin_one]
  have hdiff1 : |X 0 1 / (7 * Real.sqrt (1 + (X 0 1) ^ 2)) -
      Y 0 1 / (7 * Real.sqrt (1 + (Y 0 1) ^ 2))| ≤ |X 0 1 - Y 0 1| := by
    have heq :
        X 0 1 / (7 * Real.sqrt (1 + (X 0 1) ^ 2)) -
          Y 0 1 / (7 * Real.sqrt (1 + (Y 0 1) ^ 2)) =
          (1 / 7 : ℝ) * (X 0 1 / Real.sqrt (1 + (X 0 1) ^ 2) -
            Y 0 1 / Real.sqrt (1 + (Y 0 1) ^ 2)) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 7)]
    linarith [abs_div_sqrt_one_add_sq_sub_le (X 0 1) (Y 0 1), abs_nonneg (X 0 1 - Y 0 1)]
  have hmax : max |X 0 0 - Y 0 0|
      |X 0 1 / (7 * Real.sqrt (1 + (X 0 1) ^ 2)) -
        Y 0 1 / (7 * Real.sqrt (1 + (Y 0 1) ^ 2))| ≤
      |X 0 0 - Y 0 0| + |X 0 1 - Y 0 1| :=
    max_le (le_add_of_nonneg_right (abs_nonneg _))
      (hdiff1.trans (le_add_of_nonneg_left (abs_nonneg _)))
  have hextra : 0 ≤ (1 / 1000 : ℝ) *
      max |X 0 0| |X 0 1 / (7 * Real.sqrt (1 + (X 0 1) ^ 2))| *
      (|X 0 0 - Y 0 0| + |X 0 1 - Y 0 1|) := by
    have : 0 ≤ max |X 0 0| |X 0 1 / (7 * Real.sqrt (1 + (X 0 1) ^ 2))| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    positivity
  linarith

end ObjectiveSetup

/-! ### 3. Stochastic Gradient and Uniform Bernoulli i.i.d. Space -/

section StochasticOracleSetup

/-- Uniform probability measure on `Bool` (`Measure.uniformOfFinset Finset.univ`). -/
noncomputable def ceNoiseMeasure : Measure Bool :=
  Measure.uniformOfFinset (Finset.univ : Finset Bool)

/-- Singleton evaluation of `ceNoiseMeasure`: every Boolean outcome has probability `1 / 2`. -/
@[simp]
theorem ceNoiseMeasure_singleton (b : Bool) : ceNoiseMeasure {b} = 1 / 2 := by
  rw [ceNoiseMeasure, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ b)]
  norm_num [Fintype.card_bool]

/-- `ceNoiseMeasure` is a probability measure. -/
theorem isProbabilityMeasure_ceNoiseMeasure : IsProbabilityMeasure ceNoiseMeasure := by
  refine ⟨?_⟩
  rw [ceNoiseMeasure, Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self]

/-- Explicit Dirac mixture form of `ceNoiseMeasure`. -/
theorem ceNoiseMeasure_eq_dirac :
    ceNoiseMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true := by
  rw [Measure.ext_iff_singleton]
  intro b; cases b <;> simp

/-- Infinite-product sample probability measure on `ℕ → Bool`. -/
noncomputable def ceSampleMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ ceNoiseMeasure)

/-- The coordinate process `ξ k ω = ω k` on `(ℕ → Bool, ceSampleMeasure)` is i.i.d. with common
law `ceNoiseMeasure`. -/
theorem isIIDSample_ceSampleMeasure :
    IsIIDSample (fun (k : ℕ) (ω : ℕ → Bool) ↦ ω k) ceNoiseMeasure ceSampleMeasure := by
  have : IsProbabilityMeasure ceNoiseMeasure := isProbabilityMeasure_ceNoiseMeasure
  exact isIIDSample_eval_infinitePi ceNoiseMeasure

/-- Zero-mean perturbation `δ(v)` applied to `v = ∇_0 f(X)` in `ceStochGrad`. -/
noncomputable def cePerturb (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  @ite _ ((1 / 9 : ℝ) * |v 0| ≤ |v 1|) (Classical.propDecidable _)
    (WithLp.toLp 2 ![-(4 / 9 : ℝ) * v 0,
      (4 / 9 : ℝ) * |v 0| * @ite _ (0 ≤ v 1) (Classical.propDecidable _) (1 : ℝ) (-1)])
    0

lemma cePerturb_of_le_nonneg {v : EuclideanSpace ℝ (Fin 2)}
    (h : (1 / 9 : ℝ) * |v 0| ≤ |v 1|) (hv1 : 0 ≤ v 1) :
    cePerturb v = WithLp.toLp 2 ![-(4 / 9 : ℝ) * v 0, (4 / 9 : ℝ) * |v 0|] := by
  classical
  dsimp [cePerturb]
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  ext j; fin_cases j <;> simp [hv1]

lemma cePerturb_of_le_neg {v : EuclideanSpace ℝ (Fin 2)}
    (h : (1 / 9 : ℝ) * |v 0| ≤ |v 1|) (hv1 : v 1 < 0) :
    cePerturb v = WithLp.toLp 2 ![-(4 / 9 : ℝ) * v 0, -(4 / 9 : ℝ) * |v 0|] := by
  classical
  dsimp [cePerturb]
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  ext j; fin_cases j <;> simp [not_le.mpr hv1]

lemma cePerturb_of_lt {v : EuclideanSpace ℝ (Fin 2)}
    (h : |v 1| < (1 / 9 : ℝ) * |v 0|) : cePerturb v = 0 := by
  classical
  dsimp [cePerturb]
  exact ite_eq_right_iff.mpr (fun hn ↦ absurd hn (not_le.mpr h))

/-- Stochastic gradient estimator `g_stoch b X = ∇ f(X) + (±1) • δ(∇_0 f(X))`. -/
noncomputable def ceStochGrad (b : Bool)
    (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))) :
    PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) :=
  let v := layerGrad ceObjective X 0
  WithLp.toLp 2 fun _ : Fin 1 ↦ v + (if b then (1 : ℝ) else -1) • cePerturb v

lemma ceStochGrad_def (b : Bool) (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))) :
    ceStochGrad b X =
      let v := layerGrad ceObjective X 0
      WithLp.toLp 2 fun _ : Fin 1 ↦ v + (if b then (1 : ℝ) else -1) • cePerturb v := by
  rfl

@[simp, grind =]
lemma ceStochGrad_apply (b : Bool) (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)))
    (i : Fin 1) :
    ceStochGrad b X i =
      layerGrad ceObjective X 0 +
        (if b then (1 : ℝ) else -1) • cePerturb (layerGrad ceObjective X 0) := by
  rfl

/-- Joint measurability of `Function.uncurry ceStochGrad : Bool × S → S`. -/
theorem measurable_ceStochGrad : Measurable (Function.uncurry ceStochGrad) := by
  classical
  have hlayer : Measurable (fun X ↦ layerGrad ceObjective X 0) :=
    (isLayerwiseL0L1Smooth_ceObjective.continuous_layerGrad
      (fun _ ↦ isDefinite_l1Seminorm2) 0).measurable
  have hpert : Measurable cePerturb := by
    have hv0 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous.measurable
    have hv1 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous.measurable
    have hv0_abs : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ |v 0|) :=
      continuous_abs.measurable.comp hv0
    have hv1_abs : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ |v 1|) :=
      continuous_abs.measurable.comp hv1
    have hcond : MeasurableSet {v : EuclideanSpace ℝ (Fin 2) | (1 / 9 : ℝ) * |v 0| ≤ |v 1|} :=
      measurableSet_le (measurable_const.mul hv0_abs) hv1_abs
    have hsgn : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ if 0 ≤ v 1 then (1 : ℝ) else -1) :=
      Measurable.ite (measurableSet_le measurable_const hv1) measurable_const measurable_const
    have hbranch : Measurable fun v : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![-(4 / 9 : ℝ) * v 0,
          (4 / 9 : ℝ) * |v 0| * (if 0 ≤ v 1 then 1 else -1)] := by
      refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun j ↦ ?_)
      fin_cases j
      · exact measurable_const.mul hv0
      · exact (measurable_const.mul hv0_abs).mul hsgn
    have heq_p : cePerturb = fun v ↦ if (1 / 9 : ℝ) * |v 0| ≤ |v 1| then
        WithLp.toLp 2 ![-(4 / 9 : ℝ) * v 0, (4 / 9 : ℝ) * |v 0| * (if 0 ≤ v 1 then 1 else -1)]
        else 0 := by ext v j; rfl
    rw [heq_p]; exact Measurable.ite hcond hbranch measurable_const
  have hfst_b : Measurable (fun p : Bool × PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) ↦
      if p.1 then (1 : ℝ) else -1) :=
    (measurable_from_top (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp measurable_fst
  have hv : Measurable (fun p : Bool × PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) ↦
      layerGrad ceObjective p.2 0) := hlayer.comp measurable_snd
  have heq : Function.uncurry ceStochGrad =
      fun p : Bool × PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦
          layerGrad ceObjective p.2 0 + (if p.1 then (1 : ℝ) else -1) •
            cePerturb (layerGrad ceObjective p.2 0) := by ext ⟨b, X⟩ i j; rfl
  rw [heq]
  exact (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun _ ↦ hv.add (hfst_b.smul (hpert.comp hv)))

/-- `ceStochGrad` satisfies Assumption 4 (`IsUnbiasedBoundedRelVar`) with `ζ = 4 / 5` globally
under `l1Seminorm2` and `ceNoiseMeasure`. -/
theorem isUnbiasedBoundedRelVar_ceStochGrad :
    IsUnbiasedBoundedRelVar (fun _ : Fin 1 ↦ l1Seminorm2) ceNoiseMeasure ceObjective
      ceStochGrad (4 / 5) := by
  have : IsProbabilityMeasure ceNoiseMeasure := isProbabilityMeasure_ceNoiseMeasure
  rw [isUnbiasedBoundedRelVar_def]
  refine ⟨measurable_ceStochGrad, by norm_num, by norm_num, fun X ↦ ⟨Integrable.of_finite, ?_⟩,
    fun X ↦ Filter.Eventually.of_forall fun b i ↦ ?_⟩
  · have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    rw [ceNoiseMeasure_eq_dirac, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ceStochGrad_apply, ite_true,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, ← layerGrad_apply]
    norm_num; ring
  · have hi : i = 0 := Subsingleton.elim i 0; subst hi
    set v := layerGrad ceObjective X 0
    rw [ceStochGrad_apply]
    change dualNorm l1Seminorm2 (v + (if b then (1 : ℝ) else -1) • cePerturb v - v) ≤
      (4 / 5 : ℝ) * dualNorm l1Seminorm2 (v + (if b then (1 : ℝ) else -1) • cePerturb v)
    rw [add_sub_cancel_left]
    by_cases hcond : (1 / 9 : ℝ) * |v 0| ≤ |v 1|
    · have hpert0 : cePerturb v 0 = -(4 / 9 : ℝ) * v 0 := by
        by_cases hv1 : 0 ≤ v 1
        · rw [cePerturb_of_le_nonneg hcond hv1]; simp
        · rw [cePerturb_of_le_neg hcond (lt_of_not_ge hv1)]; simp
      have hpert1 : cePerturb v 1 = (4 / 9 : ℝ) * |v 0| * (if 0 ≤ v 1 then 1 else -1) := by
        by_cases hv1 : 0 ≤ v 1
        · rw [cePerturb_of_le_nonneg hcond hv1]; simp [hv1]
        · rw [cePerturb_of_le_neg hcond (lt_of_not_ge hv1)]; simp [hv1]
      let sgn : ℝ := if b then 1 else -1
      have hl0 : |sgn * (-(4 / 9 : ℝ) * v 0)| = (4 / 9 : ℝ) * |v 0| := by
        rw [abs_mul, abs_mul]; dsimp [sgn]; split_ifs <;> norm_num
      have hl1 : |sgn * ((4 / 9 : ℝ) * |v 0| * (if 0 ≤ v 1 then 1 else -1))| =
          (4 / 9 : ℝ) * |v 0| := by
        rw [abs_mul, abs_mul, abs_mul]; dsimp [sgn]; split_ifs <;> norm_num [abs_abs]
      rw [dualNorm_l1Seminorm2, dualNorm_l1Seminorm2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpert0, hpert1]
      change max |sgn * (-(4 / 9 : ℝ) * v 0)|
          |sgn * ((4 / 9 : ℝ) * |v 0| * (if 0 ≤ v 1 then 1 else -1))| ≤
        (4 / 5 : ℝ) * max |v 0 + sgn * (-(4 / 9 : ℝ) * v 0)|
          |v 1 + sgn * ((4 / 9 : ℝ) * |v 0| * (if 0 ≤ v 1 then 1 else -1))|
      rw [hl0, hl1, max_self]
      cases b
      · have hsgn : sgn = -1 := rfl
        have hr0 : |v 0 + sgn * (-(4 / 9 : ℝ) * v 0)| = (13 / 9 : ℝ) * |v 0| := by
          rw [hsgn, show v 0 + (-1 : ℝ) * (-(4 / 9 : ℝ) * v 0) = (13 / 9 : ℝ) * v 0 by ring,
            abs_mul, abs_of_nonneg (by norm_num)]
        rw [hr0]
        exact (by linarith [abs_nonneg (v 0)] :
          (4 / 9 : ℝ) * |v 0| ≤ (4 / 5 : ℝ) * ((13 / 9 : ℝ) * |v 0|)).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      · have hsgn : sgn = 1 := rfl
        have hr1 : |v 1 + sgn * ((4 / 9 : ℝ) * |v 0| * (if 0 ≤ v 1 then 1 else -1))| =
            |v 1| + (4 / 9 : ℝ) * |v 0| := by
          rw [hsgn]
          split_ifs with hv1
          · rw [abs_of_nonneg hv1, abs_of_nonneg (by positivity)]; ring
          · rw [abs_of_nonpos (not_le.mp hv1).le,
              show v 1 + 1 * ((4 / 9 : ℝ) * |v 0| * -1) = -(-v 1 + (4 / 9 : ℝ) * |v 0|) by ring,
              abs_neg, abs_of_nonneg (by linarith [abs_nonneg (v 0)])]
        rw [hr1]
        exact (by linarith [hcond, abs_nonneg (v 0)] :
          (4 / 9 : ℝ) * |v 0| ≤ (4 / 5 : ℝ) * (|v 1| + (4 / 9 : ℝ) * |v 0|)).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    · rw [cePerturb_of_lt (not_le.mp hcond), smul_zero, dualNorm_zero]
      exact mul_nonneg (by norm_num) (dualNorm_nonneg l1Seminorm2 isDefinite_l1Seminorm2 _)

end StochasticOracleSetup

/-! ### 4. Failure of Expectation-Free Part 2 on `X⁰ = (1, 200)` -/

section CounterexampleProof

/-- Initial point `X⁰ = (1, 200)` in `PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def ceX0 : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![WithLp.toLp 2 ![1, 200]]

lemma ceX0_def : ceX0 = WithLp.toLp 2 ![WithLp.toLp 2 ![1, 200]] := by rfl
@[simp] lemma ceX0_apply_zero_zero : ceX0 0 0 = 1 := by rfl
@[simp] lemma ceX0_apply_zero_one : ceX0 0 1 = 200 := by rfl

/-- Exact evaluation and bounds on `Δ⁰ = initSuboptimality ceObjective ceX0`. -/
theorem initSuboptimality_ceX0_bounds :
    initSuboptimality ceObjective ceX0 = 1 / 2 + (1 / 7 : ℝ) * (Real.sqrt 40001 - 1) ∧
      0 < initSuboptimality ceObjective ceX0 ∧
      initSuboptimality ceObjective ceX0 < 407 / 14 := by
  have heq :
      initSuboptimality ceObjective ceX0 = 1 / 2 + (1 / 7 : ℝ) * (Real.sqrt 40001 - 1) := by
    rw [initSuboptimality_def, sInf_range_ceObjective, sub_zero, ceObjective_apply,
      ceX0_apply_zero_zero, ceX0_apply_zero_one]; norm_num
  have hsqrt_ge : 1 ≤ Real.sqrt 40001 := Real.one_le_sqrt.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 40001 < 201 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  exact ⟨heq, by linarith, by linarith⟩

/-- Harmonic-mean inverse smoothness weight `hmInv` for `L¹ = ![1 / 1000]` on `Fin 1`. -/
noncomputable def ceHmInv : ℝ :=
  (Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ j : Fin 1, ((![1 / 1000] : Fin 1 → ℝ) j)⁻¹

/-- Iteration count `K₂` of Theorem 7 Part 2 at `L⁰ = ![1]`, `L¹ = ![1 / 1000]`, `ζ = 4 / 5`,
`ε = 99 / 100`, and `X⁰ = (1, 200)`. -/
noncomputable def ceK2 : ℕ :=
  Nat.ceil
    (2 * initSuboptimality ceObjective ceX0 *
        (∑ i : Fin 1, (![1] : Fin 1 → ℝ) i / (![1 / 1000] : Fin 1 → ℝ) i ^ 2) /
        ((1 - (4 / 5 : ℝ)) ^ 2 * (99 / 100 : ℝ) ^ 2 * ceHmInv ^ 2) +
      2 * initSuboptimality ceObjective ceX0 * (1 + (4 / 5 : ℝ)) /
        ((1 - (4 / 5 : ℝ)) ^ 2 * (99 / 100 : ℝ) * ceHmInv))

lemma ceHmInv_eq : ceHmInv = 1000 := by
  rw [ceHmInv]; simp

/-- Explicit bounds `1 ≤ ceK2 ≤ 1540` for `ceK2`. -/
theorem ce_K2_bounds : 1 ≤ ceK2 ∧ ceK2 ≤ 1540 := by
  have hΔ := initSuboptimality_ceX0_bounds
  have hsum : ∑ i : Fin 1, (![1] : Fin 1 → ℝ) i / (![1 / 1000] : Fin 1 → ℝ) i ^ 2 = 1000000 := by
    simp; norm_num
  have hexpr :
      2 * initSuboptimality ceObjective ceX0 *
          (∑ i : Fin 1, (![1] : Fin 1 → ℝ) i / (![1 / 1000] : Fin 1 → ℝ) i ^ 2) /
          ((1 - (4 / 5 : ℝ)) ^ 2 * (99 / 100 : ℝ) ^ 2 * ceHmInv ^ 2) +
        2 * initSuboptimality ceObjective ceX0 * (1 + (4 / 5 : ℝ)) /
          ((1 - (4 / 5 : ℝ)) ^ 2 * (99 / 100 : ℝ) * ceHmInv) =
        initSuboptimality ceObjective ceX0 * (500891 / 9801 : ℝ) := by
    rw [ceHmInv_eq, hsum]; ring
  rw [ceK2]
  exact ⟨Nat.ceil_pos.mpr (by rw [hexpr]; positivity [hΔ.2.1]),
    Nat.ceil_le.mpr (by rw [hexpr]; linarith [hΔ.2.2])⟩

/-- Positive-probability event on `ℕ → Bool` where the first `r` coordinates equal `true`. -/
def ceAllTruePrefix (r : ℕ) : Set (ℕ → Bool) :=
  ⋂ k < r, (fun ω : ℕ → Bool ↦ ω k) ⁻¹' {true}

lemma ceAllTruePrefix_def (r : ℕ) :
    ceAllTruePrefix r = ⋂ k < r, (fun ω : ℕ → Bool ↦ ω k) ⁻¹' {true} := by
  rfl

theorem mem_ceAllTruePrefix_iff {r : ℕ} {ω : ℕ → Bool} :
    ω ∈ ceAllTruePrefix r ↔ ∀ k < r, ω k = true := by
  simp [ceAllTruePrefix_def]

/-- Exact probability `(1 / 2) ^ r > 0` of `ceAllTruePrefix r` under `ceSampleMeasure`. -/
theorem ceSampleMeasure_ceAllTruePrefix (r : ℕ) :
    ceSampleMeasure (ceAllTruePrefix r) = (1 / 2 : ℝ≥0∞) ^ r := by
  rw [ceAllTruePrefix_def,
    isIIDSample_ceSampleMeasure.measure_iInter_preimage_eq (measurableSet_singleton true) r,
    ceNoiseMeasure_singleton true]

theorem ceSampleMeasure_ceAllTruePrefix_pos (r : ℕ) :
    0 < ceSampleMeasure (ceAllTruePrefix r) := by
  rw [ceSampleMeasure_ceAllTruePrefix]; exact ENNReal.pow_pos (by norm_num) r

private lemma ce_single_step_preserve
    {X M : ℕ → (ℕ → Bool) → PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))}
    {M_init : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))}
    (hX : IsStochGluonTrajectory (fun _ : Fin 1 ↦ l1Seminorm2) (fun k ω ↦ ω k) ceStochGrad
      (fun _ ↦ 0)
      (fun k ω i ↦ stochAdaptiveStepsize (fun _ : Fin 1 ↦ l1Seminorm2) ![1] ![1 / 1000] (4 / 5)
        (ceStochGrad (ω k) (X k ω)) i)
      ceX0 M_init X M)
    {k : ℕ} {ω : ℕ → Bool} (hω : ω k = true)
    (hx0 : X k ω 0 0 = 1) (hx1 : 10 ≤ X k ω 0 1) :
    X (k + 1) ω 0 0 = 1 ∧ X k ω 0 1 - 3 / 25 ≤ X (k + 1) ω 0 1 := by
  set y : ℝ := X k ω 0 1
  set v : EuclideanSpace ℝ (Fin 2) := layerGrad ceObjective (X k ω) 0
  have hv_eq : v = WithLp.toLp 2 ![X k ω 0 0, y / (7 * Real.sqrt (1 + y ^ 2))] :=
    layerGrad_ceObjective (X k ω)
  have hv0 : v 0 = 1 := by rw [hv_eq, hx0]; simp
  have hv1 : v 1 = y / (7 * Real.sqrt (1 + y ^ 2)) := by rw [hv_eq]; simp
  have hsqrt_pos : 0 < Real.sqrt (1 + y ^ 2) := by positivity
  have hy_pos : 0 < y := by linarith
  have hv1_gt : (1 / 8 : ℝ) < v 1 := by
    rw [hv1, lt_div_iff₀ (by positivity)]
    have hsq_lt : (7 * Real.sqrt (1 + y ^ 2)) ^ 2 < (8 * y) ^ 2 := by
      have hsq : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (y - 10)]
    have hnonneg : 0 ≤ 7 * Real.sqrt (1 + y ^ 2) := by positivity
    nlinarith
  have hv1_lt : v 1 < 1 / 7 := by
    rw [hv1, div_lt_iff₀ (by positivity)]
    linarith [Real.lt_sqrt_of_sq_lt (by linarith : y ^ 2 < 1 + y ^ 2)]
  have hcond : (1 / 9 : ℝ) * |v 0| ≤ |v 1| := by
    rw [hv0, abs_one, abs_of_pos (by linarith)]; linarith
  have hpert : cePerturb v = WithLp.toLp 2 ![-(4 / 9 : ℝ), 4 / 9] := by
    rw [cePerturb_of_le_nonneg hcond (by linarith), hv0, abs_one]
    ext j; fin_cases j <;> simp
  set g : EuclideanSpace ℝ (Fin 2) := ceStochGrad true (X k ω) 0
  have hg0 : g 0 = 5 / 9 := by
    dsimp [g, v]; rw [ceStochGrad_apply]
    change v 0 + (1 : ℝ) * cePerturb v 0 = 5 / 9
    rw [hv0, hpert]; norm_num
  have hg1 : g 1 = v 1 + 4 / 9 := by
    dsimp [g, v]; rw [ceStochGrad_apply]
    change v 1 + (1 : ℝ) * cePerturb v 1 = v 1 + 4 / 9
    rw [hpert]; simp
  have hg1_gt : (5 / 9 : ℝ) < g 1 := by linarith
  have hg1_lt : g 1 < 3 / 5 := by linarith
  have hdual : dualNorm l1Seminorm2 g = g 1 := by
    rw [dualNorm_l1Seminorm2, hg0, abs_of_nonneg (by norm_num), abs_of_pos (by linarith)]
    exact max_eq_right (by linarith)
  set t : ℝ := stochAdaptiveStepsize (fun _ : Fin 1 ↦ l1Seminorm2) ![1] ![1 / 1000] (4 / 5)
    (ceStochGrad (ω k) (X k ω)) 0
  have ht_nn : 0 ≤ t := (hX.2.2.2.2 k ω 0).1
  have ht_le : t ≤ 3 / 25 := by
    dsimp [t]; rw [stochAdaptiveStepsize_def, hω]
    change ((1 - (4 / 5 : ℝ)) * dualNorm l1Seminorm2 g) /
        (1 + (1 + (4 / 5 : ℝ)) * (1 / 1000 : ℝ) * dualNorm l1Seminorm2 g) ≤ 3 / 25
    rw [hdual]
    have hden : 1 ≤ 1 + (1 + (4 / 5 : ℝ)) * (1 / 1000 : ℝ) * g 1 := by linarith
    exact (div_le_div_of_nonneg_left (by linarith) zero_lt_one hden).trans (by linarith)
  have hmom : M k ω 0 = g := by
    cases k with
    | zero => simpa [g, hω] using hX.2.2.1 ω 0
    | succ k => simpa [g, hω] using hX.2.2.2.1 k ω 0
  have hlmo : IsLinearMinOracle (seminormBall l1Seminorm2 (X k ω 0) t) g (X (k + 1) ω 0) := by
    simpa [hmom, t] using (hX.2.2.2.2 k ω 0).2
  let w : EuclideanSpace ℝ (Fin 2) := X k ω 0 - t • WithLp.toLp 2 ![0, 1]
  have hw_mem : w ∈ seminormBall l1Seminorm2 (X k ω 0) t := by
    rw [mem_seminormBall_iff, l1Seminorm2_apply]; simp [w, abs_of_nonneg ht_nn]
  have hopt : ⟪g, X (k + 1) ω 0⟫_ℝ ≤ ⟪g, w⟫_ℝ := hlmo.2 w hw_mem
  have hinner_diff : ⟪g, X (k + 1) ω 0 - X k ω 0⟫_ℝ ≤ -t * g 1 := by
    have hle : ⟪g, X (k + 1) ω 0 - X k ω 0⟫_ℝ ≤ ⟪g, w - X k ω 0⟫_ℝ := by
      rw [inner_sub_right, inner_sub_right]; linarith
    have hrhs : ⟪g, w - X k ω 0⟫_ℝ = -t * g 1 := by
      rw [show w - X k ω 0 = -(t • WithLp.toLp 2 ![0, 1]) by simp [w],
        inner_neg_right, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
      simp [RCLike.inner_apply]
    exact hle.trans_eq hrhs
  set dx : ℝ := X (k + 1) ω 0 0 - X k ω 0 0
  set dy : ℝ := X (k + 1) ω 0 1 - X k ω 0 1
  have hball : |dx| + |dy| ≤ t := by simpa [dx, dy] using mem_seminormBall_iff.mp hlmo.mem
  have hinner_eq : ⟪g, X (k + 1) ω 0 - X k ω 0⟫_ℝ = (5 / 9 : ℝ) * dx + g 1 * dy := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [dx, dy, hg0, RCLike.inner_apply]; ring
  have hlb0 : -(5 / 9 : ℝ) * |dx| ≤ (5 / 9 : ℝ) * dx := by nlinarith [neg_abs_le dx]
  have hlb1 : -(g 1) * |dy| ≤ g 1 * dy := by nlinarith [neg_abs_le dy]
  have hub : (5 / 9 : ℝ) * dx + g 1 * dy ≤ -(g 1 * |dx|) - g 1 * |dy| := by
    have hmul : -t * g 1 ≤ -(|dx| + |dy|) * g 1 := by nlinarith
    linarith
  have hzero : (g 1 - 5 / 9) * |dx| = 0 :=
    le_antisymm (by linarith) (mul_nonneg (by linarith) (abs_nonneg dx))
  have hdx0 : |dx| = 0 := (mul_eq_zero.mp hzero).resolve_left (by linarith)
  have hdx_eq : X (k + 1) ω 0 0 = 1 := by
    have : dx = 0 := abs_eq_zero.mp hdx0
    linarith [show dx = X (k + 1) ω 0 0 - X k ω 0 0 from rfl]
  have hdy_ge : X k ω 0 1 - 3 / 25 ≤ X (k + 1) ω 0 1 := by
    have : -dy ≤ |dy| := neg_le_abs dy
    have : |dy| ≤ 3 / 25 := by linarith [abs_nonneg dx]
    linarith [show dy = X (k + 1) ω 0 1 - X k ω 0 1 from rfl]
  exact ⟨hdx_eq, hdy_ge⟩

/-- Trajectory invariant on `ceAllTruePrefix r` (`r ≤ 1540`): every step `k ≤ r` stays at
`X k ω 0 0 = 1` with `200 - (k : ℝ) * (3 / 25) ≤ X k ω 0 1`. -/
theorem ce_traj_invariant_on_allTruePrefix
    {X M : ℕ → (ℕ → Bool) → PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))}
    {M_init : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))}
    (hX : IsStochGluonTrajectory (fun _ : Fin 1 ↦ l1Seminorm2) (fun k ω ↦ ω k) ceStochGrad
      (fun _ ↦ 0)
      (fun k ω i ↦ stochAdaptiveStepsize (fun _ : Fin 1 ↦ l1Seminorm2) ![1] ![1 / 1000] (4 / 5)
        (ceStochGrad (ω k) (X k ω)) i)
      ceX0 M_init X M)
    {r : ℕ} (hr : r ≤ 1540) {ω : ℕ → Bool} (hω : ω ∈ ceAllTruePrefix r) :
    ∀ k ≤ r, X k ω 0 0 = 1 ∧ 200 - (k : ℝ) * (3 / 25) ≤ X k ω 0 1 := by
  intro k hk
  induction k with
  | zero => rw [hX.1 ω]; simp
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih (Nat.le_of_succ_le hk)
    have hk_le : (k : ℝ) ≤ 1540 := by exact_mod_cast (Nat.le_trans (Nat.le_of_succ_le hk) hr)
    have hstep := ce_single_step_preserve hX ((mem_ceAllTruePrefix_iff.mp hω) k hk) ih0
      (by linarith)
    refine ⟨hstep.1, ?_⟩; push_cast; linarith

/-- **Universal trajectory counterexample to expectation-free Part 2 of Theorem 7 (`Errata 3`)**:
for ANY `IsStochGluonTrajectory` on `ceObjective` (`p = 1`, `L⁰ = ![1]`, `L¹ = ![1 / 1000]`,
`ζ = 4 / 5`, `X⁰ = (1, 200)`, `ε = 99 / 100`), both the pointwise and `P`-almost-sure unaveraged
Part 2 conclusions fail over `k < max 1 ceK2`. -/
theorem forall_traj_stochAdaptive_part2_counterexample
    {X M : ℕ → (ℕ → Bool) → PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))}
    {M_init : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))}
    (hX : IsStochGluonTrajectory (fun _ : Fin 1 ↦ l1Seminorm2) (fun k ω ↦ ω k) ceStochGrad
      (fun _ ↦ 0)
      (fun k ω i ↦ stochAdaptiveStepsize (fun _ : Fin 1 ↦ l1Seminorm2) ![1] ![1 / 1000] (4 / 5)
        (ceStochGrad (ω k) (X k ω)) i)
      ceX0 M_init X M) :
    (∃ ω : ℕ → Bool, ∀ k < max 1 ceK2,
      (99 / 100 : ℝ) < dualNorm l1Seminorm2 (layerGrad ceObjective (X k ω) 0) ∧
      (99 / 100 : ℝ) < ∑ i : Fin 1, (((![1 / 1000] : Fin 1 → ℝ) i)⁻¹ / ceHmInv) *
        dualNorm l1Seminorm2 (layerGrad ceObjective (X k ω) i)) ∧
    ¬ (∀ᵐ ω ∂ceSampleMeasure, ∃ k < max 1 ceK2,
      dualNorm l1Seminorm2 (layerGrad ceObjective (X k ω) 0) ≤ (99 / 100 : ℝ)) ∧
    ¬ (∀ᵐ ω ∂ceSampleMeasure, ∃ k < max 1 ceK2,
      ∑ i : Fin 1, (((![1 / 1000] : Fin 1 → ℝ) i)⁻¹ / ceHmInv) *
        dualNorm l1Seminorm2 (layerGrad ceObjective (X k ω) i) ≤ (99 / 100 : ℝ)) := by
  have hK2 := ce_K2_bounds
  have hK2_max : max 1 ceK2 = ceK2 := max_eq_right hK2.1
  have hfail_on : ∀ ω ∈ ceAllTruePrefix ceK2, ∀ k < max 1 ceK2,
      (99 / 100 : ℝ) < dualNorm l1Seminorm2 (layerGrad ceObjective (X k ω) 0) ∧
      (99 / 100 : ℝ) < ∑ i : Fin 1, (((![1 / 1000] : Fin 1 → ℝ) i)⁻¹ / ceHmInv) *
        dualNorm l1Seminorm2 (layerGrad ceObjective (X k ω) i) := by
    intro ω hω k hk
    have hinv := ce_traj_invariant_on_allTruePrefix hX hK2.2 hω k (lt_of_lt_of_eq hk hK2_max).le
    have hdual : 1 ≤ dualNorm l1Seminorm2 (layerGrad ceObjective (X k ω) 0) := by
      rw [layerGrad_ceObjective, dualNorm_l1Seminorm2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        hinv.1, abs_one]
      exact le_max_left _ _
    have hsum :
        (∑ i : Fin 1, (((![1 / 1000] : Fin 1 → ℝ) i)⁻¹ / ceHmInv) *
            dualNorm l1Seminorm2 (layerGrad ceObjective (X k ω) i)) =
          dualNorm l1Seminorm2 (layerGrad ceObjective (X k ω) 0) := by
      rw [Fin.sum_univ_one]; simp [ceHmInv_eq]
    exact ⟨by linarith, by rw [hsum]; linarith⟩
  have hpos : 0 < ceSampleMeasure (ceAllTruePrefix ceK2) :=
    ceSampleMeasure_ceAllTruePrefix_pos ceK2
  have hne : (ceAllTruePrefix ceK2).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨ω₀, hω₀⟩ := hne
  refine ⟨⟨ω₀, hfail_on ω₀ hω₀⟩, ?_, ?_⟩
  · intro hae; rw [ae_iff] at hae
    have hsub : ceAllTruePrefix ceK2 ⊆
        {ω : ℕ → Bool | ¬ ∃ k < max 1 ceK2,
          dualNorm l1Seminorm2 (layerGrad ceObjective (X k ω) 0) ≤ (99 / 100 : ℝ)} :=
      fun ω hω ⟨k, hk, hle⟩ ↦ by linarith [(hfail_on ω hω k hk).1]
    have hle0 := measure_mono (μ := ceSampleMeasure) hsub
    rw [hae, nonpos_iff_eq_zero] at hle0; exact hpos.ne' hle0
  · intro hae; rw [ae_iff] at hae
    have hsub : ceAllTruePrefix ceK2 ⊆
        {ω : ℕ → Bool | ¬ ∃ k < max 1 ceK2,
          ∑ i : Fin 1, (((![1 / 1000] : Fin 1 → ℝ) i)⁻¹ / ceHmInv) *
            dualNorm l1Seminorm2 (layerGrad ceObjective (X k ω) i) ≤ (99 / 100 : ℝ)} :=
      fun ω hω ⟨k, hk, hle⟩ ↦ by linarith [(hfail_on ω hω k hk).2]
    have hle0 := measure_mono (μ := ceSampleMeasure) hsub
    rw [hae, nonpos_iff_eq_zero] at hle0; exact hpos.ne' hle0

/-- **Complete Errata 3 counterexample on `stochGluonIter` with `canonicalUnitBallLMO`**:
exhibits a smooth (`C^∞`) convex objective (`p = 1`), definite `ℓ₁` layer norm, positive
`L⁰ = ![1]`, `L¹ = ![1 / 1000]`, i.i.d. uniform Bernoulli noise (`ζ = 4 / 5`), and the canonical
adaptive `stochGluonIter` trajectory satisfying every standing assumption of Theorem 7 Part 2
while violating the unaveraged Part 2 inequality both pointwise and `P`-almost surely. -/
theorem stochAdaptive_part2_counterexample :
    let N : Fin 1 → Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ l1Seminorm2
    let lmo : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ canonicalUnitBallLMO l1Seminorm2 isDefinite_l1Seminorm2
    let L0 : Fin 1 → ℝ := ![1]
    let L1 : Fin 1 → ℝ := ![1 / 1000]
    let ζ : ℝ := 4 / 5
    let ε : ℝ := 99 / 100
    let ξ : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
    let X := stochGluonIter lmo ξ ceStochGrad (fun _ ↦ 0)
      (fun _ _ _ g i ↦ stochAdaptiveStepsize N L0 L1 ζ g i) ceX0 ceX0
    let M := stochGluonMom lmo ξ ceStochGrad (fun _ ↦ 0)
      (fun _ _ _ g i ↦ stochAdaptiveStepsize N L0 L1 ζ g i) ceX0 ceX0
    let hmInv := (Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ j : Fin 1, (L1 j)⁻¹
    let K₂ := Nat.ceil
      (2 * initSuboptimality ceObjective ceX0 * (∑ i : Fin 1, L0 i / L1 i ^ 2) /
          ((1 - ζ) ^ 2 * ε ^ 2 * hmInv ^ 2) +
        2 * initSuboptimality ceObjective ceX0 * (1 + ζ) / ((1 - ζ) ^ 2 * ε * hmInv))
    (∀ i, (N i).IsDefinite) ∧ ConvexOn ℝ Set.univ ceObjective ∧
      ContDiff ℝ (⊤ : ℕ∞) ceObjective ∧ IsLayerwiseL0L1Smooth N L0 L1 ceObjective ∧
      BddBelow (Set.range ceObjective) ∧ 0 < initSuboptimality ceObjective ceX0 ∧
      (∀ i, 0 < L0 i) ∧ (∀ i, 0 < L1 i) ∧
      IsUnbiasedBoundedRelVar N ceNoiseMeasure ceObjective ceStochGrad ζ ∧
      IsIIDSample ξ ceNoiseMeasure ceSampleMeasure ∧
      IsStochGluonTrajectory N ξ ceStochGrad (fun _ ↦ 0)
        (fun k ω i ↦ stochAdaptiveStepsize N L0 L1 ζ (ceStochGrad (ξ k ω) (X k ω)) i)
        ceX0 ceX0 X M ∧
      K₂ ≤ 1540 ∧ ceSampleMeasure (ceAllTruePrefix K₂) = (1 / 2 : ℝ≥0∞) ^ K₂ ∧
      0 < ceSampleMeasure (ceAllTruePrefix K₂) ∧
      (∃ ω : ℕ → Bool, ∀ k < max 1 K₂,
        ε < dualNorm (N 0) (layerGrad ceObjective (X k ω) 0) ∧
        ε < ∑ i : Fin 1, ((L1 i)⁻¹ / hmInv) *
          dualNorm (N i) (layerGrad ceObjective (X k ω) i)) ∧
      ¬ (∀ᵐ ω ∂ceSampleMeasure, ∃ k < max 1 K₂,
        dualNorm (N 0) (layerGrad ceObjective (X k ω) 0) ≤ ε) ∧
      ¬ (∀ᵐ ω ∂ceSampleMeasure, ∃ k < max 1 K₂,
        ∑ i : Fin 1, ((L1 i)⁻¹ / hmInv) *
          dualNorm (N i) (layerGrad ceObjective (X k ω) i) ≤ ε) := by
  intro N lmo L0 L1 ζ ε ξ X M hmInv K₂
  have hN : ∀ i, (N i).IsDefinite := fun _ ↦ isDefinite_l1Seminorm2
  have hstep_meas : ∀ (_k : ℕ) (i : Fin 1), Measurable fun p :
      PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) ×
        PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) ×
        PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) ↦
      stochAdaptiveStepsize N L0 L1 ζ p.2.2 i := by
    intro _ i
    have hnorm : Measurable fun p :
        PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) ×
          PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) ×
          PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) ↦
        dualNorm (N i) (p.2.2 i) :=
      (measurable_dualNorm (hN i)).comp
        ((PiLp.proj (p := 2) (𝕜 := ℝ)
          (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) i).continuous.measurable.comp
          (measurable_snd.comp measurable_snd))
    simp_rw [stochAdaptiveStepsize_def]
    exact (measurable_const.mul hnorm).div (measurable_const.add (measurable_const.mul hnorm))
  have hstep_nonneg : ∀ (_k : ℕ) (_A _B g : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)))
      (i : Fin 1), 0 ≤ stochAdaptiveStepsize N L0 L1 ζ g i := fun _ _ _ g i ↦ by
    rw [stochAdaptiveStepsize_def]
    have := dualNorm_nonneg (N i) (hN i) (g i)
    have h0 : 0 ≤ L0 i := by fin_cases i; norm_num [L0]
    have h1 : 0 ≤ L1 i := by fin_cases i; norm_num [L1]
    positivity
  have hX : IsStochGluonTrajectory N ξ ceStochGrad (fun _ ↦ 0)
      (fun k ω i ↦ stochAdaptiveStepsize N L0 L1 ζ (ceStochGrad (ξ k ω) (X k ω)) i)
      ceX0 ceX0 X M :=
    isStochGluonTrajectory_stochGluonIter hN (isMeasurableUnitBallLMO_canonical hN)
      ξ measurable_ceStochGrad (fun _ ↦ 0) hstep_meas hstep_nonneg ceX0 ceX0
  have hce := forall_traj_stochAdaptive_part2_counterexample hX
  have hhm_eq : hmInv = ceHmInv := by rfl
  have hK2_eq : K₂ = ceK2 := by rfl
  rw [hhm_eq, hK2_eq]
  exact ⟨hN, convexOn_ceObjective, contDiff_ceObjective, isLayerwiseL0L1Smooth_ceObjective,
    bddBelow_range_ceObjective, initSuboptimality_ceX0_bounds.2.1,
    fun i ↦ by fin_cases i; norm_num [L0], fun i ↦ by fin_cases i; norm_num [L1],
    isUnbiasedBoundedRelVar_ceStochGrad, isIIDSample_ceSampleMeasure, hX, ce_K2_bounds.2,
    ceSampleMeasure_ceAllTruePrefix ceK2, ceSampleMeasure_ceAllTruePrefix_pos ceK2,
    hce.1, hce.2.1, hce.2.2⟩

end CounterexampleProof

end Papers.arxiv_2505_13416
