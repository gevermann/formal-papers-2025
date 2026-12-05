/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Sezik, Jacob Knight, Henry Alston,
   Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi, "Conditional splitting
   probabilities for hidden-state inference in drift-diffusive processes", arXiv:2508.07386,
   https://arxiv.org/abs/2508.07386, DOI: https://doi.org/10.1098/rspa.2025.0716. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07386.IntermittentRatchet

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Papers.arxiv_2508_07386.EllipticUniqueness

/-!
# Intermittent Piecewise-Linear Potential: Positivity and Symmetric Apex Bias

Qualitative properties of Section 4.2 (`\label{ss:intermittent}`, lines 621--633) of Sezik,
Knight, Alston, Roberts, Bertrand, Pruessner, and Cocconi, *Conditional splitting probabilities
for hidden-state inference in drift-diffusive processes* (arXiv:2508.07386):

1. Strict interior positivity of diagonal joint splitting probabilities
   (`ratchetJointLeft_self_pos`, `ratchetJoint_self_pos`) and marginal splitting probabilities
   (`marginalSplit_ratchetJoint_pos`).
2. Universal `[0, 1]` bounds and normalization for Bayesian conditional splitting probabilities
   (`condSplitPrior_ratchetJoint_dirac_nonneg`, `condSplitPrior_ratchetJoint_dirac_le_one`,
   `condSplitPrior_ratchetJoint_dirac_true_add_false`).
3. Sharp directional bias at symmetric apex `a = 0`, `x_0 = 0`, and uniform initial state prior
   (`condSplitPrior_ratchetJoint_center_neg_h_lt_half`,
   `condSplitPrior_ratchetJoint_center_pos_h_gt_half`, and the `y_1 = false` counterparts),
   providing the sharp `a = 0` repair of the unquantified `h < 0` claim at `main.tex:622`
   (see `README.md#formalization-notes` and `RatchetErrataCounterexamples.lean` for an asymmetric
   `a < 0`
   counterexample).

## Main declarations

* `Papers.«arxiv-2508.07386».ratchetJointLeft_self_pos`,
  `Papers.«arxiv-2508.07386».ratchetJoint_self_pos`,
  `Papers.«arxiv-2508.07386».marginalSplit_ratchetJoint_pos`,
  `Papers.«arxiv-2508.07386».condSplitPrior_ratchetJoint_dirac_nonneg`,
  `Papers.«arxiv-2508.07386».condSplitPrior_ratchetJoint_dirac_le_one`,
  `Papers.«arxiv-2508.07386».condSplitPrior_ratchetJoint_dirac_true_add_false`,
  `Papers.«arxiv-2508.07386».condSplitPrior_ratchetJoint_center_neg_h_lt_half`,
  `Papers.«arxiv-2508.07386».condSplitPrior_ratchetJoint_center_pos_h_gt_half`,
  `Papers.«arxiv-2508.07386».condSplitPrior_ratchetJoint_center_neg_h_off_gt_half`,
  `Papers.«arxiv-2508.07386».condSplitPrior_ratchetJoint_center_pos_h_off_lt_half`.

## Source correspondence

* `main.tex` (`\label{ss:intermittent}`, lines 621--633,
  Fig. 6): conditional splitting bias for `h < 0` and `h > 0` at `x = 0` under uniform prior.

## Formalization notes

See `README.md#formalization-notes` (Section 6) and `RatchetErrataCounterexamples.lean` for
a compiling counterexample to the unrestricted `h < 0` `< 1 / 2` assertion (`main.tex:622`) when
`a ∈ (-L / 2, 0)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_07386

private lemma sum_bool (f : Bool → ℝ) : ∑ b : Bool, f b = f true + f false := by simp

private lemma sum_splitSide (f : SplitSide → ℝ) : ∑ s : SplitSide, f s = f .left + f .right := by
  have huniv : (Finset.univ : Finset SplitSide) = {.left, .right} := rfl
  rw [huniv, Finset.sum_pair (by decide)]

private lemma ratchetGenerator_self (r : ℝ) (y : Bool) : ratchetGenerator r y y = -r := by
  simp [ratchetGenerator_apply]

private lemma sub_derivs {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (fun z ↦ f z - g z) x = deriv f x - deriv g x ∧
      deriv (deriv (fun z ↦ f z - g z)) x = deriv (deriv f) x - deriv (deriv g) x := by
  have hd1 : ∀ z, deriv (fun t ↦ f t - g t) z = deriv f z - deriv g z := fun z ↦
    ((hf.differentiable (by decide) z).hasDerivAt.sub
      (hg.differentiable (by decide) z).hasDerivAt).deriv
  refine ⟨hd1 x, ?_⟩
  rw [show deriv (fun t ↦ f t - g t) = fun t ↦ deriv f t - deriv g t from funext hd1]
  exact ((hf.differentiable_deriv_two x).hasDerivAt.sub
    (hg.differentiable_deriv_two x).hasDerivAt).deriv

/-! ### 1. Strict Interior Positivity and Conditional Probability Bounds -/

/-- Strict positivity `0 < ratchetJointLeft D r L a h y₁ x y₁` on `[-L / 2, L / 2)`. -/
theorem ratchetJointLeft_self_pos {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ : Bool) {x : ℝ} (hx : x ∈ Ico (-L / 2) (L / 2)) :
    0 < ratchetJointLeft D r L a h y₁ x y₁ := by
  have hL : 0 < L := by linarith [ha.1, ha.2]
  let α : ℝ := h / (L / 2 + a)
  let β : ℝ := h / (L / 2 - a)
  let M : ℝ := |α| + |β|
  let γ : ℝ := (M + 1) / D + r + 1
  have hM_nn : 0 ≤ M := add_nonneg (abs_nonneg α) (abs_nonneg β)
  have hγ_pos : 0 < γ := by
    dsimp [γ]; exact add_pos (add_pos (div_pos (by linarith) hD) hr) one_pos
  have h1 : 1 ≤ D * γ - M := by
    have hle : (M + 1) / D ≤ γ := by dsimp [γ]; linarith
    rw [div_le_iff₀ hD, mul_comm] at hle; linarith
  have hquad : r ≤ D * γ ^ 2 - M * γ := by
    have h2 : r + 1 ≤ γ := by dsimp [γ]; linarith [div_nonneg (by linarith : 0 ≤ M + 1) hD.le]
    have hmul := mul_le_mul h1 h2 (by linarith) (by linarith)
    nlinarith
  let denom : ℝ := Real.exp (γ * L) - 1
  have hdenom_pos : 0 < denom := by
    dsimp [denom]; linarith [Real.one_lt_exp_iff.mpr (mul_pos hγ_pos hL)]
  let φ : ℝ → ℝ := fun z ↦ (Real.exp (γ * (L / 2 - z)) - 1) / denom
  let u : ℝ → Bool → ℝ := fun z y₀ ↦ if y₀ = y₁ then φ z else 0
  have hφ_cd : ContDiff ℝ 2 φ :=
    ((Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).sub
      contDiff_const).div_const denom
  have hφ_hd1 : ∀ z, HasDerivAt φ (-γ * Real.exp (γ * (L / 2 - z)) / denom) z := fun z ↦ by
    have hlin : HasDerivAt (fun t ↦ γ * (L / 2 - t)) (-γ) z := by
      simpa using ((hasDerivAt_const z (L / 2)).sub (hasDerivAt_id z)).const_mul γ
    exact (((hlin.exp).sub_const 1).div_const denom).congr_deriv (by ring)
  have hφ_hd2 : ∀ z, HasDerivAt (deriv φ) (γ ^ 2 * Real.exp (γ * (L / 2 - z)) / denom) z :=
    fun z ↦ by
    rw [show deriv φ = fun t ↦ -γ * Real.exp (γ * (L / 2 - t)) / denom from
      funext fun t ↦ (hφ_hd1 t).deriv]
    have hlin : HasDerivAt (fun t ↦ γ * (L / 2 - t)) (-γ) z := by
      simpa using ((hasDerivAt_const z (L / 2)).sub (hasDerivAt_id z)).const_mul γ
    exact (((hlin.exp).const_mul (-γ)).div_const denom).congr_deriv (by ring)
  have hu_cd : ∀ y₀, ContDiff ℝ 2 (fun z ↦ u z y₀) := fun y₀ ↦ by
    by_cases hy : y₀ = y₁
    · simp only [u, hy, ↓reduceIte]; exact hφ_cd
    · simp only [u, hy, ↓reduceIte]; exact contDiff_const
  have hODE_step : ∀ b_k z y₀, |b_k| ≤ M → z ≤ L / 2 →
      0 ≤ D * deriv (deriv (fun t ↦ u t y₀)) z + b_k * deriv (fun t ↦ u t y₀) z +
        ∑ y', ratchetGenerator r y₀ y' * u z y' := fun b_k z y₀ hbk hz ↦ by
    have hsum_y : ∑ y', ratchetGenerator r y₀ y' * u z y' =
        ratchetGenerator r y₀ y₁ * φ z := by
      rw [sum_bool]; cases y₁ <;> simp [u]
    have hexp_ge : 1 ≤ Real.exp (γ * (L / 2 - z)) :=
      Real.one_le_exp (mul_nonneg hγ_pos.le (sub_nonneg.mpr hz))
    have hφ_nn : 0 ≤ φ z := div_nonneg (by linarith) hdenom_pos.le
    by_cases hy : y₀ = y₁
    · subst hy
      rw [show (fun t ↦ u t y₀) = φ from funext fun t ↦ by simp [u],
        (hφ_hd2 z).deriv, (hφ_hd1 z).deriv, hsum_y, ratchetGenerator_self]
      have hcoef : 0 ≤ D * γ ^ 2 - b_k * γ - r := by
        have := (abs_le.mp hbk).2; nlinarith
      have hrew : D * (γ ^ 2 * Real.exp (γ * (L / 2 - z)) / denom) +
          b_k * (-γ * Real.exp (γ * (L / 2 - z)) / denom) +
          (-r) * ((Real.exp (γ * (L / 2 - z)) - 1) / denom) =
          ((D * γ ^ 2 - b_k * γ - r) * Real.exp (γ * (L / 2 - z)) + r) / denom := by ring
      rw [hrew]
      exact div_nonneg (by nlinarith [Real.exp_pos (γ * (L / 2 - z))]) hdenom_pos.le
    · rw [show (fun t ↦ u t y₀) = fun _ ↦ 0 from funext fun t ↦ by simp [u, hy]]
      simp only [deriv_const', mul_zero, add_zero, zero_add, hsum_y]
      have hgen_nn : 0 ≤ ratchetGenerator r y₀ y₁ := by
        simp [ratchetGenerator_apply, hy, hr.le]
      exact mul_nonneg hgen_nn hφ_nn
  have hsub := le_ratchetJointLeft_of_piecewise_subsolution (h := h) hD hr ha y₁
    (u₁ := u) (u₂ := u) hu_cd hu_cd
    (fun z hz y₀ ↦ hODE_step (if y₀ then -α else 0) z y₀ (by
      cases y₀
      · simp only [Bool.false_eq_true, ↓reduceIte, abs_zero]; exact hM_nn
      · simp only [↓reduceIte, abs_neg, M]; linarith [abs_nonneg β]) (hz.2.le.trans ha.2.le))
    (fun z hz y₀ ↦ hODE_step (if y₀ then β else 0) z y₀ (by
      cases y₀
      · simp only [Bool.false_eq_true, ↓reduceIte, abs_zero]; exact hM_nn
      · simp only [↓reduceIte, M]; linarith [abs_nonneg α]) hz.2)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun y₀ ↦ by
      by_cases hy : y₀ = y₁
      · subst hy
        simp [u, φ, denom, show L / 2 - -L / 2 = L by ring, div_self hdenom_pos.ne']
      · have hy' : y₁ ≠ y₀ := fun h' ↦ hy h'.symm
        simp [u, hy, hy'])
    (fun y₀ ↦ by by_cases hy : y₀ = y₁ <;> simp [u, φ, hy])
  have hu_pos : 0 < u x y₁ := by
    simp only [u, ↓reduceIte, φ]
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hγ_pos (by linarith [hx.2]))))
      hdenom_pos
  rcases le_or_gt x a with hle | hgt
  · exact lt_of_lt_of_le hu_pos (hsub.1 x ⟨hx.1, hle⟩ y₁)
  · exact lt_of_lt_of_le hu_pos (hsub.2 x ⟨hgt.le, hx.2.le⟩ y₁)

/-- Strict positivity `0 < ratchetJoint D r L a h s y₁ x y₁` on `(-L / 2, L / 2)`. -/
theorem ratchetJoint_self_pos {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (s : SplitSide) (y₁ : Bool) {x : ℝ}
    (hx : x ∈ Ioo (-L / 2) (L / 2)) : 0 < ratchetJoint D r L a h s y₁ x y₁ := by
  have ha' : -a ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  cases s <;> simp only [ratchetJoint_apply]
  · exact ratchetJointLeft_self_pos h hD hr ha y₁ ⟨hx.1.le, hx.2⟩
  · exact ratchetJointLeft_self_pos h hD hr ha' y₁ ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Strict positivity `0 < marginalSplit Measure.count (ratchetJoint D r L a h) s x y₀` for
`x ∈ (-L / 2, L / 2)`. -/
theorem marginalSplit_ratchetJoint_pos {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (s : SplitSide) {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2))
    (y₀ : Bool) : 0 < marginalSplit Measure.count (ratchetJoint D r L a h) s x y₀ := by
  have hx_Icc : x ∈ Icc (-L / 2) (L / 2) := Ioo_subset_Icc_self hx
  have hself : 0 < ratchetJoint D r L a h s y₀ x y₀ :=
    ratchetJoint_self_pos h hD hr ha s y₀ hx
  have hother : 0 ≤ ratchetJoint D r L a h s (!y₀) x y₀ :=
    ratchetJoint_nonneg h hD hr ha s (!y₀) hx_Icc y₀
  rw [marginalSplit_apply, integral_count, sum_bool]
  cases y₀ <;> simp only [Bool.not_true, Bool.not_false] at hother ⊢ <;> linarith

/-- Nonnegativity `0 ≤ condSplitPrior ... (ratchetJoint D r L a h) s y₁` on `[-L / 2, L / 2]`. -/
theorem condSplitPrior_ratchetJoint_dirac_nonneg (μY_init : Measure Bool)
    [IsFiniteMeasure μY_init] {D r L a x₀ : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (hx₀ : x₀ ∈ Icc (-L / 2) (L / 2))
    (s : SplitSide) (y₁ : Bool) :
    0 ≤ condSplitPrior Measure.count ((Measure.dirac x₀).prod μY_init)
      (ratchetJoint D r L a h) s y₁ := by
  rw [condSplitPrior_ratchetJoint_dirac]
  have hnn : ∀ y' y₀, 0 ≤ ratchetJoint D r L a h s y' x₀ y₀ :=
    fun y' y₀ ↦ ratchetJoint_nonneg h hD hr ha s y' hx₀ y₀
  have hmarg : ∀ y₀, 0 ≤ marginalSplit Measure.count (ratchetJoint D r L a h) s x₀ y₀ := fun y₀ ↦ by
    rw [marginalSplit_apply, integral_count, sum_bool]
    exact add_nonneg (hnn true y₀) (hnn false y₀)
  exact div_nonneg (add_nonneg (mul_nonneg (hnn y₁ true) measureReal_nonneg)
      (mul_nonneg (hnn y₁ false) measureReal_nonneg))
    (add_nonneg (mul_nonneg (hmarg true) measureReal_nonneg)
      (mul_nonneg (hmarg false) measureReal_nonneg))

/-- Upper bound `condSplitPrior ... (ratchetJoint D r L a h) s y₁ ≤ 1` on `[-L / 2, L / 2]`. -/
theorem condSplitPrior_ratchetJoint_dirac_le_one (μY_init : Measure Bool)
    [IsFiniteMeasure μY_init] {D r L a x₀ : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (hx₀ : x₀ ∈ Icc (-L / 2) (L / 2))
    (s : SplitSide) (y₁ : Bool) :
    condSplitPrior Measure.count ((Measure.dirac x₀).prod μY_init)
      (ratchetJoint D r L a h) s y₁ ≤ 1 := by
  rw [condSplitPrior_ratchetJoint_dirac]
  have hnn : ∀ y' y₀, 0 ≤ ratchetJoint D r L a h s y' x₀ y₀ :=
    fun y' y₀ ↦ ratchetJoint_nonneg h hD hr ha s y' hx₀ y₀
  have hle : ∀ y₀, ratchetJoint D r L a h s y₁ x₀ y₀ ≤
      marginalSplit Measure.count (ratchetJoint D r L a h) s x₀ y₀ := fun y₀ ↦ by
    rw [marginalSplit_apply, integral_count, sum_bool]
    cases y₁ <;> linarith [hnn true y₀, hnn false y₀]
  have hden_nn : 0 ≤ marginalSplit Measure.count (ratchetJoint D r L a h) s x₀ true *
        μY_init.real {true} +
      marginalSplit Measure.count (ratchetJoint D r L a h) s x₀ false *
        μY_init.real {false} := by
    refine add_nonneg (mul_nonneg ?_ measureReal_nonneg) (mul_nonneg ?_ measureReal_nonneg) <;>
      · rw [marginalSplit_apply, integral_count, sum_bool]
        exact add_nonneg (hnn true _) (hnn false _)
  exact div_le_one_of_le₀
    (add_le_add (mul_le_mul_of_nonneg_right (hle true) measureReal_nonneg)
      (mul_le_mul_of_nonneg_right (hle false) measureReal_nonneg))
    hden_nn

/-- Posterior normalization `Π(true | s, x₀) + Π(false | s, x₀) = 1` on `(-L / 2, L / 2)` for any
probability prior `μY_init` on `Bool`. -/
theorem condSplitPrior_ratchetJoint_dirac_true_add_false (μY_init : Measure Bool)
    [IsProbabilityMeasure μY_init] {D r L a x₀ : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (hx₀ : x₀ ∈ Ioo (-L / 2) (L / 2)) (s : SplitSide) :
    condSplitPrior Measure.count ((Measure.dirac x₀).prod μY_init)
        (ratchetJoint D r L a h) s true +
      condSplitPrior Measure.count ((Measure.dirac x₀).prod μY_init)
        (ratchetJoint D r L a h) s false = 1 := by
  have hm_t := marginalSplit_ratchetJoint_pos h hD hr ha s hx₀ true
  have hm_f := marginalSplit_ratchetJoint_pos h hD hr ha s hx₀ false
  have hprob : μY_init.real {true} + μY_init.real {false} = 1 := by
    have hdisj : Disjoint ({true} : Set Bool) ({false} : Set Bool) :=
      Set.disjoint_singleton.mpr (by decide)
    have huniv : ({true} : Set Bool) ∪ ({false} : Set Bool) = Set.univ := by
      ext y; cases y <;> simp
    rw [← measureReal_union hdisj (measurableSet_singleton false), huniv, probReal_univ]
  have hden_pos : 0 < marginalSplit Measure.count (ratchetJoint D r L a h) s x₀ true *
        μY_init.real {true} +
      marginalSplit Measure.count (ratchetJoint D r L a h) s x₀ false *
        μY_init.real {false} := by
    rcases (measureReal_nonneg (μ := μY_init) (s := {true})).eq_or_lt with h0 | hpos
    · have hf : μY_init.real {false} = 1 := by linarith
      rw [← h0, hf, mul_zero, mul_one, zero_add]; exact hm_f
    · exact add_pos_of_pos_of_nonneg (mul_pos hm_t hpos)
        (mul_nonneg hm_f.le measureReal_nonneg)
  have hm_eq : ∀ y₀, marginalSplit Measure.count (ratchetJoint D r L a h) s x₀ y₀ =
      ratchetJoint D r L a h s true x₀ y₀ + ratchetJoint D r L a h s false x₀ y₀ := fun y₀ ↦ by
    rw [marginalSplit_apply, integral_count, sum_bool]
  rw [condSplitPrior_ratchetJoint_dirac, condSplitPrior_ratchetJoint_dirac, ← add_div]
  rw [show ratchetJoint D r L a h s true x₀ true * μY_init.real {true} +
        ratchetJoint D r L a h s true x₀ false * μY_init.real {false} +
        (ratchetJoint D r L a h s false x₀ true * μY_init.real {true} +
          ratchetJoint D r L a h s false x₀ false * μY_init.real {false}) =
      marginalSplit Measure.count (ratchetJoint D r L a h) s x₀ true * μY_init.real {true} +
        marginalSplit Measure.count (ratchetJoint D r L a h) s x₀ false * μY_init.real {false}
      by rw [hm_eq true, hm_eq false]; ring]
  exact div_self hden_pos.ne'

/-! ### 2. Strict Directional Bias for Symmetric Apex (`a = 0`, `x_0 = 0`) -/

private lemma ratchetSymmetric_strict_pos_of_sub {D r L β c₀ : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (hc₀ : 0 < c₀) {w₁ w₂ : ℝ → Bool → ℝ}
    (hw₁ : ∀ y₀, ContDiff ℝ 2 (fun x ↦ w₁ x y₀))
    (hw₂ : ∀ y₀, ContDiff ℝ 2 (fun x ↦ w₂ x y₀))
    (hODE₁ : ∀ x ∈ Ioo (-L / 2) 0, ∀ y₀,
      D * deriv (deriv (fun z ↦ w₁ z y₀)) x +
        (if y₀ then -β else 0) * deriv (fun z ↦ w₁ z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * w₁ x y' ≤ 0)
    (hODE₂ : ∀ x ∈ Icc 0 (L / 2), ∀ y₀,
      D * deriv (deriv (fun z ↦ w₂ z y₀)) x +
        (if y₀ then β else 0) * deriv (fun z ↦ w₂ z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * w₂ x y' ≤ 0)
    (hglue_val : ∀ y₀, w₁ 0 y₀ = w₂ 0 y₀)
    (hglue_deriv : ∀ y₀, deriv (fun z ↦ w₁ z y₀) 0 = deriv (fun z ↦ w₂ z y₀) 0)
    (hbc_left : ∀ y₀, 0 ≤ w₁ (-L / 2) y₀) (hbc_right : ∀ y₀, 0 ≤ w₂ (L / 2) y₀)
    (hsym_q : w₁ (-L / 4) true = w₂ (L / 4) true)
    (hstrict : ∀ x ∈ Icc (L / 8) (3 * L / 8),
      D * deriv (deriv (fun z ↦ w₂ z true)) x +
        β * deriv (fun z ↦ w₂ z true) x +
        ∑ y', ratchetGenerator r true y' * w₂ x y' ≤ -c₀) :
    0 < w₁ 0 true + w₁ 0 false := by
  have hgen := isMarkovGenerator_ratchetGenerator hr.le
  have hnn := nonneg_of_cooperative_elliptic_piecewise_dirichlet (u₁ := w₁) (u₂ := w₂)
    (b₁ := fun y ↦ if y then -β else 0) (b₂ := fun y ↦ if y then β else 0)
    (a := -L / 2) (c := 0) (b := L / 2) (by linarith) (by linarith) hD hw₁ hw₂
    (fun _ _ hij ↦ hgen.offDiag hij) (fun y ↦ (hgen.row_sum y).le)
    hODE₁ hODE₂ hglue_val hglue_deriv hbc_left hbc_right
  let φ : ℝ → ℝ := fun z ↦ (z - L / 8) * (3 * L / 8 - z)
  have hφ_cd : ContDiff ℝ 2 φ :=
    (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)
  have hφ_hd1 : ∀ z, HasDerivAt φ (L / 2 - 2 * z) z := fun z ↦ by
    have h1 : HasDerivAt (fun t ↦ t - L / 8) 1 z := (hasDerivAt_id z).sub_const (L / 8)
    have h2 : HasDerivAt (fun t ↦ 3 * L / 8 - t) (-1) z := by
      simpa [id] using ((hasDerivAt_const z (3 * L / 8)).fun_sub (hasDerivAt_id z)).congr_deriv
        (by norm_num)
    exact (h1.mul h2).congr_deriv (by ring)
  have hφ_hd2 : ∀ z, HasDerivAt (deriv φ) (-2) z := fun z ↦ by
    rw [show deriv φ = fun t ↦ L / 2 - 2 * t from funext fun t ↦ (hφ_hd1 t).deriv]
    simpa [id] using ((hasDerivAt_const z (L / 2)).fun_sub
      ((hasDerivAt_id z).const_mul 2)).congr_deriv (by ring)
  let Mφ : ℝ := 2 * D + |β| * (L / 4) + r * (L ^ 2 / 64) + 1
  have hMφ_pos : 0 < Mφ := by
    dsimp [Mφ]; positivity
  let ε : ℝ := c₀ / Mφ
  have hε_pos : 0 < ε := div_pos hc₀ hMφ_pos
  let ψ : ℝ → Bool → ℝ := fun z y ↦ if y then ε * φ z else 0
  let v₂ : ℝ → Bool → ℝ := fun z y ↦ w₂ z y - ψ z y
  have hv₂_cd : ∀ y, ContDiff ℝ 2 (fun z ↦ v₂ z y) := fun y ↦
    (hw₂ y).sub (by
      cases y <;> simp only [ψ, Bool.false_eq_true, ↓reduceIte]
      · exact contDiff_const
      · exact contDiff_const.mul hφ_cd)
  have hv₂_nn : 0 ≤ v₂ (L / 4) true := by
    have hsub := nonneg_of_cooperative_elliptic_dirichlet (u := v₂) (a := L / 8) (b := 3 * L / 8)
      (D := D) (b_drift := fun _ y ↦ if y then β else 0) (Q := fun _ ↦ ratchetGenerator r)
      (by linarith) hD (fun y ↦ (hv₂_cd y).continuous.continuousOn)
      (fun y z _ ↦ (hv₂_cd y).differentiable (by decide) z)
      (fun y z _ ↦ ((contDiff_succ_iff_deriv (n := 1)).mp
        (hv₂_cd y)).2.2.differentiable one_ne_zero z)
      (fun _ _ _ _ hij ↦ hgen.offDiag hij) (fun _ _ y ↦ (hgen.row_sum y).le)
      ⟨|β|, fun _ _ y ↦ by cases y <;> simp⟩ ⟨r, fun _ _ y ↦ by simp⟩
      (fun z hz y ↦ by
        have hz_Icc : z ∈ Icc (L / 8) (3 * L / 8) := Ioo_subset_Icc_self hz
        have hz_0L : z ∈ Icc 0 (L / 2) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have hφ_nn : 0 ≤ φ z := mul_nonneg (by linarith [hz.1]) (by linarith [hz.2])
        have hφ_le : φ z ≤ L ^ 2 / 64 := by
          have : L ^ 2 / 64 - φ z = (z - L / 4) ^ 2 := by dsimp [φ]; ring
          nlinarith [sq_nonneg (z - L / 4)]
        cases y
        · have hdiff1 : deriv (fun t ↦ v₂ t false) z = deriv (fun t ↦ w₂ t false) z := by
            simp only [v₂, ψ, Bool.false_eq_true, ↓reduceIte, sub_zero]
          have hdiff2 : deriv (deriv (fun t ↦ v₂ t false)) z =
              deriv (deriv (fun t ↦ w₂ t false)) z := by
            simp only [v₂, ψ, Bool.false_eq_true, ↓reduceIte, sub_zero]
          have hsum_eq : ∑ y', ratchetGenerator r false y' * v₂ z y' =
              ∑ y', ratchetGenerator r false y' * w₂ z y' - r * (ε * φ z) := by
            simp only [sum_bool, v₂, ψ, Bool.false_eq_true, ↓reduceIte,
              ratchetGenerator_apply]
            ring
          rw [hdiff1, hdiff2, hsum_eq]
          linarith [hODE₂ z hz_0L false, show 0 ≤ r * (ε * φ z) by positivity]
        · have hd1 : deriv (fun t ↦ v₂ t true) z =
              deriv (fun t ↦ w₂ t true) z - ε * (L / 2 - 2 * z) := by
            rw [show (fun t ↦ v₂ t true) = fun t ↦ w₂ t true - ε * φ t from rfl]
            have h1 := ((hw₂ true).differentiable (by decide) z).hasDerivAt
            have h2 := (hφ_hd1 z).const_mul ε
            exact (h1.sub h2).deriv
          have hd2 : deriv (deriv (fun t ↦ v₂ t true)) z =
              deriv (deriv (fun t ↦ w₂ t true)) z - ε * (-2) := by
            have hd_fun : deriv (fun t ↦ v₂ t true) =
                fun t ↦ deriv (fun s ↦ w₂ s true) t - ε * deriv φ t := funext fun t ↦ by
              rw [show (fun s ↦ v₂ s true) = fun s ↦ w₂ s true - ε * φ s from rfl]
              exact (((hw₂ true).differentiable (by decide) t).hasDerivAt.sub
                (((hφ_cd.differentiable (by decide) t).hasDerivAt).const_mul ε)).deriv
            rw [hd_fun]
            have h1 := ((hw₂ true).differentiable_deriv_two z).hasDerivAt
            have h2 := (hφ_hd2 z).const_mul ε
            exact (h1.sub h2).deriv
          have hsum_eq : ∑ y', ratchetGenerator r true y' * v₂ z y' =
              ∑ y', ratchetGenerator r true y' * w₂ z y' - (-r) * (ε * φ z) := by
            simp only [sum_bool, v₂, ψ, Bool.false_eq_true, ↓reduceIte,
              ratchetGenerator_apply]
            ring
          have hdz_bd : |L / 2 - 2 * z| ≤ L / 4 :=
            abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
          have hM_bound :
              -D * (ε * (-2)) - β * (ε * (L / 2 - 2 * z)) - (-r) * (ε * φ z) ≤ ε * Mφ := by
            have h1 : |β * (L / 2 - 2 * z)| ≤ |β| * (L / 4) := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdz_bd (abs_nonneg _)
            have h2 : -(β * (L / 2 - 2 * z)) ≤ |β| * (L / 4) := by
              linarith [(abs_le.mp h1).1]
            have h3 : -D * (ε * (-2)) - β * (ε * (L / 2 - 2 * z)) - (-r) * (ε * φ z) =
                ε * (2 * D - β * (L / 2 - 2 * z) + r * φ z) := by ring
            have h4 : 2 * D - β * (L / 2 - 2 * z) + r * φ z ≤ Mφ := by
              dsimp [Mφ]; nlinarith [hφ_le]
            nlinarith
          have heps_eq : ε * Mφ = c₀ := div_mul_cancel₀ c₀ hMφ_pos.ne'
          rw [hd1, hd2, hsum_eq]
          have hs := hstrict z hz_Icc
          simp only [↓reduceIte] at hs ⊢
          linarith)
      (fun y ↦ by
        cases y
        · simpa [v₂, ψ] using hnn.2 (L / 8) ⟨by linarith, by linarith⟩ false
        · simpa [v₂, ψ, φ] using hnn.2 (L / 8) ⟨by linarith, by linarith⟩ true)
      (fun y ↦ by
        cases y
        · simpa [v₂, ψ] using hnn.2 (3 * L / 8) ⟨by linarith, by linarith⟩ false
        · simpa [v₂, ψ, φ] using hnn.2 (3 * L / 8) ⟨by linarith, by linarith⟩ true)
    exact hsub (L / 4) ⟨by linarith, by linarith⟩ true
  have hwq_pos : 0 < w₂ (L / 4) true := by
    have hφq : φ (L / 4) = L ^ 2 / 64 := by dsimp [φ]; ring
    have h1 : ε * (L ^ 2 / 64) ≤ w₂ (L / 4) true := by simpa [v₂, ψ, hφq] using hv₂_nn
    linarith [show 0 < ε * (L ^ 2 / 64) by positivity]
  let γ : ℝ := (|β| + 1) / D + r + 1
  have hγ_pos : 0 < γ := by
    dsimp [γ]; positivity
  have h1 : 1 ≤ D * γ - |β| := by
    have hle : (|β| + 1) / D ≤ γ := by dsimp [γ]; linarith
    rw [div_le_iff₀ hD, mul_comm] at hle; linarith
  have hquad : r ≤ D * γ ^ 2 - |β| * γ := by
    have h2 : r + 1 ≤ γ := by dsimp [γ]; linarith [div_nonneg (by positivity : 0 ≤ |β| + 1) hD.le]
    have hmul := mul_le_mul h1 h2 (by positivity) (by linarith)
    nlinarith
  let δ : ℝ := w₂ (L / 4) true / Real.cosh (γ * L / 4)
  have hδ_pos : 0 < δ := div_pos hwq_pos (Real.cosh_pos _)
  let b : ℝ → Bool → ℝ := fun z y ↦ if y then δ * Real.cosh (γ * z) else 0
  have hb_cd : ∀ y, ContDiff ℝ 2 (fun z ↦ b z y) := fun y ↦ by
    cases y
    · exact contDiff_const
    · exact contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))
  have hch_hd1 : ∀ z, HasDerivAt (fun t ↦ δ * Real.cosh (γ * t)) (δ * γ * Real.sinh (γ * z)) z :=
    fun z ↦ by
    have hlin : HasDerivAt (fun t ↦ γ * t) γ z := by simpa using (hasDerivAt_id z).const_mul γ
    exact ((hlin.cosh).const_mul δ).congr_deriv (by ring)
  have hch_hd2 : ∀ z, HasDerivAt (deriv (fun t ↦ δ * Real.cosh (γ * t)))
      (δ * γ ^ 2 * Real.cosh (γ * z)) z := fun z ↦ by
    rw [show deriv (fun t ↦ δ * Real.cosh (γ * t)) = fun t ↦ δ * γ * Real.sinh (γ * t) from
      funext fun t ↦ (hch_hd1 t).deriv]
    have hlin : HasDerivAt (fun t ↦ γ * t) γ z := by simpa using (hasDerivAt_id z).const_mul γ
    exact ((hlin.sinh).const_mul (δ * γ)).congr_deriv (by ring)
  have hb_sub_step : ∀ drift z y, |drift| ≤ |β| →
      0 ≤ D * deriv (deriv (fun t ↦ b t y)) z + drift * deriv (fun t ↦ b t y) z +
        ∑ y', ratchetGenerator r y y' * b z y' := fun drift z y hdrift ↦ by
    have hsum_eq : ∑ y', ratchetGenerator r y y' * b z y' =
        ratchetGenerator r y true * (δ * Real.cosh (γ * z)) := by
      rw [sum_bool]; simp [b]
    cases y
    · rw [show (fun t ↦ b t false) = fun _ ↦ 0 from funext fun _ ↦ rfl]
      simp only [deriv_const', mul_zero, add_zero, zero_add]
      rw [hsum_eq, ratchetGenerator_apply]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact mul_nonneg hr.le (mul_nonneg hδ_pos.le (Real.cosh_pos _).le)
    · rw [show (fun t ↦ b t true) = fun t ↦ δ * Real.cosh (γ * t) from rfl,
        (hch_hd2 z).deriv, (hch_hd1 z).deriv, hsum_eq, ratchetGenerator_self]
      have hsh_le : |Real.sinh (γ * z)| ≤ Real.cosh (γ * z) := by
        rw [abs_le]; constructor
        · have := Real.sinh_lt_cosh (-(γ * z))
          rw [Real.sinh_neg, Real.cosh_neg] at this; linarith
        · exact (Real.sinh_lt_cosh (γ * z)).le
      have hbd : -(|β| * γ * Real.cosh (γ * z)) ≤ drift * γ * Real.sinh (γ * z) := by
        have hmul : |drift * γ * Real.sinh (γ * z)| ≤ |β| * γ * Real.cosh (γ * z) := by
          rw [abs_mul, abs_mul, abs_of_pos hγ_pos]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hdrift hγ_pos.le) hsh_le (abs_nonneg _)
            (by positivity)
        exact (abs_le.mp hmul).1
      have hrew : D * (δ * γ ^ 2 * Real.cosh (γ * z)) + drift * (δ * γ * Real.sinh (γ * z)) +
          (-r) * (δ * Real.cosh (γ * z)) =
          δ * ((D * γ ^ 2 - r) * Real.cosh (γ * z) + drift * γ * Real.sinh (γ * z)) := by ring
      rw [hrew]
      exact mul_nonneg hδ_pos.le (by nlinarith [Real.cosh_pos (γ * z)])
  have hsub_ctr := nonneg_of_cooperative_elliptic_piecewise_dirichlet
    (u₁ := fun z y ↦ w₁ z y - b z y) (u₂ := fun z y ↦ w₂ z y - b z y)
    (b₁ := fun y ↦ if y then -β else 0) (b₂ := fun y ↦ if y then β else 0)
    (a := -L / 4) (c := 0) (b := L / 4) (by linarith) (by linarith) hD
    (fun y ↦ (hw₁ y).sub (hb_cd y)) (fun y ↦ (hw₂ y).sub (hb_cd y))
    (fun _ _ hij ↦ hgen.offDiag hij) (fun y ↦ (hgen.row_sum y).le)
    (fun z hz y ↦ by
      obtain ⟨hd1, hd2⟩ := sub_derivs (hw₁ y) (hb_cd y) z
      rw [hd1, hd2, show ∑ y', ratchetGenerator r y y' * (w₁ z y' - b z y') =
        ∑ y', ratchetGenerator r y y' * w₁ z y' - ∑ y', ratchetGenerator r y y' * b z y' by
        simp only [mul_sub, Finset.sum_sub_distrib]]
      have h1 := hODE₁ z ⟨by linarith [hz.1], hz.2⟩ y
      have h2 := hb_sub_step (if y then -β else 0) z y (by cases y <;> simp)
      linarith)
    (fun z hz y ↦ by
      obtain ⟨hd1, hd2⟩ := sub_derivs (hw₂ y) (hb_cd y) z
      rw [hd1, hd2, show ∑ y', ratchetGenerator r y y' * (w₂ z y' - b z y') =
        ∑ y', ratchetGenerator r y y' * w₂ z y' - ∑ y', ratchetGenerator r y y' * b z y' by
        simp only [mul_sub, Finset.sum_sub_distrib]]
      have h1 := hODE₂ z ⟨hz.1, by linarith [hz.2]⟩ y
      have h2 := hb_sub_step (if y then β else 0) z y (by cases y <;> simp)
      linarith)
    (fun y ↦ by simp [hglue_val y])
    (fun y ↦ by
      rw [(sub_derivs (hw₁ y) (hb_cd y) 0).1, (sub_derivs (hw₂ y) (hb_cd y) 0).1, hglue_deriv y])
    (fun y ↦ by
      cases y
      · simpa [b] using hnn.1 (-L / 4) ⟨by linarith, by linarith⟩ false
      · have hch : Real.cosh (γ * (-L / 4)) = Real.cosh (γ * L / 4) := by
          rw [show γ * (-L / 4) = -(γ * L / 4) by ring, Real.cosh_neg]
        simp only [b, ↓reduceIte, hch]
        have heq : δ * Real.cosh (γ * L / 4) = w₂ (L / 4) true :=
          div_mul_cancel₀ _ (Real.cosh_pos _).ne'
        rw [heq, hsym_q, sub_self])
    (fun y ↦ by
      cases y
      · simpa [b] using hnn.2 (L / 4) ⟨by linarith, by linarith⟩ false
      · have hch : Real.cosh (γ * (L / 4)) = Real.cosh (γ * L / 4) := by
          rw [show γ * (L / 4) = γ * L / 4 by ring]
        simp only [b, ↓reduceIte, hch]
        have heq : δ * Real.cosh (γ * L / 4) = w₂ (L / 4) true :=
          div_mul_cancel₀ _ (Real.cosh_pos _).ne'
        rw [heq, sub_self])
  have hw0_t : δ ≤ w₁ 0 true := by
    have h0 := sub_nonneg.mp (hsub_ctr.1 0 ⟨by linarith, le_refl _⟩ true)
    simpa [b] using h0
  have hw0_f : 0 ≤ w₁ 0 false := hnn.1 0 ⟨by linarith, le_refl _⟩ false
  linarith

private lemma ratchetSymmetric_center_cmp {D r L h : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (hh : h ≠ 0) :
    (h < 0 → ratchetJoint D r L 0 h .left true 0 true +
      ratchetJoint D r L 0 h .left true 0 false < 1 / 2) ∧
    (0 < h → 1 / 2 < ratchetJoint D r L 0 h .left true 0 true +
      ratchetJoint D r L 0 h .left true 0 false) := by
  have ha0 : (0 : ℝ) ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith, by linarith⟩
  have hp := ratchetLeftBranch_props h hD hr ha0 true
  let b1 := ratchetLeftBranch1 D r L 0 h true
  let b2 := ratchetLeftBranch2 D r L 0 h true
  let u₁ : ℝ → Bool → ℝ := fun x y₀ ↦ b1 x y₀ + b2 (-x) y₀
  let u₂ : ℝ → Bool → ℝ := fun x y₀ ↦ b2 x y₀ + b1 (-x) y₀
  let q : ℝ := Real.sqrt (2 * r / D)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq_sq : q ^ 2 = 2 * r / D := Real.sq_sqrt (by positivity)
  have hch_ne : Real.cosh (q * L / 2) ≠ 0 := (Real.cosh_pos _).ne'
  let sg : Bool → ℝ := fun y ↦ if y then 1 else -1
  let f : ℝ → Bool → ℝ := fun x y₀ ↦ (1 + sg y₀ * (Real.cosh (q * x) / Real.cosh (q * L / 2))) / 2
  have hu₁_cd : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u₁ x y₀) := fun y₀ ↦
    (hp.1 y₀).add ((hp.2.1 y₀).comp contDiff_neg)
  have hu₂_cd : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u₂ x y₀) := fun y₀ ↦
    (hp.2.1 y₀).add ((hp.1 y₀).comp contDiff_neg)
  have hf_cd : ∀ y₀, ContDiff ℝ 2 (fun x ↦ f x y₀) := fun y₀ ↦
    (contDiff_const.add (contDiff_const.mul
      ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).div_const _))).div_const 2
  have hd_add_neg : ∀ (g₁ g₂ : ℝ → ℝ), ContDiff ℝ 2 g₁ → ContDiff ℝ 2 g₂ → ∀ x,
      deriv (fun z ↦ g₁ z + g₂ (-z)) x = deriv g₁ x - deriv g₂ (-x) ∧
      deriv (deriv (fun z ↦ g₁ z + g₂ (-z))) x = deriv (deriv g₁) x + deriv (deriv g₂) (-x) :=
    fun g₁ g₂ hg₁ hg₂ ↦ by
    have hd : ∀ z, deriv (fun t ↦ g₁ t + g₂ (-t)) z = deriv g₁ z - deriv g₂ (-z) := fun z ↦
      (((hg₁.differentiable (by decide) z).hasDerivAt.add
        ((hg₂.differentiable (by decide) (-z)).hasDerivAt.comp z (hasDerivAt_neg z))).congr_deriv
        (by ring)).deriv
    intro x; refine ⟨hd x, ?_⟩
    rw [show deriv (fun t ↦ g₁ t + g₂ (-t)) = fun t ↦ deriv g₁ t - deriv g₂ (-t) from funext hd]
    exact (((hg₁.differentiable_deriv_two x).hasDerivAt.sub
      ((hg₂.differentiable_deriv_two (-x)).hasDerivAt.comp x (hasDerivAt_neg x))).congr_deriv
      (by ring)).deriv
  let β : ℝ := 2 * h / L
  have hα_eq : h / (L / 2 + 0) = β := by dsimp [β]; rw [add_zero]; ring
  have hβ_eq : h / (L / 2 - 0) = β := by dsimp [β]; rw [sub_zero]; ring
  have hu₁_ode : ∀ x y₀, D * deriv (deriv (fun z ↦ u₁ z y₀)) x +
      (if y₀ then -β else 0) * deriv (fun z ↦ u₁ z y₀) x +
      ∑ y', ratchetGenerator r y₀ y' * u₁ x y' = 0 := fun x y₀ ↦ by
    obtain ⟨hd1, hd2⟩ := hd_add_neg (fun z ↦ b1 z y₀) (fun z ↦ b2 z y₀) (hp.1 y₀) (hp.2.1 y₀) x
    rw [hd1, hd2]
    have h1 := hp.2.2.1 x y₀; have h2 := hp.2.2.2.1 (-x) y₀
    rw [hα_eq] at h1; rw [hβ_eq] at h2
    simp only [u₁, sum_bool] at h1 h2 ⊢
    cases y₀ <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢ <;> linarith
  have hu₂_ode : ∀ x y₀, D * deriv (deriv (fun z ↦ u₂ z y₀)) x +
      (if y₀ then β else 0) * deriv (fun z ↦ u₂ z y₀) x +
      ∑ y', ratchetGenerator r y₀ y' * u₂ x y' = 0 := fun x y₀ ↦ by
    obtain ⟨hd1, hd2⟩ := hd_add_neg (fun z ↦ b2 z y₀) (fun z ↦ b1 z y₀) (hp.2.1 y₀) (hp.1 y₀) x
    rw [hd1, hd2]
    have h1 := hp.2.2.2.1 x y₀; have h2 := hp.2.2.1 (-x) y₀
    rw [hβ_eq] at h1; rw [hα_eq] at h2
    simp only [u₂, sum_bool] at h1 h2 ⊢
    cases y₀ <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢ <;> linarith
  have hlin : ∀ z, HasDerivAt (fun t ↦ q * t) q z := fun z ↦ by
    simpa using (hasDerivAt_id z).const_mul q
  have hf_hd1 : ∀ y₀ z, HasDerivAt (fun t ↦ f t y₀)
      (sg y₀ * (q * Real.sinh (q * z) / Real.cosh (q * L / 2)) / 2) z := fun y₀ z ↦ by
    exact ((((hlin z).cosh.div_const _).const_mul (sg y₀)).const_add 1).div_const 2
      |>.congr_deriv (by ring)
  have hf_hd2 : ∀ y₀ z, HasDerivAt (deriv (fun t ↦ f t y₀))
      (sg y₀ * (q ^ 2 * Real.cosh (q * z) / Real.cosh (q * L / 2)) / 2) z := fun y₀ z ↦ by
    rw [show deriv (fun t ↦ f t y₀) = fun t ↦
        sg y₀ * (q * Real.sinh (q * t) / Real.cosh (q * L / 2)) / 2 from
      funext fun t ↦ (hf_hd1 y₀ t).deriv]
    exact ((((hlin z).sinh.const_mul q).div_const _).const_mul (sg y₀)).div_const 2
      |>.congr_deriv (by ring)
  have hf_free : ∀ x y₀, D * deriv (deriv (fun z ↦ f z y₀)) x +
      ∑ y', ratchetGenerator r y₀ y' * f x y' = 0 := fun x y₀ ↦ by
    rw [(hf_hd2 y₀ x).deriv, hq_sq, sum_bool]
    have hD0 : D ≠ 0 := hD.ne'
    cases y₀ <;> simp only [f, sg, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      ratchetGenerator_apply] <;> field_simp <;> ring
  have hglue_u : ∀ y₀, u₁ 0 y₀ = u₂ 0 y₀ := fun y₀ ↦ by simp [u₁, u₂, add_comm]
  have hglue_du : ∀ y₀, deriv (fun z ↦ u₁ z y₀) 0 = deriv (fun z ↦ u₂ z y₀) 0 := fun y₀ ↦ by
    rw [(hd_add_neg (fun z ↦ b1 z y₀) (fun z ↦ b2 z y₀) (hp.1 y₀) (hp.2.1 y₀) 0).1,
      (hd_add_neg (fun z ↦ b2 z y₀) (fun z ↦ b1 z y₀) (hp.2.1 y₀) (hp.1 y₀) 0).1, neg_zero,
      hp.2.2.2.2.2.1 y₀]
  have hbc_uL : ∀ y₀, u₁ (-L / 2) y₀ = f (-L / 2) y₀ := fun y₀ ↦ by
    have hb1 : b1 (-L / 2) y₀ = if true = y₀ then 1 else 0 := hp.2.2.2.2.2.2.1 y₀
    have hb2 : b2 (L / 2) y₀ = 0 := hp.2.2.2.2.2.2.2 y₀
    have hch_neg : Real.cosh (q * (-L / 2)) = Real.cosh (q * L / 2) := by
      rw [show q * (-L / 2) = -(q * L / 2) by ring, Real.cosh_neg]
    dsimp only [u₁]
    rw [show -(-L / 2) = L / 2 by ring, hb1, hb2, add_zero]
    simp only [f, sg, hch_neg, div_self hch_ne]
    cases y₀ <;> norm_num
  have hbc_uR : ∀ y₀, u₂ (L / 2) y₀ = f (L / 2) y₀ := fun y₀ ↦ by
    have hb1 : b1 (-L / 2) y₀ = if true = y₀ then 1 else 0 := hp.2.2.2.2.2.2.1 y₀
    have hb2 : b2 (L / 2) y₀ = 0 := hp.2.2.2.2.2.2.2 y₀
    have hch_pos : Real.cosh (q * (L / 2)) = Real.cosh (q * L / 2) := by
      rw [show q * (L / 2) = q * L / 2 by ring]
    dsimp only [u₂]
    rw [show -(L / 2) = -L / 2 by ring, hb1, hb2, zero_add]
    simp only [f, sg, hch_pos, div_self hch_ne]
    cases y₀ <;> norm_num
  have hjoint_eq : ratchetJoint D r L 0 h .left true 0 true +
      ratchetJoint D r L 0 h .left true 0 false = (u₁ 0 true + u₁ 0 false) / 2 := by
    have hb12 : ∀ y₀, b2 0 y₀ = b1 0 y₀ := fun y₀ ↦ (hp.2.2.2.2.1 y₀).symm
    have hj : ∀ y₀, ratchetJoint D r L 0 h .left true 0 y₀ = b1 0 y₀ := fun y₀ ↦ by
      simp [ratchetJoint_apply, ratchetJointLeft_apply, b1]
    rw [hj true, hj false]; simp only [u₁, neg_zero, hb12]; ring
  have hf0_sum : f 0 true + f 0 false = 1 := by
    simp only [f, sg, ↓reduceIte, Bool.false_eq_true]; ring
  let c₀ : ℝ := |β| * (q * Real.sinh (q * L / 8) / Real.cosh (q * L / 2)) / 2
  have hc₀_pos : 0 < c₀ := by
    have hβ_ne : β ≠ 0 := by dsimp [β]; exact div_ne_zero (mul_ne_zero two_ne_zero hh) hL.ne'
    have hsh_pos : 0 < Real.sinh (q * L / 8) := Real.sinh_pos_iff.mpr (by positivity)
    exact div_pos (mul_pos (abs_pos.mpr hβ_ne) (div_pos (mul_pos hq_pos hsh_pos)
      (Real.cosh_pos _))) two_pos
  have hsym_uf : (fun x y₀ ↦ f x y₀ - u₁ x y₀) (-L / 4) true =
      (fun x y₀ ↦ f x y₀ - u₂ x y₀) (L / 4) true := by
    simp only [u₁, u₂, f, show -L / 4 = -(L / 4) by ring, show -(-(L / 4)) = L / 4 by ring,
      show q * -(L / 4) = -(q * L / 4) by ring, show q * (L / 4) = q * L / 4 by ring,
      Real.cosh_neg]
    ring
  constructor
  · intro hh_neg
    have hβ_neg : β < 0 := by dsimp [β]; exact div_neg_of_neg_of_pos (by linarith) hL
    have hw := ratchetSymmetric_strict_pos_of_sub (D := D) (r := r) (L := L) (β := β) (c₀ := c₀)
      hD hr hL hc₀_pos (w₁ := fun x y₀ ↦ f x y₀ - u₁ x y₀) (w₂ := fun x y₀ ↦ f x y₀ - u₂ x y₀)
      (fun y₀ ↦ (hf_cd y₀).sub (hu₁_cd y₀)) (fun y₀ ↦ (hf_cd y₀).sub (hu₂_cd y₀))
      (fun x hx y₀ ↦ by
        obtain ⟨hd1, hd2⟩ := sub_derivs (hf_cd y₀) (hu₁_cd y₀) x
        rw [hd1, hd2, show ∑ y', ratchetGenerator r y₀ y' * (f x y' - u₁ x y') =
          ∑ y', ratchetGenerator r y₀ y' * f x y' - ∑ y', ratchetGenerator r y₀ y' * u₁ x y' by
          simp only [mul_sub, Finset.sum_sub_distrib]]
        have hsum_eq : D * deriv (deriv (fun z ↦ f z y₀)) x +
            (if y₀ then -β else 0) * deriv (fun z ↦ f z y₀) x +
            ∑ y', ratchetGenerator r y₀ y' * f x y' =
            (if y₀ then -β else 0) * deriv (fun z ↦ f z y₀) x := by linarith [hf_free x y₀]
        have hu1 := hu₁_ode x y₀
        cases y₀
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul] at hsum_eq hu1 ⊢; linarith
        · rw [(hf_hd1 true x).deriv] at hsum_eq ⊢
          have hsh_neg : Real.sinh (q * x) ≤ 0 :=
            Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq_pos.le hx.2.le)
          have hterm :
              -β * (sg true * (q * Real.sinh (q * x) / Real.cosh (q * L / 2)) / 2) ≤ 0 := by
            have : 0 ≤ -β := by linarith
            simp only [sg, ↓reduceIte, one_mul]
            exact mul_nonpos_of_nonneg_of_nonpos this (div_nonpos_of_nonpos_of_nonneg
              (div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos hq_pos.le hsh_neg) (Real.cosh_pos _).le)
              zero_le_two)
          simp only [↓reduceIte, sg, one_mul] at hsum_eq hu1 hterm ⊢
          linarith)
      (fun x hx y₀ ↦ by
        obtain ⟨hd1, hd2⟩ := sub_derivs (hf_cd y₀) (hu₂_cd y₀) x
        rw [hd1, hd2, show ∑ y', ratchetGenerator r y₀ y' * (f x y' - u₂ x y') =
          ∑ y', ratchetGenerator r y₀ y' * f x y' - ∑ y', ratchetGenerator r y₀ y' * u₂ x y' by
          simp only [mul_sub, Finset.sum_sub_distrib]]
        have hu2 := hu₂_ode x y₀
        cases y₀
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul] at hu2 ⊢; linarith [hf_free x false]
        · rw [(hf_hd1 true x).deriv]
          have hsh_nn : 0 ≤ Real.sinh (q * x) :=
            Real.sinh_nonneg_iff.mpr (mul_nonneg hq_pos.le hx.1)
          have hterm :
              β * (sg true * (q * Real.sinh (q * x) / Real.cosh (q * L / 2)) / 2) ≤ 0 := by
            simp only [sg, ↓reduceIte, one_mul]
            exact mul_nonpos_of_nonpos_of_nonneg hβ_neg.le (div_nonneg (div_nonneg
              (mul_nonneg hq_pos.le hsh_nn) (Real.cosh_pos _).le) zero_le_two)
          have hf0 := hf_free x true
          simp only [↓reduceIte, sg, one_mul] at hu2 hterm ⊢
          linarith)
      (fun y₀ ↦ by simp [hglue_u y₀])
      (fun y₀ ↦ by
        rw [(sub_derivs (hf_cd y₀) (hu₁_cd y₀) 0).1, (sub_derivs (hf_cd y₀) (hu₂_cd y₀) 0).1,
          hglue_du y₀])
      (fun y₀ ↦ by simp [hbc_uL y₀]) (fun y₀ ↦ by simp [hbc_uR y₀])
      hsym_uf
      (fun x hx ↦ by
        obtain ⟨hd1, hd2⟩ := sub_derivs (hf_cd true) (hu₂_cd true) x
        rw [hd1, hd2, show ∑ y', ratchetGenerator r true y' * (f x y' - u₂ x y') =
          ∑ y', ratchetGenerator r true y' * f x y' - ∑ y', ratchetGenerator r true y' * u₂ x y' by
          simp only [mul_sub, Finset.sum_sub_distrib], (hf_hd1 true x).deriv]
        have hu2 := hu₂_ode x true; simp only [↓reduceIte] at hu2
        have hsh_ge : Real.sinh (q * L / 8) ≤ Real.sinh (q * x) :=
          Real.sinh_le_sinh.mpr (by nlinarith [hx.1])
        have hβ_abs : |β| = -β := abs_of_neg hβ_neg
        have hbd : β * (sg true * (q * Real.sinh (q * x) / Real.cosh (q * L / 2)) / 2) ≤ -c₀ := by
          dsimp [c₀]; rw [hβ_abs]; simp only [sg, ↓reduceIte, one_mul]
          have hdiv : q * Real.sinh (q * L / 8) / Real.cosh (q * L / 2) / 2 ≤
              q * Real.sinh (q * x) / Real.cosh (q * L / 2) / 2 := by gcongr
          nlinarith
        have hf0 := hf_free x true
        simp only [sg, ↓reduceIte, one_mul] at hbd ⊢
        linarith)
    linarith
  · intro hh_pos
    have hβ_pos : 0 < β := by dsimp [β]; positivity
    have hsym_fu : (fun x y₀ ↦ u₁ x y₀ - f x y₀) (-L / 4) true =
        (fun x y₀ ↦ u₂ x y₀ - f x y₀) (L / 4) true := by
      simp only [u₁, u₂, f, show -L / 4 = -(L / 4) by ring, show -(-(L / 4)) = L / 4 by ring,
        show q * -(L / 4) = -(q * L / 4) by ring, show q * (L / 4) = q * L / 4 by ring,
        Real.cosh_neg]
      ring
    have hw := ratchetSymmetric_strict_pos_of_sub (D := D) (r := r) (L := L) (β := β) (c₀ := c₀)
      hD hr hL hc₀_pos (w₁ := fun x y₀ ↦ u₁ x y₀ - f x y₀) (w₂ := fun x y₀ ↦ u₂ x y₀ - f x y₀)
      (fun y₀ ↦ (hu₁_cd y₀).sub (hf_cd y₀)) (fun y₀ ↦ (hu₂_cd y₀).sub (hf_cd y₀))
      (fun x hx y₀ ↦ by
        obtain ⟨hd1, hd2⟩ := sub_derivs (hu₁_cd y₀) (hf_cd y₀) x
        rw [hd1, hd2, show ∑ y', ratchetGenerator r y₀ y' * (u₁ x y' - f x y') =
          ∑ y', ratchetGenerator r y₀ y' * u₁ x y' - ∑ y', ratchetGenerator r y₀ y' * f x y' by
          simp only [mul_sub, Finset.sum_sub_distrib]]
        have hu1 := hu₁_ode x y₀
        cases y₀
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul] at hu1 ⊢; linarith [hf_free x false]
        · rw [(hf_hd1 true x).deriv]
          have hsh_neg : Real.sinh (q * x) ≤ 0 :=
            Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq_pos.le hx.2.le)
          have hterm :
              0 ≤ -β * (sg true * (q * Real.sinh (q * x) / Real.cosh (q * L / 2)) / 2) := by
            simp only [sg, ↓reduceIte, one_mul]
            exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (div_nonpos_of_nonpos_of_nonneg
              (div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos hq_pos.le hsh_neg) (Real.cosh_pos _).le)
              zero_le_two)
          have hf0 := hf_free x true
          simp only [↓reduceIte, sg, one_mul] at hu1 hterm ⊢
          linarith)
      (fun x hx y₀ ↦ by
        obtain ⟨hd1, hd2⟩ := sub_derivs (hu₂_cd y₀) (hf_cd y₀) x
        rw [hd1, hd2, show ∑ y', ratchetGenerator r y₀ y' * (u₂ x y' - f x y') =
          ∑ y', ratchetGenerator r y₀ y' * u₂ x y' - ∑ y', ratchetGenerator r y₀ y' * f x y' by
          simp only [mul_sub, Finset.sum_sub_distrib]]
        have hu2 := hu₂_ode x y₀
        cases y₀
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul] at hu2 ⊢; linarith [hf_free x false]
        · rw [(hf_hd1 true x).deriv]
          have hsh_nn : 0 ≤ Real.sinh (q * x) :=
            Real.sinh_nonneg_iff.mpr (mul_nonneg hq_pos.le hx.1)
          have hterm : 0 ≤ β * (sg true * (q * Real.sinh (q * x) / Real.cosh (q * L / 2)) / 2) := by
            simp only [sg, ↓reduceIte, one_mul]
            exact mul_nonneg hβ_pos.le (div_nonneg (div_nonneg
              (mul_nonneg hq_pos.le hsh_nn) (Real.cosh_pos _).le) zero_le_two)
          have hf0 := hf_free x true
          simp only [↓reduceIte, sg, one_mul] at hu2 hterm ⊢
          linarith)
      (fun y₀ ↦ by simp [hglue_u y₀])
      (fun y₀ ↦ by
        rw [(sub_derivs (hu₁_cd y₀) (hf_cd y₀) 0).1, (sub_derivs (hu₂_cd y₀) (hf_cd y₀) 0).1,
          hglue_du y₀])
      (fun y₀ ↦ by simp [hbc_uL y₀]) (fun y₀ ↦ by simp [hbc_uR y₀])
      hsym_fu
      (fun x hx ↦ by
        obtain ⟨hd1, hd2⟩ := sub_derivs (hu₂_cd true) (hf_cd true) x
        rw [hd1, hd2, show ∑ y', ratchetGenerator r true y' * (u₂ x y' - f x y') =
          ∑ y', ratchetGenerator r true y' * u₂ x y' - ∑ y', ratchetGenerator r true y' * f x y' by
          simp only [mul_sub, Finset.sum_sub_distrib], (hf_hd1 true x).deriv]
        have hu2 := hu₂_ode x true; simp only [↓reduceIte] at hu2
        have hsh_ge : Real.sinh (q * L / 8) ≤ Real.sinh (q * x) :=
          Real.sinh_le_sinh.mpr (by nlinarith [hx.1])
        have hβ_abs : |β| = β := abs_of_pos hβ_pos
        have hbd : c₀ ≤ β * (sg true * (q * Real.sinh (q * x) / Real.cosh (q * L / 2)) / 2) := by
          dsimp [c₀]; rw [hβ_abs]; simp only [sg, ↓reduceIte, one_mul]
          have hdiv : q * Real.sinh (q * L / 8) / Real.cosh (q * L / 2) / 2 ≤
              q * Real.sinh (q * x) / Real.cosh (q * L / 2) / 2 := by gcongr
          nlinarith
        have hf0 := hf_free x true
        simp only [sg, ↓reduceIte, one_mul] at hbd ⊢
        linarith)
    linarith

private lemma condSplitPrior_ratchetJoint_center_symm_eq {D r L : ℝ} (h : ℝ)
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide) :
    condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
        (ratchetJoint D r L 0 h) s true =
      ratchetJoint D r L 0 h .left true 0 true +
        ratchetJoint D r L 0 h .left true 0 false := by
  have ha0 : (0 : ℝ) ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith, by linarith⟩
  have hx0 : (0 : ℝ) ∈ Icc (-L / 2) (L / 2) := Ioo_subset_Icc_self ha0
  have hrow : ∀ y₀, ratchetJoint D r L 0 h .left true 0 y₀ +
      ratchetJoint D r L 0 h .left false 0 y₀ = 1 / 2 := fun y₀ ↦ by
    have hsum := sum_ratchetJoint_eq_one h hD hr ha0 hx0 y₀
    rw [sum_splitSide, sum_bool, sum_bool] at hsum
    have hsym : ∀ y₁, ratchetJoint D r L 0 h .right y₁ 0 y₀ =
        ratchetJoint D r L 0 h .left y₁ 0 y₀ := fun y₁ ↦ by
      simp [ratchetJoint_apply]
    rw [hsym true, hsym false] at hsum
    linarith
  have hsym_s : ∀ y₁ y₀, ratchetJoint D r L 0 h s y₁ 0 y₀ =
      ratchetJoint D r L 0 h .left y₁ 0 y₀ := fun y₁ y₀ ↦ by
    cases s <;> simp [ratchetJoint_apply]
  have hnum : ratchetJoint D r L 0 h s true 0 true + ratchetJoint D r L 0 h s true 0 false =
      ratchetJoint D r L 0 h .left true 0 true + ratchetJoint D r L 0 h .left true 0 false := by
    rw [hsym_s true true, hsym_s true false]
  have hden : marginalSplit Measure.count (ratchetJoint D r L 0 h) s 0 true +
      marginalSplit Measure.count (ratchetJoint D r L 0 h) s 0 false = 1 := by
    simp only [marginalSplit_apply, integral_count, sum_bool, hsym_s]
    linarith [hrow true, hrow false]
  rw [condSplitPrior_ratchetJoint_uniform_center, hnum, hden, div_one]

/-- **Sharp confining-potential bias (`h < 0`, symmetric apex `a = 0`, `x_0 = 0`)**:
when the potential minimum lies at the interval center `a = 0`, the conditional probability of
exiting with the potential "on" (`y₁ = true`) given exit via either boundary is strictly less
than `1 / 2` (`main.tex:622`). -/
theorem condSplitPrior_ratchetJoint_center_neg_h_lt_half {D r L h : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (hh : h < 0) (s : SplitSide) :
    condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
      (ratchetJoint D r L 0 h) s true < 1 / 2 := by
  rw [condSplitPrior_ratchetJoint_center_symm_eq h hD hr hL s]
  exact (ratchetSymmetric_center_cmp hD hr hL hh.ne).1 hh

/-- **Sharp repulsive-potential bias (`0 < h`, symmetric apex `a = 0`, `x_0 = 0`)**:
when a positive potential barrier sits at the center `a = 0`, the conditional probability of
exiting with the potential "on" (`y₁ = true`) given exit via either boundary is strictly greater
than `1 / 2` (`main.tex:624`, Fig. 6). -/
theorem condSplitPrior_ratchetJoint_center_pos_h_gt_half {D r L h : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (hh : 0 < h) (s : SplitSide) :
    1 / 2 < condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
      (ratchetJoint D r L 0 h) s true := by
  rw [condSplitPrior_ratchetJoint_center_symm_eq h hD hr hL s]
  exact (ratchetSymmetric_center_cmp hD hr hL hh.ne').2 hh

/-- Dual `y₁ = false` ("off") bound for `h < 0`, `a = 0`, `x₀ = 0`. -/
theorem condSplitPrior_ratchetJoint_center_neg_h_off_gt_half {D r L h : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (hh : h < 0) (s : SplitSide) :
    1 / 2 < condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
      (ratchetJoint D r L 0 h) s false := by
  have ha0 : (0 : ℝ) ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith, by linarith⟩
  have hsum :=
    condSplitPrior_ratchetJoint_dirac_true_add_false rntUniformBoolPrior h hD hr ha0 ha0 s
  linarith [condSplitPrior_ratchetJoint_center_neg_h_lt_half hD hr hL hh s]

/-- Dual `y₁ = false` ("off") bound for `0 < h`, `a = 0`, `x₀ = 0`. -/
theorem condSplitPrior_ratchetJoint_center_pos_h_off_lt_half {D r L h : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (hh : 0 < h) (s : SplitSide) :
    condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
      (ratchetJoint D r L 0 h) s false < 1 / 2 := by
  have ha0 : (0 : ℝ) ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith, by linarith⟩
  have hsum :=
    condSplitPrior_ratchetJoint_dirac_true_add_false rntUniformBoolPrior h hD hr ha0 ha0 s
  linarith [condSplitPrior_ratchetJoint_center_pos_h_gt_half hD hr hL hh s]

/-- For a symmetric apex `a = 0` at `x₀ = 0`, the marginal exit probability through either
boundary equals `1 / 2` for every barrier height `h` and initial potential state `y₀`. -/
theorem marginalSplit_ratchetJoint_symm_center {D r L : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (hL : 0 < L) (s : SplitSide) (y₀ : Bool) :
    marginalSplit Measure.count (ratchetJoint D r L 0 h) s 0 y₀ = 1 / 2 := by
  have ha0 : (0 : ℝ) ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith, by linarith⟩
  have hx0 : (0 : ℝ) ∈ Icc (-L / 2) (L / 2) := Ioo_subset_Icc_self ha0
  have hsum := sum_marginalSplit_ratchetJoint_eq_one h hD hr ha0 hx0 y₀
  have hsym : marginalSplit Measure.count (ratchetJoint D r L 0 h) .right 0 y₀ =
      marginalSplit Measure.count (ratchetJoint D r L 0 h) .left 0 y₀ := by
    simp only [marginalSplit_apply, integral_count, sum_bool, ratchetJoint_apply, neg_zero]
  rw [sum_splitSide, hsym] at hsum
  cases s
  · linarith
  · rw [hsym]; linarith

end Papers.arxiv_2508_07386

end
