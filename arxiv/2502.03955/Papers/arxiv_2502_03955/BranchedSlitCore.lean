module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rod Halburd, Risto Korhonen, Yan Liu,
   Techheang Meng, "On the extension of analytic solutions of first-order difference equations",
   arXiv:2502.03955, https://arxiv.org/abs/2502.03955, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130336. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2502_03955.BranchedSeries
public import Mathlib.Analysis.Convex.Star

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Right-Slit Plane, Holomorphic Square Roots, Base Branch `h₀`, and Branch Points

Core slit-plane foundations (`HalburdKLM.tex:675-696, 727-741, 825-833`) for
`arXiv:2502.03955v1`, proved under standard Lean axioms:

- **Right-slit plane & global holomorphic square roots**: `slitRight a`, star-convexity and
  preconnectedness, and global holomorphic square roots on `slitRight a ∩ Metric.ball 0 R` and
  `slitRight a` via rectangular path primitives (`slitLogInt`) and
  `Mathlib.Analysis.Complex.HasPrimitives`.
- **Base branch `hZero` (`h₀`) and conjugate partner `hOne` (`h₁`)**: analytic continuation of
  `gSeries lam (-1)` from `Metric.ball 0 (rHat lam h0 h1)` to `slitRight (rHat lam h0 h1)` via
  inductive disk exhaustion, functional equations, Schwarz reflection, and Claim 3 on `slitRight`.
- **Iterated quadratic pullback & branch-point singularities**: `iterSq`, Claim 3 on
  arbitrary open connected continuations, `branchSet`, and `hZero_not_analytic_at_branchSet`.
-/

public section

namespace Papers.arxiv_2502_03955

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section SlitRightAndSqrt

/-- Right-slit complex plane `ℂ \ [a, +∞)` (`HalburdKLM.tex:688`). -/
def slitRight (a : ℝ) : Set ℂ := {w : ℂ | ¬ (w.im = 0 ∧ a ≤ w.re)}

theorem slitRight_def (a : ℝ) :
    slitRight a = {w : ℂ | ¬ (w.im = 0 ∧ a ≤ w.re)} := by rw [slitRight]

@[simp] theorem mem_slitRight_iff {a : ℝ} {w : ℂ} :
    w ∈ slitRight a ↔ w.im ≠ 0 ∨ w.re < a := by
  rw [slitRight_def, mem_ofPred_eq, not_and, not_le, imp_iff_not_or]

theorem isOpen_slitRight (a : ℝ) : IsOpen (slitRight a) := by
  rw [show slitRight a = {w : ℂ | w.im ≠ 0} ∪ {w : ℂ | w.re < a} by
    ext w; simp [mem_slitRight_iff]]
  exact (isOpen_ne.preimage Complex.continuous_im).union
    (isOpen_lt Complex.continuous_re continuous_const)

theorem slitRight_mono {a b : ℝ} (hab : a ≤ b) : slitRight a ⊆ slitRight b := fun _ hw ↦ by
  rw [mem_slitRight_iff] at hw ⊢
  exact hw.imp_right fun h ↦ lt_of_lt_of_le h hab

theorem ball_subset_slitRight {a : ℝ} (_ha : 0 < a) :
    Metric.ball (0 : ℂ) a ⊆ slitRight a := fun w hw ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hw
  exact mem_slitRight_iff.mpr (Or.inr ((Complex.re_le_norm w).trans_lt hw))

theorem zero_mem_slitRight {a : ℝ} (ha : 0 < a) : (0 : ℂ) ∈ slitRight a :=
  ball_subset_slitRight ha (Metric.mem_ball_self ha)

theorem mul_mem_slitRight_iff {a c : ℝ} (hc : 0 < c) {w : ℂ} :
    (c : ℂ) * w ∈ slitRight (c * a) ↔ w ∈ slitRight a := by
  simp only [mem_slitRight_iff, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, sub_zero, ne_eq, mul_eq_zero, hc.ne', false_or,
    mul_lt_mul_iff_of_pos_left hc]

theorem mul_mem_slitRight {a c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ∈ slitRight a) :
    (c : ℂ) * w ∈ slitRight (c * a) :=
  (mul_mem_slitRight_iff hc).mpr hw

theorem star_mem_slitRight_iff {a : ℝ} {w : ℂ} :
    star w ∈ slitRight a ↔ w ∈ slitRight a := by
  simp [mem_slitRight_iff]

theorem nonempty_slitRight (_a : ℝ) : (slitRight _a).Nonempty :=
  ⟨Complex.I, mem_slitRight_iff.mpr (Or.inl one_ne_zero)⟩

theorem starConvex_slitRight {a : ℝ} (ha : 0 < a) : StarConvex ℝ (0 : ℂ) (slitRight a) := by
  intro w hw t₀ t₁ _ ht₁ _
  rw [smul_zero, zero_add, Complex.real_smul]
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · simpa using zero_mem_slitRight ha
  · have ht₁_le : t₁ ≤ 1 := by linarith
    rw [mem_slitRight_iff] at hw ⊢
    rcases hw with him | hre
    · left; simp [Complex.mul_im, ht₁_pos.ne', him]
    · right; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hre0 : w.re ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos ht₁_pos.le hre0).trans_lt ha
      · exact (mul_le_of_le_one_left (le_of_not_ge hre0) ht₁_le).trans_lt hre

private lemma starConvex_at_sub_one_slitRight (a : ℝ) :
    StarConvex ℝ ((a - 1 : ℝ) : ℂ) (slitRight a) := by
  intro w hw t₀ t₁ ht₀ ht₁ hsum
  rw [Complex.real_smul, Complex.real_smul]
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · have ht0 : t₀ = 1 := by linarith
    rw [ht0, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    exact mem_slitRight_iff.mpr (Or.inr (by simp))
  · rw [mem_slitRight_iff] at hw ⊢
    rcases hw with him | hre
    · left; simp [Complex.add_im, Complex.mul_im, ht₁_pos.ne', him]
    · right
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have h1 : t₀ * (a - 1) ≤ t₀ * a := mul_le_mul_of_nonneg_left (by linarith) ht₀
      have h2 : t₁ * w.re < t₁ * a := mul_lt_mul_of_pos_left hre ht₁_pos
      have h3 : t₀ * a + t₁ * a = a := by linear_combination hsum * a
      linarith

theorem isPreconnected_slitRight (a : ℝ) : IsPreconnected (slitRight a) :=
  ((starConvex_at_sub_one_slitRight a).isPathConnected
    (mem_slitRight_iff.mpr (Or.inr (by simp)))).isConnected.isPreconnected

theorem starConvex_slitRight_inter_ball {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    StarConvex ℝ (0 : ℂ) (slitRight a ∩ Metric.ball 0 R) :=
  (starConvex_slitRight ha).inter ((convex_ball (0 : ℂ) R).starConvex (Metric.mem_ball_self hR))

theorem isPreconnected_slitRight_inter_ball {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    IsPreconnected (slitRight a ∩ Metric.ball 0 R) :=
  ((starConvex_slitRight_inter_ball ha hR).isPathConnected
    ⟨zero_mem_slitRight ha, Metric.mem_ball_self hR⟩).isConnected.isPreconnected

private noncomputable def slitLogInt (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  Complex.I * (∫ y : ℝ in 0..w.im, g ((y : ℂ) * Complex.I)) +
    ∫ x : ℝ in 0..w.re, g ((x : ℂ) + (w.im : ℂ) * Complex.I)

private lemma mem_slitRight_of_im_mem_uIcc {a : ℝ} {z₀ w : ℂ} {r : ℝ}
    (hz₀_im : z₀.im ≠ 0) (hr : r ≤ |z₀.im| / 2) (hw : w ∈ Metric.ball z₀ r)
    {y : ℝ} (hy : y ∈ Set.uIcc z₀.im w.im) :
    ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ∈ slitRight a := by
  intro x
  refine mem_slitRight_iff.mpr (Or.inl ?_)
  simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  have hw_im : |w.im - z₀.im| < |z₀.im| / 2 := by
    have h1 := Complex.abs_im_le_norm (w - z₀)
    rw [Complex.sub_im] at h1
    rw [Metric.mem_ball, dist_eq_norm] at hw
    exact h1.trans_lt (hw.trans_le hr)
  have hy_sub : |y - z₀.im| ≤ |w.im - z₀.im| := by
    rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
      constructor <;> linarith [le_abs_self (w.im - z₀.im), neg_abs_le (w.im - z₀.im)]
  have hy_pos : |z₀.im| / 2 < |y| := by
    have := abs_sub_abs_le_abs_sub z₀.im y
    rw [abs_sub_comm] at this
    linarith [abs_pos.mpr hz₀_im]
  exact fun hy0 ↦ by rw [hy0, abs_zero] at hy_pos; linarith [abs_pos.mpr hz₀_im]

private lemma mem_slitRight_of_re_mem_uIcc {a : ℝ} (ha : 0 < a) {z₀ w : ℂ} {r : ℝ}
    (hz₀_re : z₀.re < a) (hr : r ≤ (a - z₀.re) / 2) (hw : w ∈ Metric.ball z₀ r)
    {x : ℝ} (hx : x ∈ Set.uIcc 0 w.re) :
    ∀ y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ∈ slitRight a := by
  intro y
  refine mem_slitRight_iff.mpr (Or.inr ?_)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
  have hw_re : w.re < a := by
    have h1 := Complex.abs_re_le_norm (w - z₀)
    rw [Complex.sub_re] at h1
    rw [Metric.mem_ball, dist_eq_norm] at hw
    linarith [le_abs_self (w.re - z₀.re)]
  rcases mem_uIcc.mp hx with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact h2.trans_lt hw_re
  · exact h2.trans_lt ha

private lemma rectangle_im_mul_I_subset {a : ℝ} (ha : 0 < a) {S : Set ℂ}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hS_im : ∀ z ∈ S, (z.im : ℂ) * Complex.I ∈ S)
    {z₀ : ℂ} (hz₀ : z₀ ∈ slitRight a ∩ S) :
    ∃ r > 0, Metric.ball z₀ r ⊆ slitRight a ∩ S ∧
      ∀ w ∈ Metric.ball z₀ r,
        Rectangle ((z₀.im : ℂ) * Complex.I) w ⊆ slitRight a ∩ S := by
  have hU_open : IsOpen (slitRight a ∩ S) := (isOpen_slitRight a).inter hS_open
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
  let r : ℝ := if z₀.im = 0 then min r₀ ((a - z₀.re) / 2) else min r₀ (|z₀.im| / 2)
  have hr_pos : 0 < r := by
    dsimp only [r]; split_ifs with him
    · have hre : z₀.re < a := (mem_slitRight_iff.mp hz₀.1).resolve_left (not_not.mpr him)
      exact lt_min hr₀_pos (by linarith)
    · exact lt_min hr₀_pos (by positivity)
  have hr_r₀ : r ≤ r₀ := by dsimp only [r]; split_ifs <;> exact min_le_left _ _
  have hball_U : Metric.ball z₀ r ⊆ slitRight a ∩ S :=
    (Metric.ball_subset_ball hr_r₀).trans hr₀_sub
  refine ⟨r, hr_pos, hball_U, fun w hw z hz ↦ ?_⟩
  have hz' := Complex.mem_reProdIm.mp hz
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_self, Complex.mul_im, mul_one, add_zero] at hz'
  refine ⟨?_, ?_⟩
  · rw [← Complex.re_add_im z]
    by_cases him : z₀.im = 0
    · have hre : z₀.re < a := (mem_slitRight_iff.mp hz₀.1).resolve_left (not_not.mpr him)
      exact mem_slitRight_of_re_mem_uIcc ha hre (by dsimp [r]; simp [him]) hw hz'.1 z.im
    · exact mem_slitRight_of_im_mem_uIcc him (by dsimp [r]; simp [him]) hw hz'.2 z.re
  · have hcorner1 : ((z₀.im : ℂ) * Complex.I) ∈ S := hS_im z₀ hz₀.2
    have hcorner2 : w ∈ S := (hball_U hw).2
    have hcorner3 : (((z₀.im : ℂ) * Complex.I).re : ℂ) + (w.im : ℂ) * Complex.I ∈ S := by
      simpa using hS_im w hcorner2
    have hcorner4 : (w.re : ℂ) + (((z₀.im : ℂ) * Complex.I).im : ℂ) * Complex.I ∈ S := by
      refine (hball_U ?_).2
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have hdiff : ((w.re : ℂ) + (((z₀.im : ℂ) * Complex.I).im : ℂ) * Complex.I) - z₀ =
          ((w.re - z₀.re : ℝ) : ℂ) := by apply Complex.ext <;> simp
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm (w - z₀)).trans_lt hw
    exact hS_conv.rectangle_subset hcorner1 hcorner2 hcorner3 hcorner4 hz

private lemma hasDerivAt_slitLogInt {a : ℝ} (ha : 0 < a) {S : Set ℂ}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hS_zero : (0 : ℂ) ∈ S)
    (hS_im : ∀ z ∈ S, (z.im : ℂ) * Complex.I ∈ S)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (slitRight a ∩ S))
    {z₀ : ℂ} (hz₀ : z₀ ∈ slitRight a ∩ S) :
    HasDerivAt (slitLogInt g) (g z₀) z₀ := by
  let U := slitRight a ∩ S
  obtain ⟨r, hr_pos, hball_U, hrect_sub⟩ :=
    rectangle_im_mul_I_subset ha hS_open hS_conv hS_im hz₀
  have hrect_z₀ : Rectangle ((z₀.im : ℂ) * Complex.I) z₀ ⊆ U :=
    hrect_sub z₀ (Metric.mem_ball_self hr_pos)
  have hint_im_z₀ : IntervalIntegrable (fun y : ℝ ↦ g ((y : ℂ) * Complex.I)) volume 0 z₀.im := by
    refine (hg.continuousOn.comp (by fun_prop) (fun y hy ↦ ?_)).intervalIntegrable
    rw [← segment_eq_uIcc] at hy
    obtain ⟨t₀, t₁, ht₀, ht₁, hsum, hy_eq⟩ := hy
    refine ⟨mem_slitRight_iff.mpr (Or.inr (by simpa using ha)), ?_⟩
    have hseg : (y : ℂ) * Complex.I = t₀ • (0 : ℂ) + t₁ • ((z₀.im : ℂ) * Complex.I) := by
      rw [smul_zero, zero_add, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← hy_eq]
      simp [smul_eq_mul]
    rw [hseg]
    exact hS_conv hS_zero (hS_im z₀ hz₀.2) ht₀ ht₁ hsum
  have hint_re_z₀ :
      IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (z₀.im : ℂ) * Complex.I)) volume 0 z₀.re := by
    refine (hg.continuousOn.comp (by fun_prop) (fun x hx ↦ hrect_z₀ ?_)).intervalIntegrable
    rw [Rectangle, Complex.mem_reProdIm]
    refine ⟨by simpa using hx, by simp⟩
  have hdiff_ball : DifferentiableOn ℂ g (Metric.ball z₀ r) := hg.mono hball_U
  have hw_deriv := hdiff_ball.isConservativeOn.hasDerivAt_wedgeIntegral hdiff_ball.continuousOn
    (Metric.mem_ball_self hr_pos)
  have hev : (fun w ↦ wedgeIntegral z₀ w g + slitLogInt g z₀) =ᶠ[𝓝 z₀] slitLogInt g := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with w hw
    have hrect_w : Rectangle ((z₀.im : ℂ) * Complex.I) w ⊆ U := hrect_sub w hw
    have hint_im_zw :
        IntervalIntegrable (fun y : ℝ ↦ g ((y : ℂ) * Complex.I)) volume z₀.im w.im := by
      refine (hg.continuousOn.comp (by fun_prop) (fun y hy ↦ hrect_w ?_)).intervalIntegrable
      rw [Rectangle, Complex.mem_reProdIm]
      exact ⟨by simp, by simpa using hy⟩
    have hint_re_zw :
        IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (z₀.im : ℂ) * Complex.I))
          volume z₀.re w.re := by
      refine (hg.continuousOn.comp (by fun_prop) (fun x hx ↦ hball_U ?_)).intervalIntegrable
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have hdiff : ((x : ℂ) + (z₀.im : ℂ) * Complex.I) - z₀ = ((x - z₀.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
      have hx_le : |x - z₀.re| ≤ |w.re - z₀.re| := by
        rcases mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
          constructor <;> linarith [le_abs_self (w.re - z₀.re), neg_abs_le (w.re - z₀.re)]
      exact hx_le.trans_lt (by
        have h1 := Complex.abs_re_le_norm (w - z₀)
        rw [Complex.sub_re] at h1
        exact h1.trans_lt hw)
    have hcg := integral_boundary_rect_eq_zero_of_differentiableOn g ((z₀.im : ℂ) * Complex.I) w
      (hg.mono hrect_w)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_self, Complex.mul_im, mul_one, add_zero, smul_eq_mul,
      Complex.ofReal_zero, zero_add] at hcg
    have hre_adj' : (∫ x : ℝ in 0..w.re, g ((x : ℂ) + (z₀.im : ℂ) * Complex.I)) =
        (∫ x : ℝ in 0..z₀.re, g ((x : ℂ) + (z₀.im : ℂ) * Complex.I)) +
          ∫ x : ℝ in z₀.re..w.re, g ((x : ℂ) + (z₀.im : ℂ) * Complex.I) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_re_z₀ hint_re_zw).symm
    have him_adj' : (∫ y : ℝ in 0..w.im, g ((y : ℂ) * Complex.I)) =
        (∫ y : ℝ in 0..z₀.im, g ((y : ℂ) * Complex.I)) +
          ∫ y : ℝ in z₀.im..w.im, g ((y : ℂ) * Complex.I) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_im_z₀ hint_im_zw).symm
    rw [hre_adj'] at hcg
    simp only [wedgeIntegral, slitLogInt, smul_eq_mul, him_adj']
    linear_combination hcg
  exact (hw_deriv.add_const (slitLogInt g z₀)).congr_of_eventuallyEq hev.symm

private lemma exists_holomorphic_sqrt_slitRight_inter {a : ℝ} (ha : 0 < a) {S : Set ℂ}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hS_zero : (0 : ℂ) ∈ S)
    (hS_im : ∀ z ∈ S, (z.im : ℂ) * Complex.I ∈ S)
    (hU_conn : IsPreconnected (slitRight a ∩ S))
    {Φ : ℂ → ℂ} (hΦ : AnalyticOnNhd ℂ Φ (slitRight a ∩ S))
    (hΦ_ne : ∀ w ∈ slitRight a ∩ S, Φ w ≠ 0)
    {z₀ s₀ : ℂ} (hz₀ : z₀ ∈ slitRight a ∩ S) (hs₀ : s₀ ^ 2 = Φ z₀) :
    ∃ S_fn : ℂ → ℂ, AnalyticOnNhd ℂ S_fn (slitRight a ∩ S) ∧
      (∀ w ∈ slitRight a ∩ S, S_fn w ^ 2 = Φ w) ∧ S_fn z₀ = s₀ := by
  let U := slitRight a ∩ S
  have hU_open : IsOpen U := (isOpen_slitRight a).inter hS_open
  let g : ℂ → ℂ := fun w ↦ deriv Φ w / Φ w
  have hg_diff : DifferentiableOn ℂ g U :=
    (hΦ.differentiableOn.deriv hU_open).div hΦ.differentiableOn hΦ_ne
  let L : ℂ → ℂ := slitLogInt g
  have hL_deriv : ∀ z ∈ U, HasDerivAt L (g z) z := fun z hz ↦
    hasDerivAt_slitLogInt ha hS_open hS_conv hS_zero hS_im hg_diff hz
  let H : ℂ → ℂ := fun w ↦ Φ w * Complex.exp (-L w)
  have hH_deriv : ∀ z ∈ U, HasDerivAt H 0 z := fun z hz ↦ by
    have hΦ_d : HasDerivAt Φ (deriv Φ z) z := (hΦ z hz).differentiableAt.hasDerivAt
    have hE_d : HasDerivAt (fun w ↦ Complex.exp (-L w))
        (Complex.exp (-L z) * -(g z)) z := (hL_deriv z hz).neg.cexp
    convert hΦ_d.mul hE_d using 1
    dsimp only [g]
    field_simp [hΦ_ne z hz]
    ring
  have hH_const : ∀ w ∈ U, H w = H z₀ := fun w hw ↦
    hU_open.is_const_of_deriv_eq_zero hU_conn
      (fun z hz ↦ (hH_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hH_deriv z hz).deriv) hw hz₀
  have hL_an : AnalyticOnNhd ℂ L U :=
    (analyticOnNhd_iff_differentiableOn hU_open).mpr
      (fun z hz ↦ (hL_deriv z hz).differentiableAt.differentiableWithinAt)
  refine ⟨fun w ↦ s₀ * Complex.exp ((1 / 2 : ℂ) * (L w - L z₀)), ?_, ?_, ?_⟩
  · exact analyticOnNhd_const.mul ((analyticOnNhd_const.mul (hL_an.sub analyticOnNhd_const)).cexp)
  · intro w hw
    have hΦ_eq : Φ w = Φ z₀ * Complex.exp (L w - L z₀) := by
      have hcw := hH_const w hw
      dsimp only [H] at hcw
      calc Φ w = (Φ w * Complex.exp (-L w)) * Complex.exp (L w) := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        _ = (Φ z₀ * Complex.exp (-L z₀)) * Complex.exp (L w) := by rw [hcw]
        _ = Φ z₀ * Complex.exp (L w - L z₀) := by
            rw [mul_assoc, ← Complex.exp_add, sub_eq_add_neg, add_comm]
    rw [mul_pow, hs₀, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * (L w - L z₀)) = L w - L z₀ by push_cast; ring,
      ← hΦ_eq]
  · simp

/-- Existence of a global holomorphic square root on `slitRight a ∩ Metric.ball 0 R`
(`HalburdKLM.tex:675-696`). -/
theorem exists_holomorphic_sqrt_slitRight_inter_ball {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {Φ : ℂ → ℂ} (hΦ : AnalyticOnNhd ℂ Φ (slitRight a ∩ Metric.ball 0 R))
    (hΦ_ne : ∀ w ∈ slitRight a ∩ Metric.ball 0 R, Φ w ≠ 0)
    {z₀ s₀ : ℂ} (hz₀ : z₀ ∈ slitRight a ∩ Metric.ball 0 R) (hs₀ : s₀ ^ 2 = Φ z₀) :
    ∃ S : ℂ → ℂ, AnalyticOnNhd ℂ S (slitRight a ∩ Metric.ball 0 R) ∧
      (∀ w ∈ slitRight a ∩ Metric.ball 0 R, S w ^ 2 = Φ w) ∧ S z₀ = s₀ :=
  exists_holomorphic_sqrt_slitRight_inter ha Metric.isOpen_ball (convex_ball (0 : ℂ) R)
    (Metric.mem_ball_self hR) (fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      simpa [Complex.norm_real] using (Complex.abs_im_le_norm z).trans_lt hz)
    (isPreconnected_slitRight_inter_ball ha hR) hΦ hΦ_ne hz₀ hs₀

/-- Existence of a global holomorphic square root on `slitRight a`
(`HalburdKLM.tex:675-696`). -/
theorem exists_holomorphic_sqrt_slitRight {a : ℝ} (ha : 0 < a)
    {Φ : ℂ → ℂ} (hΦ : AnalyticOnNhd ℂ Φ (slitRight a))
    (hΦ_ne : ∀ w ∈ slitRight a, Φ w ≠ 0)
    {z₀ s₀ : ℂ} (hz₀ : z₀ ∈ slitRight a) (hs₀ : s₀ ^ 2 = Φ z₀) :
    ∃ S : ℂ → ℂ, AnalyticOnNhd ℂ S (slitRight a) ∧
      (∀ w ∈ slitRight a, S w ^ 2 = Φ w) ∧ S z₀ = s₀ := by
  have hinter : slitRight a ∩ Set.univ = slitRight a := Set.inter_univ _
  rw [← hinter] at hΦ hΦ_ne hz₀ ⊢
  exact exists_holomorphic_sqrt_slitRight_inter ha isOpen_univ convex_univ (Set.mem_univ 0)
    (fun _ _ ↦ Set.mem_univ _) (by rw [hinter]; exact isPreconnected_slitRight a) hΦ hΦ_ne hz₀ hs₀


end SlitRightAndSqrt

section BaseBranchH0H1Core

/-- `lam * rHat` lies in `Metric.ball 0 rHat`. -/
theorem lam_mul_rHat_ball {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (lam : ℂ) * (rHat lam h0 h1 : ℂ) ∈ Metric.ball (0 : ℂ) (rHat lam h0 h1) := by
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg h0.le, Complex.norm_real, Real.norm_of_nonneg (rHat_pos h0 h1).le]
  exact mul_lt_of_lt_one_left (rHat_pos h0 h1) h1

/-- Scaling identity `lam * (rHat * lam ^ (-(k + 1))) = rHat * lam ^ (-k)`. -/
theorem rHat_zpow_succ_mul {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (k : ℕ) :
    lam * (rHat lam h0 h1 * lam ^ (-((k + 1 : ℕ) : ℤ))) = rHat lam h0 h1 * lam ^ (-(k : ℤ)) := by
  rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ h0.ne', zpow_neg_one]
  field_simp [h0.ne']

/-- Scaling identity `lam ^ k * (rHat * lam ^ (-k)) = rHat`. -/
theorem pow_mul_rHat_zpow {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (k : ℕ) :
    lam ^ k * (rHat lam h0 h1 * lam ^ (-(k : ℤ))) = rHat lam h0 h1 := by
  rw [zpow_neg, zpow_natCast]; field_simp [(pow_pos h0 k).ne']

/-- Multiplication by `lam ^ m` preserves `slitRight r` when `0 < lam < 1` and `0 < r`. -/
theorem pow_mul_mem_slitRight {lam r : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hr : 0 < r)
    (m : ℕ) {w : ℂ} (hw : w ∈ slitRight r) : (lam : ℂ) ^ m * w ∈ slitRight r := by
  induction m with
  | zero => simpa using hw
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact slitRight_mono (mul_le_of_le_one_left hr.le h1.le) (mul_mem_slitRight h0 ih)

private lemma exists_pow_mul_ball {lam ε : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hε : 0 < ε)
    (M : ℝ) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ z : ℂ, ‖z‖ ≤ M → (lam : ℂ) ^ n * z ∈ Metric.ball (0 : ℂ) ε := by
  let M' := max M 1
  have hM' : 0 < M' := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hM') h1
  refine ⟨m, fun n hn z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg h0.le]
  have hm' := mul_lt_mul_of_pos_right hm hM'
  rw [div_mul_cancel₀ _ hM'.ne'] at hm'
  exact (mul_le_mul (pow_le_pow_of_le_one h0.le h1.le hn) (hz.trans (le_max_left M 1))
    (norm_nonneg z) (pow_nonneg h0.le m)).trans_lt hm'

/-- Monotonicity of slit endpoints `rHat * lam ^ (-a) ≤ rHat * lam ^ (-b)` for `a ≤ b`. -/
theorem rHat_zpow_mono {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {a b : ℕ} (hab : a ≤ b) :
    rHat lam h0 h1 * lam ^ (-(a : ℤ)) ≤ rHat lam h0 h1 * lam ^ (-(b : ℤ)) := by
  refine mul_le_mul_of_nonneg_left ?_ (rHat_pos h0 h1).le
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos h0 b) (pow_le_pow_of_le_one h0.le h1.le hab)

private noncomputable def qStep (lam : ℝ) (y : ℂ) : ℂ := (lam : ℂ) * y + y ^ 2

private lemma qStep_iterate_of_fe {lam : ℝ} {U : Set ℂ} {F : ℂ → ℂ}
    (hfe : ∀ z ∈ U, F ((lam : ℂ) * z) = qStep lam (F z))
    {z : ℂ} (hz : ∀ n : ℕ, (lam : ℂ) ^ n * z ∈ U) (n : ℕ) :
    F ((lam : ℂ) ^ n * z) = (qStep lam)^[n] (F z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, hfe _ (hz n), ih, Function.iterate_succ_apply']

private lemma qStep_iterate_gSeries {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (rHat lam h0 h1)) (n : ℕ) :
    gSeries lam (-1) ((lam : ℂ) ^ n * z) = (qStep lam)^[n] (gSeries lam (-1) z) := by
  refine qStep_iterate_of_fe (fun w hw ↦ gSeries_functional_eq_ball_rHat h0 h1 w hw)
    (fun m ↦ ?_) n
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le]
  exact (mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ h0.le h1.le)).trans_lt hz

private lemma eq_of_eventually_gSeries_eq {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {v₁ v₂ : ℂ}
    (h : ∃ m : ℕ, ∀ n ≥ m,
      gSeries lam (-1) ((lam : ℂ) ^ n * v₁) = gSeries lam (-1) ((lam : ℂ) ^ n * v₂)) :
    v₁ = v₂ := by
  obtain ⟨ε, hε_pos, _, hinj⟩ := injOn_gSeries_ball_zero h0 h1
  obtain ⟨m, hm⟩ := h
  obtain ⟨k, hk⟩ := exists_pow_mul_ball h0 h1 hε_pos (max ‖v₁‖ ‖v₂‖)
  let n := max m k
  have hv1 := hk n (le_max_right _ _) v₁ (le_max_left _ _)
  have hv2 := hk n (le_max_right _ _) v₂ (le_max_right _ _)
  exact mul_left_cancel₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr h0.ne'))
    (hinj hv1 hv2 (hm n (le_max_left _ _)))

private lemma exists_hZero_ball {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∀ k : ℕ, ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F
        (slitRight (rHat lam h0 h1) ∩ Metric.ball 0 (rHat lam h0 h1 * lam ^ (-(k : ℤ)))) ∧
      Set.EqOn F (gSeries lam (-1)) (Metric.ball 0 (rHat lam h0 h1)) ∧
      ∀ w ∈ slitRight (rHat lam h0 h1) ∩ Metric.ball 0 (rHat lam h0 h1 * lam ^ (-(k : ℤ))),
        F ((lam : ℂ) * w) = (lam : ℂ) * F w + F w ^ 2 := by
  let r := rHat lam h0 h1
  have hr_pos : 0 < r := rHat_pos h0 h1
  let R : ℕ → ℝ := fun k ↦ r * lam ^ (-(k : ℤ))
  have hR_pos (k : ℕ) : 0 < R k := mul_pos hr_pos (zpow_pos h0 _)
  intro k
  induction k with
  | zero =>
    have hR0 : R 0 = r := by simp [R]
    refine ⟨gSeries lam (-1), ?_, fun _ _ ↦ rfl, ?_⟩
    · rw [show slitRight r ∩ Metric.ball 0 (R 0) = Metric.ball 0 r by
        rw [hR0]; exact Set.inter_eq_right.mpr (ball_subset_slitRight hr_pos)]
      exact analyticOnNhd_gSeries_ball_rHat h0 h1
    · intro w hw; exact gSeries_functional_eq_ball_rHat h0 h1 w (by simpa [R] using hw.2)
  | succ k ih =>
    obtain ⟨F, hF_an, hF_eq, hF_fe⟩ := ih
    let Uk := slitRight r ∩ Metric.ball 0 (R k)
    let Uk1 := slitRight r ∩ Metric.ball 0 (R (k + 1))
    have hUk_sub : Uk ⊆ Uk1 :=
      Set.inter_subset_inter_right _
        (Metric.ball_subset_ball (rHat_zpow_mono h0 h1 (Nat.le_succ k)))
    have hmaps_lam : Set.MapsTo (fun w : ℂ ↦ (lam : ℂ) * w) Uk1 Uk := fun w hw ↦ by
      refine ⟨slitRight_mono (mul_le_of_le_one_left hr_pos.le h1.le) (mul_mem_slitRight h0 hw.1),
        ?_⟩
      have hw2 := hw.2
      rw [Metric.mem_ball, dist_zero_right] at hw2 ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
      exact (mul_lt_mul_of_pos_left hw2 h0).trans_eq (rHat_zpow_succ_mul h0 h1 k)
    let Φ : ℂ → ℂ := fun w ↦ F ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4
    have hΦ_an : AnalyticOnNhd ℂ Φ Uk1 :=
      (hF_an.comp (analyticOnNhd_const.mul analyticOnNhd_id) hmaps_lam).add analyticOnNhd_const
    have hΦ_ne : ∀ w ∈ Uk1, Φ w ≠ 0 := fun w hw hzero ↦ by
      have hFw : F ((lam : ℂ) * w) = gSeries lam (-1) ((lam : ℂ) * (r : ℂ)) := by
        rw [gSeries_lam_mul_rHat h0 h1]; linear_combination hzero
      have horb : ∀ n : ℕ, (lam : ℂ) ^ n * ((lam : ℂ) * w) ∈ Uk := fun n ↦ by
        induction n with
        | zero => simpa using hmaps_lam hw
        | succ n ihn => rw [pow_succ', mul_assoc]; exact hmaps_lam (hUk_sub ihn)
      obtain ⟨m, hm⟩ := exists_pow_mul_ball h0 h1 hr_pos ‖w‖
      have hweq : w = (r : ℂ) := eq_of_eventually_gSeries_eq h0 h1 ⟨m + 1, fun n hn ↦ by
        rcases Nat.exists_eq_add_of_le' hn with ⟨d, rfl⟩
        have hball : (lam : ℂ) ^ (d + (m + 1)) * w ∈ Metric.ball (0 : ℂ) r :=
          hm (d + (m + 1)) (by omega) w le_rfl
        have h1' : gSeries lam (-1) ((lam : ℂ) ^ (d + (m + 1)) * w) =
            (qStep lam)^[d + m] (F ((lam : ℂ) * w)) := by
          rw [← hF_eq hball,
            show (lam : ℂ) ^ (d + (m + 1)) * w = (lam : ℂ) ^ (d + m) * ((lam : ℂ) * w) by ring]
          exact qStep_iterate_of_fe (fun z hz ↦ hF_fe z hz) horb (d + m)
        have h2' : gSeries lam (-1) ((lam : ℂ) ^ (d + (m + 1)) * (r : ℂ)) =
            (qStep lam)^[d + m] (gSeries lam (-1) ((lam : ℂ) * (r : ℂ))) := by
          rw [show (lam : ℂ) ^ (d + (m + 1)) * (r : ℂ) =
            (lam : ℂ) ^ (d + m) * ((lam : ℂ) * (r : ℂ)) by ring]
          exact qStep_iterate_gSeries h0 h1 (lam_mul_rHat_ball h0 h1) (d + m)
        rw [h1', h2', hFw]⟩
      have hw1 := hw.1; rw [hweq] at hw1; simp at hw1
    have h0_Uk1 : (0 : ℂ) ∈ Uk1 := ⟨zero_mem_slitRight hr_pos, Metric.mem_ball_self (hR_pos _)⟩
    have hΦ0 : ((lam : ℂ) / 2) ^ 2 = Φ 0 := by
      dsimp only [Φ]; rw [mul_zero, hF_eq (Metric.mem_ball_self hr_pos), gSeries_zero]; ring
    obtain ⟨S, hS_an, hS_sq, hS0⟩ :=
      exists_holomorphic_sqrt_slitRight_inter_ball hr_pos (hR_pos (k + 1)) hΦ_an hΦ_ne h0_Uk1 hΦ0
    let F' : ℂ → ℂ := fun w ↦ S w - (lam : ℂ) / 2
    have hF'_an : AnalyticOnNhd ℂ F' Uk1 := hS_an.sub analyticOnNhd_const
    have hball_sub_Uk1 : Metric.ball (0 : ℂ) r ⊆ Uk1 := fun w hw ↦
      ⟨ball_subset_slitRight hr_pos hw,
        Metric.ball_subset_ball (by
          have hle : r ≤ R (k + 1) := by
            have hm := rHat_zpow_mono h0 h1 (Nat.zero_le (k + 1))
            rw [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hm
            exact hm
          exact hle) hw⟩
    have hF'_eq_g : Set.EqOn F' (gSeries lam (-1)) (Metric.ball 0 r) := by
      refine (hF'_an.mono hball_sub_Uk1).eqOn_of_preconnected_of_eventuallyEq
        (analyticOnNhd_gSeries_ball_rHat h0 h1) (convex_ball (0 : ℂ) r).isPreconnected
        (Metric.mem_ball_self hr_pos) ?_
      have hcont : ContinuousAt
          (fun w ↦ (F' w + (lam : ℂ) / 2) + (gSeries lam (-1) w + (lam : ℂ) / 2)) 0 :=
        ((hF'_an 0 h0_Uk1).continuousAt.add continuousAt_const).add
          ((analyticOnNhd_gSeries_ball_rHat h0 h1 0
            (Metric.mem_ball_self hr_pos)).continuousAt.add continuousAt_const)
      have hne0 : (F' 0 + (lam : ℂ) / 2) + (gSeries lam (-1) 0 + (lam : ℂ) / 2) ≠ 0 := by
        simp only [F', hS0, sub_add_cancel, gSeries_zero, zero_add]
        rw [show (lam : ℂ) / 2 + (lam : ℂ) / 2 = (lam : ℂ) by ring]
        exact Complex.ofReal_ne_zero.mpr h0.ne'
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos, hcont.eventually_ne hne0] with w hw hne
      have hlw : (lam : ℂ) * w ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right] at hw ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
        exact (mul_le_of_le_one_left (norm_nonneg w) h1.le).trans_lt hw
      have hsq : (F' w + (lam : ℂ) / 2) ^ 2 = (gSeries lam (-1) w + (lam : ℂ) / 2) ^ 2 := by
        dsimp only [F']; rw [sub_add_cancel, hS_sq w (hball_sub_Uk1 hw)]
        dsimp only [Φ]; rw [hF_eq hlw, gSeries_functional_eq_ball_rHat h0 h1 w hw]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hsq :
        (F' w - gSeries lam (-1) w) *
          ((F' w + (lam : ℂ) / 2) + (gSeries lam (-1) w + (lam : ℂ) / 2)) = 0)).resolve_right hne)
    have hF'_eq_F : Set.EqOn F' F Uk := by
      refine (hF'_an.mono hUk_sub).eqOn_of_preconnected_of_eventuallyEq hF_an
        (isPreconnected_slitRight_inter_ball hr_pos (hR_pos k))
        ⟨zero_mem_slitRight hr_pos, Metric.mem_ball_self (hR_pos k)⟩ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos] with w hw
      rw [hF'_eq_g hw, hF_eq hw]
    refine ⟨F', hF'_an, hF'_eq_g, fun w hw ↦ ?_⟩
    rw [hF'_eq_F (hmaps_lam hw)]
    have hsq := hS_sq w hw
    dsimp only [Φ] at hsq
    rw [show S w = F' w + (lam : ℂ) / 2 by dsimp only [F']; ring] at hsq
    linear_combination -hsq

private lemma exists_norm_lt_rHat_zpow {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (w : ℂ) :
    ∃ k : ℕ, ‖w‖ < rHat lam h0 h1 * lam ^ (-(k : ℤ)) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (div_pos (rHat_pos h0 h1) (by positivity : 0 < ‖w‖ + 1)) h1
  refine ⟨k, ?_⟩
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos h0 k)]
  have hlt := mul_lt_mul_of_pos_right hk (by positivity : 0 < ‖w‖ + 1)
  rw [div_mul_cancel₀ _ (by positivity : ‖w‖ + 1 ≠ 0)] at hlt
  nlinarith [norm_nonneg w, pow_nonneg h0.le k]

private noncomputable def hZeroIdx {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (w : ℂ) : ℕ :=
  Nat.find (exists_norm_lt_rHat_zpow h0 h1 w)

private lemma norm_lt_rHat_mul_zpow_hZeroIdx {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (w : ℂ) :
    ‖w‖ < rHat lam h0 h1 * lam ^ (-(hZeroIdx h0 h1 w : ℤ)) :=
  Nat.find_spec (exists_norm_lt_rHat_zpow h0 h1 w)

/-- Principal branch `h₀` on `slitRight (rHat lam h0 h1)` (`HalburdKLM.tex:677, 688`). -/
noncomputable def hZero (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (w : ℂ) : ℂ :=
  (exists_hZero_ball h0 h1 (hZeroIdx h0 h1 w)).choose w

private lemma hZero_eqOn_approx {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (k : ℕ) {F : ℂ → ℂ}
    (hF_an : AnalyticOnNhd ℂ F
      (slitRight (rHat lam h0 h1) ∩ Metric.ball 0 (rHat lam h0 h1 * lam ^ (-(k : ℤ)))))
    (hF_eq : Set.EqOn F (gSeries lam (-1)) (Metric.ball 0 (rHat lam h0 h1))) :
    Set.EqOn (hZero lam h0 h1) F
      (slitRight (rHat lam h0 h1) ∩ Metric.ball 0 (rHat lam h0 h1 * lam ^ (-(k : ℤ)))) := by
  let r := rHat lam h0 h1
  have hr_pos : 0 < r := rHat_pos h0 h1
  intro w hw
  let kw := hZeroIdx h0 h1 w
  let Fw := (exists_hZero_ball h0 h1 kw).choose
  have hFw_spec := (exists_hZero_ball h0 h1 kw).choose_spec
  let m := min k kw
  have hm_k := rHat_zpow_mono h0 h1 (min_le_left k kw)
  have hm_kw := rHat_zpow_mono h0 h1 (min_le_right k kw)
  have hw_m : w ∈ slitRight r ∩ Metric.ball 0 (r * lam ^ (-(m : ℤ))) := by
    refine ⟨hw.1, ?_⟩
    rcases min_cases k kw with ⟨hm, _⟩ | ⟨hm, _⟩
    · dsimp only [m]; rw [hm]; exact hw.2
    · dsimp only [m]; rw [hm, Metric.mem_ball, dist_zero_right]
      exact norm_lt_rHat_mul_zpow_hZeroIdx h0 h1 w
  have hEq_m : Set.EqOn Fw F (slitRight r ∩ Metric.ball 0 (r * lam ^ (-(m : ℤ)))) :=
    (hFw_spec.1.mono (Set.inter_subset_inter_right _
      (Metric.ball_subset_ball hm_kw))).eqOn_of_preconnected_of_eventuallyEq
      (hF_an.mono (Set.inter_subset_inter_right _ (Metric.ball_subset_ball hm_k)))
      (isPreconnected_slitRight_inter_ball hr_pos (mul_pos hr_pos (zpow_pos h0 _)))
      ⟨zero_mem_slitRight hr_pos, Metric.mem_ball_self (mul_pos hr_pos (zpow_pos h0 _))⟩ (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos] with z hz
        rw [hFw_spec.2.1 hz, hF_eq hz])
  exact hEq_m hw_m

/-- `hZero lam h0 h1` is analytic on `slitRight (rHat lam h0 h1)`. -/
theorem analyticOnNhd_hZero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    AnalyticOnNhd ℂ (hZero lam h0 h1) (slitRight (rHat lam h0 h1)) := by
  intro w hw
  let k := hZeroIdx h0 h1 w
  let F := (exists_hZero_ball h0 h1 k).choose
  have hF := (exists_hZero_ball h0 h1 k).choose_spec
  let U := slitRight (rHat lam h0 h1) ∩ Metric.ball 0 (rHat lam h0 h1 * lam ^ (-(k : ℤ)))
  have hwU : w ∈ U := ⟨hw, by
    rw [Metric.mem_ball, dist_zero_right]; exact norm_lt_rHat_mul_zpow_hZeroIdx h0 h1 w⟩
  refine (hF.1 w hwU).congr ?_
  filter_upwards [((isOpen_slitRight _).inter Metric.isOpen_ball).mem_nhds hwU] with z hz
  exact (hZero_eqOn_approx h0 h1 k hF.1 hF.2.1 hz).symm

/-- `hZero lam h0 h1` agrees with `gSeries lam (-1)` on `Metric.ball 0 (rHat lam h0 h1)`. -/
theorem hZero_eqOn_gSeries {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Set.EqOn (hZero lam h0 h1) (gSeries lam (-1)) (Metric.ball 0 (rHat lam h0 h1)) := by
  intro w hw
  have h0_spec := (exists_hZero_ball h0 h1 0).choose_spec
  have hw0 : w ∈ slitRight (rHat lam h0 h1) ∩
      Metric.ball 0 (rHat lam h0 h1 * lam ^ (-(0 : ℤ))) :=
    ⟨ball_subset_slitRight (rHat_pos h0 h1) hw, by simpa using hw⟩
  rw [hZero_eqOn_approx h0 h1 0 h0_spec.1 h0_spec.2.1 hw0, h0_spec.2.1 hw]

@[simp] theorem hZero_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    hZero lam h0 h1 0 = 0 := by
  rw [hZero_eqOn_gSeries h0 h1 (Metric.mem_ball_self (rHat_pos h0 h1)), gSeries_zero]

/-- Functional equation `(7.1)` / `(7.11)` for `h₀` on `slitRight (rHat lam h0 h1)`. -/
theorem hZero_functional_eq {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∀ w ∈ slitRight (rHat lam h0 h1),
      hZero lam h0 h1 ((lam : ℂ) * w) =
        (lam : ℂ) * hZero lam h0 h1 w + hZero lam h0 h1 w ^ 2 := by
  intro w hw
  let k := max (hZeroIdx h0 h1 w) (hZeroIdx h0 h1 ((lam : ℂ) * w))
  let F := (exists_hZero_ball h0 h1 k).choose
  have hF := (exists_hZero_ball h0 h1 k).choose_spec
  have hwU : w ∈ slitRight (rHat lam h0 h1) ∩
      Metric.ball 0 (rHat lam h0 h1 * lam ^ (-(k : ℤ))) := ⟨hw, by
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_lt_rHat_mul_zpow_hZeroIdx h0 h1 w).trans_le
      (rHat_zpow_mono h0 h1 (le_max_left _ _))⟩
  have hlwU : (lam : ℂ) * w ∈ slitRight (rHat lam h0 h1) ∩
      Metric.ball 0 (rHat lam h0 h1 * lam ^ (-(k : ℤ))) :=
    ⟨slitRight_mono (mul_le_of_le_one_left (rHat_pos h0 h1).le h1.le)
        (mul_mem_slitRight h0 hw), by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_lt_rHat_mul_zpow_hZeroIdx h0 h1 _).trans_le
        (rHat_zpow_mono h0 h1 (le_max_right _ _))⟩
  rw [hZero_eqOn_approx h0 h1 k hF.1 hF.2.1 hlwU, hZero_eqOn_approx h0 h1 k hF.1 hF.2.1 hwU]
  exact hF.2.2 w hwU

private lemma hZero_pow_mul {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {w : ℂ}
    (hw : w ∈ slitRight (rHat lam h0 h1)) (n : ℕ) :
    hZero lam h0 h1 ((lam : ℂ) ^ n * w) = (qStep lam)^[n] (hZero lam h0 h1 w) :=
  qStep_iterate_of_fe (fun z hz ↦ hZero_functional_eq h0 h1 z hz)
    (fun m ↦ pow_mul_mem_slitRight h0 h1 (rHat_pos h0 h1) m hw) n

/-- Nonvanishing `h₀(lam * w) + lam^2 / 4 ≠ 0` on `slitRight (rHat lam h0 h1)`
(`HalburdKLM.tex:688-696`). -/
theorem hZero_mul_lam_add_ne_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∀ w ∈ slitRight (rHat lam h0 h1),
      hZero lam h0 h1 ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4 ≠ 0 := by
  intro w hw hzero
  have hr := rHat_pos h0 h1
  have hFw :
      hZero lam h0 h1 ((lam : ℂ) * w) = gSeries lam (-1) ((lam : ℂ) * (rHat lam h0 h1 : ℂ)) := by
    rw [gSeries_lam_mul_rHat h0 h1]; linear_combination hzero
  obtain ⟨m, hm⟩ := exists_pow_mul_ball h0 h1 hr ‖w‖
  have hweq : w = (rHat lam h0 h1 : ℂ) := eq_of_eventually_gSeries_eq h0 h1 ⟨m + 1, fun n hn ↦ by
    rcases Nat.exists_eq_add_of_le' hn with ⟨d, rfl⟩
    have hball : (lam : ℂ) ^ (d + (m + 1)) * w ∈ Metric.ball (0 : ℂ) (rHat lam h0 h1) :=
      hm (d + (m + 1)) (by omega) w le_rfl
    have h1' : gSeries lam (-1) ((lam : ℂ) ^ (d + (m + 1)) * w) =
        (qStep lam)^[d + m] (hZero lam h0 h1 ((lam : ℂ) * w)) := by
      rw [← hZero_eqOn_gSeries h0 h1 hball,
        show (lam : ℂ) ^ (d + (m + 1)) * w = (lam : ℂ) ^ (d + m) * ((lam : ℂ) * w) by ring]
      have hlw_slit : (lam : ℂ) * w ∈ slitRight (rHat lam h0 h1) :=
        slitRight_mono (mul_le_of_le_one_left hr.le h1.le) (mul_mem_slitRight h0 hw)
      exact hZero_pow_mul h0 h1 hlw_slit (d + m)
    have h2' : gSeries lam (-1) ((lam : ℂ) ^ (d + (m + 1)) * (rHat lam h0 h1 : ℂ)) =
        (qStep lam)^[d + m] (gSeries lam (-1) ((lam : ℂ) * (rHat lam h0 h1 : ℂ))) := by
      rw [show (lam : ℂ) ^ (d + (m + 1)) * (rHat lam h0 h1 : ℂ) =
        (lam : ℂ) ^ (d + m) * ((lam : ℂ) * (rHat lam h0 h1 : ℂ)) by ring]
      exact qStep_iterate_gSeries h0 h1 (lam_mul_rHat_ball h0 h1) (d + m)
    rw [h1', h2', hFw]⟩
  rw [hweq] at hw; simp at hw

/-- Schwarz reflection symmetry `h₀(star w) = star (h₀ w)` on `slitRight (rHat lam h0 h1)`. -/
theorem hZero_conj {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {w : ℂ}
    (hw : w ∈ slitRight (rHat lam h0 h1)) :
    hZero lam h0 h1 (star w) = star (hZero lam h0 h1 w) := by
  let g_conj : ℂ → ℂ := fun z ↦ star (hZero lam h0 h1 (star z))
  have han_conj : AnalyticOnNhd ℂ g_conj (slitRight (rHat lam h0 h1)) := by
    rw [analyticOnNhd_iff_differentiableOn (isOpen_slitRight _)]
    intro z hz
    have hd : HasDerivAt (hZero lam h0 h1) (deriv (hZero lam h0 h1) (star z)) (star z) :=
      ((analyticOnNhd_hZero h0 h1 (star z)
        (star_mem_slitRight_iff.mpr hz)).differentiableAt).hasDerivAt
    have hstar0 : Tendsto (star : ℂ → ℂ) (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa using continuous_star.tendsto (0 : ℂ)
    have ht0 : Tendsto (star : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hstar0.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with t ht; simpa using ht)
    have hd' : HasDerivAt g_conj (star (deriv (hZero lam h0 h1) (star z))) z := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht0
      refine ((continuous_star.tendsto _).comp ht).congr fun t ↦ ?_
      simp [g_conj, smul_eq_mul, map_inv₀]
    exact hd'.differentiableAt.differentiableWithinAt
  have heq : Set.EqOn g_conj (hZero lam h0 h1) (slitRight (rHat lam h0 h1)) := by
    refine han_conj.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_hZero h0 h1)
      (isPreconnected_slitRight _) (zero_mem_slitRight (rHat_pos h0 h1)) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (rHat_pos h0 h1)] with z hz
    have hzs : star z ∈ Metric.ball (0 : ℂ) (rHat lam h0 h1) := by simpa using hz
    dsimp only [g_conj]
    rw [hZero_eqOn_gSeries h0 h1 hzs, hZero_eqOn_gSeries h0 h1 hz]
    have hsum_z := hasSum_gSeries_ball_rHat h0 h1 z hz
    have hsum_sz := hasSum_gSeries_ball_rHat h0 h1 (star z) hzs
    have hgs : gSeries lam (-1) (star z) = star (gSeries lam (-1) z) := by
      have hconj := hsum_z.map (starRingEnd ℂ : ℂ →+ ℂ) Complex.continuous_conj
      refine hsum_sz.unique (hconj.congr_fun fun n ↦ ?_)
      have hcn : star (gCoeff lam (-1) n) = gCoeff lam (-1) n := by
        rw [Complex.star_def, Complex.conj_eq_iff_im]; exact gCoeff_neg_one_im lam n
      change gCoeff lam (-1) n * star z ^ n = star (gCoeff lam (-1) n * z ^ n)
      rw [star_mul, star_pow, hcn, mul_comm]
    rw [hgs, star_star]
  simpa [g_conj] using congrArg star (heq hw)

/-- Conjugate partner branch `h₁(w) = -lam - h₀(w)` (`HalburdKLM.tex:739`). -/
noncomputable def hOne (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (w : ℂ) : ℂ :=
  -(lam : ℂ) - hZero lam h0 h1 w

theorem hOne_def (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    hOne lam h0 h1 = fun w ↦ -(lam : ℂ) - hZero lam h0 h1 w := by
  ext w; rw [hOne]

@[simp] theorem hOne_apply (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (w : ℂ) :
    hOne lam h0 h1 w = -(lam : ℂ) - hZero lam h0 h1 w := by
  rw [hOne]

theorem analyticOnNhd_hOne {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    AnalyticOnNhd ℂ (hOne lam h0 h1) (slitRight (rHat lam h0 h1)) :=
  analyticOnNhd_const.sub (analyticOnNhd_hZero h0 h1)

theorem hZero_add_hOne (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (w : ℂ) :
    hZero lam h0 h1 w + hOne lam h0 h1 w = -(lam : ℂ) := by
  rw [hOne_apply]; ring

theorem hOne_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    hOne lam h0 h1 0 = -(lam : ℂ) := by
  rw [hOne_apply, hZero_zero, sub_zero]

/-- Quadratic equation `(7.11)` relating `h₁` to `h₀`: `h₀(lam * w) = h₁(w)^2 + lam * h₁(w)`. -/
theorem hOne_eq_sq {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {w : ℂ}
    (hw : w ∈ slitRight (rHat lam h0 h1)) :
    hZero lam h0 h1 ((lam : ℂ) * w) = hOne lam h0 h1 w ^ 2 + (lam : ℂ) * hOne lam h0 h1 w := by
  rw [hOne_apply, hZero_functional_eq h0 h1 w hw]; ring

/-- Functional equation of `h₁` (`HalburdKLM.tex:767`):
`h₁(lam * w) = -h₁(w)^2 - lam * h₁(w) - lam`. -/
theorem hOne_functional_eq {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {w : ℂ}
    (hw : w ∈ slitRight (rHat lam h0 h1)) :
    hOne lam h0 h1 ((lam : ℂ) * w) =
      -hOne lam h0 h1 w ^ 2 - (lam : ℂ) * hOne lam h0 h1 w - (lam : ℂ) := by
  rw [hOne_apply, hOne_eq_sq h0 h1 hw]; ring

theorem hOne_conj {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {w : ℂ}
    (hw : w ∈ slitRight (rHat lam h0 h1)) :
    hOne lam h0 h1 (star w) = star (hOne lam h0 h1 w) := by
  rw [hOne_apply, hOne_apply, hZero_conj h0 h1 hw]; simp

/-- Claim 3 on `slitRight (rHat lam h0 h1)` (`HalburdKLM.tex:828-831`):
`h₀(v₀) ≠ h₁(v₁)` for all `v₀, v₁ ∈ slitRight (rHat lam h0 h1)`. -/
theorem hZero_ne_hOne_of_mem_slitRight {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {v₀ v₁ : ℂ}
    (hv₀ : v₀ ∈ slitRight (rHat lam h0 h1)) (hv₁ : v₁ ∈ slitRight (rHat lam h0 h1)) :
    hZero lam h0 h1 v₀ ≠ hOne lam h0 h1 v₁ := by
  intro heq
  have hr := rHat_pos h0 h1
  have h1eq : hZero lam h0 h1 ((lam : ℂ) * v₀) = hZero lam h0 h1 ((lam : ℂ) * v₁) := by
    rw [hZero_functional_eq h0 h1 v₀ hv₀, hOne_eq_sq h0 h1 hv₁, heq]; ring
  obtain ⟨m, hm⟩ := exists_pow_mul_ball h0 h1 hr (max ‖v₀‖ ‖v₁‖)
  have hveq : v₀ = v₁ := eq_of_eventually_gSeries_eq h0 h1 ⟨m + 1, fun n hn ↦ by
    rcases Nat.exists_eq_add_of_le' hn with ⟨d, rfl⟩
    have hb0 := hm (d + (m + 1)) (by omega) v₀ (le_max_left _ _)
    have hb1 := hm (d + (m + 1)) (by omega) v₁ (le_max_right _ _)
    have hv0s : (lam : ℂ) * v₀ ∈ slitRight (rHat lam h0 h1) :=
      slitRight_mono (mul_le_of_le_one_left hr.le h1.le) (mul_mem_slitRight h0 hv₀)
    have hv1s : (lam : ℂ) * v₁ ∈ slitRight (rHat lam h0 h1) :=
      slitRight_mono (mul_le_of_le_one_left hr.le h1.le) (mul_mem_slitRight h0 hv₁)
    rw [← hZero_eqOn_gSeries h0 h1 hb0, ← hZero_eqOn_gSeries h0 h1 hb1,
      show (lam : ℂ) ^ (d + (m + 1)) * v₀ = (lam : ℂ) ^ (d + m) * ((lam : ℂ) * v₀) by ring,
      show (lam : ℂ) ^ (d + (m + 1)) * v₁ = (lam : ℂ) ^ (d + m) * ((lam : ℂ) * v₁) by ring,
      hZero_pow_mul h0 h1 hv0s, hZero_pow_mul h0 h1 hv1s, h1eq]⟩
  subst hveq
  have hmid : hZero lam h0 h1 v₀ = -(lam : ℂ) / 2 := by
    rw [hOne_apply] at heq; linear_combination heq / 2
  exact hZero_mul_lam_add_ne_zero h0 h1 v₀ hv₀ (by
    rw [hZero_functional_eq h0 h1 v₀ hv₀, hmid]; ring)

/-- Left/slit-plane boundary limit of `h₀` at `rHat` equals `-(lam : ℂ) / 2`. -/
theorem hZero_tendsto_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Tendsto (hZero lam h0 h1) (𝓝[slitRight (rHat lam h0 h1)] (rHat lam h0 h1 : ℂ))
      (𝓝 (-(lam : ℂ) / 2)) := by
  let r := rHat lam h0 h1
  have hr_pos := rHat_pos h0 h1
  let φ : ℂ → ℂ := fun w ↦ gSeries lam (-1) ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4
  have hφ_lim : Tendsto φ (𝓝 (r : ℂ)) (𝓝 0) := by
    have hcont : ContinuousAt φ (r : ℂ) :=
      (((analyticOnNhd_gSeries_ball_rHat h0 h1 _ (lam_mul_rHat_ball h0 h1)).continuousAt.comp
        (continuousAt_const.mul continuousAt_id))).add continuousAt_const
    convert hcont.tendsto using 2
    dsimp [φ]; rw [gSeries_lam_mul_rHat h0 h1]; ring
  have hsq_lim : Tendsto (fun w ↦ ‖hZero lam h0 h1 w + (lam : ℂ) / 2‖ ^ 2)
      (𝓝[slitRight r] (r : ℂ)) (𝓝 0) := by
    have hnorm_lim : Tendsto (fun w ↦ ‖φ w‖) (𝓝[slitRight r] (r : ℂ)) (𝓝 0) := by
      have h : Tendsto (fun w ↦ ‖φ w‖) (𝓝[slitRight r] (r : ℂ)) (𝓝 ‖(0 : ℂ)‖) :=
        (continuous_norm.tendsto (0 : ℂ)).comp (hφ_lim.mono_left nhdsWithin_le_nhds)
      rwa [norm_zero] at h
    refine hnorm_lim.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (slitRight r)
      (Metric.ball_mem_nhds (r : ℂ) (by
        have : r < r / lam := (lt_div_iff₀ h0).mpr (mul_lt_of_lt_one_right hr_pos h1)
        linarith : 0 < r / lam - r))] with w ⟨hw_slit, hw_ball⟩
    have hlw : (lam : ℂ) * w ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball] at hw_ball
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h0.le]
      have h1' : ‖w‖ ≤ ‖w - (r : ℂ)‖ + r := by
        have h := norm_add_le (w - (r : ℂ)) (r : ℂ)
        rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at h
        exact h
      rw [← dist_eq_norm] at h1'
      exact (mul_lt_mul_of_pos_left (by linarith : ‖w‖ < r / lam) h0).trans_eq
        (mul_div_cancel₀ r h0.ne')
    rw [← norm_pow, show (hZero lam h0 h1 w + (lam : ℂ) / 2) ^ 2 = φ w by
      dsimp only [φ]
      rw [← hZero_eqOn_gSeries h0 h1 hlw, hZero_functional_eq h0 h1 w hw_slit]
      ring]
  have hnorm0 : Tendsto (fun w ↦ ‖hZero lam h0 h1 w + (lam : ℂ) / 2‖)
      (𝓝[slitRight r] (r : ℂ)) (𝓝 0) := by
    convert (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hsq_lim using 1
    · ext w; exact (Real.sqrt_sq (norm_nonneg _)).symm
    · rw [Real.sqrt_zero]
  simpa [sub_eq_add_neg, neg_div] using
    (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0).sub_const ((lam : ℂ) / 2)

/-- Left/slit-plane boundary limit of `h₁` at `rHat` equals `-(lam : ℂ) / 2`. -/
theorem hOne_tendsto_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Tendsto (hOne lam h0 h1) (𝓝[slitRight (rHat lam h0 h1)] (rHat lam h0 h1 : ℂ))
      (𝓝 (-(lam : ℂ) / 2)) := by
  rw [hOne_def]
  convert tendsto_const_nhds.sub (hZero_tendsto_rHat h0 h1) using 1
  ring

/-- Boundary-extended Claim 3 (`HalburdKLM.tex:828`): extending `h₀, h₁` continuously to `rHat`
via `-(lam : ℂ) / 2`, they agree on `slitRight rHat ∪ {(rHat : ℂ)}` if and only if
`v₀ = rHat ∧ v₁ = rHat`. -/
theorem claim3_iff_rHat_boundary {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    let h₀Ext : ℂ → ℂ := fun w ↦
      if w = (rHat lam h0 h1 : ℂ) then -(lam : ℂ) / 2 else hZero lam h0 h1 w
    let h₁Ext : ℂ → ℂ := fun w ↦
      if w = (rHat lam h0 h1 : ℂ) then -(lam : ℂ) / 2 else hOne lam h0 h1 w
    ∀ {v₀ v₁ : ℂ}, v₀ ∈ slitRight (rHat lam h0 h1) ∪ {(rHat lam h0 h1 : ℂ)} →
      v₁ ∈ slitRight (rHat lam h0 h1) ∪ {(rHat lam h0 h1 : ℂ)} →
      (h₀Ext v₀ = h₁Ext v₁ ↔ v₀ = (rHat lam h0 h1 : ℂ) ∧ v₁ = (rHat lam h0 h1 : ℂ)) := by
  intro h₀Ext h₁Ext v₀ v₁ hv₀ hv₁
  constructor
  · intro heq
    by_cases h0r : v₀ = (rHat lam h0 h1 : ℂ) <;> by_cases h1r : v₁ = (rHat lam h0 h1 : ℂ)
    · exact ⟨h0r, h1r⟩
    · exfalso
      have hv₁s : v₁ ∈ slitRight (rHat lam h0 h1) := hv₁.resolve_right h1r
      have hv : hOne lam h0 h1 v₁ = -(lam : ℂ) / 2 := by
        simpa [h₀Ext, h₁Ext, h0r, h1r] using heq.symm
      exact hZero_mul_lam_add_ne_zero h0 h1 v₁ hv₁s (by
        rw [hOne_eq_sq h0 h1 hv₁s, hv]; ring)
    · exfalso
      have hv₀s : v₀ ∈ slitRight (rHat lam h0 h1) := hv₀.resolve_right h0r
      have hv : hZero lam h0 h1 v₀ = -(lam : ℂ) / 2 := by
        simpa [h₀Ext, h₁Ext, h0r, h1r] using heq
      exact hZero_mul_lam_add_ne_zero h0 h1 v₀ hv₀s (by
        rw [hZero_functional_eq h0 h1 v₀ hv₀s, hv]; ring)
    · exfalso
      exact hZero_ne_hOne_of_mem_slitRight h0 h1 (hv₀.resolve_right h0r) (hv₁.resolve_right h1r)
        (by simpa [h₀Ext, h₁Ext, h0r, h1r] using heq)
  · rintro ⟨rfl, rfl⟩; simp [h₀Ext, h₁Ext]

/-- Iterated quadratic pullback `F(z) ↦ F(z / lam)^2 + lam * F(z / lam)`. -/
noncomputable def iterSq (lam : ℝ) : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, F => F
  | j + 1, F => fun z ↦
      iterSq lam j F (z / (lam : ℂ)) ^ 2 + (lam : ℂ) * iterSq lam j F (z / (lam : ℂ))

/-- Zero-step evaluation of `iterSq`. -/
theorem iterSq_zero (lam : ℝ) (F : ℂ → ℂ) (z : ℂ) : iterSq lam 0 F z = F z := by
  rw [iterSq]

/-- Inductive step of `iterSq`. -/
theorem iterSq_succ (lam : ℝ) (j : ℕ) (F : ℂ → ℂ) (z : ℂ) :
    iterSq lam (j + 1) F z =
      iterSq lam j F (z / (lam : ℂ)) ^ 2 + (lam : ℂ) * iterSq lam j F (z / (lam : ℂ)) := by
  rw [iterSq]

/-- Composition law `iterSq lam (a + b) F = iterSq lam a (iterSq lam b F)`. -/
theorem iterSq_add (lam : ℝ) (a b : ℕ) (F : ℂ → ℂ) :
    iterSq lam (a + b) F = iterSq lam a (iterSq lam b F) := by
  induction a with
  | zero => simp [iterSq]
  | succ a ih => ext z; rw [Nat.succ_add, iterSq_succ, iterSq_succ, ih]

/-- Left-step law `iterSq lam (j + 1) F = iterSq lam j (iterSq lam 1 F)`. -/
theorem iterSq_succ_left (lam : ℝ) (j : ℕ) (F : ℂ → ℂ) :
    iterSq lam (j + 1) F = iterSq lam j (iterSq lam 1 F) :=
  iterSq_add lam j 1 F

private lemma iterSq_apply_pow_mul {lam : ℝ} (h0 : 0 < lam) (j : ℕ) (F : ℂ → ℂ) (w : ℂ) :
    iterSq lam (j + 1) F ((lam : ℂ) ^ (j + 1) * w) =
      iterSq lam j F ((lam : ℂ) ^ j * w) ^ 2 +
        (lam : ℂ) * iterSq lam j F ((lam : ℂ) ^ j * w) := by
  rw [iterSq_succ]
  have harg : (lam : ℂ) ^ (j + 1) * w / (lam : ℂ) = (lam : ℂ) ^ j * w := by
    rw [pow_succ]; field_simp [Complex.ofReal_ne_zero.mpr h0.ne']
  rw [harg]

/-- Pointwise equality propagates along `iterSq lam j _ (lam ^ j * _)`. -/
theorem iterSq_eq_of_eq {lam : ℝ} (h0 : 0 < lam) (j : ℕ) {F₁ F₂ : ℂ → ℂ} {v₁ v₂ : ℂ}
    (hF : F₁ v₁ = F₂ v₂) :
    iterSq lam j F₁ ((lam : ℂ) ^ j * v₁) = iterSq lam j F₂ ((lam : ℂ) ^ j * v₂) := by
  induction j with
  | zero => simpa [iterSq_zero] using hF
  | succ j ih => rw [iterSq_apply_pow_mul h0, iterSq_apply_pow_mul h0, ih]

/-- Analyticity of `iterSq lam j F` on the rescaled domain. -/
theorem analyticOnNhd_iterSq {lam : ℝ} (h0 : 0 < lam) (j : ℕ) {F : ℂ → ℂ} {W : Set ℂ}
    (hF : AnalyticOnNhd ℂ F W) :
    AnalyticOnNhd ℂ (iterSq lam j F) ((fun z : ℂ ↦ z / (lam : ℂ) ^ j) ⁻¹' W) := by
  induction j with
  | zero => simpa [iterSq] using hF
  | succ j ih =>
    have hmaps : Set.MapsTo (fun z : ℂ ↦ z / (lam : ℂ))
        ((fun z : ℂ ↦ z / (lam : ℂ) ^ (j + 1)) ⁻¹' W)
        ((fun z : ℂ ↦ z / (lam : ℂ) ^ j) ⁻¹' W) := fun z hz ↦ by
      rw [Set.mem_preimage] at hz ⊢; rwa [div_div, ← pow_succ']
    have hcomp := ih.comp (fun z _ ↦
      (analyticAt_id : AnalyticAt ℂ id z).div analyticAt_const
        (Complex.ofReal_ne_zero.mpr h0.ne')) hmaps
    exact (hcomp.pow 2).add (analyticOnNhd_const.mul hcomp)

/-- `iterSq` preserves `hZero` along `slitRight (rHat lam h0 h1)`. -/
theorem iterSq_hZero_pow_mul {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (j : ℕ) {w : ℂ}
    (hw : w ∈ slitRight (rHat lam h0 h1)) :
    iterSq lam j (hZero lam h0 h1) ((lam : ℂ) ^ j * w) =
      hZero lam h0 h1 ((lam : ℂ) ^ j * w) ∧
      (lam : ℂ) ^ j * w ∈ slitRight (rHat lam h0 h1) := by
  induction j with
  | zero => simpa [iterSq_zero] using hw
  | succ j ih =>
    have hmem := pow_mul_mem_slitRight h0 h1 (rHat_pos h0 h1) (j + 1) hw
    refine ⟨?_, hmem⟩
    rw [iterSq_apply_pow_mul h0, ih.1, add_comm, ← hZero_functional_eq h0 h1 _ ih.2,
      ← mul_assoc, ← pow_succ']

/-- `iterSq` maps `hOne` back to `hZero` for `j ≥ 1`. -/
theorem iterSq_hOne_pow_mul {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {j : ℕ} (hj : 1 ≤ j)
    {w : ℂ} (hw : w ∈ slitRight (rHat lam h0 h1)) :
    iterSq lam j (hOne lam h0 h1) ((lam : ℂ) ^ j * w) =
      hZero lam h0 h1 ((lam : ℂ) ^ j * w) ∧
      (lam : ℂ) ^ j * w ∈ slitRight (rHat lam h0 h1) := by
  rcases Nat.exists_eq_add_of_le' hj with ⟨m, rfl⟩
  induction m with
  | zero =>
    rw [Nat.zero_add, pow_one, iterSq_succ, iterSq_zero,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr h0.ne')]
    exact ⟨(hOne_eq_sq h0 h1 hw).symm,
      slitRight_mono (mul_le_of_le_one_left (rHat_pos h0 h1).le h1.le) (mul_mem_slitRight h0 hw)⟩
  | succ m ih =>
    obtain ⟨ih_eq, ih_mem⟩ := ih (Nat.le_add_left 1 m)
    have hmem := pow_mul_mem_slitRight h0 h1 (rHat_pos h0 h1) (m + 1 + 1) hw
    refine ⟨?_, hmem⟩
    rw [show m + 1 + 1 = (m + 1) + 1 by omega]
    rw [iterSq_apply_pow_mul h0, ih_eq, add_comm, ← hZero_functional_eq h0 h1 _ ih_mem,
      ← mul_assoc, ← pow_succ']

private lemma exists_bounded_open_preconnected_subset {U V : Set ℂ} (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) (hV_sub : V ⊆ U) (hV_ne : V.Nonempty) {v : ℂ} (hv : v ∈ U) :
    ∃ (W : Set ℂ) (R : ℝ) (z₀ : ℂ), 0 < R ∧ IsOpen W ∧ IsPreconnected W ∧ W ⊆ U ∧
      W ⊆ Metric.ball 0 R ∧ z₀ ∈ V ∩ W ∧ v ∈ W := by
  obtain ⟨z₀, hz₀V⟩ := hV_ne
  have hU_path : IsPathConnected U :=
    (hU_open.isConnected_iff_isPathConnected).mp ⟨⟨z₀, hV_sub hz₀V⟩, hU_conn⟩
  have hjoin := hU_path.joinedIn z₀ (hV_sub hz₀V) v hv
  let γ := hjoin.somePath
  let K : Set ℂ := Set.range γ
  have hK_comp : IsCompact K := isCompact_range γ.continuous
  have hK_conn : IsConnected K := by
    simpa [K] using isConnected_univ.image γ γ.continuous.continuousOn
  obtain ⟨δ, hδ_pos, hthick_sub⟩ := hK_comp.exists_thickening_subset_open hU_open
    (by rintro x ⟨t, rfl⟩; exact hjoin.somePath_mem t)
  let W : Set ℂ := Metric.thickening δ K
  have hW_eq : W = ⋃ x ∈ K, Metric.ball x δ := Metric.thickening_eq_biUnion_ball
  have hK_sub_W : K ⊆ W := Metric.self_subset_thickening hδ_pos K
  have hW_conn : IsPreconnected W := by
    intro u v' hu hv' hWuv ⟨a, haW, hau⟩ ⟨b, hbW, hbv⟩
    rw [hW_eq, Set.mem_iUnion₂] at haW hbW
    obtain ⟨x, hxK, hax⟩ := haW; obtain ⟨y, hyK, hby⟩ := hbW
    have hx_sub : Metric.ball x δ ⊆ W := by
      rw [hW_eq]; exact Set.subset_biUnion_of_mem (u := fun z ↦ Metric.ball z δ) hxK
    have hy_sub : Metric.ball y δ ⊆ W := by
      rw [hW_eq]; exact Set.subset_biUnion_of_mem (u := fun z ↦ Metric.ball z δ) hyK
    by_cases hxv : x ∈ v'
    · exact ((convex_ball x δ).isPreconnected u v' hu hv' (hx_sub.trans hWuv)
        ⟨a, hax, hau⟩ ⟨x, Metric.mem_ball_self hδ_pos, hxv⟩).mono
        (Set.inter_subset_inter_left _ hx_sub)
    · have hxu : x ∈ u := (hWuv (hK_sub_W hxK)).resolve_right hxv
      by_cases hyu : y ∈ u
      · exact ((convex_ball y δ).isPreconnected u v' hu hv' (hy_sub.trans hWuv)
          ⟨y, Metric.mem_ball_self hδ_pos, hyu⟩ ⟨b, hby, hbv⟩).mono
          (Set.inter_subset_inter_left _ hy_sub)
      · exact (hK_conn.isPreconnected u v' hu hv' (hK_sub_W.trans hWuv)
          ⟨x, hxK, hxu⟩ ⟨y, hyK, (hWuv (hK_sub_W hyK)).resolve_left hyu⟩).mono
          (Set.inter_subset_inter_left _ hK_sub_W)
  obtain ⟨R₀, hR₀⟩ := (hK_comp.isBounded.thickening (δ := δ)).subset_ball (0 : ℂ)
  refine ⟨W, max R₀ 1, z₀, by positivity, Metric.isOpen_thickening, hW_conn, hthick_sub,
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _)),
    ⟨hz₀V, hK_sub_W ⟨0, γ.source⟩⟩, hK_sub_W ⟨1, γ.target⟩⟩

private lemma iterSq_eq_gSeries_of_bounded {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {U V W : Set ℂ} {R ε : ℝ} {z₀ v : ℂ} {F : ℂ → ℂ} {N : ℕ}
    (hW_open : IsOpen W) (hW_conn : IsPreconnected W) (hW_sub : W ⊆ U)
    (hW_ball : W ⊆ Metric.ball 0 R) (hN_lt : lam ^ N * R < ε) (hε_le : ε ≤ rHat lam h0 h1)
    (hV_open : IsOpen V) (hz₀V : z₀ ∈ V) (hz₀W : z₀ ∈ W) (hvW : v ∈ W)
    (hF_an : AnalyticOnNhd ℂ F U)
    (hV_eq : ∀ w ∈ V, iterSq lam N F ((lam : ℂ) ^ N * w) =
      hZero lam h0 h1 ((lam : ℂ) ^ N * w) ∧ (lam : ℂ) ^ N * w ∈ slitRight (rHat lam h0 h1)) :
    (lam : ℂ) ^ N * v ∈ Metric.ball (0 : ℂ) ε ∧
      iterSq lam N F ((lam : ℂ) ^ N * v) = gSeries lam (-1) ((lam : ℂ) ^ N * v) := by
  have hlamN_ne : (lam : ℂ) ^ N ≠ 0 := pow_ne_zero N (Complex.ofReal_ne_zero.mpr h0.ne')
  let WN : Set ℂ := (fun z : ℂ ↦ z / (lam : ℂ) ^ N) ⁻¹' W
  have hWN_conn : IsPreconnected WN := by
    have heq' : WN = (fun w : ℂ ↦ (lam : ℂ) ^ N * w) '' W := by
      ext z; constructor
      · intro hz; exact ⟨z / (lam : ℂ) ^ N, hz, mul_div_cancel₀ _ hlamN_ne⟩
      · rintro ⟨w, hw, rfl⟩; rw [Set.mem_preimage, mul_div_cancel_left₀ _ hlamN_ne]; exact hw
    rw [heq']; exact hW_conn.image _ (continuous_const.mul continuous_id).continuousOn
  have hWN_ball : WN ⊆ Metric.ball (0 : ℂ) ε := fun z hz ↦ by
    have hmem := hW_ball hz
    rw [Metric.mem_ball, dist_zero_right, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg h0.le, div_lt_iff₀ (pow_pos h0 N)] at hmem
    rw [Metric.mem_ball, dist_zero_right]
    exact hmem.trans (by rwa [mul_comm])
  have hWN_rHat : WN ⊆ Metric.ball (0 : ℂ) (rHat lam h0 h1) :=
    hWN_ball.trans (Metric.ball_subset_ball hε_le)
  have hzN_mem : (lam : ℂ) ^ N * z₀ ∈ WN := by
    rw [Set.mem_preimage, mul_div_cancel_left₀ _ hlamN_ne]; exact hz₀W
  have hvN_mem : (lam : ℂ) ^ N * v ∈ WN := by
    rw [Set.mem_preimage, mul_div_cancel_left₀ _ hlamN_ne]; exact hvW
  have hEq' : Set.EqOn (iterSq lam N F) (gSeries lam (-1)) WN := by
    refine (analyticOnNhd_iterSq h0 N (hF_an.mono hW_sub)).eqOn_of_preconnected_of_eventuallyEq
      ((analyticOnNhd_gSeries_ball_rHat h0 h1).mono hWN_rHat) hWN_conn hzN_mem ?_
    have hz0_mem : (lam : ℂ) ^ N * z₀ ∈ (fun z : ℂ ↦ z / (lam : ℂ) ^ N) ⁻¹' (V ∩ W) := by
      simp [hlamN_ne, hz₀V, hz₀W]
    filter_upwards [((hV_open.inter hW_open).preimage (continuous_id.div_const _)).mem_nhds
      hz0_mem] with z hz
    change z / (lam : ℂ) ^ N ∈ V ∩ W at hz
    have hz_eq : z = (lam : ℂ) ^ N * (z / (lam : ℂ) ^ N) := (mul_div_cancel₀ _ hlamN_ne).symm
    nth_rw 1 [hz_eq]
    rw [(hV_eq _ hz.1).1, ← hz_eq, hZero_eqOn_gSeries h0 h1 (hWN_rHat hz.2)]
  exact ⟨hWN_ball hvN_mem, hEq' hvN_mem⟩

/-- If an analytic continuation `F` matches `hZero` after `m₀` quadratic steps and takes
the value `-lam^2 / 4` at `v`, then `v = lam * rHat`. -/
theorem iterSq_eq_neg_sq_div_four_imp {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {U V : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hV_sub : V ⊆ U) (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    {v : ℂ} (hv : v ∈ U) {F : ℂ → ℂ} (hF_an : AnalyticOnNhd ℂ F U)
    (m₀ : ℕ) (hV_eq : ∀ j ≥ m₀, ∀ w ∈ V,
      iterSq lam j F ((lam : ℂ) ^ j * w) = hZero lam h0 h1 ((lam : ℂ) ^ j * w) ∧
      (lam : ℂ) ^ j * w ∈ slitRight (rHat lam h0 h1))
    (hFv : F v = -(lam : ℂ) ^ 2 / 4) :
    v = (lam : ℂ) * (rHat lam h0 h1 : ℂ) := by
  obtain ⟨ε, hε_pos, hε_le, hinj⟩ := injOn_gSeries_ball_zero h0 h1
  obtain ⟨W, R, z₀, hR_pos, hW_open, hW_conn, hW_sub, hW_ball, ⟨hz₀V, hz₀W⟩, hvW⟩ :=
    exists_bounded_open_preconnected_subset hU_open hU_conn hV_sub hV_ne hv
  let r := rHat lam h0 h1
  have hr_pos := rHat_pos h0 h1
  let M : ℝ := max R (lam * r + 1)
  have hM_pos : 0 < M := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (div_pos hε_pos hM_pos) h1
  let N := max N₀ (max m₀ 1)
  have hN_lt : lam ^ N * M < ε := by
    have hpow_le : lam ^ N ≤ lam ^ N₀ := pow_le_pow_of_le_one h0.le h1.le (le_max_left _ _)
    have h1' := mul_lt_mul_of_pos_right hN₀ hM_pos
    rw [div_mul_cancel₀ _ hM_pos.ne'] at h1'
    exact (mul_le_mul_of_nonneg_right hpow_le hM_pos.le).trans_lt h1'
  have hN_R : lam ^ N * R < ε :=
    (mul_le_mul_of_nonneg_left (le_max_left R _) (pow_nonneg h0.le N)).trans_lt hN_lt
  have hv_res := iterSq_eq_gSeries_of_bounded h0 h1 hW_open hW_conn hW_sub hW_ball hN_R hε_le
    hV_open hz₀V hz₀W hvW hF_an (hV_eq N ((le_max_left m₀ 1).trans (le_max_right _ _)))
  have hFv' : F v = hZero lam h0 h1 ((lam : ℂ) * (r : ℂ)) := by
    rw [hZero_eqOn_gSeries h0 h1 (lam_mul_rHat_ball h0 h1), gSeries_lam_mul_rHat h0 h1, hFv]
  have hN_r : (lam : ℂ) ^ N * ((lam : ℂ) * (r : ℂ)) ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h0.le, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact (mul_le_mul_of_nonneg_left (by dsimp [M]; exact (le_max_right R _).trans' (by linarith))
      (pow_nonneg h0.le N)).trans_lt hN_lt
  have hgeq : gSeries lam (-1) ((lam : ℂ) ^ N * v) =
      gSeries lam (-1) ((lam : ℂ) ^ N * ((lam : ℂ) * (r : ℂ))) := by
    rw [← hv_res.2, iterSq_eq_of_eq h0 N hFv',
      (iterSq_hZero_pow_mul h0 h1 N (ball_subset_slitRight hr_pos (lam_mul_rHat_ball h0 h1))).1,
      hZero_eqOn_gSeries h0 h1 (Metric.ball_subset_ball hε_le hN_r)]
  exact mul_left_cancel₀ (pow_ne_zero N (Complex.ofReal_ne_zero.mpr h0.ne'))
    (hinj hv_res.1 hN_r hgeq)

/-- Any analytic continuation `F` of `hOne` on an open connected set `U` satisfying
`F v = -(lam : ℂ) ^ 2 / 4` must satisfy `v = (lam : ℂ) * (rHat lam h0 h1 : ℂ)`. -/
theorem hOne_analyticContinuation_eq_neg_sq_div_four_imp {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {U V : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hV_sub : V ⊆ U ∩ slitRight (rHat lam h0 h1)) (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    {v : ℂ} (hv : v ∈ U) {F : ℂ → ℂ} (hF_an : AnalyticOnNhd ℂ F U)
    (hF_eq : Set.EqOn F (hOne lam h0 h1) V) (hFv : F v = -(lam : ℂ) ^ 2 / 4) :
    v = (lam : ℂ) * (rHat lam h0 h1 : ℂ) := by
  refine iterSq_eq_neg_sq_div_four_imp h0 h1 hU_open hU_conn
    (hV_sub.trans Set.inter_subset_left) hV_open hV_ne hv hF_an 1 (fun j hj w hw ↦ ?_) hFv
  rw [iterSq_eq_of_eq h0 j (hF_eq hw)]
  exact iterSq_hOne_pow_mul h0 h1 hj (hV_sub hw).2

/-- Any analytic continuation `F` of `hZero` on an open connected set `U` satisfying
`F v = -(lam : ℂ) ^ 2 / 4` must satisfy `v = (lam : ℂ) * (rHat lam h0 h1 : ℂ)`. -/
theorem hZero_analyticContinuation_eq_neg_sq_div_four_imp {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {U V : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hV_sub : V ⊆ U ∩ slitRight (rHat lam h0 h1)) (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    {v : ℂ} (hv : v ∈ U) {F : ℂ → ℂ} (hF_an : AnalyticOnNhd ℂ F U)
    (hF_eq : Set.EqOn F (hZero lam h0 h1) V) (hFv : F v = -(lam : ℂ) ^ 2 / 4) :
    v = (lam : ℂ) * (rHat lam h0 h1 : ℂ) := by
  refine iterSq_eq_neg_sq_div_four_imp h0 h1 hU_open hU_conn
    (hV_sub.trans Set.inter_subset_left) hV_open hV_ne hv hF_an 0 (fun j _ w hw ↦ ?_) hFv
  rw [iterSq_eq_of_eq h0 j (hF_eq hw)]
  exact iterSq_hZero_pow_mul h0 h1 j (hV_sub hw).2

/-- General Claim 3 equality lemma: any analytic continuations `F₀, F₁` of `h₀, h₁` on open
connected sets `U₀, U₁` agreeing at `v₀ ∈ U₀, v₁ ∈ U₁` must satisfy `v₀ = v₁`. -/
theorem claim3_analyticContinuation_eq_imp_eq {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {U₀ U₁ V₀ V₁ : Set ℂ} (hU₀_open : IsOpen U₀) (hU₀_conn : IsPreconnected U₀)
    (hU₁_open : IsOpen U₁) (hU₁_conn : IsPreconnected U₁)
    (hV₀_sub : V₀ ⊆ U₀ ∩ slitRight (rHat lam h0 h1)) (hV₀_open : IsOpen V₀) (hV₀_ne : V₀.Nonempty)
    (hV₁_sub : V₁ ⊆ U₁ ∩ slitRight (rHat lam h0 h1)) (hV₁_open : IsOpen V₁) (hV₁_ne : V₁.Nonempty)
    {v₀ v₁ : ℂ} (hv₀ : v₀ ∈ U₀) (hv₁ : v₁ ∈ U₁)
    {F₀ F₁ : ℂ → ℂ} (hF₀ : AnalyticOnNhd ℂ F₀ U₀) (hF₁ : AnalyticOnNhd ℂ F₁ U₁)
    (hF₀_eq : Set.EqOn F₀ (hZero lam h0 h1) V₀) (hF₁_eq : Set.EqOn F₁ (hOne lam h0 h1) V₁)
    (heq : F₀ v₀ = F₁ v₁) : v₀ = v₁ := by
  obtain ⟨ε, hε_pos, hε_le, hinj⟩ := injOn_gSeries_ball_zero h0 h1
  obtain ⟨W₀, R₀, z₀, hR₀_pos, hW₀_open, hW₀_conn, hW₀_sub, hW₀_ball, ⟨hz₀V, hz₀W⟩, hv₀W⟩ :=
    exists_bounded_open_preconnected_subset hU₀_open hU₀_conn
      (hV₀_sub.trans Set.inter_subset_left) hV₀_ne hv₀
  obtain ⟨W₁, R₁, z₁, _, hW₁_open, hW₁_conn, hW₁_sub, hW₁_ball, ⟨hz₁V, hz₁W⟩, hv₁W⟩ :=
    exists_bounded_open_preconnected_subset hU₁_open hU₁_conn
      (hV₁_sub.trans Set.inter_subset_left) hV₁_ne hv₁
  let R := max R₀ R₁
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos (le_max_left R₀ R₁)
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (div_pos hε_pos hR_pos) h1
  let N := max N₀ 1
  have hN_lt : lam ^ N * R < ε := by
    have hpow_le : lam ^ N ≤ lam ^ N₀ := pow_le_pow_of_le_one h0.le h1.le (le_max_left _ _)
    have h1' := mul_lt_mul_of_pos_right hN₀ hR_pos
    rw [div_mul_cancel₀ _ hR_pos.ne'] at h1'
    exact (mul_le_mul_of_nonneg_right hpow_le hR_pos.le).trans_lt h1'
  have h0_res := iterSq_eq_gSeries_of_bounded h0 h1 hW₀_open hW₀_conn hW₀_sub
    (hW₀_ball.trans (Metric.ball_subset_ball (le_max_left _ _))) hN_lt hε_le hV₀_open hz₀V hz₀W
    hv₀W hF₀ (fun w hw ↦ by
      rw [iterSq_eq_of_eq h0 N (hF₀_eq hw)]; exact iterSq_hZero_pow_mul h0 h1 N (hV₀_sub hw).2)
  have h1_res := iterSq_eq_gSeries_of_bounded h0 h1 hW₁_open hW₁_conn hW₁_sub
    (hW₁_ball.trans (Metric.ball_subset_ball (le_max_right _ _))) hN_lt hε_le hV₁_open hz₁V hz₁W
    hv₁W hF₁ (fun w hw ↦ by
      rw [iterSq_eq_of_eq h0 N (hF₁_eq hw)]
      exact iterSq_hOne_pow_mul h0 h1 (le_max_right N₀ 1) (hV₁_sub hw).2)
  have hgeq : gSeries lam (-1) ((lam : ℂ) ^ N * v₀) =
      gSeries lam (-1) ((lam : ℂ) ^ N * v₁) := by
    rw [← h0_res.2, ← h1_res.2]; exact iterSq_eq_of_eq h0 N heq
  exact mul_left_cancel₀ (pow_ne_zero N (Complex.ofReal_ne_zero.mpr h0.ne'))
    (hinj h0_res.1 h1_res.1 hgeq)

/-- Branch-point set `branchSet lam h0 h1 m = {rHat * lam ^ (-(k + m)) | k : ℕ}`
(`HalburdKLM.tex:689, 825, 866, 897`). -/
def branchSet (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (m : ℕ) : Set ℂ :=
  {((rHat lam h0 h1 * lam ^ (-((k + m : ℕ) : ℤ)) : ℝ) : ℂ) | k : ℕ}

theorem branchSet_def (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (m : ℕ) :
    branchSet lam h0 h1 m =
      {((rHat lam h0 h1 * lam ^ (-((k + m : ℕ) : ℤ)) : ℝ) : ℂ) | k : ℕ} := by
  rw [branchSet]

@[simp] theorem mem_branchSet_iff {lam : ℝ} {h0 : 0 < lam} {h1 : lam < 1} {m : ℕ} {w : ℂ} :
    w ∈ branchSet lam h0 h1 m ↔
      ∃ k : ℕ, ((rHat lam h0 h1 * lam ^ (-((k + m : ℕ) : ℤ)) : ℝ) : ℂ) = w := by
  rw [branchSet_def, mem_ofPred_eq]

/-- No function matching `hZero` or `hOne` after `N` quadratic steps in the upper half-plane
extends analytically across `rHat * lam ^ (-N)`. -/
theorem not_analytic_at_branchPoint_of_iterSq {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (N : ℕ) {U : Set ℂ} (hU_open : IsOpen U)
    (hwU : ((rHat lam h0 h1 * lam ^ (-(N : ℤ)) : ℝ) : ℂ) ∈ U)
    {F : ℂ → ℂ} (hF_an : AnalyticOnNhd ℂ F U) (b : Bool)
    (hEq : ∀ w ∈ U ∩ {w : ℂ | 0 < w.im},
      (if b then -(lam : ℂ) - iterSq lam N F ((lam : ℂ) ^ N * w)
        else iterSq lam N F ((lam : ℂ) ^ N * w)) = hZero lam h0 h1 ((lam : ℂ) ^ N * w)) :
    False := by
  let r := rHat lam h0 h1
  have hr_pos : 0 < r := rHat_pos h0 h1
  let w₀ : ℂ := ((r * lam ^ (-(N : ℤ)) : ℝ) : ℂ)
  obtain ⟨δ, hδ_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open w₀ hwU
  let δ' : ℝ := lam ^ N * δ
  have hδ'_pos : 0 < δ' := mul_pos (pow_pos h0 N) hδ_pos
  have hlamN_ne : (lam : ℂ) ^ N ≠ 0 := pow_ne_zero N (Complex.ofReal_ne_zero.mpr h0.ne')
  have hmaps : Set.MapsTo (fun z : ℂ ↦ z / (lam : ℂ) ^ N)
      (Metric.ball (r : ℂ) δ') (Metric.ball w₀ δ) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    rw [show z / (lam : ℂ) ^ N - w₀ = (z - (r : ℂ)) / (lam : ℂ) ^ N by
      dsimp only [w₀]; push_cast; rw [zpow_neg, zpow_natCast]; field_simp [hlamN_ne],
      norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le,
      div_lt_iff₀ (pow_pos h0 N)]
    simpa [δ', mul_comm] using hz
  let G : ℂ → ℂ := if b then fun z ↦ -(lam : ℂ) - iterSq lam N F z else iterSq lam N F
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball (r : ℂ) δ') := by
    have hIt : AnalyticOnNhd ℂ (iterSq lam N F) (Metric.ball (r : ℂ) δ') :=
      (analyticOnNhd_iterSq h0 N (hF_an.mono hball_U)).mono hmaps
    cases b <;> [exact hIt; exact analyticOnNhd_const.sub hIt]
  have hG_im : ∀ z ∈ Metric.ball (r : ℂ) δ', 0 < z.im → G z = hZero lam h0 h1 z := by
    intro z hz hzim
    have hz_div_im : 0 < (z / (lam : ℂ) ^ N).im := by
      rw [← Complex.ofReal_pow, Complex.div_ofReal_im]; exact div_pos hzim (pow_pos h0 N)
    have hz_eq : z = (lam : ℂ) ^ N * (z / (lam : ℂ) ^ N) := (mul_div_cancel₀ _ hlamN_ne).symm
    have hmem : z / (lam : ℂ) ^ N ∈ U ∩ {w : ℂ | 0 < w.im} :=
      ⟨hball_U (hmaps hz), hz_div_im⟩
    have h1' := hEq _ hmem
    rw [← hz_eq] at h1'
    cases b <;> simpa [G] using h1'
  let t : ℝ := min (δ' / 4) (r / 4)
  have ht_pos : 0 < t := by positivity
  let z_test : ℂ := ((r - t : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hz_test_r : z_test ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖z_test‖ ^ 2 = (r - t) ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z_test]; ring
    have hlt : (r - t) ^ 2 + t ^ 2 < r ^ 2 := by nlinarith [min_le_right (δ' / 4) (r / 4)]
    nlinarith [norm_nonneg z_test]
  have hz_test_d : z_test ∈ Metric.ball (r : ℂ) δ' := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : z_test - (r : ℂ) = ((-t : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      dsimp [z_test]; push_cast; ring
    have hsq : ‖z_test - (r : ℂ)‖ ^ 2 = 2 * t ^ 2 := by
      rw [hdiff, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hlt : 2 * t ^ 2 < δ' ^ 2 := by nlinarith [min_le_left (δ' / 4) (r / 4)]
    nlinarith [norm_nonneg (z_test - (r : ℂ))]
  have hEq_ball : Set.EqOn G (gSeries lam (-1))
      (Metric.ball (r : ℂ) δ' ∩ Metric.ball (0 : ℂ) r) := by
    refine (hG_an.mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((analyticOnNhd_gSeries_ball_rHat h0 h1).mono Set.inter_subset_right)
      ((convex_ball (r : ℂ) δ').inter (convex_ball (0 : ℂ) r)).isPreconnected
      ⟨hz_test_d, hz_test_r⟩ ?_
    have him_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [((Metric.isOpen_ball.inter Metric.isOpen_ball).inter him_open).mem_nhds
      ⟨⟨hz_test_d, hz_test_r⟩, by simp [z_test, ht_pos]⟩] with z ⟨⟨hz1, hz2⟩, hzim⟩
    rw [hG_im z hz1 hzim, hZero_eqOn_gSeries h0 h1 hz2]
  exact (claim1_branch_point_at_rHat h0 h1).2.2.2.2 (Metric.ball (r : ℂ) δ') G
    Metric.isOpen_ball (Metric.mem_ball_self hδ'_pos) hG_an hEq_ball

/-- Claim 2, singular part (`HalburdKLM.tex:689-696`): `h₀` admits no analytic continuation
across any branch point `w₀ ∈ branchSet lam h0 h1 0` even from the upper half-plane. -/
theorem hZero_not_analytic_at_branchSet {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ branchSet lam h0 h1 0) {U : Set ℂ} (hU_open : IsOpen U)
    (hw₀U : w₀ ∈ U) {F : ℂ → ℂ} (hF_an : AnalyticOnNhd ℂ F U)
    (hF_eq : Set.EqOn F (hZero lam h0 h1) (U ∩ {w : ℂ | 0 < w.im})) : False := by
  obtain ⟨k, rfl⟩ := mem_branchSet_iff.mp hw₀
  refine not_analytic_at_branchPoint_of_iterSq h0 h1 k hU_open (by simpa using hw₀U) hF_an false
    (fun w hw ↦ ?_)
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iterSq_eq_of_eq h0 k (hF_eq hw)]
  exact (iterSq_hZero_pow_mul h0 h1 k (mem_slitRight_iff.mpr (Or.inl hw.2.ne'))).1

end BaseBranchH0H1Core

end Papers.arxiv_2502_03955
