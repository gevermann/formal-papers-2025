/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Betken, Aljosa Marjanovic, Katharina
   Proksch, "Extending Characterizations of Multivariate Laws via Distance Distributions",
   arXiv:2511.04870, https://arxiv.org/abs/2511.04870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Papers.arxiv_2511_04870.Characterization

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Canberra Distance: Volume Regularity and Standard Normal Characterization

Formalization of the Canberra distance (`\label{eqn::Canberra_k}`, `\label{eqn::Phi_Canberra_1D}`,
`\label{bsp::Canberra}`): 1D ball shapes and volumes (`\label{eqn::Canberra_1D_cube}`,
`\label{eqn::Phi_1D}`), higher-dimensional rectangular bounds (`\label{eqn::Canberra_upper}`,
`\label{eqn::Canberra_lower}`), volume regularity with ratio `δ(x, ξ) = ∏ i, |x i / ξ i|`,
unboundedness of `δ` and failure of Ahlfors regularity, and the multivariate standard normal
characterization under standard Lean axioms.

## Main declarations

- `canberra1D`, `canberraDist`, `canberraDelta`, `stdNormalPi`: definitions and basic properties.
- `hBall_canberra1D_pos`, `hBall_canberra1D_neg`, `hBall_canberra1D_zero_lt_one`,
  `hBall_canberra1D_zero_one`, `hBall_canberra1D_zero_gt_one`, `hBallVolume_canberra1D`: 1D theory.
- `hBall_canberraDist_subset`, `pi_hBall_subset_hBall_canberraDist`, `hBallVolume_canberraDist_le`,
  `le_hBallVolume_canberraDist`, `hBallVolume_canberraDist_eq_zero_of_exists_zero`,
  `ae_ne_zero_pi`: `k`-dimensional enclosures, volume bounds, and a.e. nonvanishing coordinates.
- `isVolumeRegular_canberraDist`, `not_isAhlforsRegularDist_canberraDist`,
  `not_bddAbove_canberraDelta`: volume regularity, non-Ahlfors property, and unboundedness of `δ`.
- `isProbDensity_stdNormalPi`, `isHLebesgueDiffAt_canberraDist_of_continuous`,
  `hasUnifBoundedCenteredOsc_canberraDist_stdNormalPi`,
  `integrable_stdNormalPi_mul_canberraDelta`, `integrable_stdNormalPi_sq_mul_canberraDelta`,
  `canberra_stdNormal_characterization`, `claimed_stdNormal_integral_ne_one`: standard normal
  density verification, characterization, and normalization counterexample.

## Source correspondence

- `main.tex` (`arXiv:2511.04870`): Section 1 (lines 141--153) and
  Section 3, Example 2 (`\label{bsp::Canberra}`, lines 610--700).

## Formalization notes

Two mathematical discrepancies in Example 2 (`\label{bsp::Canberra}`):
1. For strict open balls `B_t(0) = {y | h(0, y) < t}`, `B_1(0) = {0}` has measure `0`, while
   `B_t(0) = ℝ` holds for `t > 1` (main.tex lines 644--654 wrote `t ≥ 1`; see
   `hBall_canberra1D_zero_one`).
2. `stdNormalPi` carries the normalized `k`-dimensional factor `(2 * π) ^ (-k / 2)`, whereas
   main.tex lines 688 and 695 wrote `(2 * π) ^ (-1 / 2)` without the `k`-exponent, which does not
   integrate to `1` for `k ≥ 2` (`claimed_stdNormal_integral_ne_one`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04870

section DefinitionsAndBasicProperties

/-- One-dimensional Canberra distance `|x - y| / (|x| + |y|)` guarded by `0` at `x = y = 0`. -/
@[expose] noncomputable def canberra1D (x y : ℝ) : ℝ :=
  if |x| + |y| = 0 then 0 else |x - y| / (|x| + |y|)

/-- Definitional unfolding of `canberra1D`. -/
theorem canberra1D_def :
    canberra1D = fun x y : ℝ ↦ if |x| + |y| = 0 then 0 else |x - y| / (|x| + |y|) := rfl

/-- Evaluation of `canberra1D`. -/
@[simp, grind =]
theorem canberra1D_apply (x y : ℝ) :
    canberra1D x y = if |x| + |y| = 0 then 0 else |x - y| / (|x| + |y|) := rfl

/-- The `k`-dimensional Canberra distance `∑ i, canberra1D (x i) (y i)`. -/
@[expose] noncomputable def canberraDist (k : ℕ) (x y : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, canberra1D (x i) (y i)

/-- Definitional unfolding of `canberraDist`. -/
theorem canberraDist_def (k : ℕ) :
    canberraDist k = fun x y : Fin k → ℝ ↦ ∑ i : Fin k, canberra1D (x i) (y i) := rfl

/-- Evaluation of `canberraDist`. -/
@[simp, grind =]
theorem canberraDist_apply (k : ℕ) (x y : Fin k → ℝ) :
    canberraDist k x y = ∑ i : Fin k, canberra1D (x i) (y i) := rfl

/-- Asymptotic ball-volume ratio `δ(x, y) = ∏ i, |x i / y i|` for the Canberra distance. -/
@[expose] noncomputable def canberraDelta (k : ℕ) (x y : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, |x i / y i|

/-- Definitional unfolding of `canberraDelta`. -/
theorem canberraDelta_def (k : ℕ) :
    canberraDelta k = fun x y : Fin k → ℝ ↦ ∏ i : Fin k, |x i / y i| := rfl

/-- Evaluation of `canberraDelta`. -/
@[simp, grind =]
theorem canberraDelta_apply (k : ℕ) (x y : Fin k → ℝ) :
    canberraDelta k x y = ∏ i : Fin k, |x i / y i| := rfl

/-- Nonnegativity of `canberra1D`. -/
theorem canberra1D_nonneg (x y : ℝ) : 0 ≤ canberra1D x y := by
  rw [canberra1D_apply]; split_ifs
  · exact le_rfl
  · positivity

/-- Upper bound `canberra1D x y ≤ 1` for all `x, y : ℝ`. -/
theorem canberra1D_le_one (x y : ℝ) : canberra1D x y ≤ 1 := by
  rw [canberra1D_apply]; split_ifs with h0
  · norm_num
  · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))).mpr (abs_sub _ _)

/-- Identity of indiscernibles for `canberra1D`. -/
theorem canberra1D_eq_zero_iff (x y : ℝ) : canberra1D x y = 0 ↔ x = y := by
  rw [canberra1D_apply]; split_ifs with h0
  · have hx0 : |x| = 0 := by linarith [abs_nonneg x, abs_nonneg y]
    have hy0 : |y| = 0 := by linarith [abs_nonneg x, abs_nonneg y]
    simp [abs_eq_zero.mp hx0, abs_eq_zero.mp hy0]
  · have hpos : 0 < |x| + |y| := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_eq_zero_iff, abs_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.resolve_right hpos.ne', fun h ↦ Or.inl h⟩

/-- `canberra1D` is a generalized distance function on `ℝ`. -/
theorem canberra1D_isGenDist : IsGenDist canberra1D :=
  ⟨canberra1D_nonneg, canberra1D_eq_zero_iff⟩

/-- Symmetry of `canberra1D`. -/
theorem canberra1D_symm (x y : ℝ) : canberra1D x y = canberra1D y x := by
  simp only [canberra1D_apply, add_comm |x| |y|, abs_sub_comm x y]

/-- Reflection invariance of `canberra1D`. -/
theorem canberra1D_neg_neg (x y : ℝ) : canberra1D (-x) (-y) = canberra1D x y := by
  simp only [canberra1D_apply, abs_neg, show -x - -y = -(x - y) by ring]

/-- Joint measurability of `canberra1D` on `ℝ × ℝ`. -/
theorem measurable_canberra1D : Measurable (Function.uncurry canberra1D) := by
  have hfun : Function.uncurry canberra1D = fun p : ℝ × ℝ ↦
      if |p.1| + |p.2| = 0 then 0 else |p.1 - p.2| / (|p.1| + |p.2|) := by
    ext ⟨x, y⟩; simp [canberra1D_apply]
  rw [hfun]
  have hm_sum : Measurable (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) :=
    (continuous_fst.abs.add continuous_snd.abs).measurable
  have hm_diff : Measurable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) :=
    (continuous_fst.sub continuous_snd).abs.measurable
  exact Measurable.ite (hm_sum (measurableSet_singleton 0)) measurable_const (hm_diff.div hm_sum)

/-- `canberraDist k` is a generalized distance function on `Fin k → ℝ`. -/
theorem canberraDist_isGenDist (k : ℕ) : IsGenDist (canberraDist k) := by
  refine ⟨fun x y ↦ Finset.sum_nonneg fun i _ ↦ canberra1D_nonneg (x i) (y i), fun x y ↦ ?_⟩
  rw [canberraDist_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ canberra1D_nonneg (x i) (y i)]
  simp only [Finset.mem_univ, forall_true_left, canberra1D_eq_zero_iff]
  exact ⟨funext, fun h ↦ by simp [h]⟩

/-- Symmetry of `canberraDist k`. -/
theorem canberraDist_symm (k : ℕ) (x y : Fin k → ℝ) :
    canberraDist k x y = canberraDist k y x :=
  Finset.sum_congr rfl fun i _ ↦ canberra1D_symm (x i) (y i)

/-- Joint measurability of `canberraDist k` on `(Fin k → ℝ) × (Fin k → ℝ)`. -/
theorem measurable_canberraDist (k : ℕ) : Measurable (Function.uncurry (canberraDist k)) := by
  have hfun : Function.uncurry (canberraDist k) =
      fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ ∑ i : Fin k, canberra1D (p.1 i) (p.2 i) := by
    ext ⟨x, y⟩; simp [canberraDist_apply]
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hm : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      Function.uncurry canberra1D (p.1 i, p.2 i)) :=
    measurable_canberra1D.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  simpa [Function.uncurry_apply_pair] using hm

end DefinitionsAndBasicProperties

section Canberra1D

/-- Exact description of a 1D Canberra ball centered at `x > 0` for `0 < t < 1`. -/
theorem hBall_canberra1D_pos {x t : ℝ} (hx : 0 < x) (ht0 : 0 < t) (ht1 : t < 1) :
    hBall canberra1D x t = Ioo (x * (1 - t) / (1 + t)) (x * (1 + t) / (1 - t)) := by
  ext y; rw [mem_hBall, mem_Ioo, canberra1D_apply]
  have hsum_pos : 0 < |x| + |y| := by positivity
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum_pos.ne']
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have h1pt : 0 < 1 + t := by linarith
  by_cases hy : 0 < y
  · rw [abs_of_pos hx, abs_of_pos hy, div_lt_iff₀ (add_pos hx hy), abs_lt]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(div_lt_iff₀ h1pt).mpr (by nlinarith),
      (lt_div_iff₀ h1mt).mpr (by nlinarith)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    have h1' := (div_lt_iff₀ h1pt).mp h1
    have h2' := (lt_div_iff₀ h1mt).mp h2
    exact ⟨by linarith, by linarith⟩
  · have hy0 : y ≤ 0 := le_of_not_gt hy
    have hlo : 0 < x * (1 - t) / (1 + t) := by positivity
    rw [abs_of_pos hx, abs_of_nonpos hy0, abs_of_pos (by linarith : 0 < x - y),
      show x - y = x + -y by ring, div_self (by linarith : x + -y ≠ 0)]
    exact ⟨fun hlt ↦ absurd hlt ht1.not_gt, fun ⟨h1, _⟩ ↦ by linarith⟩

/-- Exact description of a 1D Canberra ball centered at `x < 0` for `0 < t < 1`. -/
theorem hBall_canberra1D_neg {x t : ℝ} (hx : x < 0) (ht0 : 0 < t) (ht1 : t < 1) :
    hBall canberra1D x t = Ioo (x * (1 + t) / (1 - t)) (x * (1 - t) / (1 + t)) := by
  ext y; rw [mem_hBall, mem_Ioo, ← canberra1D_neg_neg x y]
  have hmem : -y ∈ hBall canberra1D (-x) t ↔
      -y ∈ Ioo ((-x) * (1 - t) / (1 + t)) ((-x) * (1 + t) / (1 - t)) := by
    rw [hBall_canberra1D_pos (neg_pos.mpr hx) ht0 ht1]
  rw [mem_hBall, mem_Ioo] at hmem; rw [hmem]
  have e1 : (-x) * (1 + t) / (1 - t) = -(x * (1 + t) / (1 - t)) := by ring
  have e2 : (-x) * (1 - t) / (1 + t) = -(x * (1 - t) / (1 + t)) := by ring
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma hBall_canberra1D_zero_of_le_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    hBall canberra1D 0 t = {0} := by
  ext y; rw [mem_hBall, mem_singleton_iff, canberra1D_apply]
  by_cases hy : y = 0
  · subst hy; simp [ht0]
  · have hsum : |0| + |y| = |y| := by simp
    have hne : |0| + |y| ≠ 0 := by simpa [hsum] using hy
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_sub, abs_neg, hsum,
      div_self (abs_ne_zero.mpr hy)]
    exact ⟨fun h ↦ absurd h ht1.not_gt, fun h ↦ absurd h hy⟩

/-- For `0 < t < 1`, the 1D Canberra ball centered at `0` is `{0}`. -/
theorem hBall_canberra1D_zero_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    hBall canberra1D 0 t = {0} :=
  hBall_canberra1D_zero_of_le_one ht0 ht1.le

/-- For `0 < t < 1`, the 1D Canberra ball volume centered at `0` is `0`. -/
theorem hBallVolume_canberra1D_zero_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    hBallVolume volume canberra1D 0 t = 0 := by
  rw [hBallVolume_def, hBall_canberra1D_zero_lt_one ht0 ht1, Real.volume_singleton,
    ENNReal.toReal_zero]

/-- At radius `t = 1`, the strict 1D Canberra ball centered at `0` is `{0}`. -/
theorem hBall_canberra1D_zero_one : hBall canberra1D 0 1 = {0} :=
  hBall_canberra1D_zero_of_le_one zero_lt_one le_rfl

/-- For `1 < t`, the 1D Canberra ball centered at `0` is `Set.univ` (and has infinite measure). -/
theorem hBall_canberra1D_zero_gt_one {t : ℝ} (ht1 : 1 < t) :
    hBall canberra1D 0 t = Set.univ ∧ volume (hBall canberra1D 0 t) = ⊤ := by
  have hball : hBall canberra1D 0 t = Set.univ := by
    ext y; simp only [mem_hBall, mem_univ, iff_true]
    exact lt_of_le_of_lt (canberra1D_le_one 0 y) ht1
  exact ⟨hball, by rw [hball, Real.volume_univ]⟩

private lemma volume_hBall_canberra1D_eq {x t : ℝ} (hx : x ≠ 0) (ht0 : 0 < t) (ht1 : t < 1) :
    volume (hBall canberra1D x t) = ENNReal.ofReal (4 * t * |x| / (1 - t ^ 2)) := by
  have h1mt : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have h1pt : 1 + t ≠ 0 := by linarith
  have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
  rcases hx.lt_or_gt with hxneg | hxpos
  · rw [hBall_canberra1D_neg hxneg ht0 ht1, Real.volume_Ioo]
    congr 1; rw [abs_of_neg hxneg]; field_simp [h1mt, h1pt, hden]; ring
  · rw [hBall_canberra1D_pos hxpos ht0 ht1, Real.volume_Ioo]
    congr 1; rw [abs_of_pos hxpos]; field_simp [h1mt, h1pt, hden]; ring

/-- Exact 1D Canberra ball volume `Φ(x, t) = 4 t |x| / (1 - t^2)` for `x ≠ 0` and `0 < t < 1`. -/
theorem hBallVolume_canberra1D {x t : ℝ} (hx : x ≠ 0) (ht0 : 0 < t) (ht1 : t < 1) :
    hBallVolume volume canberra1D x t = 4 * t * |x| / (1 - t ^ 2) := by
  rw [hBallVolume_def, volume_hBall_canberra1D_eq hx ht0 ht1, ENNReal.toReal_ofReal]
  have hden : 0 < 1 - t ^ 2 := by nlinarith
  positivity

end Canberra1D

section CanberraHigherDim

/-- Every `k`-dimensional Canberra ball lies in the product of 1D Canberra balls of radius `t`. -/
theorem hBall_canberraDist_subset (k : ℕ) (x : Fin k → ℝ) (t : ℝ) :
    hBall (canberraDist k) x t ⊆ Set.univ.pi (fun i ↦ hBall canberra1D (x i) t) := by
  intro y hy i _; rw [mem_hBall] at hy ⊢; rw [canberraDist_apply] at hy
  exact lt_of_le_of_lt
    (Finset.single_le_sum (fun j _ ↦ canberra1D_nonneg (x j) (y j)) (Finset.mem_univ i)) hy

/-- For `1 ≤ k`, the product of 1D Canberra balls of radius `t / k` is contained in the
`k`-dimensional Canberra ball of radius `t`. -/
theorem pi_hBall_subset_hBall_canberraDist {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) (t : ℝ) :
    Set.univ.pi (fun i ↦ hBall canberra1D (x i) (t / k)) ⊆ hBall (canberraDist k) x t := by
  intro y hy; rw [mem_hBall, canberraDist_apply]
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ (mem_hBall.mp (hy i (mem_univ i)))
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hk_ne] at hlt

private lemma volume_pi_hBall_canberra1D {k : ℕ} {x : Fin k → ℝ} {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hx : ∀ i, x i ≠ 0) :
    volume (Set.univ.pi (fun i ↦ hBall canberra1D (x i) s)) =
      ENNReal.ofReal ((4 * s / (1 - s ^ 2)) ^ k * ∏ i : Fin k, |x i|) := by
  rw [MeasureTheory.volume_pi_pi]
  simp_rw [fun i : Fin k ↦ volume_hBall_canberra1D_eq (hx i) hs0 hs1]
  have hden : 0 < 1 - s ^ 2 := by nlinarith
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
  congr 1
  simp_rw [show ∀ i : Fin k, 4 * s * |x i| / (1 - s ^ 2) = (4 * s / (1 - s ^ 2)) * |x i|
    from fun i ↦ by ring]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma volume_hBall_canberraDist_lt_top {k : ℕ} {x : Fin k → ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hx : ∀ i, x i ≠ 0) :
    volume (hBall (canberraDist k) x t) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (hBall_canberraDist_subset k x t)) ?_
  rw [volume_pi_hBall_canberra1D ht0 ht1 hx]; exact ENNReal.ofReal_lt_top

/-- Upper volume bound `\Phi(x, t) ≤ (4 t / (1 - t^2))^k ∏ i, |x i|` for `0 < t < 1` and
`∀ i, x i ≠ 0` (`\label{eqn::Canberra_upper}`). -/
theorem hBallVolume_canberraDist_le {k : ℕ} {x : Fin k → ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hx : ∀ i, x i ≠ 0) :
    hBallVolume volume (canberraDist k) x t ≤
      (4 * t / (1 - t ^ 2)) ^ k * ∏ i : Fin k, |x i| := by
  have hmono := (measure_mono (hBall_canberraDist_subset k x t)).trans_eq
    (volume_pi_hBall_canberra1D ht0 ht1 hx)
  have hden : 0 < 1 - t ^ 2 := by nlinarith
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (pow_nonneg (by positivity) k) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)) hmono

/-- Lower volume bound `(4 (t / k) / (1 - (t / k)^2))^k ∏ i, |x i| ≤ \Phi(x, t)` for `1 ≤ k`,
`0 < t < 1`, and `∀ i, x i ≠ 0` (`\label{eqn::Canberra_lower}`). -/
theorem le_hBallVolume_canberraDist {k : ℕ} (hk : 1 ≤ k) {x : Fin k → ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hx : ∀ i, x i ≠ 0) :
    (4 * (t / k) / (1 - (t / k) ^ 2)) ^ k * ∏ i : Fin k, |x i| ≤
      hBallVolume volume (canberraDist k) x t := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htk0 : 0 < t / k := div_pos ht0 hk_pos
  have htk1 : t / k < 1 := lt_of_le_of_lt (div_le_self ht0.le hk_ge1) ht1
  have hmono : ENNReal.ofReal ((4 * (t / k) / (1 - (t / k) ^ 2)) ^ k * ∏ i : Fin k, |x i|) ≤
      volume (hBall (canberraDist k) x t) := by
    rw [← volume_pi_hBall_canberra1D htk0 htk1 hx]
    exact measure_mono (pi_hBall_subset_hBall_canberraDist hk x t)
  exact (ENNReal.ofReal_le_iff_le_toReal (volume_hBall_canberraDist_lt_top ht0 ht1 hx).ne).mp hmono

private lemma volume_coord_eq_zero (k : ℕ) (i : Fin k) :
    volume {y : Fin k → ℝ | y i = 0} = 0 := by
  have hset : {y : Fin k → ℝ | y i = 0} =
      Set.univ.pi (fun j : Fin k ↦ if j = i then ({0} : Set ℝ) else Set.univ) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun hy j ↦ ?_, fun hy ↦ by simpa using hy i⟩
    split_ifs with hj
    · subst hj; exact hy
    · trivial
  rw [hset, MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- If `x` has at least one zero coordinate and `0 < t < 1`, then `Φ(x, t) = 0`. -/
theorem hBallVolume_canberraDist_eq_zero_of_exists_zero {k : ℕ} {x : Fin k → ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hx : ∃ i, x i = 0) :
    hBallVolume volume (canberraDist k) x t = 0 := by
  obtain ⟨i, hxi⟩ := hx
  have hsub : hBall (canberraDist k) x t ⊆ {y : Fin k → ℝ | y i = 0} := fun y hy ↦ by
    have hyi : y i ∈ hBall canberra1D (x i) t := hBall_canberraDist_subset k x t hy i (mem_univ i)
    rwa [hxi, hBall_canberra1D_zero_lt_one ht0 ht1, mem_singleton_iff] at hyi
  rw [hBallVolume_def, measure_mono_null hsub (volume_coord_eq_zero k i), ENNReal.toReal_zero]

/-- Almost every point `x : Fin k → ℝ` with respect to Lebesgue measure has all coordinates
nonzero. -/
theorem ae_ne_zero_pi (k : ℕ) : ∀ᵐ x : Fin k → ℝ ∂volume, ∀ i : Fin k, x i ≠ 0 := by
  rw [ae_iff, show {x : Fin k → ℝ | ¬ ∀ i : Fin k, x i ≠ 0} =
    ⋃ i : Fin k, {x : Fin k → ℝ | x i = 0} by ext x; simp]
  exact measure_iUnion_null (volume_coord_eq_zero k)

end CanberraHigherDim

section VolumeRegularityAndUnboundedness

private lemma canberraVolume_lower_simple {k : ℕ} (hk : 1 ≤ k) {x : Fin k → ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hx : ∀ i, x i ≠ 0) :
    (4 * t / k) ^ k * ∏ i : Fin k, |x i| ≤ hBallVolume volume (canberraDist k) x t := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htk0 : 0 < t / k := div_pos ht0 hk_pos
  have htk1 : t / k < 1 := lt_of_le_of_lt (div_le_self ht0.le hk_ge1) ht1
  have hden_pos : 0 < 1 - (t / k) ^ 2 := by nlinarith
  have hbase : 4 * t / k ≤ 4 * (t / k) / (1 - (t / k) ^ 2) := by
    rw [show 4 * t / k = 4 * (t / k) by ring]
    exact le_div_self (by positivity) hden_pos (by nlinarith [sq_nonneg (t / k)])
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase k)
    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)).trans
    (le_hBallVolume_canberraDist hk ht0 ht1 hx)

private lemma canberraVolume_upper_simple {k : ℕ} {x : Fin k → ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht2 : t < 1 / 2) (hx : ∀ i, x i ≠ 0) :
    hBallVolume volume (canberraDist k) x t ≤ (16 / 3 * t) ^ k * ∏ i : Fin k, |x i| := by
  have hbase : 4 * t / (1 - t ^ 2) ≤ 16 / 3 * t := by rw [div_le_iff₀ (by nlinarith)]; nlinarith
  have hpow := pow_le_pow_left₀ (div_nonneg (by positivity) (by nlinarith)) hbase k
  exact (hBallVolume_canberraDist_le ht0 (by linarith) hx).trans
    (mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))

/-- For `1 ≤ k` and `∀ i, ξ i ≠ 0`, `canberraDist k` is volume-regular with ratio
`canberraDelta k`. -/
theorem isVolumeRegular_canberraDist {k : ℕ} (hk : 1 ≤ k) {ξ : Fin k → ℝ} (hξ : ∀ i, ξ i ≠ 0) :
    IsVolumeRegular volume (canberraDist k) (canberraDelta k) ξ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk_nz : k ≠ 0 := by omega
  have hprod_ξ_pos : 0 < ∏ i : Fin k, |ξ i| := Finset.prod_pos fun i _ ↦ abs_pos.mpr (hξ i)
  rw [isVolumeRegular_iff]
  refine ⟨canberraDist_isGenDist k, 1 / 2, ((3 / 4 : ℝ) / k) ^ k, (4 * (k : ℝ) / 3) ^ k,
    by norm_num, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro x t _
    exact ((measurable_canberraDist k).comp (measurable_const.prodMk measurable_id))
      measurableSet_Iio
  · intro t ⟨ht0, ht2⟩
    have hlo : 0 < hBallVolume volume (canberraDist k) ξ t :=
      lt_of_lt_of_le (mul_pos (pow_pos (by positivity) k) hprod_ξ_pos)
        (canberraVolume_lower_simple hk ht0 (by linarith) hξ)
    exact ⟨(ENNReal.toReal_pos_iff.mp hlo).1, volume_hBall_canberraDist_lt_top ht0 (by linarith) hξ⟩
  · filter_upwards [ae_ne_zero_pi k] with x hx
    have hprod_x_pos : 0 < ∏ i : Fin k, |x i| := Finset.prod_pos fun i _ ↦ abs_pos.mpr (hx i)
    have hdelta_eq : canberraDelta k x ξ = (∏ i : Fin k, |x i|) / (∏ i : Fin k, |ξ i|) := by
      rw [canberraDelta_apply, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ abs_div (x i) (ξ i)
    refine ⟨?_, hdelta_eq ▸ div_pos hprod_x_pos hprod_ξ_pos, fun t ⟨ht0, ht2⟩ ↦ ?_⟩
    · have hlim : Tendsto (fun t : ℝ ↦ (16 / 3 * t) ^ k * ∏ i : Fin k, |x i|) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_pow hk_nz] using ((((continuous_const_mul (16 / 3 : ℝ)).pow k).mul_const
          (∏ i : Fin k, |x i|)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Filter.Eventually.of_forall fun t ↦ hBallVolume_nonneg volume (canberraDist k) x t) ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      exact canberraVolume_upper_simple ht.1 ht.2 hx
    · have ht1 : t < 1 := by linarith
      have hΦx_lo := canberraVolume_lower_simple hk ht0 ht1 hx
      have hΦx_hi := canberraVolume_upper_simple ht0 ht2 hx
      have hΦξ_lo := canberraVolume_lower_simple hk ht0 ht1 hξ
      have hΦξ_hi := canberraVolume_upper_simple ht0 ht2 hξ
      have hΦx_pos : 0 < hBallVolume volume (canberraDist k) x t :=
        lt_of_lt_of_le (mul_pos (pow_pos (by positivity) k) hprod_x_pos) hΦx_lo
      have hΦξ_pos : 0 < hBallVolume volume (canberraDist k) ξ t :=
        lt_of_lt_of_le (mul_pos (pow_pos (by positivity) k) hprod_ξ_pos) hΦξ_lo
      refine ⟨(ENNReal.toReal_pos_iff.mp hΦx_pos).1,
        volume_hBall_canberraDist_lt_top ht0 ht1 hx, ?_, ?_⟩
      · rw [volumeRatio_def, hdelta_eq]
        refine le_trans (le_of_eq ?_) (div_le_div₀ (by positivity) hΦx_lo hΦξ_pos hΦξ_hi)
        rw [mul_div_mul_comm, ← div_pow]
        congr 2; field_simp [ht0.ne', hk_ne]; norm_num
      · rw [volumeRatio_def, hdelta_eq]
        refine (div_le_div₀ (by positivity) hΦx_hi (by positivity) hΦξ_lo).trans_eq ?_
        rw [mul_div_mul_comm, ← div_pow]
        congr 2; field_simp [ht0.ne', hk_ne]; norm_num

/-- For `1 ≤ k`, the Canberra distance is not Ahlfors `α`-regular for any `α : ℝ`. -/
theorem not_isAhlforsRegularDist_canberraDist {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    ¬ IsAhlforsRegularDist volume (canberraDist k) α := by
  intro hAhl
  obtain ⟨_, hα, c, C, ε, hc, _, hε, hbounds⟩ := isAhlforsRegularDist_iff.mp hAhl
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht0 : 0 < t := lt_min (half_pos hε) (by norm_num)
  have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨hlo, _⟩ := (hbounds 0 t ⟨ht0.le, htε⟩).2 ⟨ht0, htε⟩
  have hsub : hBall (canberraDist k) (0 : Fin k → ℝ) t ⊆ {y : Fin k → ℝ | y ⟨0, hk⟩ = 0} :=
    fun y hy ↦ by
      have hyi : y ⟨0, hk⟩ ∈ hBall canberra1D ((0 : Fin k → ℝ) ⟨0, hk⟩) t :=
        hBall_canberraDist_subset k 0 t hy ⟨0, hk⟩ (mem_univ _)
      rwa [Pi.zero_apply, hBall_canberra1D_zero_lt_one ht0 ht1, mem_singleton_iff] at hyi
  have hvol0 : volume (hBall (canberraDist k) (0 : Fin k → ℝ) t) = 0 :=
    measure_mono_null hsub (volume_coord_eq_zero k ⟨0, hk⟩)
  rw [hvol0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hlo
  linarith [mul_pos hc (Real.rpow_pos_of_pos ht0 α)]

/-- For `1 ≤ k` and `∀ i, ξ i ≠ 0`, `canberraDelta k · ξ` is not essentially bounded above on
`Fin k → ℝ` (so the global ratio bound of Theorem 4 fails for Canberra). -/
theorem not_bddAbove_canberraDelta {k : ℕ} (hk : 1 ≤ k) {ξ : Fin k → ℝ} (hξ : ∀ i, ξ i ≠ 0) :
    ¬ ∃ M : ℝ, ∀ᵐ x : Fin k → ℝ ∂volume, canberraDelta k x ξ ≤ M := by
  rintro ⟨M, hM⟩
  let L : ℝ := max 2 (M + 1)
  have hL2 : 2 ≤ L := le_max_left _ _
  have hLM : M < L := lt_of_lt_of_le (lt_add_one M) (le_max_right _ _)
  let S : Set (Fin k → ℝ) := Set.univ.pi fun i ↦ Ioo (|ξ i| * L) (|ξ i| * L + 1)
  have hS_vol : volume S = 1 := by
    simp only [S, MeasureTheory.volume_pi_pi, Real.volume_Ioo, add_sub_cancel_left,
      ENNReal.ofReal_one, Finset.prod_const_one]
  have hS_sub : S ⊆ {x : Fin k → ℝ | ¬ canberraDelta k x ξ ≤ M} := by
    intro x hx; simp only [Set.mem_ofPred_eq, not_le]
    have hfactor : ∀ i : Fin k, L < |x i / ξ i| := fun i ↦ by
      have hxi := hx i (mem_univ i)
      have hξ_pos : 0 < |ξ i| := abs_pos.mpr (hξ i)
      rw [abs_div, abs_of_pos (lt_trans (mul_pos hξ_pos (by linarith)) hxi.1), lt_div_iff₀ hξ_pos]
      nlinarith [hxi.1]
    have hprod_le : ∀ s : Finset (Fin k), ∏ _ ∈ s, L ≤ ∏ j ∈ s, |x j / ξ j| := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hjs ih =>
          rw [Finset.prod_insert hjs, Finset.prod_insert hjs]
          exact mul_le_mul (hfactor j).le ih (Finset.prod_nonneg fun _ _ ↦ by linarith)
            (abs_nonneg _)
    let i₀ : Fin k := ⟨0, hk⟩
    have hprod_pos : 0 < ∏ _ ∈ Finset.univ.erase i₀, L := Finset.prod_pos fun _ _ ↦ by linarith
    have hprod_gt : L ^ k < canberraDelta k x ξ := by
      calc L ^ k = L * ∏ _ ∈ Finset.univ.erase i₀, L := by
            rw [Finset.mul_prod_erase Finset.univ (fun _ ↦ L) (Finset.mem_univ _),
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ < |x i₀ / ξ i₀| * ∏ _ ∈ Finset.univ.erase i₀, L :=
            mul_lt_mul_of_pos_right (hfactor i₀) hprod_pos
        _ ≤ |x i₀ / ξ i₀| * ∏ j ∈ Finset.univ.erase i₀, |x j / ξ j| :=
            mul_le_mul_of_nonneg_left (hprod_le _) (abs_nonneg _)
        _ = canberraDelta k x ξ := by
            rw [canberraDelta_apply,
              Finset.mul_prod_erase Finset.univ (fun j ↦ |x j / ξ j|) (Finset.mem_univ _)]
    have hL_le_pow : L ≤ L ^ k := le_self_pow₀ (by linarith) (by omega)
    linarith
  have hnull : volume S = 0 := measure_mono_null hS_sub (ae_iff.mp hM)
  rw [hS_vol] at hnull; exact one_ne_zero hnull

end VolumeRegularityAndUnboundedness

section StandardNormalExample

/-- Standard multivariate normal probability density on `Fin k → ℝ`, defined via
`InformationTheory.isotropicGaussianPDF 1` transported along `WithLp.toLp 2`. -/
@[expose] noncomputable def stdNormalPi (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  InformationTheory.isotropicGaussianPDF 1 (WithLp.toLp 2 x)

/-- Definitional unfolding of `stdNormalPi`. -/
theorem stdNormalPi_def (k : ℕ) :
    stdNormalPi k =
      fun x : Fin k → ℝ ↦ InformationTheory.isotropicGaussianPDF 1 (WithLp.toLp 2 x) := rfl

/-- Evaluation of `stdNormalPi`. -/
@[simp, grind =]
theorem stdNormalPi_apply (k : ℕ) (x : Fin k → ℝ) :
    stdNormalPi k x = InformationTheory.isotropicGaussianPDF 1 (WithLp.toLp 2 x) := rfl

/-- Explicit Gaussian formula `(2π)^(-k/2) exp(-∑ i, x i ^ 2 / 2)` for `stdNormalPi`. -/
theorem stdNormalPi_eq (k : ℕ) (x : Fin k → ℝ) :
    stdNormalPi k x = (2 * π) ^ (-(k : ℝ) / 2) * Real.exp (-(∑ i : Fin k, x i ^ 2) / 2) := by
  rw [stdNormalPi_apply, InformationTheory.isotropicGaussianPDF_apply one_pos,
    finrank_euclideanSpace_fin, PiLp.norm_sq_eq_of_L2]
  simp only [mul_one, Real.norm_eq_abs, sq_abs, neg_div]

/-- Strict positivity of `stdNormalPi`. -/
theorem stdNormalPi_pos (k : ℕ) (x : Fin k → ℝ) : 0 < stdNormalPi k x := by
  rw [stdNormalPi_apply]; exact InformationTheory.isotropicGaussianPDF_pos one_pos _

/-- Nonnegativity of `stdNormalPi`. -/
theorem stdNormalPi_nonneg (k : ℕ) (x : Fin k → ℝ) : 0 ≤ stdNormalPi k x :=
  (stdNormalPi_pos k x).le

/-- Continuity of `stdNormalPi`. -/
theorem continuous_stdNormalPi (k : ℕ) : Continuous (stdNormalPi k) := by
  rw [stdNormalPi_def]
  exact (InformationTheory.contDiff_isotropicGaussianPDF 1 (k := 1)).continuous.comp
    (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ))

/-- Global pointwise upper bound `stdNormalPi k x ≤ (2 * π) ^ (-(k : ℝ) / 2)`. -/
theorem stdNormalPi_le (k : ℕ) (x : Fin k → ℝ) :
    stdNormalPi k x ≤ (2 * π) ^ (-(k : ℝ) / 2) := by
  rw [stdNormalPi_eq]
  have hexp : Real.exp (-(∑ i : Fin k, x i ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hsum : 0 ≤ ∑ i : Fin k, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
    linarith
  exact mul_le_of_le_one_right (by positivity) hexp

/-- `stdNormalPi k` is a Lebesgue probability density on `Fin k → ℝ`. -/
theorem isProbDensity_stdNormalPi (k : ℕ) : IsProbDensity volume (stdNormalPi k) := by
  let e := (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  have hemb : MeasurableEmbedding e := e.measurableEmbedding
  have hcomp : (stdNormalPi k) ∘ e =
      (InformationTheory.isotropicGaussianPDF 1 : EuclideanSpace ℝ (Fin k) → ℝ) := by
    ext y; change stdNormalPi k (WithLp.ofLp y) = _; rw [stdNormalPi_apply, WithLp.toLp_ofLp]
  have hgauss := InformationTheory.isProbabilityDensity_isotropicGaussianPDF
    (E := EuclideanSpace ℝ (Fin k)) one_pos
  refine ⟨(continuous_stdNormalPi k).aestronglyMeasurable, stdNormalPi_nonneg k,
    (hmp.integrable_comp_emb hemb).mp (hcomp ▸ hgauss.integrable), ?_⟩
  rw [← hmp.integral_comp hemb (stdNormalPi k)]
  change ∫ y : EuclideanSpace ℝ (Fin k), ((stdNormalPi k) ∘ e) y ∂volume = 1
  rw [hcomp]; exact hgauss.integral_eq_one

private lemma abs_sub_lt_of_mem_hBall_canberra1D_pos {x y t : ℝ} (hx : 0 < x)
    (ht0 : 0 < t) (ht2 : t < 1 / 2) (hy : y ∈ hBall canberra1D x t) :
    |y - x| < 4 * t * x := by
  rw [hBall_canberra1D_pos hx ht0 (by linarith : t < 1), mem_Ioo] at hy
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have htx : 0 < t * x := mul_pos ht0 hx
  have hupper : x * (1 + t) / (1 - t) - x = 2 * (t * x) / (1 - t) := by
    field_simp [h1mt.ne']; ring
  have hlower : x - x * (1 - t) / (1 + t) = 2 * (t * x) / (1 + t) := by
    field_simp [h1pt.ne']; ring
  have hlt1 : 2 * (t * x) / (1 - t) < 4 * (t * x) := (div_lt_iff₀ h1mt).mpr
    (by linarith [mul_lt_mul_of_pos_left (by linarith : (2 : ℝ) < 4 * (1 - t)) htx])
  have hlt2 : 2 * (t * x) / (1 + t) < 4 * (t * x) := (div_lt_iff₀ h1pt).mpr
    (by linarith [mul_lt_mul_of_pos_left (by linarith : (2 : ℝ) < 4 * (1 + t)) htx])
  exact abs_sub_lt_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩

private lemma dist_lt_of_mem_hBall_canberraDist {k : ℕ} {x y : Fin k → ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht2 : t < 1 / 2) (hx : ∀ i, x i ≠ 0) (hy : y ∈ hBall (canberraDist k) x t) :
    dist y x < t * (4 * (‖x‖ + 1)) := by
  rw [dist_pi_lt_iff (by positivity)]
  intro i; rw [Real.dist_eq]
  have hyi : y i ∈ hBall canberra1D (x i) t := hBall_canberraDist_subset k x t hy i (mem_univ i)
  have hxi_le : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
  have hcoord : |y i - x i| < 4 * t * |x i| := by
    rcases (hx i).lt_or_gt with hneg | hpos
    · have hyi_neg : -y i ∈ hBall canberra1D (-x i) t := by rwa [mem_hBall, canberra1D_neg_neg]
      rw [abs_of_neg hneg, show y i - x i = -((-y i) - (-x i)) by ring, abs_neg]
      exact abs_sub_lt_of_mem_hBall_canberra1D_pos (neg_pos.mpr hneg) ht0 ht2 hyi_neg
    · rw [abs_of_pos hpos]; exact abs_sub_lt_of_mem_hBall_canberra1D_pos hpos ht0 ht2 hyi
  calc |y i - x i| < 4 * t * |x i| := hcoord
    _ ≤ 4 * t * ‖x‖ := mul_le_mul_of_nonneg_left hxi_le (by positivity)
    _ < t * (4 * (‖x‖ + 1)) := by linarith

/-- Any function `f : (Fin k → ℝ) → ℝ` continuous at `x` with `∀ i, x i ≠ 0` (`1 ≤ k`) is
Lebesgue differentiable with respect to `canberraDist k` at `x`. -/
theorem isHLebesgueDiffAt_canberraDist_of_continuous {k : ℕ} (hk : 1 ≤ k)
    {f : (Fin k → ℝ) → ℝ} {x : Fin k → ℝ} (hf : ContinuousAt f x) (hx : ∀ i, x i ≠ 0) :
    IsHLebesgueDiffAt volume (canberraDist k) f x := by
  rw [isHLebesgueDiffAt_iff, Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hf (η / 2) (half_pos hη)
  have ht₀_pos : 0 < min (1 / 2) (δ / (4 * (‖x‖ + 1))) :=
    lt_min (by norm_num) (div_pos hδ (by positivity))
  filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ⟨ht0, ht_top⟩
  have ht2 : t < 1 / 2 := lt_of_lt_of_le ht_top (min_le_left _ _)
  have ht1 : t < 1 := by linarith
  have htr : t * (4 * (‖x‖ + 1)) < δ :=
    (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le ht_top (min_le_right _ _))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < ∏ i : Fin k, |x i| := Finset.prod_pos fun i _ ↦ abs_pos.mpr (hx i)
  have hfin : volume (hBall (canberraDist k) x t) < ⊤ := volume_hBall_canberraDist_lt_top ht0 ht1 hx
  have hΦ_pos : 0 < hBallVolume volume (canberraDist k) x t :=
    lt_of_lt_of_le (mul_pos (pow_pos (by positivity) k) hprod_pos)
      (canberraVolume_lower_simple hk ht0 ht1 hx)
  have hint_le : ∫ y in hBall (canberraDist k) x t, |f y - f x| ∂volume ≤
      (η / 2) * hBallVolume volume (canberraDist k) x t := by
    by_cases hInt : IntegrableOn (fun y ↦ |f y - f x|) (hBall (canberraDist k) x t) volume
    · have hmeas : MeasurableSet (hBall (canberraDist k) x t) :=
        ((measurable_canberraDist k).comp (measurable_const.prodMk measurable_id))
          measurableSet_Iio
      calc ∫ y in hBall (canberraDist k) x t, |f y - f x| ∂volume
          ≤ ∫ _ in hBall (canberraDist k) x t, (η / 2) ∂volume := by
            refine setIntegral_mono_on hInt (integrableOn_const hfin.ne) hmeas fun y hy ↦ ?_
            exact le_of_lt (by
              simpa [Real.dist_eq] using
                hcont ((dist_lt_of_mem_hBall_canberraDist ht0 ht2 hx hy).trans htr))
        _ = (η / 2) * hBallVolume volume (canberraDist k) x t := by
            rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm, hBallVolume_def]
    · rw [integral_undef hInt]; exact mul_nonneg (half_pos hη).le hΦ_pos.le
  have hdiv_le := (div_le_iff₀ hΦ_pos).mpr hint_le
  have hdiv_nn : 0 ≤ (∫ y in hBall (canberraDist k) x t, |f y - f x| ∂volume) /
      hBallVolume volume (canberraDist k) x t :=
    div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hΦ_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nn]; linarith

/-- `stdNormalPi k` is `canberraDist k`-Lebesgue differentiable almost everywhere (`1 ≤ k`). -/
theorem ae_isHLebesgueDiffAt_canberraDist_stdNormalPi {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ x : Fin k → ℝ ∂volume, IsHLebesgueDiffAt volume (canberraDist k) (stdNormalPi k) x := by
  filter_upwards [ae_ne_zero_pi k] with x hx
  exact isHLebesgueDiffAt_canberraDist_of_continuous hk (continuous_stdNormalPi k).continuousAt hx

/-- `stdNormalPi k` has uniformly bounded centered oscillations with respect to `canberraDist k`. -/
theorem hasUnifBoundedCenteredOsc_canberraDist_stdNormalPi (k : ℕ) :
    HasUnifBoundedCenteredOsc volume (canberraDist k) (stdNormalPi k) := by
  rw [hasUnifBoundedCenteredOsc_iff]
  let M : ℝ := (2 * π) ^ (-(k : ℝ) / 2)
  have hM_pos : 0 < M := by positivity
  refine ⟨1, M, zero_lt_one, hM_pos, Filter.Eventually.of_forall fun x t _ ↦ ?_⟩
  by_cases hΦ0 : hBallVolume volume (canberraDist k) x t = 0
  · rw [hΦ0, div_zero]; exact hM_pos.le
  · have hΦ_pos : 0 < hBallVolume volume (canberraDist k) x t :=
      lt_of_le_of_ne (hBallVolume_nonneg volume (canberraDist k) x t) (Ne.symm hΦ0)
    have hfin : volume (hBall (canberraDist k) x t) ≠ ⊤ := fun htop ↦
      hΦ0 (by rw [hBallVolume_def, htop, ENNReal.toReal_top])
    have hmeas : MeasurableSet (hBall (canberraDist k) x t) :=
      ((measurable_canberraDist k).comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
    have hcont : Continuous (fun y : Fin k → ℝ ↦ |stdNormalPi k y - stdNormalPi k x|) :=
      ((continuous_stdNormalPi k).sub continuous_const).abs
    have hbound : ∀ y, |stdNormalPi k y - stdNormalPi k x| ≤ M := fun y ↦
      abs_sub_le_of_nonneg_of_le (stdNormalPi_nonneg k y) (stdNormalPi_le k y)
        (stdNormalPi_nonneg k x) (stdNormalPi_le k x)
    have hInt := IntegrableOn.of_bound hfin.lt_top hcont.aestronglyMeasurable.restrict M
      (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs, abs_abs] using hbound y)
    have hint : ∫ y in hBall (canberraDist k) x t, |stdNormalPi k y - stdNormalPi k x| ∂volume ≤
        M * hBallVolume volume (canberraDist k) x t := by
      calc ∫ y in hBall (canberraDist k) x t, |stdNormalPi k y - stdNormalPi k x| ∂volume
          ≤ ∫ _ in hBall (canberraDist k) x t, M ∂volume :=
            setIntegral_mono_on hInt (integrableOn_const hfin) hmeas fun y _ ↦ hbound y
        _ = M * hBallVolume volume (canberraDist k) x t := by
            rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm, hBallVolume_def]
    exact (div_le_iff₀ hΦ_pos).mpr hint

private lemma integrable_abs_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ |t| * Real.exp (-a * t ^ 2)) volume := by
  refine ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul (1 + a⁻¹)).mono'
    (continuous_abs.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable ?_
  filter_upwards with t
  have h1 : |t| ≤ 1 + (1 / 2 : ℝ) * t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have h2 : 1 + (1 / 2 : ℝ) * t ^ 2 ≤ (1 + a⁻¹) * (1 + (a / 2) * t ^ 2) := by
    have hinv : 0 < a⁻¹ := inv_pos.mpr ha
    have hmul : a⁻¹ * ((a / 2) * t ^ 2) = (1 / 2 : ℝ) * t ^ 2 := by field_simp [ha.ne']
    nlinarith [sq_nonneg t]
  have h3 : 1 + (a / 2) * t ^ 2 ≤ Real.exp ((a / 2) * t ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * t ^ 2)]
  have hexp_nn : 0 ≤ Real.exp (-a * t ^ 2) := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg t) hexp_nn)]
  calc |t| * Real.exp (-a * t ^ 2)
      ≤ (1 + (1 / 2 : ℝ) * t ^ 2) * Real.exp (-a * t ^ 2) := mul_le_mul_of_nonneg_right h1 hexp_nn
    _ ≤ ((1 + a⁻¹) * (1 + (a / 2) * t ^ 2)) * Real.exp (-a * t ^ 2) :=
        mul_le_mul_of_nonneg_right h2 hexp_nn
    _ ≤ ((1 + a⁻¹) * Real.exp ((a / 2) * t ^ 2)) * Real.exp (-a * t ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hexp_nn
    _ = (1 + a⁻¹) * Real.exp (-(a / 2) * t ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrable_exp_neg_sum_sq_mul_canberraDelta (k : ℕ) {a : ℝ} (ha : 0 < a) (c : ℝ)
    {ξ : Fin k → ℝ} (hξ : ∀ i, ξ i ≠ 0) :
    Integrable (fun x : Fin k → ℝ ↦
      c * Real.exp (-a * ∑ i : Fin k, x i ^ 2) * canberraDelta k x ξ) volume := by
  have hprod_ξ_ne : (∏ i : Fin k, |ξ i|) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ abs_pos.mpr (hξ i)).ne'
  have hprod := MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin k ↦ (volume : Measure ℝ))
    (fun _ ↦ integrable_abs_mul_exp_neg_mul_sq ha)
  refine (hprod.const_mul (c / ∏ i : Fin k, |ξ i|)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [canberraDelta_apply]
  have hsum_exp : Real.exp (-a * ∑ i : Fin k, x i ^ 2) = ∏ i : Fin k, Real.exp (-a * x i ^ 2) := by
    rw [← Real.exp_sum, Finset.mul_sum]
  have hdelta_rw : ∏ i : Fin k, |x i / ξ i| = (∏ i : Fin k, |x i|) / ∏ i : Fin k, |ξ i| := by
    simp_rw [abs_div, Finset.prod_div_distrib]
  rw [hsum_exp, hdelta_rw, Finset.prod_mul_distrib]; field_simp [hprod_ξ_ne]

/-- Weighted integrability `stdNormalPi k * canberraDelta k · ξ ∈ L¹(volume)` for `∀ i, ξ i ≠ 0`.
-/
theorem integrable_stdNormalPi_mul_canberraDelta (k : ℕ) {ξ : Fin k → ℝ} (hξ : ∀ i, ξ i ≠ 0) :
    Integrable (fun x : Fin k → ℝ ↦ stdNormalPi k x * canberraDelta k x ξ) volume := by
  refine (integrable_exp_neg_sum_sq_mul_canberraDelta k (by norm_num : (0 : ℝ) < 1 / 2)
    ((2 * π) ^ (-(k : ℝ) / 2)) hξ).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [stdNormalPi_eq]
  rw [show -(∑ i : Fin k, x i ^ 2) / 2 = -(1 / 2 : ℝ) * ∑ i : Fin k, x i ^ 2 by ring]

/-- Weighted `L²` integrability `(stdNormalPi k)^2 * canberraDelta k · ξ ∈ L¹(volume)` for
`∀ i, ξ i ≠ 0`. -/
theorem integrable_stdNormalPi_sq_mul_canberraDelta (k : ℕ) {ξ : Fin k → ℝ} (hξ : ∀ i, ξ i ≠ 0) :
    Integrable (fun x : Fin k → ℝ ↦ stdNormalPi k x ^ 2 * canberraDelta k x ξ) volume := by
  refine (integrable_exp_neg_sum_sq_mul_canberraDelta k one_pos
    (((2 * π) ^ (-(k : ℝ) / 2)) ^ 2) hξ).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [stdNormalPi_eq, mul_pow, ← Real.exp_nat_mul]
  rw [show (2 : ℕ) * (-(∑ i : Fin k, x i ^ 2) / 2) = -1 * ∑ i : Fin k, x i ^ 2 by
    push_cast; ring]

/-- Characterization of multivariate probability densities via Canberra interpoint distance
distributions (`1 ≤ k`, Theorem 3 specialized to `canberraDist k`). -/
theorem canberra_characterization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {ξ : Fin k → ℝ} (hξ : ∀ i, ξ i ≠ 0)
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → Fin k → ℝ} {f g : (Fin k → ℝ) → ℝ}
    (hX₁ : HasDensityLaw P volume X₁ f) (hX₂ : HasDensityLaw P volume X₂ f)
    (hX₃ : HasDensityLaw P volume X₃ f) (hY₁ : HasDensityLaw P volume Y₁ g)
    (hY₂ : HasDensityLaw P volume Y₂ g) (hY₃ : HasDensityLaw P volume Y₃ g)
    (hX12 : IndepFun X₁ X₂ P) (hY12 : IndepFun Y₁ Y₂ P) (hXY3 : IndepFun X₃ Y₃ P)
    (hf_diff : ∀ᵐ x ∂volume, IsHLebesgueDiffAt volume (canberraDist k) f x)
    (hg_diff : ∀ᵐ x ∂volume, IsHLebesgueDiffAt volume (canberraDist k) g x)
    (hf_osc : HasUnifBoundedCenteredOsc volume (canberraDist k) f)
    (hg_osc : HasUnifBoundedCenteredOsc volume (canberraDist k) g)
    (hfδ : Integrable (fun x ↦ f x * canberraDelta k x ξ) volume)
    (hgδ : Integrable (fun x ↦ g x * canberraDelta k x ξ) volume)
    (hf2δ : Integrable (fun x ↦ f x ^ 2 * canberraDelta k x ξ) volume)
    (hg2δ : Integrable (fun x ↦ g x ^ 2 * canberraDelta k x ξ) volume) :
    f =ᵐ[volume] g ↔
      (IdentDistrib (fun ω ↦ canberraDist k (X₁ ω) (X₂ ω))
        (fun ω ↦ canberraDist k (Y₁ ω) (Y₂ ω)) P P ∧
      IdentDistrib (fun ω ↦ canberraDist k (Y₁ ω) (Y₂ ω))
        (fun ω ↦ canberraDist k (X₃ ω) (Y₃ ω)) P P) :=
  main_characterization (measurable_canberraDist k) (isVolumeRegular_canberraDist hk hξ)
    hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY12 hXY3 hf_diff hg_diff hf_osc hg_osc hfδ hgδ hf2δ hg2δ

/-- Characterization of the `k`-dimensional standard normal distribution (`stdNormalPi k`) among
densities satisfying the Canberra regularity and weighted integrability conditions
(`\label{bsp::Canberra}`). -/
theorem canberra_stdNormal_characterization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {ξ : Fin k → ℝ} (hξ : ∀ i, ξ i ≠ 0)
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → Fin k → ℝ} {g : (Fin k → ℝ) → ℝ}
    (hX₁ : HasDensityLaw P volume X₁ (stdNormalPi k))
    (hX₂ : HasDensityLaw P volume X₂ (stdNormalPi k))
    (hX₃ : HasDensityLaw P volume X₃ (stdNormalPi k))
    (hY₁ : HasDensityLaw P volume Y₁ g) (hY₂ : HasDensityLaw P volume Y₂ g)
    (hY₃ : HasDensityLaw P volume Y₃ g)
    (hX12 : IndepFun X₁ X₂ P) (hY12 : IndepFun Y₁ Y₂ P) (hXY3 : IndepFun X₃ Y₃ P)
    (hg_diff : ∀ᵐ x ∂volume, IsHLebesgueDiffAt volume (canberraDist k) g x)
    (hg_osc : HasUnifBoundedCenteredOsc volume (canberraDist k) g)
    (hgδ : Integrable (fun x ↦ g x * canberraDelta k x ξ) volume)
    (hg2δ : Integrable (fun x ↦ g x ^ 2 * canberraDelta k x ξ) volume) :
    stdNormalPi k =ᵐ[volume] g ↔
      (IdentDistrib (fun ω ↦ canberraDist k (X₁ ω) (X₂ ω))
        (fun ω ↦ canberraDist k (Y₁ ω) (Y₂ ω)) P P ∧
      IdentDistrib (fun ω ↦ canberraDist k (Y₁ ω) (Y₂ ω))
        (fun ω ↦ canberraDist k (X₃ ω) (Y₃ ω)) P P) :=
  canberra_characterization hk hξ hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY12 hXY3
    (ae_isHLebesgueDiffAt_canberraDist_stdNormalPi hk) hg_diff
    (hasUnifBoundedCenteredOsc_canberraDist_stdNormalPi k) hg_osc
    (integrable_stdNormalPi_mul_canberraDelta k hξ) hgδ
    (integrable_stdNormalPi_sq_mul_canberraDelta k hξ) hg2δ

/-- **Counterexample** (`\label{bsp::Canberra}`, lines 688, 695): For `2 ≤ k`, the
source formula `(2π)^(-1/2) exp(-‖x‖^2 / 2)` missing the dimension exponent `k` fails to
integrate to `1` on `ℝ^k`. -/
theorem claimed_stdNormal_integral_ne_one {k : ℕ} (hk : 2 ≤ k) :
    ∫ x : Fin k → ℝ,
      (1 / Real.sqrt (2 * π)) * Real.exp (-(∑ i : Fin k, x i ^ 2) / 2) ∂volume ≠ 1 := by
  have hpow : (2 * π) ^ (((k : ℝ) - 1) / 2) * (2 * π) ^ (-(k : ℝ) / 2) =
      1 / Real.sqrt (2 * π) := by
    rw [← Real.rpow_add (by positivity),
      show ((k : ℝ) - 1) / 2 + -(k : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (by positivity), Real.sqrt_eq_rpow, ← one_div]
  have hfun : (fun x : Fin k → ℝ ↦
      (1 / Real.sqrt (2 * π)) * Real.exp (-(∑ i : Fin k, x i ^ 2) / 2)) =
      fun x ↦ (2 * π) ^ (((k : ℝ) - 1) / 2) * stdNormalPi k x := by
    ext x; rw [stdNormalPi_eq, ← mul_assoc, hpow]
  rw [hfun, integral_const_mul, (isProbDensity_stdNormalPi k).2.2.2, mul_one]
  have h2pi : (1 : ℝ) < 2 * π := by linarith [Real.two_le_pi]
  have hexp : 0 < ((k : ℝ) - 1) / 2 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  exact (Real.one_lt_rpow h2pi hexp).ne'

end StandardNormalExample

end Papers.arxiv_2511_04870
