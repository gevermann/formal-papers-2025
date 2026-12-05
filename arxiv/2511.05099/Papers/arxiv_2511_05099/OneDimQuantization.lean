module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Optimal
   Quantization on Spherical Surfaces: Continuous and Discrete Models -- A Beginner-Friendly
   Expository Study", arXiv:2511.05099, https://arxiv.org/abs/2511.05099. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05099.SphericalGeometry
public import Papers.arxiv_2511_05099.QuantizationFoundations
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Fourier.AddCircle

import PaperLib.Dynamics.Circle.OrderCocycle
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# One-Dimensional Continuous Uniform Quantization

One-dimensional uniform quantization on intervals `[0, L]` and additive circles `AddCircle L`,
corresponding to Sections 4–5, Section 6.1, and Section 9.4 of Mrinal Kanti Roychowdhury,
*Optimal Quantization on Spherical Surfaces: Continuous and Discrete Models -- A Beginner-Friendly
Expository Study* (`arXiv:2511.05099`), formalized in Lean with standard axioms.

## Main declarations

- **Beyond squared error (`r ≥ 1`)**: `oneCell_abs_rpow_midpoint`,
  `quantErrorOrder_uniformArcMeasure`.
- **Continuous uniform interval model**: `uniformArcMeasure`, `uniformArcMidpoints`,
  `isProbabilityMeasure_uniformArcMeasure`, `distortionOrder_uniformArcMeasure`,
  `thm_arc_continuous`.
- **Continuous uniform circle model (`AddCircle L`)**: `addCircle_dist_coe_eq_min`,
  `addCircle_dist_coe_eq_ite`, `isometryEquiv_addCircle_shift`,
  `measurePreserving_isometryEquiv_addCircle_shift`, `quantError_haarAddCircle`,
  `addCircleScaleEquiv`, `dist_addCircleScaleEquiv`.

## Source correspondence

- Section 9.4: `oneCell_abs_rpow_midpoint`, `quantErrorOrder_uniformArcMeasure`.
- Section 6.1 (Theorem 6.1.1 `\label{thm:arc-continuous}`): `uniformArcMeasure`,
  `uniformArcMidpoints`, `thm_arc_continuous`.
- Sections 4–5 (Theorems 4.2.1, 4.3.1, 5.1.1): `addCircle_dist_coe_eq_min`,
  `addCircle_dist_coe_eq_ite`, `isometryEquiv_addCircle_shift`,
  `measurePreserving_isometryEquiv_addCircle_shift`, `quantError_haarAddCircle`.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_05099

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

/-! ### 1. Beyond Squared Error on a Single Cell -/

section OneCellRpow

private lemma integral_abs_sub_midpoint_rpow {sL sR r : ℝ} (hLR : sL < sR) (hr : 1 ≤ r) :
    ∫ s in sL..sR, |s - (sL + sR) / 2| ^ r = (sR - sL) ^ (r + 1) / ((r + 1) * 2 ^ r) := by
  let m : ℝ := (sL + sR) / 2
  have hmL : sL < m := by dsimp [m]; linarith
  have hmR : m < sR := by dsimp [m]; linarith
  have hr1_pos : 0 < r + 1 := by linarith
  have h1 : ∫ s in sL..m, |s - m| ^ r = (m - sL) ^ (r + 1) / (r + 1) := by
    have hcongr : EqOn (fun s ↦ |s - m| ^ r) (fun s ↦ (m - s) ^ r) (Set.uIcc sL m) := by
      intro s hs; dsimp only; rw [Set.uIcc_of_le hmL.le] at hs
      rw [abs_of_nonpos (sub_nonpos.2 hs.2), neg_sub]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ r) m, sub_self,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow hr1_pos.ne', sub_zero]
  have h2 : ∫ s in m..sR, |s - m| ^ r = (sR - m) ^ (r + 1) / (r + 1) := by
    have hcongr : EqOn (fun s ↦ |s - m| ^ r) (fun s ↦ (s - m) ^ r) (Set.uIcc m sR) := fun s hs ↦ by
      dsimp only; rw [Set.uIcc_of_le hmR.le] at hs; rw [abs_of_nonneg (sub_nonneg.2 hs.1)]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ r) m, sub_self,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow hr1_pos.ne', sub_zero]
  have hint : IntervalIntegrable (fun s ↦ |s - m| ^ r) volume sL sR :=
    ((continuous_id.sub continuous_const).abs.rpow_const
      fun _ ↦ Or.inr (by linarith)).intervalIntegrable sL sR
  have hm_mem : m ∈ Set.uIcc sL sR := Set.uIcc_of_le hLR.le ▸ ⟨hmL.le, hmR.le⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (Set.uIcc_subset_uIcc_left hm_mem))
    (hint.mono_set (Set.uIcc_subset_uIcc_right hm_mem)), h1, h2,
    show m - sL = (sR - sL) / 2 by dsimp [m]; ring,
    show sR - m = (sR - sL) / 2 by dsimp [m]; ring,
    Real.div_rpow (sub_nonneg.2 hLR.le) zero_le_two, Real.rpow_add_one two_ne_zero r]
  field_simp; ring

/-- **One-cell `L^r` midpoint optimality (`r ≥ 1`)**: on `[sL, sR]` (`sL < sR`), the midpoint
`(sL + sR) / 2` minimizes `s₀ ↦ ∫ s in sL..sR, |s - s₀| ^ r` with exact value
`(sR - sL) ^ (r + 1) / ((r + 1) * 2 ^ r)`. -/
theorem oneCell_abs_rpow_midpoint {sL sR r : ℝ} (hLR : sL < sR) (hr : 1 ≤ r) :
    (∫ s in sL..sR, |s - (sL + sR) / 2| ^ r = (sR - sL) ^ (r + 1) / ((r + 1) * 2 ^ r)) ∧
    ∀ s₀ : ℝ, ∫ s in sL..sR, |s - (sL + sR) / 2| ^ r ≤ ∫ s in sL..sR, |s - s₀| ^ r := by
  refine ⟨integral_abs_sub_midpoint_rpow hLR hr, fun s₀ ↦ ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hrefl : ∫ s in sL..sR, |sL + sR - s - s₀| ^ r = ∫ s in sL..sR, |s - s₀| ^ r := by
    simpa [add_sub_cancel_right, add_sub_cancel_left] using
      intervalIntegral.integral_comp_sub_left (fun u ↦ |u - s₀| ^ r) (sL + sR) (a := sL) (b := sR)
  have hint_c (c : ℝ) : IntervalIntegrable (fun s ↦ |s - c| ^ r) volume sL sR :=
    ((continuous_id.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr hr0).intervalIntegrable
      sL sR
  have hint_2 : IntervalIntegrable (fun s ↦ |sL + sR - s - s₀| ^ r) volume sL sR :=
    (((continuous_const.sub continuous_id).sub continuous_const).abs.rpow_const
      fun _ ↦ Or.inr hr0).intervalIntegrable _ _
  have hpt : ∀ s ∈ Set.Icc sL sR, |s - (sL + sR) / 2| ^ r ≤
      (1 / 2 : ℝ) * |s - s₀| ^ r + (1 / 2 : ℝ) * |sL + sR - s - s₀| ^ r := fun s _ ↦ by
    have htri : |s - (sL + sR) / 2| ≤
        (1 / 2 : ℝ) * |s - s₀| + (1 / 2 : ℝ) * |sL + sR - s - s₀| := by
      rw [show s - (sL + sR) / 2 = (1 / 2 : ℝ) * (s - s₀) - (1 / 2 : ℝ) * (sL + sR - s - s₀) by
        ring]
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine (Real.rpow_le_rpow (abs_nonneg _) htri hr0).trans ?_
    simpa [smul_eq_mul] using (convexOn_rpow hr).2 (Set.mem_Ici.2 (abs_nonneg (s - s₀)))
      (Set.mem_Ici.2 (abs_nonneg (sL + sR - s - s₀)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmono := intervalIntegral.integral_mono_on hLR.le (hint_c ((sL + sR) / 2))
    (((hint_c s₀).const_mul (1 / 2 : ℝ)).add (hint_2.const_mul (1 / 2 : ℝ))) hpt
  rw [intervalIntegral.integral_add ((hint_c s₀).const_mul _) (hint_2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hrefl] at hmono
  linarith

end OneCellRpow

/-! ### 2. Continuous Uniform Interval Model (Theorem 6.1.1 & Section 9.4) -/

section ContinuousUniformInterval

/-- Uniform probability measure on `[0, L]` with respect to Lebesgue arc length. -/
def uniformArcMeasure (L : ℝ) : Measure ℝ :=
  (ENNReal.ofReal L)⁻¹ • volume.restrict (Set.Icc 0 L)

theorem uniformArcMeasure_def (L : ℝ) :
    uniformArcMeasure L = (ENNReal.ofReal L)⁻¹ • volume.restrict (Set.Icc 0 L) := by
  rw [uniformArcMeasure]

/-- For `0 < L`, `uniformArcMeasure L` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformArcMeasure {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (uniformArcMeasure L) where
  measure_univ := by
    rw [uniformArcMeasure_def, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      smul_eq_mul, ENNReal.inv_mul_cancel (by simp [hL]) ENNReal.ofReal_ne_top]

/-- Integration against `uniformArcMeasure L` equals `L⁻¹ * ∫ x in 0..L, f x` for `0 < L`. -/
theorem integral_uniformArcMeasure {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) :
    ∫ x, f x ∂(uniformArcMeasure L) = L⁻¹ * ∫ x in (0 : ℝ)..L, f x := by
  rw [uniformArcMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hL.le, smul_eq_mul, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]

/-- Order-`r` distortion of a nonempty finite codebook `α` under `uniformArcMeasure L`. -/
theorem distortionOrder_uniformArcMeasure {L : ℝ} (hL : 0 < L) (r : ℝ) {α : Finset ℝ}
    (hα : α.Nonempty) :
    distortionOrder r (uniformArcMeasure L) α hα =
      L⁻¹ * ∫ x in (0 : ℝ)..L, pointSetDist α hα x ^ r := by
  rw [distortionOrder_def, integral_uniformArcMeasure hL]

/-- The `n` equally spaced sub-interval midpoints `((2k + 1) L) / (2n)` on `[0, L]`. -/
def uniformArcMidpoints (L : ℝ) (n : ℕ) : Finset ℝ :=
  Finset.univ.image fun k : Fin n ↦ (2 * (k : ℝ) + 1) * L / (2 * (n : ℝ))

theorem uniformArcMidpoints_def (L : ℝ) (n : ℕ) :
    uniformArcMidpoints L n =
      Finset.univ.image fun k : Fin n ↦ (2 * (k : ℝ) + 1) * L / (2 * (n : ℝ)) := by
  rw [uniformArcMidpoints]

/-- For `0 < L` and `1 ≤ n`, `uniformArcMidpoints L n` has cardinality `n`. -/
@[simp, grind =] theorem card_uniformArcMidpoints {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    (uniformArcMidpoints L n).card = n := by
  rw [uniformArcMidpoints_def, Finset.card_image_of_injective _ fun i j hij ↦ ?_,
    Finset.card_univ, Fintype.card_fin]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hL0 : L ≠ 0 := hL.ne'
  have hmul := congrArg (fun t ↦ t * (2 * (n : ℝ)) / L) hij
  field_simp at hmul
  exact Fin.ext (Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ)))

/-- For `0 < L` and `1 ≤ n`, `uniformArcMidpoints L n` is nonempty. -/
theorem nonempty_uniformArcMidpoints {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    (uniformArcMidpoints L n).Nonempty :=
  Finset.card_pos.1 (by rw [card_uniformArcMidpoints hL hn]; omega)

private def sortedBreakpoints {k : ℕ} (L : ℝ) (a : Fin k ↪o ℝ) (i : ℕ) : ℝ :=
  if hik : i < k then
    if i = 0 then 0 else min L (max 0 ((a ⟨i - 1, by omega⟩ + a ⟨i, hik⟩) / 2))
  else L

private lemma sortedBreakpoints_zero {k : ℕ} (hk : 1 ≤ k) (L : ℝ) (a : Fin k ↪o ℝ) :
    sortedBreakpoints L a 0 = 0 := by simp [sortedBreakpoints, show 0 < k by omega]

private lemma sortedBreakpoints_self {k : ℕ} (L : ℝ) (a : Fin k ↪o ℝ) :
    sortedBreakpoints L a k = L := by simp [sortedBreakpoints]

private lemma sortedBreakpoints_mem_Icc {k : ℕ} {L : ℝ} (hL : 0 < L) (a : Fin k ↪o ℝ) (i : ℕ) :
    sortedBreakpoints L a i ∈ Set.Icc 0 L := by
  unfold sortedBreakpoints; split_ifs
  · exact ⟨le_rfl, hL.le⟩
  · exact ⟨le_min hL.le (le_max_left _ _), min_le_left _ _⟩
  · exact ⟨hL.le, le_rfl⟩

private lemma sortedBreakpoints_mono {k : ℕ} {L : ℝ} (hL : 0 < L) (a : Fin k ↪o ℝ) :
    Monotone (sortedBreakpoints L a) := fun i j hij ↦ by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  by_cases hjk : j < k
  · have hik : i < k := hlt.trans hjk
    by_cases hi0 : i = 0
    · subst hi0; simpa [sortedBreakpoints, show 0 < k by omega] using
        (sortedBreakpoints_mem_Icc hL a j).1
    · simp only [sortedBreakpoints, hik, hjk, hi0, ↓reduceDIte, ↓reduceIte, show j ≠ 0 by omega]
      have h1 : a ⟨i - 1, by omega⟩ ≤ a ⟨j - 1, by omega⟩ := a.monotone (by simp; omega)
      have h2 : a ⟨i, hik⟩ ≤ a ⟨j, hjk⟩ := a.monotone (by simp; omega)
      exact min_le_min le_rfl (max_le_max le_rfl (by linarith))
  · simp only [sortedBreakpoints, hjk, ↓reduceDIte]; exact (sortedBreakpoints_mem_Icc hL a i).2

private lemma pointSetDist_eq_abs_sub_on_cell {L : ℝ} (hL : 0 < L) {α : Finset ℝ}
    (hα : α.Nonempty) (i : Fin α.card) {x : ℝ}
    (hxL : sortedBreakpoints L (α.orderEmbOfFin rfl) i < x)
    (hxR : x < sortedBreakpoints L (α.orderEmbOfFin rfl) ((i : ℕ) + 1)) :
    pointSetDist α hα x = |x - α.orderEmbOfFin rfl i| := by
  set a := α.orderEmbOfFin rfl
  refine le_antisymm (pointSetDist_le hα (Finset.orderEmbOfFin_mem α rfl i) x) ?_
  rw [pointSetDist_def]
  refine Finset.le_inf' hα _ fun c hc ↦ ?_
  have hc_range : c ∈ Set.range a := (Finset.range_orderEmbOfFin α rfl).symm ▸ Finset.mem_coe.2 hc
  obtain ⟨j, rfl⟩ := hc_range
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hi0 : (i : ℕ) ≠ 0 := by omega
    have hik : (i : ℕ) < α.card := i.2
    have hbi : sortedBreakpoints L a i < L :=
      hxL.trans (hxR.trans_le (sortedBreakpoints_mem_Icc hL a ((i : ℕ) + 1)).2)
    simp only [sortedBreakpoints, hik, hi0, ↓reduceDIte, ↓reduceIte] at hbi hxL
    rcases min_lt_iff.1 hbi with hLL | hmax_lt
    · exact absurd hLL (lt_irrefl L)
    rw [min_eq_right hmax_lt.le] at hxL
    have hmid_le : (a ⟨(i : ℕ) - 1, by omega⟩ + a i) / 2 < x := (le_max_right _ _).trans_lt hxL
    have hj_le : a j ≤ a ⟨(i : ℕ) - 1, by omega⟩ :=
      a.monotone (Fin.le_iff_val_le_val.2 (by dsimp; omega))
    have hji_lt : a j < a i := a.strictMono hji
    simp only [Real.dist_eq]
    cases abs_cases (x - a i) <;> cases abs_cases (x - a j) <;> linarith
  · exact le_rfl
  · have hi1_ne : (i : ℕ) + 1 ≠ 0 := by omega
    have hi1_lt : (i : ℕ) + 1 < α.card := by omega
    have hbi1 : 0 < sortedBreakpoints L a ((i : ℕ) + 1) :=
      (sortedBreakpoints_mem_Icc hL a i).1.trans_lt (hxL.trans hxR)
    simp only [sortedBreakpoints, hi1_lt, hi1_ne, ↓reduceDIte, ↓reduceIte,
      Nat.add_sub_cancel] at hbi1 hxR
    rcases lt_max_iff.1 (lt_min_iff.1 hbi1).2 with h00 | h0mid
    · exact absurd h00 (lt_irrefl 0)
    rw [max_eq_right h0mid.le] at hxR
    have hx_lt_mid : x < (a i + a ⟨(i : ℕ) + 1, hi1_lt⟩) / 2 := hxR.trans_le (min_le_right _ _)
    have hj_ge : a ⟨(i : ℕ) + 1, hi1_lt⟩ ≤ a j :=
      a.monotone (Fin.le_iff_val_le_val.2 (by dsimp; omega))
    have hij_lt : a i < a j := a.strictMono hij
    simp only [Real.dist_eq]
    cases abs_cases (x - a i) <;> cases abs_cases (x - a j) <;> linarith

private lemma intervalIntegral_pointSetDist_rpow_eq_sum {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r)
    {α : Finset ℝ} (hα : α.Nonempty) :
    ∫ x in (0 : ℝ)..L, pointSetDist α hα x ^ r =
      ∑ i : Fin α.card,
        ∫ x in sortedBreakpoints L (α.orderEmbOfFin rfl) i..
          sortedBreakpoints L (α.orderEmbOfFin rfl) ((i : ℕ) + 1),
          |x - α.orderEmbOfFin rfl i| ^ r := by
  set a := α.orderEmbOfFin rfl
  set b := sortedBreakpoints L a
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    fun i (_ : i < α.card) ↦ ((continuous_pointSetDist hα).rpow_const
      fun _ ↦ Or.inr hr).intervalIntegrable (b i) (b (i + 1))
  dsimp only [b] at hsum
  rw [sortedBreakpoints_zero (Finset.card_pos.2 hα), sortedBreakpoints_self,
    ← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
      ∫ x in sortedBreakpoints L a m..sortedBreakpoints L a (m + 1),
        pointSetDist α hα x ^ r)] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : b i ≤ b ((i : ℕ) + 1) := sortedBreakpoints_mono hL a (Nat.le_succ i)
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
    rw [pointSetDist_eq_abs_sub_on_cell hL hα i hx.1 hx.2]

private lemma sum_rpow_ge_div_rpow {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {L r : ℝ}
    (hL : 0 ≤ L) (hr : 1 ≤ r) {h : Fin k → ℝ} (hh0 : ∀ i, 0 ≤ h i) (hhsum : ∑ i, h i = L) :
    L ^ (r + 1) / (n : ℝ) ^ r ≤ ∑ i : Fin k, h i ^ (r + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hjensen := (convexOn_rpow (by linarith : 1 ≤ r + 1)).map_sum_le
    (t := Finset.univ) (w := fun _ : Fin k ↦ (1 : ℝ) / (k : ℝ)) (p := h)
    (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, Fintype.card_fin, mul_inv_cancel₀ hk_pos.ne'])
    (fun i _ ↦ Set.mem_Ici.2 (hh0 i))
  simp only [smul_eq_mul, one_div_mul_eq_div] at hjensen
  rw [← Finset.sum_div, hhsum, Real.div_rpow hL hk_pos.le,
    Real.rpow_add_one hk_pos.ne' r] at hjensen
  have hk_r : (k : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos hk_pos r).ne'
  calc L ^ (r + 1) / (n : ℝ) ^ r
      ≤ L ^ (r + 1) / (k : ℝ) ^ r := by gcongr
    _ = (k : ℝ) * (L ^ (r + 1) / ((k : ℝ) ^ r * (k : ℝ))) := by field_simp
    _ ≤ (k : ℝ) * ∑ i : Fin k, h i ^ (r + 1) / (k : ℝ) :=
        mul_le_mul_of_nonneg_left hjensen hk_pos.le
    _ = ∑ i : Fin k, h i ^ (r + 1) := by rw [← Finset.sum_div, mul_div_cancel₀ _ hk_pos.ne']

private lemma card_fin_lt (k : ℕ) (i : Fin k) :
    (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < (i : ℕ)).card = (i : ℕ) := by
  have hbij : (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < (i : ℕ)) =
      (Finset.range (i : ℕ)).attach.image fun u ↦ ⟨u.1, (Finset.mem_range.1 u.2).trans i.2⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun hj ↦ ⟨j.1, hj, rfl⟩, fun ⟨u, hu, hju⟩ ↦ hju ▸ hu⟩
  rw [hbij, Finset.card_image_of_injective _ fun a b h ↦ Subtype.ext (Fin.mk.inj h),
    Finset.card_attach, Finset.card_range]

private lemma strictMono_fin_eq_of_range_eq {k : ℕ} {a g : Fin k → ℝ}
    (ha : StrictMono a) (hg : StrictMono g) (hrange : Set.range a = Set.range g) : a = g := by
  ext i; obtain ⟨j₀, hj₀⟩ := hrange ▸ Set.mem_range_self i
  have hcard_a : (Finset.univ.filter fun j : Fin k ↦ a j < a i).card = (i : ℕ) := by
    rw [show (Finset.univ.filter fun j : Fin k ↦ a j < a i) =
      Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < (i : ℕ) by
        ext j; simp [ha.lt_iff_lt, Fin.val_fin_lt], card_fin_lt]
  have hcard_g : (Finset.univ.filter fun j : Fin k ↦ g j < g j₀).card = (j₀ : ℕ) := by
    rw [show (Finset.univ.filter fun j : Fin k ↦ g j < g j₀) =
      Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < (j₀ : ℕ) by
        ext j; simp [hg.lt_iff_lt, Fin.val_fin_lt], card_fin_lt]
  have himg_eq : (Finset.univ.filter fun j : Fin k ↦ g j < g j₀).image g =
      (Finset.univ.filter fun j : Fin k ↦ a j < a i).image a := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hy⟩ ↦ let ⟨j', hj'⟩ := hrange.symm ▸ Set.mem_range_self j
        ⟨j', hj'.symm ▸ hj₀ ▸ hj, hj'.trans hy⟩,
      fun ⟨j, hj, hy⟩ ↦ let ⟨j', hj'⟩ := hrange ▸ Set.mem_range_self j
        ⟨j', hj'.symm ▸ hj₀.symm ▸ hj, hj'.trans hy⟩⟩
  have h1 := congrArg Finset.card himg_eq
  rw [Finset.card_image_of_injective _ hg.injective,
    Finset.card_image_of_injective _ ha.injective, hcard_a, hcard_g] at h1
  rw [← hj₀, Fin.ext h1]

private lemma distortionOrder_uniformArcMidpoints {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 1 ≤ r) :
    distortionOrder r (uniformArcMeasure L) (uniformArcMidpoints L n)
      (nonempty_uniformArcMidpoints hL hn) =
      L ^ r / ((r + 1) * 2 ^ r * (n : ℝ) ^ r) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  let f : Fin n → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * L / (2 * (n : ℝ))
  have hf_strict : StrictMono f := fun i j hij ↦ by
    dsimp [f]; have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.2 hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hL) (by positivity)
  have hcard : (uniformArcMidpoints L n).card = n := card_uniformArcMidpoints hL hn
  let g : Fin (uniformArcMidpoints L n).card → ℝ := fun i ↦ f ⟨i.1, i.2.trans_eq hcard⟩
  have hg_strict : StrictMono g := fun i j hij ↦ hf_strict (Fin.mk_lt_mk.2 hij)
  have hg_range : Set.range g = (uniformArcMidpoints L n : Set ℝ) := by
    ext x; simp only [Set.mem_range, g, Finset.mem_coe, uniformArcMidpoints_def, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.1, i.2.trans_eq hcard⟩, hi⟩,
      fun ⟨k, hk⟩ ↦ ⟨⟨k.1, k.2.trans_eq hcard.symm⟩, hk⟩⟩
  have ha_eq : (⇑((uniformArcMidpoints L n).orderEmbOfFin rfl)) = g :=
    strictMono_fin_eq_of_range_eq ((uniformArcMidpoints L n).orderEmbOfFin rfl).strictMono
      hg_strict ((Finset.range_orderEmbOfFin (uniformArcMidpoints L n) rfl).trans hg_range.symm)
  have hb_eq : ∀ m ≤ (uniformArcMidpoints L n).card,
      sortedBreakpoints L ((uniformArcMidpoints L n).orderEmbOfFin rfl) m =
        (m : ℝ) * L / (n : ℝ) := fun m hm ↦ by
    unfold sortedBreakpoints; split_ifs with hmk hm0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := by omega
      have hmid : (((uniformArcMidpoints L n).orderEmbOfFin rfl) ⟨m - 1, by omega⟩ +
          ((uniformArcMidpoints L n).orderEmbOfFin rfl) ⟨m, hmk⟩) / 2 =
          (m : ℝ) * L / (n : ℝ) := by
        rw [ha_eq]; dsimp [g, f]; rw [Nat.cast_sub hm1, Nat.cast_one]; field_simp; ring
      rw [hmid, max_eq_right (by positivity), min_eq_right]
      exact (div_le_iff₀ hn_pos).2 (by
        nlinarith [show (m : ℝ) ≤ (n : ℝ) by exact_mod_cast hmk.le.trans hcard.le])
    · have hmn : m = n := by omega
      subst hmn; field_simp
  rw [distortionOrder_uniformArcMeasure hL r,
    intervalIntegral_pointSetDist_rpow_eq_sum hL (zero_le_one.trans hr)]
  have hterm : ∀ i : Fin (uniformArcMidpoints L n).card,
      ∫ x in sortedBreakpoints L ((uniformArcMidpoints L n).orderEmbOfFin rfl) i..
        sortedBreakpoints L ((uniformArcMidpoints L n).orderEmbOfFin rfl) ((i : ℕ) + 1),
        |x - ((uniformArcMidpoints L n).orderEmbOfFin rfl) i| ^ r =
      (L / (n : ℝ)) ^ (r + 1) / ((r + 1) * 2 ^ r) := fun i ↦ by
    rw [hb_eq i i.2.le, hb_eq ((i : ℕ) + 1) (Nat.succ_le_of_lt i.2), ha_eq]
    have hLR : (i : ℝ) * L / (n : ℝ) < (((i : ℕ) + 1 : ℕ) : ℝ) * L / (n : ℝ) := by
      push_cast; exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hL) hn_pos
    rw [show g i = ((i : ℝ) * L / (n : ℝ) + (((i : ℕ) + 1 : ℕ) : ℝ) * L / (n : ℝ)) / 2 by
      dsimp [g, f]; push_cast; field_simp; ring,
      (oneCell_abs_rpow_midpoint hLR hr).1,
      show (((i : ℕ) + 1 : ℕ) : ℝ) * L / (n : ℝ) - (i : ℝ) * L / (n : ℝ) = L / (n : ℝ) by
        push_cast; field_simp; ring]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard, nsmul_eq_mul]
  rw [Real.div_rpow hL.le hn_pos.le, Real.rpow_add_one hL.ne' r,
    Real.rpow_add_one hn_pos.ne' r]; field_simp

/-- **Order-`r` quantization on `[0, L]` (`r ≥ 1`, Section 9.4)**: `uniformArcMidpoints L n` is
optimal of order `r` for `uniformArcMeasure L`, with exact quantization error
`L ^ r / ((r + 1) * 2 ^ r * n ^ r)`. -/
theorem quantErrorOrder_uniformArcMeasure {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 1 ≤ r) :
    IsOptimalCodebookOrder n r (uniformArcMeasure L) (uniformArcMidpoints L n) ∧
      quantErrorOrder n r (uniformArcMeasure L) = L ^ r / ((r + 1) * 2 ^ r * (n : ℝ) ^ r) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hval := distortionOrder_uniformArcMidpoints hL hn hr
  have hlb : L ^ r / ((r + 1) * 2 ^ r * (n : ℝ) ^ r) ≤
      quantErrorOrder n r (uniformArcMeasure L) := by
    refine (le_quantErrorOrder_iff hn).2 fun α hα hcard ↦ ?_
    set a := α.orderEmbOfFin rfl; set b := sortedBreakpoints L a
    have hcell : ∀ i : Fin α.card,
        (b ((i : ℕ) + 1) - b i) ^ (r + 1) / ((r + 1) * 2 ^ r) ≤
          ∫ x in b i..b ((i : ℕ) + 1), |x - a i| ^ r := fun i ↦ by
      rcases eq_or_lt_of_le (sortedBreakpoints_mono hL a (Nat.le_succ i)) with heq | hlt
      · change b i = b ((i : ℕ) + 1) at heq
        rw [heq, sub_self, Real.zero_rpow (by linarith), zero_div, intervalIntegral.integral_same]
      · change b i < b ((i : ℕ) + 1) at hlt
        exact (oneCell_abs_rpow_midpoint hlt hr).1 ▸ (oneCell_abs_rpow_midpoint hlt hr).2 (a i)
    have hsum_h : ∑ i : Fin α.card, (b ((i : ℕ) + 1) - b i) = L := by
      rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ b (m + 1) - b m), Finset.sum_range_sub b α.card]
      simp [b, sortedBreakpoints_zero (Finset.card_pos.2 hα), sortedBreakpoints_self]
    have hjen := sum_rpow_ge_div_rpow (Finset.card_pos.2 hα) hcard hL.le hr
      (fun i ↦ sub_nonneg.2 (sortedBreakpoints_mono hL a (Nat.le_succ i))) hsum_h
    rw [distortionOrder_uniformArcMeasure hL r hα,
      intervalIntegral_pointSetDist_rpow_eq_sum hL hr0 hα]
    have hsum_le : (∑ i : Fin α.card, (b ((i : ℕ) + 1) - b i) ^ (r + 1)) / ((r + 1) * 2 ^ r) ≤
        ∑ i : Fin α.card, ∫ x in b i..b ((i : ℕ) + 1), |x - a i| ^ r := by
      rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ ↦ hcell i
    have hmul := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hjen (by positivity)).trans hsum_le) (inv_nonneg.2 hL.le)
    rwa [Real.rpow_add_one hL.ne' r, show L⁻¹ * (L ^ r * L / (n : ℝ) ^ r / ((r + 1) * 2 ^ r)) =
      L ^ r / ((r + 1) * 2 ^ r * (n : ℝ) ^ r) by field_simp] at hmul
  have hub : quantErrorOrder n r (uniformArcMeasure L) ≤
      L ^ r / ((r + 1) * 2 ^ r * (n : ℝ) ^ r) :=
    hval ▸ quantErrorOrder_le_distortionOrder (nonempty_uniformArcMidpoints hL hn)
      (card_uniformArcMidpoints hL hn).le
  have hopt_val := le_antisymm hub hlb
  exact ⟨isOptimalCodebookOrder_iff.2 ⟨nonempty_uniformArcMidpoints hL hn,
    (card_uniformArcMidpoints hL hn).le, hval.trans hopt_val.symm⟩, hopt_val⟩

private lemma sum_cube_sub_eq_sum_sq {n : ℕ} (hn : 1 ≤ n) (L : ℝ) (h : Fin n → ℝ)
    (hsum : ∑ i : Fin n, h i = L) :
    ∑ i : Fin n, (h i ^ 3 - (L / (n : ℝ)) ^ 3) =
      ∑ i : Fin n, (h i - L / (n : ℝ)) ^ 2 * (h i + 2 * L / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hlin : ∑ i : Fin n, (h i - L / (n : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hn0, sub_self]
  calc ∑ i : Fin n, (h i ^ 3 - (L / (n : ℝ)) ^ 3)
      = ∑ i : Fin n, ((h i - L / (n : ℝ)) ^ 2 * (h i + 2 * L / (n : ℝ)) +
          3 * (L / (n : ℝ)) ^ 2 * (h i - L / (n : ℝ))) := Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n, (h i - L / (n : ℝ)) ^ 2 * (h i + 2 * L / (n : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlin, mul_zero, add_zero]

/-- **Continuous uniform interval quantization (Theorem 6.1.1)**: for `0 < L` and `1 ≤ n`,
`uniformArcMidpoints L n` is the unique optimal `n`-codebook for `uniformArcMeasure L`, and
`ProbabilityTheory.quantizationError n (uniformArcMeasure L) = L ^ 2 / (12 * n ^ 2)`. -/
theorem thm_arc_continuous {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.IsOptimalNMeans n (uniformArcMeasure L) (uniformArcMidpoints L n) ∧
      (∀ α : Finset ℝ, ProbabilityTheory.IsOptimalNMeans n (uniformArcMeasure L) α →
        α = uniformArcMidpoints L n) ∧
      ProbabilityTheory.quantizationError n (uniformArcMeasure L) =
        L ^ 2 / (12 * (n : ℝ) ^ 2) := by
  have h2 := quantErrorOrder_uniformArcMeasure hL hn one_le_two
  have herr : ProbabilityTheory.quantizationError n (uniformArcMeasure L) =
      L ^ 2 / (12 * (n : ℝ) ^ 2) := by
    rw [← quantErrorOrder_two_eq_quantizationError, h2.2]; norm_num
  refine ⟨isOptimalCodebookOrder_two_iff_isOptimalNMeans.1 h2.1, fun α hα_opt ↦ ?_, herr⟩
  obtain ⟨hα, hcard, hdist_eq⟩ := isOptimalCodebookOrder_iff.1
    (isOptimalCodebookOrder_two_iff_isOptimalNMeans.2 hα_opt)
  rw [quantErrorOrder_two_eq_quantizationError, herr, distortionOrder_uniformArcMeasure hL 2 hα,
    intervalIntegral_pointSetDist_rpow_eq_sum hL zero_le_two hα] at hdist_eq
  set a := α.orderEmbOfFin rfl; set b := sortedBreakpoints L a
  have hk_pos : 1 ≤ α.card := Finset.card_pos.2 hα
  have hsum_h : ∑ i : Fin α.card, (b ((i : ℕ) + 1) - b i) = L := by
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ b (m + 1) - b m), Finset.sum_range_sub b α.card]
    simp [b, sortedBreakpoints_zero hk_pos, sortedBreakpoints_self]
  have hcell2 : ∀ i : Fin α.card,
      (b ((i : ℕ) + 1) - b i) ^ 3 / 12 ≤ ∫ x in b i..b ((i : ℕ) + 1), |x - a i| ^ (2 : ℝ) :=
    fun i ↦ by
      rcases eq_or_lt_of_le (sortedBreakpoints_mono hL a (Nat.le_succ i)) with heq | hlt
      · change b i = b ((i : ℕ) + 1) at heq; rw [heq]; simp
      · have hm := (intervalWeightedSq_const_midpoint hlt zero_lt_one).2 (a i)
        simp only [mul_one, one_mul, Real.rpow_two, sq_abs] at hm ⊢; exact hm.1
  have hjen2 : L ^ 3 / (n : ℝ) ^ 2 ≤ ∑ i : Fin α.card, (b ((i : ℕ) + 1) - b i) ^ 3 := by
    have h := sum_rpow_ge_div_rpow hk_pos hcard hL.le one_le_two
      (fun i ↦ sub_nonneg.2 (sortedBreakpoints_mono hL a (Nat.le_succ i))) hsum_h
    norm_num at h; exact h
  have hjen_card : L ^ 3 / (α.card : ℝ) ^ 2 ≤ ∑ i : Fin α.card, (b ((i : ℕ) + 1) - b i) ^ 3 := by
    have h := sum_rpow_ge_div_rpow hk_pos le_rfl hL.le one_le_two
      (fun i ↦ sub_nonneg.2 (sortedBreakpoints_mono hL a (Nat.le_succ i))) hsum_h
    norm_num at h; exact h
  have hsum_int : ∑ i : Fin α.card, ∫ x in b i..b ((i : ℕ) + 1), |x - a i| ^ (2 : ℝ) =
      L ^ 3 / (12 * (n : ℝ) ^ 2) := by
    have hmul : L * (L⁻¹ * ∑ i : Fin α.card, ∫ x in b i..b ((i : ℕ) + 1), |x - a i| ^ (2 : ℝ)) =
        L * (L ^ 2 / (12 * (n : ℝ) ^ 2)) := congrArg (L * ·) hdist_eq
    rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul
    exact hmul.trans (by ring)
  have hsum_cube_le : ∑ i : Fin α.card, (b ((i : ℕ) + 1) - b i) ^ 3 ≤ L ^ 3 / (n : ℝ) ^ 2 := by
    have hle1 : (∑ i : Fin α.card, (b ((i : ℕ) + 1) - b i) ^ 3) / 12 ≤
        ∑ i : Fin α.card, ∫ x in b i..b ((i : ℕ) + 1), |x - a i| ^ (2 : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ ↦ hcell2 i
    linarith [show L ^ 3 / (12 * (n : ℝ) ^ 2) = (L ^ 3 / (n : ℝ) ^ 2) / 12 by ring]
  have hk_eq_n : α.card = n := by
    by_contra hne
    have hlt : α.card < n := lt_of_le_of_ne hcard hne
    have hstrict : L ^ 3 / (n : ℝ) ^ 2 < L ^ 3 / (α.card : ℝ) ^ 2 := by gcongr
    linarith
  subst hk_eq_n
  have hsum_cube_eq : ∑ i : Fin α.card, (b ((i : ℕ) + 1) - b i) ^ 3 = L ^ 3 / (α.card : ℝ) ^ 2 :=
    le_antisymm hsum_cube_le hjen2
  have hcubic := sum_cube_sub_eq_sum_sq hk_pos L
    (fun i : Fin α.card ↦ b ((i : ℕ) + 1) - b i) hsum_h
  rw [Finset.sum_sub_distrib, hsum_cube_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcubic
  have hzero_sum : ∑ i : Fin α.card,
      (b ((i : ℕ) + 1) - b i - L / (α.card : ℝ)) ^ 2 *
        (b ((i : ℕ) + 1) - b i + 2 * L / (α.card : ℝ)) = 0 := by
    have hn0 : (α.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← hcubic, div_pow]; field_simp; ring
  have hh_eq : ∀ i : Fin α.card, b ((i : ℕ) + 1) - b i = L / (α.card : ℝ) := fun i ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (by
      have := sub_nonneg.2 (sortedBreakpoints_mono hL a (Nat.le_succ j))
      have : 0 < 2 * L / (α.card : ℝ) := by positivity
      linarith)).1 hzero_sum i (Finset.mem_univ i)
    rcases mul_eq_zero.1 h0 with hsq | hpos0
    · exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    · exfalso
      have := sub_nonneg.2 (sortedBreakpoints_mono hL a (Nat.le_succ i))
      have : 0 < 2 * L / (α.card : ℝ) := by positivity
      linarith
  have hb_formula : ∀ m ≤ α.card, b m = (m : ℝ) * L / (α.card : ℝ) := fun m hm ↦ by
    induction m with
    | zero => simp [b, sortedBreakpoints_zero hk_pos]
    | succ m ih =>
      have hstep : b (m + 1) - b m = L / (α.card : ℝ) := hh_eq ⟨m, hm⟩
      have hih := ih (Nat.le_of_succ_le hm)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div]; linarith
  have hcell_eq_all : ∀ i : Fin α.card,
      ∫ x in b i..b ((i : ℕ) + 1), |x - a i| ^ (2 : ℝ) = (b ((i : ℕ) + 1) - b i) ^ 3 / 12 :=
    fun i ↦ le_antisymm (by
      by_contra hgt; push Not at hgt
      have hsum_gt := Finset.sum_lt_sum (fun j _ ↦ hcell2 j) ⟨i, Finset.mem_univ i, hgt⟩
      rw [← Finset.sum_div, hsum_cube_eq, hsum_int] at hsum_gt
      linarith [show L ^ 3 / (α.card : ℝ) ^ 2 / 12 = L ^ 3 / (12 * (α.card : ℝ) ^ 2) by ring])
      (hcell2 i)
  have ha_mid : ∀ i : Fin α.card, a i = (2 * (i : ℝ) + 1) * L / (2 * (α.card : ℝ)) := fun i ↦ by
    have hlt : b i < b ((i : ℕ) + 1) := by
      have : 0 < L / (α.card : ℝ) := by positivity
      linarith [hh_eq i]
    have hm := ((intervalWeightedSq_const_midpoint hlt zero_lt_one).2 (a i)).2
    simp only [mul_one, one_mul] at hm
    rw [hm.1 (by simpa only [Real.rpow_two, sq_abs] using hcell_eq_all i), hb_formula i i.2.le,
      hb_formula ((i : ℕ) + 1) (Nat.succ_le_of_lt i.2)]
    push_cast; field_simp; ring
  ext x; simp only [uniformArcMidpoints_def, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ ha_mid i ▸ Finset.orderEmbOfFin_mem α rfl i⟩
  have hx_range : x ∈ Set.range a := (Finset.range_orderEmbOfFin α rfl).symm ▸ Finset.mem_coe.2 hx
  obtain ⟨i, rfl⟩ := hx_range; exact ⟨i, (ha_mid i).symm⟩

end ContinuousUniformInterval

/-! ### 3. Continuous Uniform Circle Model (`AddCircle L`) -/

section ContinuousUniformCircle

/-- Quotient metric formula on `[0, L)`:
`dist (x : AddCircle L) (y : AddCircle L) = min |x - y| (L - |x - y|)`. -/
theorem addCircle_dist_coe_eq_min {L x y : ℝ} (hL : 0 < L)
    (hx : x ∈ Set.Ico 0 L) (hy : y ∈ Set.Ico 0 L) :
    dist (x : AddCircle L) (y : AddCircle L) = min |x - y| (L - |x - y|) := by
  have hx' : L⁻¹ * x ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨mul_nonneg (inv_nonneg.2 hL.le) hx.1, (inv_mul_lt_iff₀ hL).2 (by simpa using hx.2)⟩
  have hy' : L⁻¹ * y ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨mul_nonneg (inv_nonneg.2 hL.le) hy.1, (inv_mul_lt_iff₀ hL).2 (by simpa using hy.2)⟩
  have hunit := UnitAddCircle.dist_coe_eq_min hx' hy'
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq' L hL]
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, ← mul_sub] at hunit
  have habs : L * |L⁻¹ * (x - y)| = |x - y| := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hL), ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  rw [hunit, mul_min_of_nonneg _ _ hL.le, habs, mul_sub, mul_one, habs]

/-- Piecewise quotient metric on `[0, L)`: `|x - y|` if `|x - y| ≤ L / 2`, else `L - |x - y|`. -/
theorem addCircle_dist_coe_eq_ite {L x y : ℝ} (hL : 0 < L)
    (hx : x ∈ Set.Ico 0 L) (hy : y ∈ Set.Ico 0 L) :
    dist (x : AddCircle L) (y : AddCircle L) =
      if |x - y| ≤ L / 2 then |x - y| else L - |x - y| := by
  rw [addCircle_dist_coe_eq_min hL hx hy]; split_ifs with h
  · exact min_eq_left (by linarith)
  · exact min_eq_right (by linarith)

/-- Translation by `c : AddCircle L` as an isometric equivalence `AddCircle L ≃ᵢ AddCircle L`. -/
def isometryEquiv_addCircle_shift (L : ℝ) (c : AddCircle L) : AddCircle L ≃ᵢ AddCircle L :=
  IsometryEquiv.addRight c

theorem isometryEquiv_addCircle_shift_def (L : ℝ) (c : AddCircle L) :
    isometryEquiv_addCircle_shift L c = IsometryEquiv.addRight c := by
  rw [isometryEquiv_addCircle_shift]

@[simp, grind =] theorem isometryEquiv_addCircle_shift_apply (L : ℝ) (c x : AddCircle L) :
    isometryEquiv_addCircle_shift L c x = x + c := by
  rw [isometryEquiv_addCircle_shift]; rfl

/-- Translation on `AddCircle L` preserves the normalized Haar measure `haarAddCircle`. -/
theorem measurePreserving_isometryEquiv_addCircle_shift {L : ℝ} [Fact (0 < L)] (c : AddCircle L) :
    MeasurePreserving (isometryEquiv_addCircle_shift L c)
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
  refine ⟨(isometryEquiv_addCircle_shift L c).continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (isometryEquiv_addCircle_shift L c).continuous.measurable hs]
  have hhaar : ∀ E : Set (AddCircle L),
      (AddCircle.haarAddCircle (T := L)) E = (ENNReal.ofReal L)⁻¹ * volume E := fun E ↦ by
    have hmul := congrArg (fun μ : Measure (AddCircle L) ↦ (ENNReal.ofReal L)⁻¹ * μ E)
      (AddCircle.volume_eq_smul_haarAddCircle (T := L))
    rw [smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp [Fact.out (p := 0 < L)]) ENNReal.ofReal_ne_top,
      one_mul] at hmul
    exact hmul.symm
  rw [hhaar, hhaar]; congr 1; exact measure_preimage_add_right volume c s

private lemma distortion_haarAddCircle_eq_interval {L : ℝ} (hL : 0 < L) [Fact (0 < L)]
    {α : Finset (AddCircle L)} (hα : α.Nonempty) :
    ProbabilityTheory.distortionError (AddCircle.haarAddCircle (T := L)) α =
      L⁻¹ * ∫ x in (0 : ℝ)..L, pointSetDist α hα (x : AddCircle L) ^ 2 := by
  rw [← distortionOrder_two_eq_distortionError _ α hα, distortionOrder_def,
    AddCircle.integral_haarAddCircle, smul_eq_mul]
  simp only [Real.rpow_two]; congr 1
  have hp := AddCircle.integral_preimage (T := L) 0 fun b : AddCircle L ↦ pointSetDist α hα b ^ 2
  rw [zero_add, ← intervalIntegral.integral_of_le hL.le] at hp; exact hp.symm

private lemma pointSetDist_circle_eq_real_of_symmetric_lifts {L : ℝ} (hL : 0 < L)
    {k : ℕ} (hk : 1 ≤ k) {u : Fin k → ℝ} (hu_strict : StrictMono u)
    (hu0 : 0 < u ⟨0, hk⟩) (huk : u ⟨k - 1, by omega⟩ < L)
    (hsym : u ⟨0, hk⟩ + u ⟨k - 1, by omega⟩ = L)
    {α : Finset (AddCircle L)} (hα : α.Nonempty)
    (hα_eq : α = Finset.univ.image fun j : Fin k ↦ (u j : AddCircle L))
    {U : Finset ℝ} (hU : U.Nonempty) (hU_eq : U = Finset.univ.image u)
    {x : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) :
    pointSetDist α hα (x : AddCircle L) = pointSetDist U hU x := by
  have hu_mem_Ico : ∀ j : Fin k, u j ∈ Set.Ico 0 L := fun j ↦
    ⟨hu0.le.trans (hu_strict.monotone (Nat.zero_le j)),
      (hu_strict.monotone (Nat.le_sub_one_of_lt j.2)).trans_lt huk⟩
  have hle_right : pointSetDist α hα (x : AddCircle L) ≤ pointSetDist U hU x := by
    obtain ⟨v, hvU, hveq⟩ := exists_mem_pointSetDist_eq hU x
    rw [hU_eq, Finset.mem_image] at hvU; obtain ⟨j, _, rfl⟩ := hvU
    have hjα : (u j : AddCircle L) ∈ α := by
      rw [hα_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    refine (pointSetDist_le hα hjα (x : AddCircle L)).trans ?_
    rw [hveq, Real.dist_eq, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq' L hL]
    have hround := round_le (L⁻¹ * (x - u j)) 0
    simp only [Int.cast_zero, sub_zero] at hround
    have hmul := mul_le_mul_of_nonneg_left hround hL.le
    rwa [abs_mul, abs_of_pos (inv_pos.2 hL), ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul
  have hle_left : pointSetDist U hU x ≤ pointSetDist α hα (x : AddCircle L) := by
    conv_rhs => rw [pointSetDist_def]
    refine Finset.le_inf' hα _ fun c hc ↦ ?_
    rw [hα_eq, Finset.mem_image] at hc; obtain ⟨j, _, rfl⟩ := hc
    have hu_le : u j ≤ u ⟨k - 1, by omega⟩ := hu_strict.monotone (Nat.le_sub_one_of_lt j.2)
    have hu0_le : u ⟨0, hk⟩ ≤ u j := hu_strict.monotone (Nat.zero_le j)
    have hmin_ge : pointSetDist U hU x ≤ min |x - u j| (L - |x - u j|) := by
      refine le_min ?_ ?_
      · have hjU : u j ∈ U := by rw [hU_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        simpa [Real.dist_eq] using pointSetDist_le hU hjU x
      · rcases le_total (u j) x with hxj | hxj
        · rw [abs_of_nonneg (sub_nonneg.2 hxj)]
          have hdist_k := pointSetDist_le hU
            (by rw [hU_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ ⟨k - 1, by omega⟩)) x
          rw [Real.dist_eq] at hdist_k; refine hdist_k.trans ?_
          cases abs_cases (x - u ⟨k - 1, by omega⟩) <;> linarith
        · rw [abs_of_nonpos (sub_nonpos.2 hxj)]
          have hdist_0 := pointSetDist_le hU
            (by rw [hU_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hk⟩)) x
          rw [Real.dist_eq] at hdist_0; refine hdist_0.trans ?_
          cases abs_cases (x - u ⟨0, hk⟩) <;> linarith
    rcases lt_or_eq_of_le hxL with hxL' | hxL_eq
    · rw [addCircle_dist_coe_eq_min hL ⟨hx0, hxL'⟩ (hu_mem_Ico j)]; exact hmin_ge
    · subst x
      rw [show ((L : ℝ) : AddCircle L) = ((0 : ℝ) : AddCircle L) by simp,
        addCircle_dist_coe_eq_min hL ⟨le_rfl, hL⟩ (hu_mem_Ico j)]
      simpa only [zero_sub, abs_neg, abs_of_nonneg (hu_mem_Ico j).1,
        abs_of_nonneg (sub_nonneg.2 (hu_mem_Ico j).2.le), sub_sub_cancel, min_comm] using hmin_ge
  exact le_antisymm hle_right hle_left

/-- **Continuous uniform circle quantization (Theorems 4.2.1, 4.3.1, 5.1.1)**: for `0 < L` and
`1 ≤ n`, `ProbabilityTheory.quantizationError n (AddCircle.haarAddCircle (T := L))` equals
`L ^ 2 / (12 * n ^ 2)`, and a codebook `α` is optimal iff it consists of `n` equally spaced points
on `AddCircle L`. -/
theorem quantError_haarAddCircle {L : ℝ} (hL : 0 < L) [Fact (0 < L)] {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.quantizationError n (AddCircle.haarAddCircle (T := L)) =
        L ^ 2 / (12 * (n : ℝ) ^ 2) ∧
      ∀ α : Finset (AddCircle L),
        ProbabilityTheory.IsOptimalNMeans n (AddCircle.haarAddCircle (T := L)) α ↔
          ∃ θ₀ : ℝ, α = Finset.univ.image fun k : Fin n ↦
            ((θ₀ + (k : ℝ) * L / (n : ℝ) : ℝ) : AddCircle L) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  let eqCode (θ₀ : ℝ) : Finset (AddCircle L) :=
    Finset.univ.image fun k : Fin n ↦ ((θ₀ + (k : ℝ) * L / (n : ℝ) : ℝ) : AddCircle L)
  have heqCode_shift : ∀ θ₀ : ℝ,
      eqCode θ₀ = (eqCode (L / (2 * (n : ℝ)))).map
        (isometryEquiv_addCircle_shift L
          ((θ₀ - L / (2 * (n : ℝ)) : ℝ) : AddCircle L)).toEquiv.toEmbedding := fun θ₀ ↦ by
    ext z; simp only [eqCode, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨_, ⟨k, rfl⟩, ?_⟩
      change isometryEquiv_addCircle_shift L _ _ = _
      rw [← hk, isometryEquiv_addCircle_shift_apply, ← AddCircle.coe_add]; congr 1; ring
    · rintro ⟨_, ⟨k, rfl⟩, hk⟩; refine ⟨k, ?_⟩
      change isometryEquiv_addCircle_shift L _ _ = z at hk
      rw [← hk, isometryEquiv_addCircle_shift_apply, ← AddCircle.coe_add]; congr 1; ring
  have hmid_img : eqCode (L / (2 * (n : ℝ))) =
      (uniformArcMidpoints L n).image (fun t : ℝ ↦ (t : AddCircle L)) := by
    ext z; simp only [eqCode, uniformArcMidpoints_def, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, ⟨k, rfl⟩, by convert hk using 2; ring⟩,
      fun ⟨_, ⟨k, rfl⟩, hk⟩ ↦ ⟨k, by convert hk using 2; ring⟩⟩
  have hmid_dist : ∀ θ₀ : ℝ,
      ProbabilityTheory.distortionError (AddCircle.haarAddCircle (T := L)) (eqCode θ₀) =
        L ^ 2 / (12 * (n : ℝ) ^ 2) := fun θ₀ ↦ by
    have hshift_eq := heqCode_shift θ₀
    set αmid := eqCode (L / (2 * (n : ℝ)))
    have hαmid : αmid.Nonempty := ⟨_, Finset.mem_image.2 ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
    have hmp := measurePreserving_isometryEquiv_addCircle_shift
      ((θ₀ - L / (2 * (n : ℝ)) : ℝ) : AddCircle L)
    have h_iso := distortionError_map_isometryEquiv
      (isometryEquiv_addCircle_shift L ((θ₀ - L / (2 * (n : ℝ)) : ℝ) : AddCircle L))
      (AddCircle.haarAddCircle (T := L)) hαmid
    rw [hmp.map_eq, ← hshift_eq] at h_iso
    rw [h_iso, distortion_haarAddCircle_eq_interval hL hαmid]
    have hpt_eq : EqOn (fun x : ℝ ↦ pointSetDist αmid hαmid (x : AddCircle L) ^ 2)
        (fun x : ℝ ↦ pointSetDist (uniformArcMidpoints L n)
          (nonempty_uniformArcMidpoints hL hn) x ^ 2) (Set.uIcc 0 L) := fun x hx ↦ by
      rw [Set.uIcc_of_le hL.le] at hx; dsimp only; congr 1
      let u : Fin n → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * L / (2 * (n : ℝ))
      have hu_strict : StrictMono u := fun i j hij ↦ by
        dsimp [u]; have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.2 hij
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hL) (by positivity)
      have hαmid_u : αmid = Finset.univ.image fun j : Fin n ↦ (u j : AddCircle L) := by
        ext z; simp only [αmid, eqCode, u, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by convert hk using 2; ring⟩,
          fun ⟨k, hk⟩ ↦ ⟨k, by convert hk using 2; ring⟩⟩
      exact pointSetDist_circle_eq_real_of_symmetric_lifts hL hn hu_strict
        (by dsimp [u]; positivity)
        (by dsimp [u]; rw [Nat.cast_sub hn, Nat.cast_one, div_lt_iff₀ (by positivity)]; nlinarith)
        (by dsimp [u]; rw [Nat.cast_sub hn, Nat.cast_one]; field_simp; ring)
        hαmid hαmid_u (nonempty_uniformArcMidpoints hL hn) (uniformArcMidpoints_def L n)
        hx.1 hx.2
    rw [intervalIntegral.integral_congr hpt_eq]
    obtain ⟨_, _, hmid_val⟩ := isOptimalCodebookOrder_iff.1
      (isOptimalCodebookOrder_two_iff_isOptimalNMeans.2 (thm_arc_continuous hL hn).1)
    rw [quantErrorOrder_two_eq_quantizationError, (thm_arc_continuous hL hn).2.2,
      distortionOrder_uniformArcMeasure hL 2 (nonempty_uniformArcMidpoints hL hn)] at hmid_val
    simpa only [Real.rpow_two] using hmid_val
  have hmid0_ne : (eqCode 0).Nonempty :=
    ⟨0, Finset.mem_image.2 ⟨⟨0, hn⟩, Finset.mem_univ _, by simp⟩⟩
  have hmid0_card : (eqCode 0).card ≤ n :=
    Finset.card_image_le.trans (by simp [Finset.card_univ, Fintype.card_fin])
  have hub : ProbabilityTheory.quantizationError n (AddCircle.haarAddCircle (T := L)) ≤
      L ^ 2 / (12 * (n : ℝ) ^ 2) := by
    rw [← hmid_dist 0]
    exact ProbabilityTheory.quantizationError_le_distortionError hmid0_ne hmid0_card
  have hreduce : ∀ (α : Finset (AddCircle L)) (hα : α.Nonempty), α.card ≤ n →
      ∃ (c_shift : AddCircle L) (U : Finset ℝ) (hU : U.Nonempty),
        U.card = α.card ∧
        ProbabilityTheory.distortionError (AddCircle.haarAddCircle (T := L)) α =
          ProbabilityTheory.distortionError (uniformArcMeasure L) U ∧
        α.map (isometryEquiv_addCircle_shift L c_shift).toEquiv.toEmbedding =
          U.image (fun t : ℝ ↦ (t : AddCircle L)) := fun α hα hcard ↦ by
    obtain ⟨c₀, hc₀⟩ := hα
    let e₁ := isometryEquiv_addCircle_shift L (-c₀)
    let α₁ := α.map e₁.toEquiv.toEmbedding
    have h0_mem : (0 : AddCircle L) ∈ α₁ := Finset.mem_map.2 ⟨c₀, hc₀, by simp [e₁]⟩
    let lift : AddCircle L → ℝ := fun z ↦ (AddCircle.equivIco L 0 z : ℝ)
    have hlift_inj : Set.InjOn lift α₁ := fun x _ y _ hxy ↦
      (AddCircle.equivIco L 0).injective (Subtype.ext hxy)
    let Tset : Finset ℝ := α₁.image lift
    have hT_card : Tset.card = α.card := by
      rw [Finset.card_image_of_injOn hlift_inj, Finset.card_map]
    have hT_pos : 1 ≤ Tset.card := hT_card ▸ Finset.card_pos.2 ⟨c₀, hc₀⟩
    let t := Tset.orderEmbOfFin rfl
    have ht_mem_Ico : ∀ j : Fin Tset.card, t j ∈ Set.Ico 0 L := fun j ↦ by
      obtain ⟨z, _, hz⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem Tset rfl j)
      rw [← hz]; simpa [lift] using (AddCircle.equivIco L 0 z).2
    have ht0_eq : t ⟨0, hT_pos⟩ = 0 := by
      have h0T : (0 : ℝ) ∈ Tset := Finset.mem_image.2 ⟨0, h0_mem, by
        dsimp [lift]
        exact AddCircle.equivIco_coe_of_mem (p := L) (a := 0) (y := 0) ⟨le_rfl, by linarith⟩⟩
      have h0_range : (0 : ℝ) ∈ Set.range t :=
        (Finset.range_orderEmbOfFin Tset rfl).symm ▸ Finset.mem_coe.2 h0T
      obtain ⟨j₀, hj₀⟩ := h0_range
      exact le_antisymm (hj₀ ▸ t.monotone (Nat.zero_le j₀)) (ht_mem_Ico ⟨0, hT_pos⟩).1
    let s₀ : ℝ := (t ⟨Tset.card - 1, by omega⟩ + L) / 2
    have hs₀_lt : s₀ < L := by dsimp [s₀]; linarith [(ht_mem_Ico ⟨Tset.card - 1, by omega⟩).2]
    let u : Fin Tset.card → ℝ := fun j ↦ t j - s₀ + L
    have hu_strict : StrictMono u := fun i j hij ↦ by dsimp [u]; linarith [t.strictMono hij]
    have hu0 : 0 < u ⟨0, hT_pos⟩ := by dsimp [u]; rw [ht0_eq]; linarith
    have huk : u ⟨Tset.card - 1, by omega⟩ < L := by
      dsimp [u, s₀]; linarith [(ht_mem_Ico ⟨Tset.card - 1, by omega⟩).2]
    have hsym : u ⟨0, hT_pos⟩ + u ⟨Tset.card - 1, by omega⟩ = L := by
      dsimp [u, s₀]; rw [ht0_eq]; ring
    let e₂ := isometryEquiv_addCircle_shift L ((-s₀ : ℝ) : AddCircle L)
    let α₂ := α₁.map e₂.toEquiv.toEmbedding
    let U : Finset ℝ := Finset.univ.image u
    have hU : U.Nonempty := ⟨u ⟨0, hT_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hU_card : U.card = α.card := by
      rw [Finset.card_image_of_injective _ hu_strict.injective, Finset.card_univ,
        Fintype.card_fin, hT_card]
    have hstep_coe : ∀ (j : Fin Tset.card) (w : AddCircle L),
        ((t j : ℝ) : AddCircle L) = e₁.toEquiv w → e₂ (e₁ w) = ((u j : ℝ) : AddCircle L) :=
      fun j w hcoe_t ↦ by
        have hper : ((u j : ℝ) : AddCircle L) = ((t j - s₀ : ℝ) : AddCircle L) := by
          dsimp [u]; simp
        have he1 : e₁.toEquiv w = w + -c₀ := rfl
        rw [isometryEquiv_addCircle_shift_apply, isometryEquiv_addCircle_shift_apply,
          hper, AddCircle.coe_sub, hcoe_t, he1, AddCircle.coe_neg]; abel
    have hα₂_eq : α₂ = U.image (fun r : ℝ ↦ (r : AddCircle L)) := by
      ext z; simp only [α₂, α₁, U, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_image,
        Finset.mem_univ, true_and, exists_exists_eq_and]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        have hwT : lift (e₁.toEquiv w) ∈ Tset :=
          Finset.mem_image_of_mem lift (Finset.mem_map.2 ⟨w, hw, rfl⟩)
        have hw_range : lift (e₁.toEquiv w) ∈ Set.range t :=
          (Finset.range_orderEmbOfFin Tset rfl).symm ▸ Finset.mem_coe.2 hwT
        obtain ⟨j, hj⟩ := hw_range
        exact ⟨j, (hstep_coe j w (by rw [hj]; exact AddCircle.coe_equivIco)).symm⟩
      · rintro ⟨j, rfl⟩
        obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem Tset rfl j)
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hy
        exact ⟨e₁.toEquiv w, ⟨w, hw, rfl⟩,
          hstep_coe j w (by rw [← hy_eq]; exact AddCircle.coe_equivIco)⟩
    have hα_ne : α.Nonempty := ⟨c₀, hc₀⟩
    have hα₂_ne : α₂.Nonempty := hα_ne.map.map
    have hmp₁ := measurePreserving_isometryEquiv_addCircle_shift (-c₀)
    have hmp₂ := measurePreserving_isometryEquiv_addCircle_shift ((-s₀ : ℝ) : AddCircle L)
    have hd₁ := distortionError_map_isometryEquiv e₁ (AddCircle.haarAddCircle (T := L)) hα_ne
    have hd₂ := distortionError_map_isometryEquiv e₂ (AddCircle.haarAddCircle (T := L))
      (α := α₁) hα_ne.map
    rw [hmp₁.map_eq] at hd₁
    rw [hmp₂.map_eq] at hd₂
    have hpt : EqOn (fun x : ℝ ↦ pointSetDist α₂ hα₂_ne (x : AddCircle L) ^ 2)
        (fun x : ℝ ↦ pointSetDist U hU x ^ 2) (Set.uIcc 0 L) := fun x hx ↦ by
      rw [Set.uIcc_of_le hL.le] at hx; dsimp only; congr 1
      exact pointSetDist_circle_eq_real_of_symmetric_lifts hL hT_pos hu_strict hu0 huk hsym
        hα₂_ne (by rw [hα₂_eq, Finset.image_image]; rfl) hU rfl hx.1 hx.2
    have hd_U : ProbabilityTheory.distortionError (AddCircle.haarAddCircle (T := L)) α₂ =
        ProbabilityTheory.distortionError (uniformArcMeasure L) U := by
      rw [distortion_haarAddCircle_eq_interval hL hα₂_ne, intervalIntegral.integral_congr hpt,
        ← distortionOrder_two_eq_distortionError _ U hU, distortionOrder_uniformArcMeasure hL 2 hU]
      simp only [Real.rpow_two]
    refine ⟨-c₀ + ((-s₀ : ℝ) : AddCircle L), U, hU, hU_card,
      hd₁.symm.trans (hd₂.symm.trans hd_U), ?_⟩
    rw [← hα₂_eq]; dsimp only [α₂, α₁]; rw [Finset.map_map]
    congr 1; ext w
    change isometryEquiv_addCircle_shift L (-c₀ + ↑(-s₀)) w = e₂ (e₁ w)
    dsimp only [e₁, e₂]; simp only [isometryEquiv_addCircle_shift_apply, add_assoc]
  have hlb : L ^ 2 / (12 * (n : ℝ) ^ 2) ≤
      ProbabilityTheory.quantizationError n (AddCircle.haarAddCircle (T := L)) := by
    rw [← quantErrorOrder_two_eq_quantizationError]
    refine (le_quantErrorOrder_iff hn).2 fun α hα hcard ↦ ?_
    obtain ⟨_, U, hU, hU_card, hd_eq, _⟩ := hreduce α hα hcard
    rw [distortionOrder_two_eq_distortionError, hd_eq,
      ← distortionOrder_two_eq_distortionError _ U hU,
      ← (thm_arc_continuous hL hn).2.2, ← quantErrorOrder_two_eq_quantizationError]
    exact quantErrorOrder_le_distortionOrder hU (hU_card.le.trans hcard)
  have herr := le_antisymm hub hlb
  refine ⟨herr, fun α ↦ ⟨fun hopt ↦ ?_, fun ⟨θ₀, hα_eq⟩ ↦ ?_⟩⟩
  · obtain ⟨hα, hcard, hdist_eq⟩ :=
      ProbabilityTheory.isOptimalNMeans_iff_distortionError_eq_quantizationError.1 hopt
    obtain ⟨c_shift, U, hU, hU_card, hd_eq, hmap_eq⟩ := hreduce α hα hcard
    have hU_opt : ProbabilityTheory.IsOptimalNMeans n (uniformArcMeasure L) U :=
      ProbabilityTheory.isOptimalNMeans_iff_distortionError_eq_quantizationError.2
        ⟨hU, hU_card.le.trans hcard,
          hd_eq.symm.trans (hdist_eq.trans (herr.trans (thm_arc_continuous hL hn).2.2.symm))⟩
    have hα_shift : α.map (isometryEquiv_addCircle_shift L c_shift).toEquiv.toEmbedding =
        eqCode (L / (2 * (n : ℝ))) := by
      rw [hmap_eq, (thm_arc_continuous hL hn).2.1 U hU_opt, hmid_img]
    induction hc : (-c_shift) using QuotientAddGroup.induction_on with
    | H θ₁ =>
      refine ⟨θ₁ + L / (2 * (n : ℝ)), ?_⟩
      have hc_eq : c_shift = ((-θ₁ : ℝ) : AddCircle L) := by
        rw [← neg_neg c_shift, hc, AddCircle.coe_neg]
      ext z
      have hz_mem : z + c_shift ∈ eqCode (L / (2 * (n : ℝ))) ↔ z ∈ α := by
        rw [← hα_shift, Finset.mem_map]
        refine ⟨fun ⟨w, hw, hw_eq⟩ ↦ ?_, fun hz ↦ ⟨z, hz, rfl⟩⟩
        rwa [add_right_cancel (hw_eq : w + c_shift = z + c_shift)] at hw
      rw [← hz_mem]; simp only [eqCode, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
        have hsub := congrArg (fun w : AddCircle L ↦ w + (-c_shift)) hk
        rw [add_assoc, add_neg_cancel, add_zero, hc, ← AddCircle.coe_add] at hsub
        rw [← hsub]; congr 1; ring
      · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
        have hadd := congrArg (fun w : AddCircle L ↦ w + c_shift) hk
        rw [← hadd, hc_eq, ← AddCircle.coe_add]; congr 1; ring
  · subst hα_eq
    have hne : (Finset.univ.image fun k : Fin n ↦
        ((θ₀ + (k : ℝ) * L / (n : ℝ) : ℝ) : AddCircle L)).Nonempty :=
      ⟨((θ₀ : ℝ) : AddCircle L), Finset.mem_image.2 ⟨⟨0, hn⟩, Finset.mem_univ _, by simp⟩⟩
    exact ProbabilityTheory.isOptimalNMeans_iff_distortionError_eq_quantizationError.2
      ⟨hne, Finset.card_image_le.trans (by simp), (hmid_dist θ₀).trans herr.symm⟩

end ContinuousUniformCircle

/-- Period-scaling equivalence `AddCircle L ≃ AddCircle (L * c)` sending `(s : AddCircle L)` to
`((s * c : ℝ) : AddCircle (L * c))` for `c ≠ 0`. -/
def addCircleScaleEquiv {L c : ℝ} (hc : c ≠ 0) : AddCircle L ≃ AddCircle (L * c) where
  toFun := QuotientAddGroup.lift (AddSubgroup.zmultiples L)
    (AddMonoidHom.comp (QuotientAddGroup.mk' (AddSubgroup.zmultiples (L * c)))
      (AddMonoidHom.mulRight c))
    (fun x hx ↦ by
      rw [AddSubgroup.mem_zmultiples_iff] at hx
      obtain ⟨k, rfl⟩ := hx
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      exact ⟨k, by simp [zsmul_eq_mul]; ring⟩)
  invFun := QuotientAddGroup.lift (AddSubgroup.zmultiples (L * c))
    (AddMonoidHom.comp (QuotientAddGroup.mk' (AddSubgroup.zmultiples L))
      (AddMonoidHom.mulRight c⁻¹))
    (fun x hx ↦ by
      rw [AddSubgroup.mem_zmultiples_iff] at hx
      obtain ⟨k, rfl⟩ := hx
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      refine ⟨k, ?_⟩
      simp only [AddMonoidHom.mulRight_apply, zsmul_eq_mul]
      field_simp)
  left_inv z := by
    induction z using QuotientAddGroup.induction_on with
    | H s =>
      change (((s * c) * c⁻¹ : ℝ) : AddCircle L) = (s : AddCircle L)
      rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
  right_inv z := by
    induction z using QuotientAddGroup.induction_on with
    | H t =>
      change (((t * c⁻¹) * c : ℝ) : AddCircle (L * c)) = (t : AddCircle (L * c))
      rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]

@[simp]
theorem addCircleScaleEquiv_coe {L c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    addCircleScaleEquiv (L := L) hc (s : AddCircle L) = ((s * c : ℝ) : AddCircle (L * c)) := by
  dsimp [addCircleScaleEquiv]

/-- `addCircleScaleEquiv` scales geodesic circle distances by `c` when `0 < L` and `0 < c`. -/
theorem dist_addCircleScaleEquiv {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (x y : AddCircle L) :
    dist (addCircleScaleEquiv (L := L) hc.ne' x) (addCircleScaleEquiv (L := L) hc.ne' y) =
      c * dist x y := by
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    induction y using QuotientAddGroup.induction_on with
    | H t =>
      rw [addCircleScaleEquiv_coe, addCircleScaleEquiv_coe, dist_eq_norm, dist_eq_norm,
        ← AddCircle.coe_sub, ← AddCircle.coe_sub,
        AddCircle.norm_eq' (L * c) (mul_pos hL hc), AddCircle.norm_eq' L hL]
      have hdiv : (L * c)⁻¹ * (s * c - t * c) = L⁻¹ * (s - t) := by
        have hLne : L ≠ 0 := hL.ne'
        have hcne : c ≠ 0 := hc.ne'
        field_simp
      rw [hdiv]; ring

end Papers.arxiv_2511_05099
end
