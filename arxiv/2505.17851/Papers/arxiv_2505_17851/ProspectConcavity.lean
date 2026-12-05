module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanglei Song, Berkan Dulek, Sinan Gezici,
   "Optimal Decision Rules for Composite Binary Hypothesis Testing under Neyman-Pearson
   Framework", arXiv:2505.17851, https://arxiv.org/abs/2505.17851. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17851.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Restricted Strict Concavity of the Prospect Weighting Function

This module establishes the restricted strict concavity of `prospectWeight (69 / 100)` on
`[0, 2 / 5]` and the symmetrization strict-improvement lemma for continuous power pairs used in
Sections IV-B and IV-C of the paper (`arXiv:2505.17851v1`) under standard Lean axioms:

1. `strictConcaveOn_prospectWeight_69_100`:
   `StrictConcaveOn ℝ (Icc 0 (2 / 5)) (prospectWeight (69 / 100))`.
2. `strict_symm_improvement_integral_Ioc`: for continuous `pPos pNeg : ℝ → ℝ` taking values in
   `[0, 2 / 5]` on `Icc 0 1`, replacing `(pPos, pNeg)` by their midpoint average `(pPos + pNeg) / 2`
   strictly increases `∫ θ in Ioc 0 1, (ω (pNeg θ) + ω (pPos θ))` whenever `pPos θ ≠ pNeg θ` at
   some `θ ∈ Icc 0 1`.
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory Set Filter Topology

/-! ### 1. Restricted Strict Concavity of `prospectWeight (69 / 100)` on `[0, 2 / 5]` -/

section ProspectConcavity

private noncomputable def prospectDerivFactor (r : ℝ) : ℝ :=
  (1 + r) ^ (2 - (69 / 100 : ℝ)) * (1 + r ^ (69 / 100 : ℝ)) ^ (-1 - 1 / (69 / 100 : ℝ)) *
    ((69 / 100 : ℝ) - 1 + (69 / 100 : ℝ) * r ^ (69 / 100 : ℝ) + r ^ ((69 / 100 : ℝ) - 1))

private lemma deriv_prospectWeight_eq_factor {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (prospectWeight (69 / 100)) t = prospectDerivFactor ((1 - t) / t) := by
  have hv : (0 : ℝ) < 69 / 100 := by norm_num
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  set r : ℝ := (1 - t) / t
  have hr_pos : 0 < r := div_pos ht1 ht0
  have h1r_eq : 1 + r = t⁻¹ := by dsimp [r]; field_simp [ht0.ne']; ring
  have hrv_pos : 0 < 1 + r ^ (69 / 100 : ℝ) := by positivity
  have hsum_eq : t ^ (69 / 100 : ℝ) + (1 - t) ^ (69 / 100 : ℝ) =
      t ^ (69 / 100 : ℝ) * (1 + r ^ (69 / 100 : ℝ)) := by
    have h1t : 1 - t = r * t := by dsimp [r]; field_simp [ht0.ne']
    rw [h1t, Real.mul_rpow hr_pos.le ht0.le]; ring
  have hden_eq : (t ^ (69 / 100 : ℝ) + (1 - t) ^ (69 / 100 : ℝ)) ^ (1 / (69 / 100 : ℝ)) =
      t * (1 + r ^ (69 / 100 : ℝ)) ^ (1 / (69 / 100 : ℝ)) := by
    rw [hsum_eq, Real.mul_rpow (Real.rpow_nonneg ht0.le _) hrv_pos.le,
      ← Real.rpow_mul ht0.le, show (69 / 100 : ℝ) * (1 / (69 / 100 : ℝ)) = 1 by norm_num,
      Real.rpow_one]
  have hpref1 : (1 + r) ^ (2 - (69 / 100 : ℝ)) = t ^ ((69 / 100 : ℝ) - 2) := by
    rw [h1r_eq, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
    congr 1; ring
  have hpref2 : (1 + r ^ (69 / 100 : ℝ)) ^ (-1 - 1 / (69 / 100 : ℝ)) =
      ((1 + r ^ (69 / 100 : ℝ)) * (1 + r ^ (69 / 100 : ℝ)) ^ (1 / (69 / 100 : ℝ)))⁻¹ := by
    rw [show (-1 - 1 / (69 / 100 : ℝ)) = -(1 + 1 / (69 / 100 : ℝ)) by ring,
      Real.rpow_neg hrv_pos.le, Real.rpow_add hrv_pos, Real.rpow_one]
  rw [deriv_prospectWeight hv ht, hden_eq, hsum_eq]
  dsimp only [prospectDerivFactor]
  rw [hpref1, hpref2, Real.rpow_sub ht0, Real.rpow_two]
  have htv0 : t ^ (69 / 100 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
  have hrv1 : (1 + r ^ (69 / 100 : ℝ)) ^ (1 / (69 / 100 : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hrv_pos _).ne'
  rw [show ((1 - t) / t) = r from rfl]
  field_simp [ht0.ne', htv0, hrv_pos.ne', hrv1]

private lemma prospectDerivPoly_pos {r : ℝ} (hr : 3 / 2 < r) :
    0 < (-4061 / 10000 : ℝ) * r ^ 2 +
      (r ^ (69 / 100 : ℝ)) ^ 2 * (2139 / 10000 * r ^ 2 - 69 / 50 * r - 2) +
      r ^ (69 / 100 : ℝ) * (7489 / 5000 * r ^ 2 + 2 * r - 31 / 100) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  set u : ℝ := r ^ (69 / 100 : ℝ)
  set s : ℝ := r ^ (1 / 5 : ℝ)
  have hs0 : 0 < s := Real.rpow_pos_of_pos hr0 _
  have hs5 : s ^ 5 = r := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hs_lo : 27 / 25 < s := by
    have hpow : (27 / 25 : ℝ) ^ 5 < s ^ 5 := by
      rw [hs5]; linarith [show (27 / 25 : ℝ) ^ 5 < 3 / 2 by norm_num]
    exact lt_of_pow_lt_pow_left₀ 5 hs0.le hpow
  have hu_ge : s ^ 3 ≤ u := by
    have h3 : s ^ 3 = r ^ (3 / 5 : ℝ) := by
      dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
    rw [h3]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hu2_le : u ^ 2 ≤ s ^ 7 := by
    have h7 : s ^ 7 = r ^ (7 / 5 : ℝ) := by
      dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
    have hu2 : u ^ 2 = r ^ (2 * (69 / 100 : ℝ)) := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
    rw [h7, hu2]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hc1_pos : 0 < 7489 / 5000 * r ^ 2 + 2 * r - 31 / 100 := by
    nlinarith [sq_nonneg r]
  have hs3_pos : 0 < s ^ 3 := by positivity
  have hs7_pos : 0 < s ^ 7 := by positivity
  have hs10_pos : 0 < s ^ 10 := by positivity
  have hs12_pos : 0 < s ^ 12 := by positivity
  have hs2 : (27 / 25 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith
  have hs5' : (3 / 2 : ℝ) ≤ s ^ 5 := by linarith
  have hs7_lo : (3 / 2 : ℝ) * (27 / 25) ^ 2 ≤ s ^ 7 := by
    rw [show s ^ 7 = s ^ 5 * s ^ 2 by ring]
    exact mul_le_mul hs5' hs2 (by positivity) (by positivity)
  by_cases hc2 : 0 ≤ 2139 / 10000 * r ^ 2 - 69 / 50 * r - 2
  · have hterm1 : s ^ 3 * (7489 / 5000 * r ^ 2 + 2 * r - 31 / 100) ≤
        u * (7489 / 5000 * r ^ 2 + 2 * r - 31 / 100) :=
      mul_le_mul_of_nonneg_right hu_ge hc1_pos.le
    have hterm2 : 0 ≤ u ^ 2 * (2139 / 10000 * r ^ 2 - 69 / 50 * r - 2) :=
      mul_nonneg (sq_nonneg u) hc2
    have hs3_gt : 1 ≤ s ^ 3 := by nlinarith
    have h1 : 1 * (7489 / 5000 * r ^ 2 + 2 * r - 31 / 100) ≤
        s ^ 3 * (7489 / 5000 * r ^ 2 + 2 * r - 31 / 100) :=
      mul_le_mul_of_nonneg_right hs3_gt hc1_pos.le
    linarith [show 0 < (-4061 / 10000 : ℝ) * r ^ 2 + (7489 / 5000 * r ^ 2 + 2 * r - 31 / 100) by
      nlinarith [sq_nonneg r]]
  · have hc2_neg : 2139 / 10000 * r ^ 2 - 69 / 50 * r - 2 ≤ 0 := le_of_not_ge hc2
    have hterm1 : s ^ 3 * (7489 / 5000 * r ^ 2 + 2 * r - 31 / 100) ≤
        u * (7489 / 5000 * r ^ 2 + 2 * r - 31 / 100) :=
      mul_le_mul_of_nonneg_right hu_ge hc1_pos.le
    have hterm2 : s ^ 7 * (2139 / 10000 * r ^ 2 - 69 / 50 * r - 2) ≤
        u ^ 2 * (2139 / 10000 * r ^ 2 - 69 / 50 * r - 2) :=
      mul_le_mul_of_nonpos_right hu2_le hc2_neg
    have hmain : (-4061 / 10000 : ℝ) * r ^ 2 +
        s ^ 7 * (2139 / 10000 * r ^ 2 - 69 / 50 * r - 2) +
        s ^ 3 * (7489 / 5000 * r ^ 2 + 2 * r - 31 / 100) =
        (2139 / 10000 : ℝ) * s ^ 17 + (7489 / 5000) * s ^ 13 - (69 / 50) * s ^ 12 -
          (4061 / 10000) * s ^ 10 + 2 * s ^ 8 - 2 * s ^ 7 - (31 / 100) * s ^ 3 := by
      rw [← hs5]; ring
    have hp1 : 0 ≤ 2 * s ^ 8 - 2 * s ^ 7 := by
      have hs1 : 0 ≤ s - 1 := by linarith
      have : 0 ≤ 2 * s ^ 7 * (s - 1) := mul_nonneg (by positivity) hs1
      linarith
    have hp2 : (2376 / 10000 : ℝ) * s ^ 12 ≤ (7489 / 5000 : ℝ) * s ^ 13 - (69 / 50) * s ^ 12 := by
      have : (2376 / 10000 : ℝ) + 69 / 50 ≤ (7489 / 5000 : ℝ) * s := by linarith
      have := mul_le_mul_of_nonneg_right this hs12_pos.le
      rw [show (7489 / 5000 : ℝ) * s * s ^ 12 = (7489 / 5000 : ℝ) * s ^ 13 by ring] at this
      linarith
    have hp3 : (3208 / 10000 : ℝ) * s ^ 12 ≤ (2139 / 10000 : ℝ) * s ^ 17 := by
      have : (3208 / 10000 : ℝ) ≤ (2139 / 10000 : ℝ) * s ^ 5 := by linarith
      have := mul_le_mul_of_nonneg_right this hs12_pos.le
      rw [show (2139 / 10000 : ℝ) * s ^ 5 * s ^ 12 = (2139 / 10000 : ℝ) * s ^ 17 by ring] at this
      linarith
    have hp4 : (2400 / 10000 : ℝ) * s ^ 10 ≤
        (5584 / 10000 : ℝ) * s ^ 12 - (4061 / 10000) * s ^ 10 := by
      have : (6461 / 10000 : ℝ) ≤ (5584 / 10000 : ℝ) * s ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_right this hs10_pos.le
      rw [show (5584 / 10000 : ℝ) * s ^ 2 * s ^ 10 = (5584 / 10000 : ℝ) * s ^ 12 by ring] at this
      linarith
    have hp5 : (31 / 100 : ℝ) * s ^ 3 < (2400 / 10000 : ℝ) * s ^ 10 := by
      have h7 : (31 / 100 : ℝ) < (2400 / 10000 : ℝ) * s ^ 7 := by linarith
      have := mul_lt_mul_of_pos_right h7 hs3_pos
      rwa [show (2400 / 10000 : ℝ) * s ^ 7 * s ^ 3 = (2400 / 10000 : ℝ) * s ^ 10 by ring] at this
    linarith

private lemma strictMonoOn_prospectDerivFactor :
    StrictMonoOn prospectDerivFactor (Ici (3 / 2)) := by
  have hcont : ContinuousOn prospectDerivFactor (Ici (3 / 2)) := by
    have hpos_r : ∀ r ∈ Ici (3 / 2 : ℝ), 0 < r := fun r hr ↦ lt_of_lt_of_le (by norm_num) hr
    have hpos_1r : ∀ r ∈ Ici (3 / 2 : ℝ), 0 < 1 + r := fun r hr ↦ by linarith [hpos_r r hr]
    have hpos_rv : ∀ r ∈ Ici (3 / 2 : ℝ), 0 < 1 + r ^ (69 / 100 : ℝ) := fun r hr ↦
      add_pos one_pos (Real.rpow_pos_of_pos (hpos_r r hr) _)
    refine ((continuousOn_const.add continuousOn_id).rpow_const fun r hr ↦
        Or.inl (hpos_1r r hr).ne').mul
      ((continuousOn_const.add (continuousOn_id.rpow_const fun r hr ↦
        Or.inl (hpos_r r hr).ne')).rpow_const fun r hr ↦ Or.inl (hpos_rv r hr).ne') |>.mul ?_
    exact (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦
      Or.inl (hpos_r r hr).ne'))).add (continuousOn_id.rpow_const fun r hr ↦
      Or.inl (hpos_r r hr).ne')
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont fun r hr ↦ ?_
  rw [interior_Ici] at hr
  have hr_gt : 3 / 2 < r := hr
  have hr0 : 0 < r := by linarith
  have h1r0 : 0 < 1 + r := by linarith
  have hrv0 : 0 < 1 + r ^ (69 / 100 : ℝ) := by positivity
  set v : ℝ := 69 / 100
  set A : ℝ → ℝ := fun x ↦ (1 + x) ^ (2 - v)
  set B : ℝ → ℝ := fun x ↦ (1 + x ^ v) ^ (-1 - 1 / v)
  set C : ℝ → ℝ := fun x ↦ v - 1 + v * x ^ v + x ^ (v - 1)
  have hA : HasDerivAt A ((2 - v) * (1 + r) ^ (2 - v - 1)) r := by
    change HasDerivAt (fun x ↦ (1 + x) ^ (2 - v)) _ r
    convert ((hasDerivAt_id' r).const_add 1).rpow_const (p := 2 - v) (Or.inl h1r0.ne') using 1
    ring
  have hrv : HasDerivAt (fun x ↦ 1 + x ^ v) (v * r ^ (v - 1)) r := by
    convert (Real.hasDerivAt_rpow_const (p := v) (Or.inl hr0.ne')).const_add 1 using 1
  have hB : HasDerivAt B ((-1 - 1 / v) * (1 + r ^ v) ^ (-1 - 1 / v - 1) * (v * r ^ (v - 1))) r := by
    change HasDerivAt (fun x ↦ (1 + x ^ v) ^ (-1 - 1 / v)) _ r
    convert hrv.rpow_const (p := -1 - 1 / v) (Or.inl hrv0.ne') using 1
    ring
  have hC : HasDerivAt C (v * (v * r ^ (v - 1)) + (v - 1) * r ^ (v - 1 - 1)) r := by
    have h1 :=
      ((Real.hasDerivAt_rpow_const (p := v) (Or.inl hr0.ne')).const_mul v).const_add (v - 1)
    have h2 := Real.hasDerivAt_rpow_const (p := v - 1) (Or.inl hr0.ne')
    convert h1.add h2 using 1
  have hF : HasDerivAt prospectDerivFactor
      (((2 - v) * (1 + r) ^ (2 - v - 1) * B r +
        A r * ((-1 - 1 / v) * (1 + r ^ v) ^ (-1 - 1 / v - 1) * (v * r ^ (v - 1)))) * C r +
       A r * B r * (v * (v * r ^ (v - 1)) + (v - 1) * r ^ (v - 1 - 1))) r := by
    change HasDerivAt (fun x ↦ A x * B x * C x) _ r
    exact (hA.mul hB).mul hC
  rw [hF.deriv]
  set u : ℝ := r ^ v
  have hA_pow : (1 + r) ^ (2 - v - 1) = A r / (1 + r) := by
    dsimp [A]; rw [Real.rpow_sub h1r0, Real.rpow_one]
  have hB_pow : (1 + r ^ v) ^ (-1 - 1 / v - 1) = B r / (1 + u) := by
    dsimp [B, u]; rw [Real.rpow_sub hrv0, Real.rpow_one]
  have hr1_eq : r ^ (v - 1) = u / r := by
    dsimp [u]; rw [Real.rpow_sub hr0, Real.rpow_one]
  have hr2_eq : r ^ (v - 1 - 1) = u / r ^ 2 := by
    rw [show v - 1 - 1 = v - 2 by ring, Real.rpow_sub hr0, Real.rpow_two]
  have hfac :
      (((2 - v) * (1 + r) ^ (2 - v - 1) * B r +
        A r * ((-1 - 1 / v) * (1 + r ^ v) ^ (-1 - 1 / v - 1) * (v * r ^ (v - 1)))) * C r +
       A r * B r * (v * (v * r ^ (v - 1)) + (v - 1) * r ^ (v - 1 - 1))) =
      (A r * B r / (r ^ 2 * (1 + r) * (1 + u))) *
        ((-4061 / 10000 : ℝ) * r ^ 2 +
          u ^ 2 * (2139 / 10000 * r ^ 2 - 69 / 50 * r - 2) +
          u * (7489 / 5000 * r ^ 2 + 2 * r - 31 / 100)) := by
    rw [hA_pow, hB_pow]
    dsimp only [C]
    rw [hr1_eq, hr2_eq]
    dsimp only [v]
    field_simp [hr0.ne', h1r0.ne', hrv0.ne']
    ring
  rw [hfac]
  have hpref_pos : 0 < A r * B r / (r ^ 2 * (1 + r) * (1 + u)) := by
    have hA_pos : 0 < A r := Real.rpow_pos_of_pos h1r0 _
    have hB_pos : 0 < B r := Real.rpow_pos_of_pos hrv0 _
    positivity
  exact mul_pos hpref_pos (prospectDerivPoly_pos hr_gt)

/-- Strict concavity of `prospectWeight (69 / 100)` on `[0, 2 / 5]` (`t ∈ [0, 0.4]`). -/
theorem strictConcaveOn_prospectWeight_69_100 :
    StrictConcaveOn ℝ (Icc (0 : ℝ) (2 / 5)) (prospectWeight (69 / 100)) := by
  have hv : (0 : ℝ) < 69 / 100 := by norm_num
  have hcont : ContinuousOn (prospectWeight (69 / 100)) (Icc 0 (2 / 5)) :=
    (isRegularUtility_prospectWeight hv).continuousOn.mono
      (Icc_subset_Icc_right (by norm_num))
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 (2 / 5)) hcont ?_
  rw [interior_Icc]
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁_01 : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨ht₁.1, ht₁.2.trans (by norm_num)⟩
  have ht₂_01 : t₂ ∈ Ioo (0 : ℝ) 1 := ⟨ht₂.1, ht₂.2.trans (by norm_num)⟩
  rw [deriv_prospectWeight_eq_factor ht₁_01, deriv_prospectWeight_eq_factor ht₂_01]
  have hr₁ : 3 / 2 ≤ (1 - t₁) / t₁ := by
    rw [le_div_iff₀ ht₁.1]; linarith [ht₁.2]
  have hr₂ : 3 / 2 ≤ (1 - t₂) / t₂ := by
    rw [le_div_iff₀ ht₂.1]; linarith [ht₂.2]
  have hr_lt : (1 - t₂) / t₂ < (1 - t₁) / t₁ := by
    rw [div_lt_div_iff₀ ht₂.1 ht₁.1]
    nlinarith
  exact strictMonoOn_prospectDerivFactor hr₂ hr₁ hr_lt

/-- Symmetrization strict-improvement inequality over `Ioc a b` (`a < b`): for continuous functions
`pNeg pPos : ℝ → ℝ` taking values in `[0, 2 / 5]` on `[a, b]`, replacing each value by the midpoint
`(pNeg θ + pPos θ) / 2` never decreases `∫ θ in Ioc a b, (ω (pNeg θ) + ω (pPos θ))` and strictly
increases it whenever `pNeg θ₀ ≠ pPos θ₀` for some `θ₀ ∈ [a, b]`. -/
theorem strict_symm_improvement_integral_Ioc_on {a b : ℝ} (hab : a < b) {pNeg pPos : ℝ → ℝ}
    (hpNeg_cont : ContinuousOn pNeg (Icc a b)) (hpPos_cont : ContinuousOn pPos (Icc a b))
    (hpNeg_mem : ∀ θ ∈ Icc a b, pNeg θ ∈ Icc (0 : ℝ) (2 / 5))
    (hpPos_mem : ∀ θ ∈ Icc a b, pPos θ ∈ Icc (0 : ℝ) (2 / 5)) :
    (∫ θ in Ioc a b,
        (prospectWeight (69 / 100) (pNeg θ) + prospectWeight (69 / 100) (pPos θ)) ∂volume) ≤
      (∫ θ in Ioc a b,
        (2 * prospectWeight (69 / 100) ((pNeg θ + pPos θ) / 2)) ∂volume) ∧
      ((∃ θ₀ ∈ Icc a b, pNeg θ₀ ≠ pPos θ₀) →
        (∫ θ in Ioc a b,
          (prospectWeight (69 / 100) (pNeg θ) + prospectWeight (69 / 100) (pPos θ)) ∂volume) <
          (∫ θ in Ioc a b,
            (2 * prospectWeight (69 / 100) ((pNeg θ + pPos θ) / 2)) ∂volume)) := by
  let ω := prospectWeight (69 / 100)
  have hconc := strictConcaveOn_prospectWeight_69_100
  have hω_cont : ContinuousOn ω (Icc 0 (2 / 5)) :=
    (isRegularUtility_prospectWeight (by norm_num)).continuousOn.mono
      (Icc_subset_Icc_right (by norm_num))
  let pMid : ℝ → ℝ := fun θ ↦ (pNeg θ + pPos θ) / 2
  have hpMid_cont : ContinuousOn pMid (Icc a b) := (hpNeg_cont.add hpPos_cont).div_const 2
  have hpMid_mem : ∀ θ ∈ Icc a b, pMid θ ∈ Icc (0 : ℝ) (2 / 5) := fun θ hθ ↦
    ⟨by dsimp only [pMid]; linarith [(hpNeg_mem θ hθ).1, (hpPos_mem θ hθ).1],
     by dsimp only [pMid]; linarith [(hpNeg_mem θ hθ).2, (hpPos_mem θ hθ).2]⟩
  have hpt_le : ∀ θ ∈ Icc a b, ω (pNeg θ) + ω (pPos θ) ≤ 2 * ω (pMid θ) := fun θ hθ ↦ by
    have hmid := hconc.concaveOn.2 (hpNeg_mem θ hθ) (hpPos_mem θ hθ)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have heq : (1 / 2 : ℝ) * pNeg θ + (1 / 2 : ℝ) * pPos θ = pMid θ := by dsimp [pMid]; ring
    rw [heq] at hmid; linarith
  have hpt_lt : ∀ θ ∈ Icc a b, pNeg θ ≠ pPos θ →
      ω (pNeg θ) + ω (pPos θ) < 2 * ω (pMid θ) := fun θ hθ hne ↦ by
    have hmid := hconc.2 (hpNeg_mem θ hθ) (hpPos_mem θ hθ) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have heq : (1 / 2 : ℝ) * pNeg θ + (1 / 2 : ℝ) * pPos θ = pMid θ := by dsimp [pMid]; ring
    rw [heq] at hmid; linarith
  have hlhs_cont : ContinuousOn (fun θ ↦ ω (pNeg θ) + ω (pPos θ)) (Icc a b) :=
    (hω_cont.comp hpNeg_cont hpNeg_mem).add (hω_cont.comp hpPos_cont hpPos_mem)
  have hrhs_cont : ContinuousOn (fun θ ↦ 2 * ω (pMid θ)) (Icc a b) :=
    continuousOn_const.mul (hω_cont.comp hpMid_cont hpMid_mem)
  have hint_lhs : IntegrableOn (fun θ ↦ ω (pNeg θ) + ω (pPos θ)) (Ioc a b) volume :=
    hlhs_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_rhs : IntegrableOn (fun θ ↦ 2 * ω (pMid θ)) (Ioc a b) volume :=
    hrhs_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hle_int : (∫ θ in Ioc a b, (ω (pNeg θ) + ω (pPos θ)) ∂volume) ≤
      (∫ θ in Ioc a b, (2 * ω (pMid θ)) ∂volume) :=
    setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc
      fun θ hθ ↦ hpt_le θ (Ioc_subset_Icc_self hθ)
  refine ⟨hle_int, ?_⟩
  rintro ⟨θ₀, hθ₀, hne⟩
  let diff : ℝ → ℝ := fun θ ↦ 2 * ω (pMid θ) - (ω (pNeg θ) + ω (pPos θ))
  have hdiff_cont : ContinuousOn diff (Icc a b) := hrhs_cont.sub hlhs_cont
  have hdiff_int : IntegrableOn diff (Ioc a b) volume := hint_rhs.sub hint_lhs
  have hdiff_nn_ae : ∀ᵐ θ ∂(volume.restrict (Ioc a b)), 0 ≤ diff θ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun θ hθ ↦ sub_nonneg.mpr (hpt_le θ (Ioc_subset_Icc_self hθ))
  have hdiff0_pos : 0 < diff θ₀ := sub_pos.mpr (hpt_lt θ₀ hθ₀ hne)
  have hmem_nhds : {θ : ℝ | 0 < diff θ} ∈ 𝓝[Icc a b] θ₀ :=
    (hdiff_cont θ₀ hθ₀).eventually (Ioi_mem_nhds hdiff0_pos)
  obtain ⟨U, hU_open, hθ₀U, hU_sub⟩ := mem_nhdsWithin.mp hmem_nhds
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open θ₀ hθ₀U
  let c : ℝ := max a (θ₀ - δ / 2)
  let d : ℝ := min b (θ₀ + δ / 2)
  have hcd : c < d := by
    dsimp only [c, d]
    refine lt_min (max_lt hab (by linarith [hθ₀.2]))
      (max_lt (by linarith [hθ₀.1]) (by linarith))
  have hsub_supp : Ioc c d ⊆ Function.support diff ∩ Ioc a b := by
    intro θ hθ
    have hθ_ab : θ ∈ Ioc a b :=
      ⟨lt_of_le_of_lt (le_max_left a _) hθ.1, le_trans hθ.2 (min_le_left b _)⟩
    have hθ_ball : θ ∈ Metric.ball θ₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : θ₀ - δ / 2 < θ := lt_of_le_of_lt (le_max_right _ _) hθ.1
      have h2 : θ ≤ θ₀ + δ / 2 := le_trans hθ.2 (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hθ_pos : 0 < diff θ := hU_sub ⟨hball_sub hθ_ball, Ioc_subset_Icc_self hθ_ab⟩
    exact ⟨hθ_pos.ne', hθ_ab⟩
  have hdiff_int_pos : 0 < ∫ θ in Ioc a b, diff θ ∂volume := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hdiff_nn_ae hdiff_int]
    refine lt_of_lt_of_le ?_ (measure_mono hsub_supp)
    rw [Real.volume_Ioc, ENNReal.ofReal_pos]
    exact sub_pos.mpr hcd
  rw [show (∫ θ in Ioc a b, diff θ ∂volume) =
      (∫ θ in Ioc a b, (2 * ω (pMid θ)) ∂volume) -
        (∫ θ in Ioc a b, (ω (pNeg θ) + ω (pPos θ)) ∂volume) from
    integral_sub hint_rhs hint_lhs] at hdiff_int_pos
  linarith

/-- Symmetrization strict-improvement inequality over `Ioc 0 1`: for continuous functions
`pNeg pPos : ℝ → ℝ` taking values in `[0, 2 / 5]` on `[0, 1]`, replacing each value by the midpoint
`(pNeg θ + pPos θ) / 2` never decreases `∫ θ in Ioc 0 1, (ω (pNeg θ) + ω (pPos θ))` and strictly
increases it whenever `pNeg θ₀ ≠ pPos θ₀` for some `θ₀ ∈ [0, 1]`. -/
theorem strict_symm_improvement_integral_Ioc {pNeg pPos : ℝ → ℝ}
    (hpNeg_cont : ContinuousOn pNeg (Icc 0 1)) (hpPos_cont : ContinuousOn pPos (Icc 0 1))
    (hpNeg_mem : ∀ θ ∈ Icc (0 : ℝ) 1, pNeg θ ∈ Icc (0 : ℝ) (2 / 5))
    (hpPos_mem : ∀ θ ∈ Icc (0 : ℝ) 1, pPos θ ∈ Icc (0 : ℝ) (2 / 5)) :
    (∫ θ in Ioc (0 : ℝ) 1,
        (prospectWeight (69 / 100) (pNeg θ) + prospectWeight (69 / 100) (pPos θ)) ∂volume) ≤
      (∫ θ in Ioc (0 : ℝ) 1,
        (2 * prospectWeight (69 / 100) ((pNeg θ + pPos θ) / 2)) ∂volume) ∧
      ((∃ θ₀ ∈ Icc (0 : ℝ) 1, pNeg θ₀ ≠ pPos θ₀) →
        (∫ θ in Ioc (0 : ℝ) 1,
          (prospectWeight (69 / 100) (pNeg θ) + prospectWeight (69 / 100) (pPos θ)) ∂volume) <
          (∫ θ in Ioc (0 : ℝ) 1,
            (2 * prospectWeight (69 / 100) ((pNeg θ + pPos θ) / 2)) ∂volume)) :=
  strict_symm_improvement_integral_Ioc_on zero_lt_one hpNeg_cont hpPos_cont hpNeg_mem hpPos_mem

/-- Symmetrization strict-improvement inequality over `Icc a b` (`a < b`). -/
theorem strict_symm_improvement_integral_Icc_on {a b : ℝ} (hab : a < b) {pNeg pPos : ℝ → ℝ}
    (hpNeg_cont : ContinuousOn pNeg (Icc a b)) (hpPos_cont : ContinuousOn pPos (Icc a b))
    (hpNeg_mem : ∀ θ ∈ Icc a b, pNeg θ ∈ Icc (0 : ℝ) (2 / 5))
    (hpPos_mem : ∀ θ ∈ Icc a b, pPos θ ∈ Icc (0 : ℝ) (2 / 5)) :
    (∫ θ in Icc a b,
        (prospectWeight (69 / 100) (pNeg θ) + prospectWeight (69 / 100) (pPos θ)) ∂volume) ≤
      (∫ θ in Icc a b,
        (2 * prospectWeight (69 / 100) ((pNeg θ + pPos θ) / 2)) ∂volume) ∧
      ((∃ θ₀ ∈ Icc a b, pNeg θ₀ ≠ pPos θ₀) →
        (∫ θ in Icc a b,
          (prospectWeight (69 / 100) (pNeg θ) + prospectWeight (69 / 100) (pPos θ)) ∂volume) <
          (∫ θ in Icc a b,
            (2 * prospectWeight (69 / 100) ((pNeg θ + pPos θ) / 2)) ∂volume)) := by
  simpa only [integral_Icc_eq_integral_Ioc] using
    strict_symm_improvement_integral_Ioc_on hab hpNeg_cont hpPos_cont hpNeg_mem hpPos_mem

end ProspectConcavity

end Papers.arxiv_2505_17851
