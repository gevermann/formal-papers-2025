module

public import Papers.arxiv_2508_13226.TailBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit Mid-Tail Tables, Quantile Calculations, and Section 4 Errata Witnesses

Formalization of Section 4 (`Tables 1–2`, `Examples 1–4`, `Figures 1–3`) of David Edelman's
*Worst-case Nonparametric Bounds for the Student T-statistic* (`arXiv:2508.13226v4`) under standard
Lean axioms:

- Exact rational evaluations of `equalWeightMidTail k t` for all entries in Table 1, Examples 1–4,
  Table 2, and Figures 1–3 (`t ∈ {1, 3/2, √3, 2, √5, √6, 3}`), the small-`t` regime
  `maxEqualWeightMidTail n t = 1/2` for `0 ≤ t < 1`, and the Hoeffding comparison
  `9/256 < (1/2) * exp(-2^2 / 2)`.
- Exact mid-tail and non-strict quantiles (`midQuantile`, `geQuantile`) at `α = 0.10, 0.05, 0.025`
  and compiled-source discrepancy witnesses for Examples 1–4 and Section 4.

## Main declarations

- `Papers.«arxiv-2508.13226».geQuantile`.
- `Papers.«arxiv-2508.13226».equalWeightMidTail_one_one`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_two_one`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_three_one`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_three_three_halves`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_three_sqrt3`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_four_sqrt3`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_five_sqrt3`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_seven_sqrt3`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_four_two`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_five_two`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_six_two`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_eight_two`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_nine_sqrt5`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_thirteen_sqrt6`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_twentyeight_three`,
  `Papers.«arxiv-2508.13226».equalWeightMidTail_one_of_lt_one`,
  `Papers.«arxiv-2508.13226».maxEqualWeightMidTail_of_lt_one`,
  `Papers.«arxiv-2508.13226».nine_div_256_lt_half_exp_neg_two`.
- `Papers.«arxiv-2508.13226».midQuantile_equalWeight_three_tenth`,
  `Papers.«arxiv-2508.13226».midQuantile_equalWeight_four_twentieth`,
  `Papers.«arxiv-2508.13226».midQuantile_equalWeight_five_fortieth`,
  `Papers.«arxiv-2508.13226».geQuantile_equalWeight_three_tenth`,
  `Papers.«arxiv-2508.13226».geQuantile_equalWeight_four_twentieth`,
  `Papers.«arxiv-2508.13226».geQuantile_equalWeight_five_fortieth`,
  `Papers.«arxiv-2508.13226».example1_k1_arithmetic_erratum`,
  `Papers.«arxiv-2508.13226».example2_k3_arithmetic_erratum`,
  `Papers.«arxiv-2508.13226».example3_k4_arithmetic_erratum`,
  `Papers.«arxiv-2508.13226».maxEqualWeightMidTail_four_two`,
  `Papers.«arxiv-2508.13226».example4_midTail_and_quantile_erratum`,
  `Papers.«arxiv-2508.13226».midTail_half_geTail_erratum`,
  `Papers.«arxiv-2508.13226».small_t_envelope_erratum`.

## Source correspondence

- `arXiv-2508.13226v4_WITH_FIGS.tex` (`arXiv:2508.13226v4`):
  - Section 4.1 (`Table 1`, `Examples 1–3`, `lines 192–247`): `equalWeightMidTail_*`,
    `nine_div_256_lt_half_exp_neg_two`, and errata witnesses `example1_k1_arithmetic_erratum`,
    `example2_k3_arithmetic_erratum`, `example3_k4_arithmetic_erratum`,
    `maxEqualWeightMidTail_four_two`.
  - Section 4.2 (`Example 4`, `lines 249–271`): `geQuantile`,
    `midQuantile_equalWeight_three_tenth`, `midQuantile_equalWeight_four_twentieth`,
    `midQuantile_equalWeight_five_fortieth`, `geQuantile_equalWeight_three_tenth`,
    `geQuantile_equalWeight_four_twentieth`, `geQuantile_equalWeight_five_fortieth`,
    and `example4_midTail_and_quantile_erratum`.
  - Section 4.3–4.5 (`Table 2`, `Figures 1–3`, `lines 279–405`): `equalWeightMidTail_nine_sqrt5`,
    `equalWeightMidTail_thirteen_sqrt6`, `equalWeightMidTail_twentyeight_three`,
    `maxEqualWeightMidTail_of_lt_one`, `midTail_half_geTail_erratum`,
    `small_t_envelope_erratum`.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Edelman, "Worst-case Nonparametric
   Bounds for the Student T-statistic", arXiv:2508.13226, https://arxiv.org/abs/2508.13226.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_13226

/-! ### Section 4: Explicit Evaluations, Tables 1–2, Examples 1–3, and Figures 1–3 -/

section ExplicitEvaluations

private lemma equalWeightMidTail_eq_of_strict_between {k : ℕ} (hk : 1 ≤ k) {t : ℝ} {lo : ℤ}
    (hlo : (lo : ℝ) < t * Real.sqrt k) (hhi : t * Real.sqrt k < ((lo + 1 : ℤ) : ℝ)) :
    equalWeightMidTail k t =
      (2 : ℝ)⁻¹ ^ k *
        ((((Finset.Iic k).filter (fun m : ℕ ↦ lo < 2 * (m : ℤ) - (k : ℤ))).sum
          (fun m ↦ k.choose m) : ℕ) : ℝ) := by
  push_cast at hhi
  rw [equalWeightMidTail_eq_binomial hk t]
  have hf1 : (Finset.Iic k).filter (fun m : ℕ ↦ 2 * (m : ℝ) - k > t * Real.sqrt k) =
      (Finset.Iic k).filter (fun m : ℕ ↦ lo < 2 * (m : ℤ) - (k : ℤ)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Iic, gt_iff_lt]
    refine and_congr_right fun _ ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · exact (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
    · have hcast : ((lo + 1 : ℤ) : ℝ) ≤ ((2 * (m : ℤ) - (k : ℤ) : ℤ) : ℝ) :=
        (Int.cast_le (R := ℝ)).mpr (by omega)
      push_cast at hcast; linarith
  have hf2 : (Finset.Iic k).filter (fun m : ℕ ↦ 2 * (m : ℝ) - k = t * Real.sqrt k) = ∅ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.notMem_empty, iff_false, not_and]
    intro _ heq
    have hgt : lo < 2 * (m : ℤ) - (k : ℤ) :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
    have hlt : 2 * (m : ℤ) - (k : ℤ) < lo + 1 :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
    omega
  rw [hf1, hf2]
  simp

private lemma equalWeightMidTail_eq_of_eq_int {k : ℕ} (hk : 1 ≤ k) {t : ℝ} {c : ℤ}
    (hc : t * Real.sqrt k = (c : ℝ)) :
    equalWeightMidTail k t =
      (2 : ℝ)⁻¹ ^ k *
          ((((Finset.Iic k).filter (fun m : ℕ ↦ c < 2 * (m : ℤ) - (k : ℤ))).sum
            (fun m ↦ k.choose m) : ℕ) : ℝ) +
        (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k *
          ((((Finset.Iic k).filter (fun m : ℕ ↦ 2 * (m : ℤ) - (k : ℤ) = c)).sum
            (fun m ↦ k.choose m) : ℕ) : ℝ) := by
  rw [equalWeightMidTail_eq_binomial hk t, hc]
  have hf1 : (Finset.Iic k).filter (fun m : ℕ ↦ 2 * (m : ℝ) - k > (c : ℝ)) =
      (Finset.Iic k).filter (fun m : ℕ ↦ c < 2 * (m : ℤ) - (k : ℤ)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Iic, gt_iff_lt]
    refine and_congr_right fun _ ↦ ?_
    have hcast : ((c : ℤ) : ℝ) < ((2 * (m : ℤ) - (k : ℤ) : ℤ) : ℝ) ↔
        c < 2 * (m : ℤ) - (k : ℤ) := Int.cast_lt
    push_cast at hcast; exact hcast
  have hf2 : (Finset.Iic k).filter (fun m : ℕ ↦ 2 * (m : ℝ) - k = (c : ℝ)) =
      (Finset.Iic k).filter (fun m : ℕ ↦ 2 * (m : ℤ) - (k : ℤ) = c) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Iic]
    refine and_congr_right fun _ ↦ ?_
    have hcast : ((2 * (m : ℤ) - (k : ℤ) : ℤ) : ℝ) = ((c : ℤ) : ℝ) ↔
        2 * (m : ℤ) - (k : ℤ) = c := Int.cast_inj
    push_cast at hcast; exact hcast
  rw [hf1, hf2, Nat.cast_sum, Nat.cast_sum]

private lemma int_lt_mul_sqrt_lt_int {lo hi : ℤ} {t : ℝ} {k : ℕ}
    (hlo_nn : 0 ≤ lo) (hhi_nn : 0 ≤ hi) (ht : 0 ≤ t)
    (h1 : ((lo : ℝ)) ^ 2 < t ^ 2 * k) (h2 : t ^ 2 * k < ((hi : ℝ)) ^ 2) :
    (lo : ℝ) < t * Real.sqrt k ∧ t * Real.sqrt k < (hi : ℝ) := by
  have hsq : (t * Real.sqrt k) ^ 2 = t ^ 2 * k := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hlo_r : (0 : ℝ) ≤ lo := Int.cast_nonneg hlo_nn
  have hhi_r : (0 : ℝ) ≤ hi := Int.cast_nonneg hhi_nn
  have hprod_nn : 0 ≤ t * Real.sqrt k := mul_nonneg ht (Real.sqrt_nonneg k)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Table 1 / Example 1 (`t = 1, k = 1`): `M_1*(1) = 1/4`. -/
theorem equalWeightMidTail_one_one : equalWeightMidTail 1 1 = 1 / 4 := by
  rw [equalWeightMidTail_eq_of_eq_int (c := 1) le_rfl (by norm_num)]
  have hs1 : ((Finset.Iic 1).filter (fun m : ℕ ↦ (1 : ℤ) < 2 * (m : ℤ) - ((1 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 1 m) = 0 := by decide
  have hs2 : ((Finset.Iic 1).filter (fun m : ℕ ↦ 2 * (m : ℤ) - ((1 : ℕ) : ℤ) = (1 : ℤ))).sum
      (fun m ↦ Nat.choose 1 m) = 1 := by decide
  rw [hs1, hs2]; norm_num

/-- Table 1 / Example 1 (`t = 1, k = 2`): `M_2*(1) = 1/4`. -/
theorem equalWeightMidTail_two_one : equalWeightMidTail 2 1 = 1 / 4 := by
  obtain ⟨hlo, hhi⟩ := int_lt_mul_sqrt_lt_int (lo := 1) (hi := 2) (t := 1) (k := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [equalWeightMidTail_eq_of_strict_between (by omega) hlo hhi]
  have hs : ((Finset.Iic 2).filter (fun m : ℕ ↦ (1 : ℤ) < 2 * (m : ℤ) - ((2 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 2 m) = 1 := by decide
  rw [hs]; norm_num

/-- Example 1 (`t = 1, k = 3`): `M_3*(1) = 1/8`. -/
theorem equalWeightMidTail_three_one : equalWeightMidTail 3 1 = 1 / 8 := by
  obtain ⟨hlo, hhi⟩ := int_lt_mul_sqrt_lt_int (lo := 1) (hi := 2) (t := 1) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [equalWeightMidTail_eq_of_strict_between (by omega) hlo hhi]
  have hs : ((Finset.Iic 3).filter (fun m : ℕ ↦ (1 : ℤ) < 2 * (m : ℤ) - ((3 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 3 m) = 1 := by decide
  rw [hs]; norm_num

/-- Table 2 (`t = 3/2, k = 3`): `M_3*(3/2) = 1/8`. -/
theorem equalWeightMidTail_three_three_halves : equalWeightMidTail 3 (3 / 2) = 1 / 8 := by
  obtain ⟨hlo, hhi⟩ := int_lt_mul_sqrt_lt_int (lo := 2) (hi := 3) (t := 3 / 2) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [equalWeightMidTail_eq_of_strict_between (by omega) hlo hhi]
  have hs : ((Finset.Iic 3).filter (fun m : ℕ ↦ (2 : ℤ) < 2 * (m : ℤ) - ((3 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 3 m) = 1 := by decide
  rw [hs]; norm_num

/-- Table 1 / Example 2 (`t = √3, k = 3`): `M_3*(√3) = 1/16`. -/
theorem equalWeightMidTail_three_sqrt3 : equalWeightMidTail 3 (Real.sqrt 3) = 1 / 16 := by
  have hc : Real.sqrt 3 * Real.sqrt 3 = ((3 : ℤ) : ℝ) := by
    rw [← sq, Real.sq_sqrt (by norm_num)]; norm_num
  rw [equalWeightMidTail_eq_of_eq_int (c := 3) (by norm_num) hc]
  have hs1 : ((Finset.Iic 3).filter (fun m : ℕ ↦ (3 : ℤ) < 2 * (m : ℤ) - ((3 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 3 m) = 0 := by decide
  have hs2 : ((Finset.Iic 3).filter (fun m : ℕ ↦ 2 * (m : ℤ) - ((3 : ℕ) : ℤ) = (3 : ℤ))).sum
      (fun m ↦ Nat.choose 3 m) = 1 := by decide
  rw [hs1, hs2]; norm_num

/-- Table 1 / Example 2 (`t = √3, k = 4`): `M_4*(√3) = 1/16`. -/
theorem equalWeightMidTail_four_sqrt3 : equalWeightMidTail 4 (Real.sqrt 3) = 1 / 16 := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, hhi⟩ := int_lt_mul_sqrt_lt_int (lo := 3) (hi := 4) (t := Real.sqrt 3) (k := 4)
    (by norm_num) (by norm_num) (by positivity) (by rw [hsq3]; norm_num) (by rw [hsq3]; norm_num)
  rw [equalWeightMidTail_eq_of_strict_between (by omega) hlo hhi]
  have hs : ((Finset.Iic 4).filter (fun m : ℕ ↦ (3 : ℤ) < 2 * (m : ℤ) - ((4 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 4 m) = 1 := by decide
  rw [hs]; norm_num

/-- Example 2 (`t = √3, k = 5`): `M_5*(√3) = 1/32`. -/
theorem equalWeightMidTail_five_sqrt3 : equalWeightMidTail 5 (Real.sqrt 3) = 1 / 32 := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, hhi⟩ := int_lt_mul_sqrt_lt_int (lo := 3) (hi := 4) (t := Real.sqrt 3) (k := 5)
    (by norm_num) (by norm_num) (by positivity) (by rw [hsq3]; norm_num) (by rw [hsq3]; norm_num)
  rw [equalWeightMidTail_eq_of_strict_between (by omega) hlo hhi]
  have hs : ((Finset.Iic 5).filter (fun m : ℕ ↦ (3 : ℤ) < 2 * (m : ℤ) - ((5 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 5 m) = 1 := by decide
  rw [hs]; norm_num

/-- Example 2 (`t = √3, k = 7`): `M_7*(√3) = 1/16`, witnessing that `k = 7` is also a maximizer
at `t = √3` alongside `k = 3, 4`. -/
theorem equalWeightMidTail_seven_sqrt3 : equalWeightMidTail 7 (Real.sqrt 3) = 1 / 16 := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, hhi⟩ := int_lt_mul_sqrt_lt_int (lo := 4) (hi := 5) (t := Real.sqrt 3) (k := 7)
    (by norm_num) (by norm_num) (by positivity) (by rw [hsq3]; norm_num) (by rw [hsq3]; norm_num)
  rw [equalWeightMidTail_eq_of_strict_between (by omega) hlo hhi]
  have hs : ((Finset.Iic 7).filter (fun m : ℕ ↦ (4 : ℤ) < 2 * (m : ℤ) - ((7 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 7 m) = 8 := by decide
  rw [hs]; norm_num

/-- Table 1 / Example 3 (`t = 2, k = 4`): `M_4*(2) = 1/32`. -/
theorem equalWeightMidTail_four_two : equalWeightMidTail 4 2 = 1 / 32 := by
  have hc : (2 : ℝ) * Real.sqrt 4 = ((4 : ℤ) : ℝ) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; norm_num
  rw [equalWeightMidTail_eq_of_eq_int (c := 4) (by norm_num) hc]
  have hs1 : ((Finset.Iic 4).filter (fun m : ℕ ↦ (4 : ℤ) < 2 * (m : ℤ) - ((4 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 4 m) = 0 := by decide
  have hs2 : ((Finset.Iic 4).filter (fun m : ℕ ↦ 2 * (m : ℤ) - ((4 : ℕ) : ℤ) = (4 : ℤ))).sum
      (fun m ↦ Nat.choose 4 m) = 1 := by decide
  rw [hs1, hs2]; norm_num

/-- Table 1 / Example 3 (`t = 2, k = 5`): `M_5*(2) = 1/32`. -/
theorem equalWeightMidTail_five_two : equalWeightMidTail 5 2 = 1 / 32 := by
  obtain ⟨hlo, hhi⟩ := int_lt_mul_sqrt_lt_int (lo := 4) (hi := 5) (t := 2) (k := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [equalWeightMidTail_eq_of_strict_between (by omega) hlo hhi]
  have hs : ((Finset.Iic 5).filter (fun m : ℕ ↦ (4 : ℤ) < 2 * (m : ℤ) - ((5 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 5 m) = 1 := by decide
  rw [hs]; norm_num

/-- Example 3 (`t = 2, k = 6`): `M_6*(2) = 1/64`. -/
theorem equalWeightMidTail_six_two : equalWeightMidTail 6 2 = 1 / 64 := by
  obtain ⟨hlo, hhi⟩ := int_lt_mul_sqrt_lt_int (lo := 4) (hi := 5) (t := 2) (k := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [equalWeightMidTail_eq_of_strict_between (by omega) hlo hhi]
  have hs : ((Finset.Iic 6).filter (fun m : ℕ ↦ (4 : ℤ) < 2 * (m : ℤ) - ((6 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 6 m) = 1 := by decide
  rw [hs]; norm_num

/-- Table 1 / Example 3 / Table 2 (`t = 2, k = 8`): `M_8*(2) = 9/256`. -/
theorem equalWeightMidTail_eight_two : equalWeightMidTail 8 2 = 9 / 256 := by
  obtain ⟨hlo, hhi⟩ := int_lt_mul_sqrt_lt_int (lo := 5) (hi := 6) (t := 2) (k := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [equalWeightMidTail_eq_of_strict_between (by omega) hlo hhi]
  have hs : ((Finset.Iic 8).filter (fun m : ℕ ↦ (5 : ℤ) < 2 * (m : ℤ) - ((8 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 8 m) = 9 := by decide
  rw [hs]; norm_num

/-- Table 2 (`t = √5, k = 9`): `M_9*(√5) = 5/256`. -/
theorem equalWeightMidTail_nine_sqrt5 : equalWeightMidTail 9 (Real.sqrt 5) = 5 / 256 := by
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, hhi⟩ := int_lt_mul_sqrt_lt_int (lo := 6) (hi := 7) (t := Real.sqrt 5) (k := 9)
    (by norm_num) (by norm_num) (by positivity) (by rw [hsq5]; norm_num) (by rw [hsq5]; norm_num)
  rw [equalWeightMidTail_eq_of_strict_between (by omega) hlo hhi]
  have hs : ((Finset.Iic 9).filter (fun m : ℕ ↦ (6 : ℤ) < 2 * (m : ℤ) - ((9 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 9 m) = 10 := by decide
  rw [hs]; norm_num

/-- Table 2 (`t = √6, k = 13`): `M_{13}*(√6) = 23/2048`. -/
theorem equalWeightMidTail_thirteen_sqrt6 : equalWeightMidTail 13 (Real.sqrt 6) = 23 / 2048 := by
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, hhi⟩ := int_lt_mul_sqrt_lt_int (lo := 8) (hi := 9) (t := Real.sqrt 6) (k := 13)
    (by norm_num) (by norm_num) (by positivity) (by rw [hsq6]; norm_num) (by rw [hsq6]; norm_num)
  rw [equalWeightMidTail_eq_of_strict_between (by omega) hlo hhi]
  have hs : ((Finset.Iic 13).filter (fun m : ℕ ↦ (8 : ℤ) < 2 * (m : ℤ) - ((13 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 13 m) = 92 := by decide
  rw [hs]; norm_num

/-- Table 2 (`t = 3, k = 28`): `M_{28}*(3) = 249589/134217728`. -/
theorem equalWeightMidTail_twentyeight_three :
    equalWeightMidTail 28 3 = 249589 / 134217728 := by
  obtain ⟨hlo, hhi⟩ := int_lt_mul_sqrt_lt_int (lo := 15) (hi := 16) (t := 3) (k := 28)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [equalWeightMidTail_eq_of_strict_between (by omega) hlo hhi]
  have hs : ((Finset.Iic 28).filter (fun m : ℕ ↦ (15 : ℤ) < 2 * (m : ℤ) - ((28 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 28 m) = 499178 := by decide
  rw [hs]; norm_num

/-- Small-`t` regime (Section 4.5 of `arXiv:2508.13226v4`): `equalWeightMidTail 1 t = 1/2` for
every `t ∈ (-1, 1)`. -/
theorem equalWeightMidTail_one_of_lt_one {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    equalWeightMidTail 1 t = 1 / 2 := by
  rw [equalWeightMidTail_def, midTail_fin1_unit]
  split_ifs <;> linarith

/-- Small-`t` envelope (Section 4.5 of `arXiv:2508.13226v4`): for every `n ≥ 1` and `0 ≤ t < 1`,
the maximum equal-weight mid-tail probability equals `1/2`, attained at `k = 1`. -/
theorem maxEqualWeightMidTail_of_lt_one {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    maxEqualWeightMidTail n t = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [maxEqualWeightMidTail_def]
    split_ifs
    refine Finset.sup'_le (Finset.nonempty_Icc.mpr hn) _ fun k _ ↦ ?_
    exact midTail_le_half (equalWeightVec k k) ht0
  · calc (1 / 2 : ℝ) = equalWeightMidTail 1 t :=
          (equalWeightMidTail_one_of_lt_one (by linarith) ht1).symm
      _ ≤ maxEqualWeightMidTail n t := equalWeightMidTail_le_maxEqualWeightMidTail le_rfl hn t

/-- Explicit Hoeffding bound comparison at `t = 2` (Example 3 of `arXiv:2508.13226v4`):
`M_8*(2) = 9/256 < (1/2) * exp(-2^2 / 2)`. -/
theorem nine_div_256_lt_half_exp_neg_two :
    (9 / 256 : ℝ) < (1 / 2) * Real.exp (-2 ^ 2 / 2) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp2 : Real.exp (-2 ^ 2 / 2) = 1 / (Real.exp 1) ^ 2 := by
    have hneg : (-2 ^ 2 / 2 : ℝ) = -(((2 : ℕ) : ℝ) * 1) := by norm_num
    rw [hneg, Real.exp_neg, Real.exp_nat_mul, one_div]
  rw [hexp2]
  have hsq_lt : (Real.exp 1) ^ 2 < 9 := by nlinarith
  have hpos_sq : 0 < (Real.exp 1) ^ 2 := sq_pos_of_pos he_pos
  have hinv_gt : (1 / 9 : ℝ) < 1 / (Real.exp 1) ^ 2 := one_div_lt_one_div_of_lt hpos_sq hsq_lt
  linarith

end ExplicitEvaluations

/-! ### Section 4.2 & Example 4: Quantile Calculations and Arithmetic Errata Witnesses -/

section QuantileCalculations

/-- Non-strict upper-tail quantile `Q(S(w); α) = sSup {t : ℝ | α ≤ geTail w t}` corresponding to
Section 4.2 (`Example 4`) of `arXiv:2508.13226v4`. -/
@[expose] noncomputable def geQuantile {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (α : ℝ) : ℝ :=
  sSup {t : ℝ | α ≤ geTail w t}

/-- Unfolding formula for `geQuantile`. -/
theorem geQuantile_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    geQuantile w α = sSup {t : ℝ | α ≤ geTail w t} := rfl

private lemma bddAbove_setOf_le_geTail {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : 0 < α) : BddAbove {t : ℝ | α ≤ geTail w t} := by
  refine ⟨∑ i : Fin n, |w i|, fun t ht ↦ ?_⟩
  by_contra hlt
  have hgt : ∑ i : Fin n, |w i| < t := not_le.mp hlt
  have hemp : {b : Fin n → Bool | t ≤ cubeSum w b} = ∅ := by
    ext b
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hle
    exact not_lt.mpr (hle.trans (cubeSum_le_sum_abs w b)) hgt
  have h0 : geTail w t = 0 := by rw [geTail_def, hemp]; simp
  linarith [show α ≤ 0 from h0 ▸ ht]

private lemma nonempty_setOf_le_geTail {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ≤ 1) : {t : ℝ | α ≤ geTail w t}.Nonempty := by
  refine ⟨-(∑ i : Fin n, |w i|), ?_⟩
  have huniv : {b : Fin n → Bool | -(∑ i : Fin n, |w i|) ≤ cubeSum w b} = Set.univ := by
    ext b
    have h1 := cubeSum_neg w b
    have h2 : cubeSum w (fun i ↦ !b i) ≤ ∑ i : Fin n, |w i| := cubeSum_le_sum_abs w _
    change -(∑ i : Fin n, |w i|) ≤ cubeSum w b ↔ True
    exact iff_true_intro (by linarith)
  have h1 : geTail w (-(∑ i : Fin n, |w i|)) = 1 := by
    rw [geTail_def, huniv]; simp
  change α ≤ geTail w (-(∑ i : Fin n, |w i|))
  linarith

private lemma geQuantile_eq_of_le_of_gt_lt {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hx_lb : α ≤ geTail w x)
    (hx_ub : ∀ y > x, geTail w y < α) :
    geQuantile w α = x := by
  refine le_antisymm ?_ ?_
  · rw [geQuantile_def]
    refine csSup_le (nonempty_setOf_le_geTail w hα1) fun t ht ↦ ?_
    by_contra hxt
    exact not_le_of_gt (hx_ub t (not_le.mp hxt)) ht
  · rw [geQuantile_def]
    exact le_csSup (bddAbove_setOf_le_geTail w hα0) hx_lb

private lemma geTail_eq_sum_cube {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    geTail w t =
      ((Finset.univ.filter (fun b : Fin n → Bool ↦ t ≤ cubeSum w b)).card : ℝ) /
        (2 : ℝ) ^ n := by
  classical
  rw [geTail_def, uniformBoolCubeMeasure_real_apply]
  have hcard : {b : Fin n → Bool | t ≤ cubeSum w b}.ncard =
      (Finset.univ.filter (fun b : Fin n → Bool ↦ t ≤ cubeSum w b)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext b; simp
  rw [hcard, Fintype.card_fin]

private lemma geTail_equalWeight_eq_zero_of_sqrt_lt {k : ℕ} {t : ℝ} (ht : Real.sqrt k < t) :
    geTail (equalWeightVec k k) t = 0 := by
  rw [geTail_eq_sum_cube]
  have hfilt : Finset.univ.filter (fun b : Fin k → Bool ↦ t ≤ cubeSum (equalWeightVec k k) b) =
      ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
    exact (cubeSum_equalWeightVec_le_sqrt k b).trans_lt ht
  simp [hfilt]

private lemma cubeSum_equalWeightVec_allTrue {k : ℕ} (hk : 1 ≤ k) :
    cubeSum (equalWeightVec k k) (fun _ ↦ true) = Real.sqrt k := by
  rw [cubeSum_def]
  have hterm : ∀ i : Fin k, equalWeightVec k k i * rademacherSign true = 1 / Real.sqrt k := by
    intro i
    simp [equalWeightVec_apply, rademacherSign_true, i.isLt]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, one_div]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hk_pos).ne', Real.mul_self_sqrt hk_pos.le]

private lemma one_div_two_pow_le_geTail_sqrt {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) ^ k ≤ geTail (equalWeightVec k k) (Real.sqrt k) := by
  rw [geTail_eq_sum_cube]
  have hmem : (fun _ : Fin k ↦ true) ∈
      Finset.univ.filter (fun b : Fin k → Bool ↦
        Real.sqrt k ≤ cubeSum (equalWeightVec k k) b) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (cubeSum_equalWeightVec_allTrue hk).ge
  have hcard1 : (1 : ℝ) ≤
      ((Finset.univ.filter (fun b : Fin k → Bool ↦
        Real.sqrt k ≤ cubeSum (equalWeightVec k k) b)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  rw [one_div_pow]
  exact div_le_div_of_nonneg_right hcard1 (by positivity)

private lemma one_div_two_pow_le_midTail_of_lt_sqrt {k : ℕ} (hk : 1 ≤ k) {y : ℝ}
    (hy : y < Real.sqrt k) :
    (1 / 2 : ℝ) ^ k ≤ midTail (equalWeightVec k k) y := by
  rw [midTail_eq_sum_cube]
  have hmem : (fun _ : Fin k ↦ true) ∈
      Finset.univ.filter (fun b : Fin k → Bool ↦ y < cubeSum (equalWeightVec k k) b) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cubeSum_equalWeightVec_allTrue hk]
    exact hy
  have hcard1 : (1 : ℝ) ≤
      ((Finset.univ.filter (fun b : Fin k → Bool ↦ y < cubeSum (equalWeightVec k k) b)).card :
        ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  have hnn : (0 : ℝ) ≤
      ((Finset.univ.filter (fun b : Fin k → Bool ↦ cubeSum (equalWeightVec k k) b = y)).card :
        ℝ) := Nat.cast_nonneg _
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ (2 : ℝ) k
  rw [hpow]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]

private lemma equalWeightMidTail_five_sqrt5 : equalWeightMidTail 5 (Real.sqrt 5) = 1 / 64 := by
  have hc : Real.sqrt 5 * Real.sqrt 5 = ((5 : ℤ) : ℝ) := by
    rw [← sq, Real.sq_sqrt (by norm_num)]; norm_num
  rw [equalWeightMidTail_eq_of_eq_int (c := 5) (by norm_num) hc]
  have hs1 : ((Finset.Iic 5).filter (fun m : ℕ ↦ (5 : ℤ) < 2 * (m : ℤ) - ((5 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 5 m) = 0 := by decide
  have hs2 : ((Finset.Iic 5).filter (fun m : ℕ ↦ 2 * (m : ℤ) - ((5 : ℕ) : ℤ) = (5 : ℤ))).sum
      (fun m ↦ Nat.choose 5 m) = 1 := by decide
  rw [hs1, hs2]; norm_num

private lemma equalWeightMidTail_six_sqrt6 : equalWeightMidTail 6 (Real.sqrt 6) = 1 / 128 := by
  have hc : Real.sqrt 6 * Real.sqrt 6 = ((6 : ℤ) : ℝ) := by
    rw [← sq, Real.sq_sqrt (by norm_num)]; norm_num
  rw [equalWeightMidTail_eq_of_eq_int (c := 6) (by norm_num) hc]
  have hs1 : ((Finset.Iic 6).filter (fun m : ℕ ↦ (6 : ℤ) < 2 * (m : ℤ) - ((6 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 6 m) = 0 := by decide
  have hs2 : ((Finset.Iic 6).filter (fun m : ℕ ↦ 2 * (m : ℤ) - ((6 : ℕ) : ℤ) = (6 : ℤ))).sum
      (fun m ↦ Nat.choose 6 m) = 1 := by decide
  rw [hs1, hs2]; norm_num

private lemma equalWeightMidTail_four_one : equalWeightMidTail 4 1 = 3 / 16 := by
  have hc : (1 : ℝ) * Real.sqrt 4 = ((2 : ℤ) : ℝ) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; norm_num
  rw [equalWeightMidTail_eq_of_eq_int (c := 2) (by norm_num) hc]
  have hs1 : ((Finset.Iic 4).filter (fun m : ℕ ↦ (2 : ℤ) < 2 * (m : ℤ) - ((4 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 4 m) = 1 := by decide
  have hs2 : ((Finset.Iic 4).filter (fun m : ℕ ↦ 2 * (m : ℤ) - ((4 : ℕ) : ℤ) = (2 : ℤ))).sum
      (fun m ↦ Nat.choose 4 m) = 4 := by decide
  rw [hs1, hs2]; norm_num

private lemma equalWeightMidTail_two_neg_half : equalWeightMidTail 2 (-1 / 2) = 3 / 4 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : ((-1 : ℤ) : ℝ) < (-1 / 2 : ℝ) * Real.sqrt 2 := by
    have h1 : ((-1 / 2 : ℝ) * Real.sqrt 2) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, hsq2]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hhi : (-1 / 2 : ℝ) * Real.sqrt 2 < ((-1 + 1 : ℤ) : ℝ) := by
    push_cast
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [equalWeightMidTail_eq_of_strict_between (by decide) hlo hhi]
  have hs : ((Finset.Iic 2).filter (fun m : ℕ ↦ (-1 : ℤ) < 2 * (m : ℤ) - ((2 : ℕ) : ℤ))).sum
      (fun m ↦ Nat.choose 2 m) = 3 := by decide
  rw [hs]; norm_num

/-- Exact mid-tail quantile at `α = 0.10 = 1/10` for `k = 3`: since `midTail (equalWeightVec 3 3) t
= 1/8 > 1/10` for `1/√3 < t < √3` and drops to `1/16 < 1/10` at `t = √3`, the mid-quantile equals
`√3` (at the lower endpoint of the Example 4 bracket `[√3, 2]`). -/
theorem midQuantile_equalWeight_three_tenth :
    midQuantile (equalWeightVec 3 3) (1 / 10) = Real.sqrt 3 := by
  refine midQuantile_eq_of_lt_of_left_ge (equalWeightVec 3 3) (by norm_num) (by norm_num) ?_ ?_
  · change equalWeightMidTail 3 (Real.sqrt 3) < 1 / 10
    rw [equalWeightMidTail_three_sqrt3]
    norm_num
  · intro y hy
    have h := one_div_two_pow_le_midTail_of_lt_sqrt (k := 3) (by decide) hy
    norm_num at h
    linarith

/-- Exact mid-tail quantile at `α = 0.05 = 1/20` for `k = 4` (Example 4 of `arXiv:2508.13226v4`):
`midQuantile (equalWeightVec 4 4) (1 / 20) = 2`. -/
theorem midQuantile_equalWeight_four_twentieth :
    midQuantile (equalWeightVec 4 4) (1 / 20) = 2 := by
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine midQuantile_eq_of_lt_of_left_ge (equalWeightVec 4 4) (by norm_num) (by norm_num) ?_ ?_
  · change equalWeightMidTail 4 2 < 1 / 20
    rw [equalWeightMidTail_four_two]
    norm_num
  · intro y hy
    have h := one_div_two_pow_le_midTail_of_lt_sqrt (k := 4) (by decide) (hsqrt4.symm ▸ hy)
    norm_num at h
    linarith

/-- Exact mid-tail quantile at `α = 0.025 = 1/40` for `k = 5` (Example 4 of `arXiv:2508.13226v4`):
`midQuantile (equalWeightVec 5 5) (1 / 40) = √5`. -/
theorem midQuantile_equalWeight_five_fortieth :
    midQuantile (equalWeightVec 5 5) (1 / 40) = Real.sqrt 5 := by
  refine midQuantile_eq_of_lt_of_left_ge (equalWeightVec 5 5) (by norm_num) (by norm_num) ?_ ?_
  · change equalWeightMidTail 5 (Real.sqrt 5) < 1 / 40
    rw [equalWeightMidTail_five_sqrt5]
    norm_num
  · intro y hy
    have h := one_div_two_pow_le_midTail_of_lt_sqrt (k := 5) (by decide) hy
    norm_num at h
    linarith

/-- Exact non-strict quantile at `α = 0.10 = 1/10` for `k = 3` (Example 4 of
`arXiv:2508.13226v4`): `geQuantile (equalWeightVec 3 3) (1 / 10) = √3`. -/
theorem geQuantile_equalWeight_three_tenth :
    geQuantile (equalWeightVec 3 3) (1 / 10) = Real.sqrt 3 := by
  refine geQuantile_eq_of_le_of_gt_lt (equalWeightVec 3 3) (by norm_num) (by norm_num) ?_ ?_
  · have h := one_div_two_pow_le_geTail_sqrt (k := 3) (by omega)
    norm_num at h
    linarith
  · intro y hy
    rw [geTail_equalWeight_eq_zero_of_sqrt_lt hy]
    norm_num

/-- Exact non-strict quantile at `α = 0.05 = 1/20` for `k = 4` (Example 4 of
`arXiv:2508.13226v4`): `geQuantile (equalWeightVec 4 4) (1 / 20) = 2`. -/
theorem geQuantile_equalWeight_four_twentieth :
    geQuantile (equalWeightVec 4 4) (1 / 20) = 2 := by
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine geQuantile_eq_of_le_of_gt_lt (equalWeightVec 4 4) (by norm_num) (by norm_num) ?_ ?_
  · have h := one_div_two_pow_le_geTail_sqrt (k := 4) (by omega)
    rw [hsqrt4] at h
    norm_num at h
    linarith
  · intro y hy
    rw [geTail_equalWeight_eq_zero_of_sqrt_lt (hsqrt4.symm ▸ hy)]
    norm_num

/-- Exact non-strict quantile at `α = 0.025 = 1/40` for `k = 5` (Example 4 of
`arXiv:2508.13226v4`): `geQuantile (equalWeightVec 5 5) (1 / 40) = √5`. -/
theorem geQuantile_equalWeight_five_fortieth :
    geQuantile (equalWeightVec 5 5) (1 / 40) = Real.sqrt 5 := by
  refine geQuantile_eq_of_le_of_gt_lt (equalWeightVec 5 5) (by norm_num) (by norm_num) ?_ ?_
  · have h := one_div_two_pow_le_geTail_sqrt (k := 5) (by omega)
    norm_num at h
    linarith
  · intro y hy
    rw [geTail_equalWeight_eq_zero_of_sqrt_lt hy]
    norm_num

/-- Arithmetic erratum witness for Example 1 (`t = 1, k = 1`, `arXiv:2508.13226v4` line 214):
`(1/4) * C(1, 0) = 1/4 = equalWeightMidTail 1 1 ≠ 1/2`. -/
theorem example1_k1_arithmetic_erratum :
    equalWeightMidTail 1 1 = 1 / 4 ∧
      (1 / 4 : ℝ) * (Nat.choose 1 0 : ℝ) = 1 / 4 ∧
      equalWeightMidTail 1 1 ≠ (1 / 2 : ℝ) := by
  refine ⟨equalWeightMidTail_one_one, by norm_num, ?_⟩
  rw [equalWeightMidTail_one_one]
  norm_num

/-- Arithmetic erratum witness for Example 2 (`t = √3, k = 3`, `arXiv:2508.13226v4` line 226):
`(1/16) * C(3, 0) = 1/16 = equalWeightMidTail 3 (√3) ≠ 1/8`. -/
theorem example2_k3_arithmetic_erratum :
    equalWeightMidTail 3 (Real.sqrt 3) = 1 / 16 ∧
      (1 / 16 : ℝ) * (Nat.choose 3 0 : ℝ) = 1 / 16 ∧
      equalWeightMidTail 3 (Real.sqrt 3) ≠ (1 / 8 : ℝ) := by
  refine ⟨equalWeightMidTail_three_sqrt3, by norm_num, ?_⟩
  rw [equalWeightMidTail_three_sqrt3]
  norm_num

/-- Arithmetic erratum witness for Example 3 (`t = 2, k = 4, 5`, `arXiv:2508.13226v4` lines 238,
244): `(1/32) * C(4, 0) = 1/32 = equalWeightMidTail 4 2 = equalWeightMidTail 5 2 ≠ 1/16`, and
`(1 / 32 : ℝ) ≠ 0.0625`. -/
theorem example3_k4_arithmetic_erratum :
    equalWeightMidTail 4 2 = 1 / 32 ∧
      equalWeightMidTail 5 2 = 1 / 32 ∧
      (1 / 32 : ℝ) * (Nat.choose 4 0 : ℝ) = 1 / 32 ∧
      equalWeightMidTail 4 2 ≠ (1 / 16 : ℝ) ∧
      (1 / 32 : ℝ) ≠ 0.0625 := by
  refine ⟨equalWeightMidTail_four_two, equalWeightMidTail_five_two, by norm_num, ?_, by norm_num⟩
  rw [equalWeightMidTail_four_two]
  norm_num

/-- Horizon-range erratum witness for Example 3 (`n = 4, t = 2`, `arXiv:2508.13226v4` line 244):
the text states `M_n*(2) = 9/256 ... for all n ≥ 4`, whereas at `n = 4` the maximum over
`1 ≤ k ≤ 4` equals `1/32` (`k = 8` requires `n ≥ 8`). -/
theorem maxEqualWeightMidTail_four_two :
    maxEqualWeightMidTail 4 2 = 1 / 32 ∧ maxEqualWeightMidTail 4 2 ≠ 9 / 256 := by
  have hmax : maxEqualWeightMidTail 4 2 = 1 / 32 := by
    refine le_antisymm ?_ ?_
    · rw [maxEqualWeightMidTail_def]
      split_ifs with h
      · refine Finset.sup'_le (Finset.nonempty_Icc.mpr h) _ fun k hk ↦ ?_
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk4⟩
        interval_cases k
        · rw [midTail_eq_zero_of_lt_sq (by norm_num) (by norm_num)]; norm_num
        · rw [midTail_eq_zero_of_lt_sq (by norm_num) (by norm_num)]; norm_num
        · rw [midTail_eq_zero_of_lt_sq (by norm_num) (by norm_num)]; norm_num
        · exact equalWeightMidTail_four_two.le
      · omega
    · calc (1 / 32 : ℝ) = equalWeightMidTail 4 2 := equalWeightMidTail_four_two.symm
        _ ≤ maxEqualWeightMidTail 4 2 :=
            equalWeightMidTail_le_maxEqualWeightMidTail (by omega) le_rfl 2
  exact ⟨hmax, by rw [hmax]; norm_num⟩

/-- Discrepancy witness for Example 4 (`arXiv:2508.13226v4` lines 256–271):
(1) Example 4 cites stale non-strict envelope values `1/8, 1/16, 1/32, 1/64` at `t = √3, 2, √5, √6`,
whereas the mid-tail values are `equalWeightMidTail 3 (√3) = 1/16`,
`equalWeightMidTail 8 2 = 9/256 < 0.05`, `equalWeightMidTail 9 (√5) = 5/256 < 0.025`, and
`equalWeightMidTail 13 (√6) = 23/2048` (with `equalWeightMidTail 5 (√5) = 1/64` and
`equalWeightMidTail 6 (√6) = 1/128`);
(2) for the `k = 3` equal-weight distribution at `α = 0.10 = 1/10`, both `midQuantile` and
`geQuantile` equal `√3 < 1.85` (witnessing `Q_{S_3}(0.10) = √3` at the left endpoint of the
Example 4 bracket `[√3, 2]`, and giving `Q_{M_\infty}(0.10) ≥ √3`). -/
theorem example4_midTail_and_quantile_erratum :
    (equalWeightMidTail 3 (Real.sqrt 3) = 1 / 16 ∧ (1 / 16 : ℝ) ≠ 1 / 8) ∧
      (equalWeightMidTail 8 2 = 9 / 256 ∧ (9 / 256 : ℝ) < 1 / 20 ∧ (9 / 256 : ℝ) ≠ 1 / 16) ∧
      (equalWeightMidTail 5 (Real.sqrt 5) = 1 / 64 ∧
        equalWeightMidTail 9 (Real.sqrt 5) = 5 / 256 ∧
        (5 / 256 : ℝ) < 1 / 40 ∧ (5 / 256 : ℝ) ≠ 1 / 32) ∧
      (equalWeightMidTail 6 (Real.sqrt 6) = 1 / 128 ∧
        equalWeightMidTail 13 (Real.sqrt 6) = 23 / 2048 ∧
        (23 / 2048 : ℝ) ≠ 1 / 64) ∧
      (midQuantile (equalWeightVec 3 3) (1 / 10) = Real.sqrt 3 ∧
        geQuantile (equalWeightVec 3 3) (1 / 10) = Real.sqrt 3 ∧
        Real.sqrt 3 < 185 / 100) := by
  refine ⟨⟨equalWeightMidTail_three_sqrt3, by norm_num⟩,
    ⟨equalWeightMidTail_eight_two, by norm_num, by norm_num⟩,
    ⟨equalWeightMidTail_five_sqrt5, equalWeightMidTail_nine_sqrt5, by norm_num, by norm_num⟩,
    ⟨equalWeightMidTail_six_sqrt6, equalWeightMidTail_thirteen_sqrt6, by norm_num⟩,
    ⟨midQuantile_equalWeight_three_tenth, geQuantile_equalWeight_three_tenth, ?_⟩⟩
  have hsq : (Real.sqrt 3) ^ 2 < (185 / 100 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-- Erratum witness for Section 4 (`arXiv:2508.13226v4` lines 185–186 and 312):
- Line 312 claims that at `t = 1, √3, 2`, the mid-tail envelope is half of the non-strict envelope;
  at `t = 2`, `equalWeightMidTail 8 2 = 9/256 ≠ (1/2) * (1/16)` (and `2` is not an atom of
  `equalWeightVec 8 8`).
- At `t = 1, k = 4`, `equalWeightMidTail 4 1 = 3/16` while `geTail (equalWeightVec 4 4) 1 = 5/16`,
  so `midTail ≠ (1/2) * geTail` because `ℙ(S_4 > 1) = 1/16 > 0`.
- Lines 185–186 and 312 also misprint `\PPstar(S ≥ t)` on both sides (`1/4 ≠ (1/2) * (1/4)`). -/
theorem midTail_half_geTail_erratum :
    (equalWeightMidTail 8 2 = 9 / 256 ∧ equalWeightMidTail 8 2 ≠ (1 / 2 : ℝ) * (1 / 16)) ∧
      (equalWeightMidTail 4 1 = 3 / 16 ∧
        geTail (equalWeightVec 4 4) 1 = 5 / 16 ∧
        equalWeightMidTail 4 1 ≠ (1 / 2 : ℝ) * geTail (equalWeightVec 4 4) 1) ∧
      (equalWeightMidTail 1 1 = 1 / 4 ∧
        equalWeightMidTail 1 1 ≠ (1 / 2 : ℝ) * equalWeightMidTail 1 1) := by
  have hge4 : geTail (equalWeightVec 4 4) 1 = 5 / 16 := by
    have hmid4 := equalWeightMidTail_four_one
    rw [equalWeightMidTail_def, midTail_eq_sum_cube] at hmid4
    rw [geTail_eq_sum_cube]
    have hfilt_eq :
        Finset.univ.filter (fun b : Fin 4 → Bool ↦ (1 : ℝ) ≤ cubeSum (equalWeightVec 4 4) b) =
          Finset.univ.filter (fun b : Fin 4 → Bool ↦ (1 : ℝ) < cubeSum (equalWeightVec 4 4) b) ∪
            Finset.univ.filter (fun b : Fin 4 → Bool ↦ cubeSum (equalWeightVec 4 4) b = 1) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    have hdisj :
        Disjoint
          (Finset.univ.filter (fun b : Fin 4 → Bool ↦ (1 : ℝ) < cubeSum (equalWeightVec 4 4) b))
          (Finset.univ.filter (fun b : Fin 4 → Bool ↦ cubeSum (equalWeightVec 4 4) b = 1)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    have hle1 :
        (Finset.univ.filter (fun b : Fin 4 → Bool ↦
          (1 : ℝ) < cubeSum (equalWeightVec 4 4) b)).card ≤ 1 := by
      rw [Finset.card_le_one]
      have hall : ∀ b : Fin 4 → Bool, (1 : ℝ) < cubeSum (equalWeightVec 4 4) b →
          b = fun _ ↦ true := by
        intro b hb
        have h4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hsum : cubeSum (equalWeightVec 4 4) b =
            ((if b 0 then (1 : ℝ) else -1) + (if b 1 then 1 else -1) +
              (if b 2 then 1 else -1) + (if b 3 then 1 else -1)) / 2 := by
          rw [cubeSum_def, Fin.sum_univ_four]
          simp only [Fin.isValue, equalWeightVec_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
            Nat.ofNat_pos, ↓reduceIte, Nat.cast_ofNat, one_div, Nat.one_mod, Nat.one_lt_ofNat,
            Nat.reduceMod, Nat.reduceLT, Nat.mod_succ, Nat.lt_add_one, rademacherSign_def]
          rw [h4]
          cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> simp <;> norm_num
        rw [hsum] at hb
        ext i
        fin_cases i <;>
          cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;> cases hb3 : b 3 <;>
          simp [hb0, hb1, hb2, hb3] at hb ⊢ <;> linarith
      intro b₁ hb₁ b₂ hb₂
      exact (hall b₁ (Finset.mem_filter.mp hb₁).2).trans
        (hall b₂ (Finset.mem_filter.mp hb₂).2).symm
    have hgt1 :
        1 ≤ (Finset.univ.filter (fun b : Fin 4 → Bool ↦
          (1 : ℝ) < cubeSum (equalWeightVec 4 4) b)).card := by
      refine Finset.card_pos.mpr ⟨fun _ ↦ true, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [cubeSum_equalWeightVec_allTrue (by omega)]
      have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
        rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    rw [hfilt_eq, Finset.card_union_of_disjoint hdisj]
    push_cast
    norm_num at hmid4 ⊢
    rw [div_eq_iff (by norm_num)] at hmid4
    norm_num at hmid4
    have hle1_r :
        ((Finset.univ.filter (fun b : Fin 4 → Bool ↦
          (1 : ℝ) < cubeSum (equalWeightVec 4 4) b)).card : ℝ) ≤ 1 := by
      exact_mod_cast hle1
    have hgt1_r : (1 : ℝ) ≤
        ((Finset.univ.filter (fun b : Fin 4 → Bool ↦
          (1 : ℝ) < cubeSum (equalWeightVec 4 4) b)).card : ℝ) := by
      exact_mod_cast hgt1
    linarith
  refine ⟨⟨equalWeightMidTail_eight_two, by rw [equalWeightMidTail_eight_two]; norm_num⟩,
    ⟨equalWeightMidTail_four_one, hge4, by rw [equalWeightMidTail_four_one, hge4]; norm_num⟩,
    ⟨equalWeightMidTail_one_one, by rw [equalWeightMidTail_one_one]; norm_num⟩⟩

/-- Erratum witness for Section 4.5 (`arXiv:2508.13226v4` line 333): the text states
`M_∞(t) = 1/2 for all t ≤ 1`, whereas at `t = 1`, `maxEqualWeightMidTail 1 1 = 1/4 ≠ 1/2`, and for
`t < 0`, `maxEqualWeightMidTail n t > 1/2` (`equalWeightMidTail 2 (-1/2) = 3/4` and
`maxEqualWeightMidTail 1 (-1) = 3/4`). -/
theorem small_t_envelope_erratum :
    (maxEqualWeightMidTail 1 1 = 1 / 4 ∧ maxEqualWeightMidTail 1 1 ≠ 1 / 2) ∧
      (equalWeightMidTail 2 (-1 / 2) = 3 / 4 ∧
        (3 / 4 : ℝ) ≤ maxEqualWeightMidTail 2 (-1 / 2) ∧
        maxEqualWeightMidTail 2 (-1 / 2) ≠ 1 / 2) ∧
      (equalWeightMidTail 1 (-1) = 3 / 4 ∧
        maxEqualWeightMidTail 1 (-1) = 3 / 4 ∧
        maxEqualWeightMidTail 1 (-1) ≠ 1 / 2) := by
  have hmax11 : maxEqualWeightMidTail 1 1 = 1 / 4 := by
    rw [maxEqualWeightMidTail_def]
    split_ifs with h
    · simp only [Finset.Icc_self, Finset.sup'_singleton]
      exact equalWeightMidTail_one_one
    · omega
  have h1m1 : equalWeightMidTail 1 (-1) = 3 / 4 := by
    rw [equalWeightMidTail_def, midTail_fin1_unit]
    norm_num
  have hmax1m1 : maxEqualWeightMidTail 1 (-1) = 3 / 4 := by
    rw [maxEqualWeightMidTail_def]
    split_ifs with h
    · simp only [Finset.Icc_self, Finset.sup'_singleton]
      exact h1m1
    · omega
  have h2_le : (3 / 4 : ℝ) ≤ maxEqualWeightMidTail 2 (-1 / 2) := by
    rw [← equalWeightMidTail_two_neg_half]
    exact equalWeightMidTail_le_maxEqualWeightMidTail (by omega) (by omega) (-1 / 2)
  refine ⟨⟨hmax11, by rw [hmax11]; norm_num⟩,
    ⟨equalWeightMidTail_two_neg_half, h2_le, by linarith⟩,
    ⟨h1m1, hmax1m1, by rw [hmax1m1]; norm_num⟩⟩

end QuantileCalculations

end Papers.arxiv_2508_13226
