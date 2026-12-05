module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "Every Fifth Real Number
   is Evil", arXiv:2510.03940, https://arxiv.org/abs/2510.03940. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03940.RawMomentAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Central Moment Asymptotics and Standardized Gaussian Moment Limits

This module completes the formalization of Theorem 3 (parts (i)-(v)) and its standardized
central-moment corollaries (skewness `→ 0`, kurtosis `→ 3`, and scaled fifth central moment `→ 0`)
from Doron Zeilberger, *"Every Fifth Real Number is Evil"* (`arXiv:2510.03940v1`), together with
non-degeneracy (`variance > 0` for all `n ≥ 2` and sharpness `variance = 0` at `n = 0, 1`).

## Main declarations

* `Papers.«arxiv-2510.03940».centralMoment_five_eq`: fifth central moment binomial expansion in
  terms of raw moments `m_1, ..., m_5` on any probability space.
* `Papers.«arxiv-2510.03940».variance_seqEvilLocReal_zero`,
  `Papers.«arxiv-2510.03940».variance_seqEvilLocReal_one`,
  `Papers.«arxiv-2510.03940».variance_seqEvilLocReal_pos`,
  `Papers.«arxiv-2510.03940».variance_evilLocReal_ico1_pos`,
  `Papers.«arxiv-2510.03940».variance_evilLocReal_ico01_pos`: exact degeneracy at `n = 0, 1` and
  strict positivity of conditional variance for every base `b > 1` and every `n ≥ 2`.
* `Papers.«arxiv-2510.03940».theorem3_part_i_ico1`,
  `Papers.«arxiv-2510.03940».theorem3_part_ii_ico1`,
  `Papers.«arxiv-2510.03940».theorem3_part_iii_ico1`,
  `Papers.«arxiv-2510.03940».theorem3_part_iv_ico1`,
  `Papers.«arxiv-2510.03940».theorem3_part_v_ico1` (and `_ico01`, `_digit`, and unified
  `theorem3_joint_ico1` / `theorem3_joint_ico01` / `theorem3_joint_digit` with a common exponential
  base `0 < α_b < 1`): asymptotic formulas for the mean, variance, and third, fourth, and fifth
  central moments of `evil-location`.
* `Papers.«arxiv-2510.03940».scaledCentralMoment`,
  `Papers.«arxiv-2510.03940».tendsto_skewness_evilLocReal_ico1`,
  `Papers.«arxiv-2510.03940».tendsto_kurtosis_evilLocReal_ico1`,
  `Papers.«arxiv-2510.03940».tendsto_scaledCentralMoment_five_evilLocReal_ico1` (and `_ico01`,
  `_seqEvilLocReal`): standardized central moment limits `0`, `3`, and `0` as `n → ∞`.

## Source correspondence

* `hodes.tex` (`arXiv:2510.03940v1`):
  - Central and scaled moment reduction (lines 166-168): `centralMoment_five_eq`,
    `scaledCentralMoment`.
  - Theorem 3 (i) (lines 174-179): `theorem3_part_i_ico1`, `theorem3_part_i_ico01`,
    `theorem3_part_i_digit`.
  - Theorem 3 (ii) (lines 183-188): `theorem3_part_ii_ico1`, `theorem3_part_ii_ico01`,
    `theorem3_part_ii_digit`.
  - Theorem 3 (iii) and skewness limit (lines 190-196): `theorem3_part_iii_ico1`,
    `theorem3_part_iii_ico01`, `theorem3_part_iii_digit`, `tendsto_skewness_evilLocReal_ico1`,
    `tendsto_skewness_evilLocReal_ico01`, `tendsto_skewness_seqEvilLocReal`.
  - Theorem 3 (iv) and kurtosis limit (lines 198-208): `theorem3_part_iv_ico1`,
    `theorem3_part_iv_ico01`, `theorem3_part_iv_digit`, `tendsto_kurtosis_evilLocReal_ico1`,
    `tendsto_kurtosis_evilLocReal_ico01`, `tendsto_kurtosis_seqEvilLocReal`.
  - Theorem 3 (v) and scaled fifth moment limit (lines 210-221): `theorem3_part_v_ico1`,
    `theorem3_part_v_ico01`, `theorem3_part_v_digit`,
    `tendsto_scaledCentralMoment_five_evilLocReal_ico1`,
    `tendsto_scaledCentralMoment_five_evilLocReal_ico01`,
    `tendsto_scaledCentralMoment_five_seqEvilLocReal`.

## Formalization notes

* Line 181's numerical specialization of Theorem 3 (i) at `b = 10, n = 666` writes `10/27` in place
  of `(10 - 5) / (3 * 9) = 5/27`; Theorem 3 (i)'s symbolic formula `(b - 5) / (3 * (b - 1))` is
  exact as stated and proved here, while the line-181 numerical slip is analyzed in
  `Papers.«arxiv-2510.03940».BaseTenComputations` and documented in `README.md`.
-/

public section

namespace Papers.arxiv_2510_03940

open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Fifth central moment binomial identity and standardized moments -/

/-- Explicit fifth central moment expansion on a probability space: for `X ∈ L⁵(μ)`,
`μ_5(X; μ) = m_5 - 5 m_1 m_4 + 10 m_1^2 m_3 - 10 m_1^3 m_2 + 4 m_1^5`. -/
theorem centralMoment_five_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : MemLp X 5 μ) :
    centralMoment X 5 μ =
      moment X 5 μ - 5 * moment X 1 μ * moment X 4 μ +
        10 * moment X 1 μ ^ 2 * moment X 3 μ -
        10 * moment X 1 μ ^ 3 * moment X 2 μ + 4 * moment X 1 μ ^ 5 := by
  have h := centralMoment_eq_sum_moment_of_memLp (n := 5) (by simpa using hX)
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, moment_zero_right,
    probReal_univ]
  norm_num [Nat.choose]
  ring

/-- Standardized (scaled) `i`-th central moment `E[(X - μ)^i] / (√Var(X))^i` of a real random
variable `X` with respect to `μ`. -/
noncomputable def scaledCentralMoment {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (i : ℕ)
    (μ : Measure Ω) : ℝ :=
  centralMoment X i μ / (Real.sqrt (variance X μ)) ^ i

/-- Definitional expansion of `scaledCentralMoment`. -/
theorem scaledCentralMoment_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (i : ℕ)
    (μ : Measure Ω) :
    scaledCentralMoment X i μ = centralMoment X i μ / (Real.sqrt (variance X μ)) ^ i :=
  (rfl)

/-- For order `i = 4`, `scaledCentralMoment X 4 μ` equals Pearson kurtosis
`centralMoment X 4 μ / (variance X μ) ^ 2`. -/
theorem scaledCentralMoment_four_eq {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    scaledCentralMoment X 4 μ = centralMoment X 4 μ / (variance X μ) ^ 2 := by
  rw [scaledCentralMoment_def, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
    Real.sq_sqrt (variance_nonneg X μ)]

/-- Equality of variances of `evil-location` across `condEvilLebIco1`, `condEvilLebIco01`, and
`condEvilDigitMeasure`. -/
theorem variance_evilLocReal_eq_digit {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    variance (evilLocReal b n) (condEvilLebIco1 b n) =
      variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) ∧
    variance (evilLocReal b n) (condEvilLebIco01 b n) =
      variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) := by
  have hdig : centralMoment (seqEvilLocReal b n) 2 (condEvilDigitMeasure b hb n) =
      variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) :=
    centralMoment_two_eq_variance (measurable_seqEvilLocReal b n).aemeasurable
  exact ⟨(variance_evilLocReal_eq_centralMoment_two hb n).1.trans
      ((centralMoment_evilLocReal_eq_digit hb n 2).1.trans hdig),
    (variance_evilLocReal_eq_centralMoment_two hb n).2.trans
      ((centralMoment_evilLocReal_eq_digit hb n 2).2.trans hdig)⟩

/-- Equality of `scaledCentralMoment` across `condEvilLebIco1`, `condEvilLebIco01`, and
`condEvilDigitMeasure`. -/
theorem scaledCentralMoment_evilLocReal_eq_digit {b : ℕ} [NeZero b] (hb : 1 < b) (n i : ℕ) :
    scaledCentralMoment (evilLocReal b n) i (condEvilLebIco1 b n) =
      scaledCentralMoment (seqEvilLocReal b n) i (condEvilDigitMeasure b hb n) ∧
    scaledCentralMoment (evilLocReal b n) i (condEvilLebIco01 b n) =
      scaledCentralMoment (seqEvilLocReal b n) i (condEvilDigitMeasure b hb n) := by
  simp only [scaledCentralMoment_def, (centralMoment_evilLocReal_eq_digit hb n i).1,
    (centralMoment_evilLocReal_eq_digit hb n i).2, (variance_evilLocReal_eq_digit hb n).1,
    (variance_evilLocReal_eq_digit hb n).2, and_self]

/-! ### 2. Variance degeneracy at `n = 0, 1` and strict positivity for all `n ≥ 2` -/

private lemma coeff_nonneg_lead (b k : ℕ) : 0 ≤ (leadPoly b).coeff k := by
  rw [leadPoly_def, finsetSum_coeff]
  refine Finset.sum_nonneg fun d _ ↦ ?_
  rw [coeff_C_mul, coeff_X_pow]; split_ifs <;> positivity

private lemma coeff_nonneg_tail (b k : ℕ) : 0 ≤ (tailPoly b).coeff k := by
  rw [tailPoly_def, finsetSum_coeff]
  refine Finset.sum_nonneg fun d _ ↦ ?_
  rw [coeff_C_mul, coeff_X_pow]; split_ifs <;> positivity

private lemma coeff_nonneg_hit (b k : ℕ) : 0 ≤ (hitTailPoly b).coeff k := by
  rw [hitTailPoly_def, finsetSum_coeff]
  refine Finset.sum_nonneg fun d _ ↦ ?_
  rw [coeff_C_mul, coeff_X_pow]; split_ifs <;> positivity

private lemma coeff_nonneg_poly_mul {p q : ℝ[X]} (hp : ∀ k, 0 ≤ p.coeff k)
    (hq : ∀ k, 0 ≤ q.coeff k) (k : ℕ) : 0 ≤ (p * q).coeff k := by
  rw [coeff_mul]; exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hp ij.1) (hq ij.2)

private lemma coeff_nonneg_poly_pow {p : ℝ[X]} (hp : ∀ k, 0 ≤ p.coeff k) (m k : ℕ) :
    0 ≤ (p ^ m).coeff k := by
  induction m generalizing k with
  | zero => rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ m ih => rw [pow_succ]; exact coeff_nonneg_poly_mul ih hp k

private lemma coeff_mul_ge_of_nonneg {p q : ℝ[X]} (hp : ∀ k, 0 ≤ p.coeff k)
    (hq : ∀ k, 0 ≤ q.coeff k) (a c : ℕ) :
    p.coeff a * q.coeff c ≤ (p * q).coeff (a + c) := by
  rw [coeff_mul]
  have hmem : (a, c) ∈ Finset.antidiagonal (a + c) := Finset.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦ p.coeff ij.1 * q.coeff ij.2)
    (fun ij _ ↦ mul_nonneg (hp ij.1) (hq ij.2)) hmem

private lemma leadPoly_coeff_one {b : ℕ} (hb : 1 < b) :
    (leadPoly b).coeff 1 = ((b - 1 : ℕ) : ℝ)⁻¹ := by
  rw [leadPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_Ico, le_refl, hb, and_self, ↓reduceIte]

private lemma hitTailPoly_coeff_one {b : ℕ} (hb : 1 < b) :
    (hitTailPoly b).coeff 1 = (b : ℝ)⁻¹ := by
  rw [hitTailPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_Ico, le_refl, hb, and_self, ↓reduceIte]

private lemma tailPoly_coeff_zero {b : ℕ} (hb : 0 < b) :
    (tailPoly b).coeff 0 = (b : ℝ)⁻¹ := by
  rw [tailPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, hb, ↓reduceIte]

private lemma tailPoly_coeff_one {b : ℕ} (hb : 1 < b) :
    (tailPoly b).coeff 1 = (b : ℝ)⁻¹ := by
  rw [tailPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, hb, ↓reduceIte]

private lemma tailPoly_pow_coeff_diag_pos {b : ℕ} (hb : 1 < b) (m : ℕ) :
    0 < (tailPoly b ^ m).coeff m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hb_pos : (0 : ℝ) < (b : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < b))
    refine (mul_pos ih hb_pos).trans_le ?_
    rw [pow_succ, ← tailPoly_coeff_one hb]
    exact coeff_mul_ge_of_nonneg (coeff_nonneg_poly_pow (coeff_nonneg_tail b) m)
      (coeff_nonneg_tail b) m 1

private lemma evilHitProb_diag_pos (b : ℕ) [NeZero b] (hb : 1 < b) {n : ℕ} (hn : 2 ≤ n) :
    0 < evilHitProb b hb n n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [← coeff_slicePoly_eq_evilHitProb b hb (m + 2) (m + 2), slicePoly_add_two]
  have hL : 0 < (leadPoly b).coeff 1 := by
    rw [leadPoly_coeff_one hb]; exact inv_pos.mpr (by exact_mod_cast (by omega : 0 < b - 1))
  have hH : 0 < (hitTailPoly b).coeff 1 := by
    rw [hitTailPoly_coeff_one hb]; exact inv_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  have hT : 0 < (tailPoly b ^ m).coeff m := tailPoly_pow_coeff_diag_pos hb m
  have h1 := coeff_mul_ge_of_nonneg (coeff_nonneg_lead b)
    (coeff_nonneg_poly_pow (coeff_nonneg_tail b) m) 1 m
  have h2 := coeff_mul_ge_of_nonneg
    (coeff_nonneg_poly_mul (coeff_nonneg_lead b) (coeff_nonneg_poly_pow (coeff_nonneg_tail b) m))
    (coeff_nonneg_hit b) (1 + m) 1
  rw [show 1 + m + 1 = m + 2 by omega] at h2
  exact (mul_pos (mul_pos hL hT) hH).trans_le
    ((mul_le_mul_of_nonneg_right h1 (coeff_nonneg_hit b 1)).trans h2)

private lemma evilHitProb_diag_succ_pos (b : ℕ) [NeZero b] (hb : 1 < b) {n : ℕ} (hn : 2 ≤ n) :
    0 < evilHitProb b hb n (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 + 1 = (m + 1) + 2 by omega,
    ← coeff_slicePoly_eq_evilHitProb b hb (m + 2) ((m + 1) + 2), slicePoly_add_two]
  have hL : 0 < (leadPoly b).coeff 1 := by
    rw [leadPoly_coeff_one hb]; exact inv_pos.mpr (by exact_mod_cast (by omega : 0 < b - 1))
  have hH : 0 < (hitTailPoly b).coeff 1 := by
    rw [hitTailPoly_coeff_one hb]; exact inv_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  have hT0 : 0 < (tailPoly b).coeff 0 := by
    rw [tailPoly_coeff_zero (by omega)]; exact inv_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  have hTm : 0 < (tailPoly b ^ (m + 1)).coeff m := by
    rw [pow_succ']
    refine (mul_pos hT0 (tailPoly_pow_coeff_diag_pos hb m)).trans_le ?_
    simpa only [zero_add] using coeff_mul_ge_of_nonneg (coeff_nonneg_tail b)
      (coeff_nonneg_poly_pow (coeff_nonneg_tail b) m) 0 m
  have h1 := coeff_mul_ge_of_nonneg (coeff_nonneg_lead b)
    (coeff_nonneg_poly_pow (coeff_nonneg_tail b) (m + 1)) 1 m
  have h2 := coeff_mul_ge_of_nonneg (coeff_nonneg_poly_mul (coeff_nonneg_lead b)
    (coeff_nonneg_poly_pow (coeff_nonneg_tail b) (m + 1))) (coeff_nonneg_hit b) (1 + m) 1
  rw [show 1 + m + 1 = m + 2 by omega] at h2
  exact (mul_pos (mul_pos hL hTm) hH).trans_le
    ((mul_le_mul_of_nonneg_right h1 (coeff_nonneg_hit b 1)).trans h2)

/-- At `n = 0`, `evil-location` is deterministically `0` and has zero variance. -/
@[simp]
theorem variance_seqEvilLocReal_zero (b : ℕ) [NeZero b] (hb : 1 < b) :
    variance (seqEvilLocReal b 0) (condEvilDigitMeasure b hb 0) = 0 := by
  have := isProbabilityMeasure_condEvilDigitMeasure b hb 0
  rw [← centralMoment_two_eq_variance (measurable_seqEvilLocReal b 0).aemeasurable,
    centralMoment_two_eq (memLp_seqEvilLocReal b hb 0 2), moment_seqEvilLocReal,
    moment_seqEvilLocReal, evilProb_zero]
  have h1 : rawMomentSum b hb 1 0 = 0 := by
    rw [rawMomentSum_def]; convert tsum_zero with k
    by_cases hk : k = 0 <;> simp [hk]
  have h2 : rawMomentSum b hb 2 0 = 0 := by
    rw [rawMomentSum_def]; convert tsum_zero with k
    by_cases hk : k = 0 <;> simp [hk]
  rw [h1, h2]; norm_num

/-- At `n = 1`, `evil-location` on `1`-evil sequences is deterministically `1` and has zero
variance. -/
@[simp]
theorem variance_seqEvilLocReal_one (b : ℕ) [NeZero b] (hb : 1 < b) :
    variance (seqEvilLocReal b 1) (condEvilDigitMeasure b hb 1) = 0 := by
  have := isProbabilityMeasure_condEvilDigitMeasure b hb 1
  have hhit : ∀ k, evilHitProb b hb 1 k = if k = 1 then ((b - 1 : ℕ) : ℝ)⁻¹ else 0 := fun k ↦ by
    rcases k with _ | _ | m
    · simp
    · simpa [hb] using evilHitProb_succ_one b hb 0
    · rw [ite_eq_right_iff.mpr (by omega), ← coeff_slicePoly_eq_evilHitProb b hb 1 (m + 2),
        slicePoly_add_two]
      have hL0 : (leadPoly b).coeff 0 = 0 := by
        rw [leadPoly_def, finsetSum_coeff]
        exact Finset.sum_eq_zero fun d hd ↦ by
          rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by
            have := (Finset.mem_Ico.mp hd).1; omega), mul_zero]
      have hH0 : (hitTailPoly b).coeff 0 = 0 := by
        rw [hitTailPoly_def, finsetSum_coeff]
        exact Finset.sum_eq_zero fun d hd ↦ by
          rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by
            have := (Finset.mem_Ico.mp hd).1; omega), mul_zero]
      have hLT0 : (leadPoly b * tailPoly b ^ m).coeff 0 = 0 := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ (leadPoly b).coeff i * (tailPoly b ^ m).coeff j)]
        simp [hL0]
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (leadPoly b * tailPoly b ^ m).coeff i * (hitTailPoly b).coeff j)]
      simp [Finset.sum_range_succ, hLT0, hH0]
  have ha : evilProb b hb 1 = ((b - 1 : ℕ) : ℝ)⁻¹ := by
    rw [← tsum_evilHitProb b hb 1]; simp_rw [hhit]; rw [tsum_ite_eq]
  have hm1 : rawMomentSum b hb 1 1 = ((b - 1 : ℕ) : ℝ)⁻¹ := by
    rw [rawMomentSum_def]; simp_rw [hhit, mul_ite, mul_zero]; rw [tsum_ite_eq]; simp
  have hm2 : rawMomentSum b hb 2 1 = ((b - 1 : ℕ) : ℝ)⁻¹ := by
    rw [rawMomentSum_def]; simp_rw [hhit, mul_ite, mul_zero]; rw [tsum_ite_eq]; simp
  have hne : ((b - 1 : ℕ) : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [← centralMoment_two_eq_variance (measurable_seqEvilLocReal b 1).aemeasurable,
    centralMoment_two_eq (memLp_seqEvilLocReal b hb 1 2), moment_seqEvilLocReal,
    moment_seqEvilLocReal, ha, hm1, hm2, div_self hne]
  norm_num

/-- For every base `b > 1` and every `n ≥ 2`, the conditional variance of `seqEvilLocReal b n`
is strictly positive (`n` can be hit at both locations `n` and `n + 1`). -/
theorem variance_seqEvilLocReal_pos (b : ℕ) [NeZero b] (hb : 1 < b) {n : ℕ} (hn : 2 ≤ n) :
    0 < variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) := by
  have := isProbabilityMeasure_condEvilDigitMeasure b hb n
  let μ₁ := moment (seqEvilLocReal b n) 1 (condEvilDigitMeasure b hb n)
  let a := evilProb b hb n
  have ha : 0 < a := evilProb_pos b hb n
  have hs0 : Summable (fun k : ℕ ↦ evilHitProb b hb n k) := summable_evilHitProb b hb n
  have hs1 := summable_pow_mul_evilHitProb b hb n 1
  have hs2 := summable_pow_mul_evilHitProb b hb n 2
  have hsq : Summable (fun k : ℕ ↦ ((k : ℝ) - μ₁) ^ 2 * evilHitProb b hb n k) := by
    refine ((hs2.sub (hs1.mul_left (2 * μ₁))).add (hs0.mul_left (μ₁ ^ 2))).congr fun k ↦ ?_
    ring
  have htsum : (∑' k : ℕ, ((k : ℝ) - μ₁) ^ 2 * evilHitProb b hb n k) / a =
      variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) := by
    have heq : (fun k : ℕ ↦ ((k : ℝ) - μ₁) ^ 2 * evilHitProb b hb n k) =
        fun k : ℕ ↦ ((k : ℝ) ^ 2 * evilHitProb b hb n k -
          (2 * μ₁) * ((k : ℝ) ^ 1 * evilHitProb b hb n k)) +
          μ₁ ^ 2 * evilHitProb b hb n k := by ext k; ring
    rw [heq, ((hs2.sub (hs1.mul_left (2 * μ₁))).tsum_add (hs0.mul_left (μ₁ ^ 2))),
      hs2.tsum_sub (hs1.mul_left (2 * μ₁)), tsum_mul_left, tsum_mul_left, tsum_evilHitProb,
      ← rawMomentSum_def, ← rawMomentSum_def,
      ← centralMoment_two_eq_variance (measurable_seqEvilLocReal b n).aemeasurable,
      centralMoment_two_eq (memLp_seqEvilLocReal b hb n 2)]
    dsimp only [μ₁, a]
    rw [moment_seqEvilLocReal, moment_seqEvilLocReal]
    have ha_ne : evilProb b hb n ≠ 0 := (evilProb_pos b hb n).ne'
    field_simp [ha_ne]; ring
  rw [← htsum]
  refine div_pos ?_ ha
  have hpair : ({n, n + 1} : Finset ℕ).sum
      (fun k ↦ ((k : ℝ) - μ₁) ^ 2 * evilHitProb b hb n k) ≤
      ∑' k : ℕ, ((k : ℝ) - μ₁) ^ 2 * evilHitProb b hb n k :=
    hsq.sum_le_tsum _ fun k _ ↦ mul_nonneg (sq_nonneg _) (evilHitProb_nonneg b hb n k)
  rw [Finset.sum_pair (by omega)] at hpair
  have hpn := evilHitProb_diag_pos b hb hn
  have hpn1 := evilHitProb_diag_succ_pos b hb hn
  let m := min (evilHitProb b hb n n) (evilHitProb b hb n (n + 1))
  have hm : 0 < m := lt_min hpn hpn1
  have hsum_sq : (1 / 2 : ℝ) ≤ ((n : ℝ) - μ₁) ^ 2 + (((n + 1 : ℕ) : ℝ) - μ₁) ^ 2 := by
    have : ((n : ℝ) - μ₁) ^ 2 + (((n + 1 : ℕ) : ℝ) - μ₁) ^ 2 - 1 / 2 =
        2 * (μ₁ - ((n : ℝ) + 1 / 2)) ^ 2 := by push_cast; ring
    nlinarith [sq_nonneg (μ₁ - ((n : ℝ) + 1 / 2))]
  have hlow : m * (1 / 2) ≤
      ((n : ℝ) - μ₁) ^ 2 * evilHitProb b hb n n +
        (((n + 1 : ℕ) : ℝ) - μ₁) ^ 2 * evilHitProb b hb n (n + 1) := by
    calc m * (1 / 2)
        ≤ m * (((n : ℝ) - μ₁) ^ 2 + (((n + 1 : ℕ) : ℝ) - μ₁) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_sq hm.le
      _ = ((n : ℝ) - μ₁) ^ 2 * m + (((n + 1 : ℕ) : ℝ) - μ₁) ^ 2 * m := by ring
      _ ≤ ((n : ℝ) - μ₁) ^ 2 * evilHitProb b hb n n +
            (((n + 1 : ℕ) : ℝ) - μ₁) ^ 2 * evilHitProb b hb n (n + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
  exact (mul_pos hm (by norm_num)).trans_le (hlow.trans hpair)

/-- Strict positivity of `variance (evilLocReal b n) (condEvilLebIco1 b n)` for all `1 < b` and
`2 ≤ n`. -/
theorem variance_evilLocReal_ico1_pos {b : ℕ} [NeZero b] (hb : 1 < b) {n : ℕ} (hn : 2 ≤ n) :
    0 < variance (evilLocReal b n) (condEvilLebIco1 b n) := by
  rw [(variance_evilLocReal_eq_digit hb n).1]; exact variance_seqEvilLocReal_pos b hb hn

/-- Strict positivity of `variance (evilLocReal b n) (condEvilLebIco01 b n)` for all `1 < b` and
`2 ≤ n`. -/
theorem variance_evilLocReal_ico01_pos {b : ℕ} [NeZero b] (hb : 1 < b) {n : ℕ} (hn : 2 ≤ n) :
    0 < variance (evilLocReal b n) (condEvilLebIco01 b n) := by
  rw [(variance_evilLocReal_eq_digit hb n).2]; exact variance_seqEvilLocReal_pos b hb hn

/-! ### 3. Polynomial-plus-exponential closure and Theorem 3 (i)-(v) -/

private def IsPolyPlusExp (f g : ℕ → ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |f n - g n| ≤ C * α ^ n

private def ApproxPoly (f g : ℕ → ℝ) : Prop :=
  IsPolyPlusExp f g ∧ ∃ d : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, |g n| ≤ M * ((n : ℝ) + 1) ^ d

private lemma poly_mul_geom_bound {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (d : ℕ) :
    ∃ α : ℝ, ρ < α ∧ α < 1 ∧ ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, ((n : ℝ) + 1) ^ d * ρ ^ n ≤ K * α ^ n := by
  let α : ℝ := (ρ + 1) / 2
  have hρα : ρ < α := by dsimp only [α]; linarith
  have hα0 : 0 < α := hρ0.trans hρα
  have hs : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ d * (ρ / α) ^ n := by
    have hratio : ‖ρ / α‖ < 1 := by
      rw [Real.norm_of_nonneg (div_nonneg hρ0.le hα0.le), div_lt_one hα0]; exact hρα
    refine (((summable_nat_add_iff (k := 1) (f := fun n ↦ (n : ℝ) ^ d * (ρ / α) ^ n)).mpr
      (summable_pow_mul_geometric_of_norm_lt_one d hratio)).mul_left (ρ / α)⁻¹).congr fun n ↦ ?_
    rw [pow_succ]; field_simp [div_ne_zero hρ0.ne' hα0.ne']
  refine ⟨α, hρα, by dsimp only [α]; linarith,
    max 1 (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ d * (ρ / α) ^ n),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  have hle : ((n : ℝ) + 1) ^ d * (ρ / α) ^ n ≤
      max 1 (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ d * (ρ / α) ^ n) := by
    rw [show ((n : ℝ) + 1) ^ d = ((n + 1 : ℕ) : ℝ) ^ d by push_cast; rfl]
    exact (hs.le_tsum n fun m _ ↦ by positivity).trans (le_max_right _ _)
  have hmul := mul_le_mul_of_nonneg_right hle (pow_pos hα0 n).le
  rwa [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_pos hα0 n).ne'] at hmul

private lemma approxPoly_const (c : ℝ) : ApproxPoly (fun _ ↦ c) (fun _ ↦ c) :=
  ⟨⟨1 / 2, by norm_num, by norm_num, 1, zero_lt_one, fun n ↦ by simp⟩,
   0, |c| + 1, by positivity, fun _ ↦ by simp⟩

private lemma approxPoly_const_mul (c : ℝ) {f g : ℕ → ℝ} (h : ApproxPoly f g) :
    ApproxPoly (fun n ↦ c * f n) (fun n ↦ c * g n) := by
  obtain ⟨⟨α, hα0, hα1, C, hC, hfg⟩, d, M, hM, hg⟩ := h
  refine ⟨⟨α, hα0, hα1, (|c| + 1) * C, by positivity, fun n ↦ ?_⟩,
    d, (|c| + 1) * M, by positivity, fun n ↦ ?_⟩
  · rw [← mul_sub, abs_mul]
    calc |c| * |f n - g n| ≤ (|c| + 1) * (C * α ^ n) :=
          mul_le_mul (by linarith) (hfg n) (abs_nonneg _) (by positivity)
      _ = (|c| + 1) * C * α ^ n := by ring
  · rw [abs_mul]
    calc |c| * |g n| ≤ (|c| + 1) * (M * ((n : ℝ) + 1) ^ d) :=
          mul_le_mul (by linarith) (hg n) (abs_nonneg _) (by positivity)
      _ = (|c| + 1) * M * ((n : ℝ) + 1) ^ d := by ring

private lemma approxPoly_add {f₁ g₁ f₂ g₂ : ℕ → ℝ} (h1 : ApproxPoly f₁ g₁) (h2 : ApproxPoly f₂ g₂) :
    ApproxPoly (fun n ↦ f₁ n + f₂ n) (fun n ↦ g₁ n + g₂ n) := by
  obtain ⟨⟨α₁, hα₁0, hα₁1, C₁, hC₁, hf1⟩, d₁, M₁, hM₁, hg1⟩ := h1
  obtain ⟨⟨α₂, hα₂0, hα₂1, C₂, hC₂, hf2⟩, d₂, M₂, hM₂, hg2⟩ := h2
  refine ⟨⟨max α₁ α₂, lt_of_lt_of_le hα₁0 (le_max_left _ _), max_lt hα₁1 hα₂1,
    C₁ + C₂, add_pos hC₁ hC₂, fun n ↦ ?_⟩,
    max d₁ d₂, M₁ + M₂, add_pos hM₁ hM₂, fun n ↦ ?_⟩
  · rw [show f₁ n + f₂ n - (g₁ n + g₂ n) = (f₁ n - g₁ n) + (f₂ n - g₂ n) by ring]
    refine (abs_add_le _ _).trans ?_
    have hb1 : C₁ * α₁ ^ n ≤ C₁ * (max α₁ α₂) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα₁0.le (le_max_left _ _) n) hC₁.le
    have hb2 : C₂ * α₂ ^ n ≤ C₂ * (max α₁ α₂) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα₂0.le (le_max_right _ _) n) hC₂.le
    linarith [hf1 n, hf2 n]
  · refine (abs_add_le _ _).trans ?_
    have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp1 : M₁ * ((n : ℝ) + 1) ^ d₁ ≤ M₁ * ((n : ℝ) + 1) ^ max d₁ d₂ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (le_max_left _ _)) hM₁.le
    have hp2 : M₂ * ((n : ℝ) + 1) ^ d₂ ≤ M₂ * ((n : ℝ) + 1) ^ max d₁ d₂ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (le_max_right _ _)) hM₂.le
    linarith [hg1 n, hg2 n]

private lemma approxPoly_sub {f₁ g₁ f₂ g₂ : ℕ → ℝ} (h1 : ApproxPoly f₁ g₁) (h2 : ApproxPoly f₂ g₂) :
    ApproxPoly (fun n ↦ f₁ n - f₂ n) (fun n ↦ g₁ n - g₂ n) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using approxPoly_add h1 (approxPoly_const_mul (-1) h2)

private lemma approxPoly_mul {f₁ g₁ f₂ g₂ : ℕ → ℝ} (h1 : ApproxPoly f₁ g₁) (h2 : ApproxPoly f₂ g₂) :
    ApproxPoly (fun n ↦ f₁ n * f₂ n) (fun n ↦ g₁ n * g₂ n) := by
  obtain ⟨⟨α₁, hα₁0, hα₁1, C₁, hC₁, hf1⟩, d₁, M₁, hM₁, hg1⟩ := h1
  obtain ⟨⟨α₂, hα₂0, hα₂1, C₂, hC₂, hf2⟩, d₂, M₂, hM₂, hg2⟩ := h2
  let ρ := max α₁ α₂
  have hρ0 : 0 < ρ := lt_of_lt_of_le hα₁0 (le_max_left _ _)
  obtain ⟨α, hρα, hα1, K, hK, hpoly⟩ := poly_mul_geom_bound hρ0 (max_lt hα₁1 hα₂1) (d₁ + d₂)
  refine ⟨⟨α, hρ0.trans hρα, hα1, (C₁ * (M₂ + C₂) + M₁ * C₂) * K, by positivity, fun n ↦ ?_⟩,
    d₁ + d₂, M₁ * M₂, mul_pos hM₁ hM₂, fun n ↦ ?_⟩
  · have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hf2_le : |f₂ n| ≤ (M₂ + C₂) * ((n : ℝ) + 1) ^ d₂ := by
      have htri : |f₂ n| ≤ |g₂ n| + |f₂ n - g₂ n| := by
        simpa only [add_sub_cancel] using abs_add_le (g₂ n) (f₂ n - g₂ n)
      have hpow : α₂ ^ n ≤ 1 := pow_le_one₀ hα₂0.le hα₂1.le
      have h1pow : 1 ≤ ((n : ℝ) + 1) ^ d₂ := one_le_pow₀ hn1
      calc |f₂ n| ≤ M₂ * ((n : ℝ) + 1) ^ d₂ + C₂ * α₂ ^ n :=
            htri.trans (add_le_add (hg2 n) (hf2 n))
        _ ≤ M₂ * ((n : ℝ) + 1) ^ d₂ + C₂ * 1 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hC₂.le)
        _ ≤ M₂ * ((n : ℝ) + 1) ^ d₂ + C₂ * ((n : ℝ) + 1) ^ d₂ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left h1pow hC₂.le)
        _ = (M₂ + C₂) * ((n : ℝ) + 1) ^ d₂ := by ring
    rw [show f₁ n * f₂ n - g₁ n * g₂ n = (f₁ n - g₁ n) * f₂ n + g₁ n * (f₂ n - g₂ n) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have ht1 : |f₁ n - g₁ n| * |f₂ n| ≤ C₁ * (M₂ + C₂) * (((n : ℝ) + 1) ^ (d₁ + d₂) * ρ ^ n) := by
      calc |f₁ n - g₁ n| * |f₂ n|
          ≤ (C₁ * α₁ ^ n) * ((M₂ + C₂) * ((n : ℝ) + 1) ^ d₂) :=
            mul_le_mul (hf1 n) hf2_le (abs_nonneg _) (by positivity)
        _ ≤ (C₁ * ρ ^ n) * ((M₂ + C₂) * ((n : ℝ) + 1) ^ (d₁ + d₂)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα₁0.le (le_max_left _ _) n)
              hC₁.le) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (Nat.le_add_left d₂ d₁))
              (by positivity)) (by positivity) (by positivity)
        _ = C₁ * (M₂ + C₂) * (((n : ℝ) + 1) ^ (d₁ + d₂) * ρ ^ n) := by ring
    have ht2 : |g₁ n| * |f₂ n - g₂ n| ≤ M₁ * C₂ * (((n : ℝ) + 1) ^ (d₁ + d₂) * ρ ^ n) := by
      calc |g₁ n| * |f₂ n - g₂ n|
          ≤ (M₁ * ((n : ℝ) + 1) ^ d₁) * (C₂ * α₂ ^ n) :=
            mul_le_mul (hg1 n) (hf2 n) (abs_nonneg _) (by positivity)
        _ ≤ (M₁ * ((n : ℝ) + 1) ^ (d₁ + d₂)) * (C₂ * ρ ^ n) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (Nat.le_add_right d₁ d₂))
              hM₁.le) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα₂0.le (le_max_right _ _) n)
              hC₂.le) (by positivity) (by positivity)
        _ = M₁ * C₂ * (((n : ℝ) + 1) ^ (d₁ + d₂) * ρ ^ n) := by ring
    calc |f₁ n - g₁ n| * |f₂ n| + |g₁ n| * |f₂ n - g₂ n|
        ≤ (C₁ * (M₂ + C₂) + M₁ * C₂) * (((n : ℝ) + 1) ^ (d₁ + d₂) * ρ ^ n) := by linarith
      _ ≤ (C₁ * (M₂ + C₂) + M₁ * C₂) * (K * α ^ n) :=
          mul_le_mul_of_nonneg_left (hpoly n) (by positivity)
      _ = (C₁ * (M₂ + C₂) + M₁ * C₂) * K * α ^ n := by ring
  · rw [abs_mul, pow_add]
    calc |g₁ n| * |g₂ n| ≤ (M₁ * ((n : ℝ) + 1) ^ d₁) * (M₂ * ((n : ℝ) + 1) ^ d₂) :=
          mul_le_mul (hg1 n) (hg2 n) (abs_nonneg _) (by positivity)
      _ = M₁ * M₂ * (((n : ℝ) + 1) ^ d₁ * ((n : ℝ) + 1) ^ d₂) := by ring

private lemma approxPoly_pow {f g : ℕ → ℝ} (h : ApproxPoly f g) (k : ℕ) :
    ApproxPoly (fun n ↦ f n ^ k) (fun n ↦ g n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using approxPoly_const 1
  | succ k ih => simpa only [pow_succ] using approxPoly_mul ih h

private lemma sub_one_ne_zero_of_one_lt {b : ℕ} (hb : 1 < b) : (b : ℝ) - 1 ≠ 0 := by
  have : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  linarith

private lemma abs_add_step {s t b : ℝ} (hs : |s| ≤ b) : |s + t| ≤ b + |t| := by
  linarith [abs_add_le s t]

private lemma approxPoly_moment_digit (b : ℕ) [NeZero b] (hb : 1 < b) {i : ℕ} (hi : i ≤ 5) :
    ApproxPoly (fun n ↦ moment (seqEvilLocReal b n) i (condEvilDigitMeasure b hb n))
      (fun n ↦ rawMomentPoly (b : ℝ) i (n : ℝ)) := by
  refine ⟨moment_seqEvilLocReal_asymptotic b hb hi, i, ?_⟩
  have hbm1 : (b : ℝ) - 1 ≠ 0 := sub_one_ne_zero_of_one_lt hb
  let x : ℝ := (b : ℝ)
  have hn_le : ∀ r ≤ i, ∀ n : ℕ, |(n : ℝ) ^ r| ≤ ((n : ℝ) + 1) ^ i := fun r hr n ↦ by
    rw [abs_of_nonneg (by positivity)]
    calc (n : ℝ) ^ r ≤ ((n : ℝ) + 1) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) r
      _ ≤ ((n : ℝ) + 1) ^ i := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hr
  interval_cases i
  · exact ⟨1, zero_lt_one, fun n ↦ by simp⟩
  · refine ⟨(|2 / (x - 1)| + |(x - 5) / (3 * (x - 1))| + 1), by positivity, fun n ↦ ?_⟩
    dsimp only
    have heq : rawMomentPoly (b : ℝ) 1 (n : ℝ) =
        (2 / (x - 1)) * (n : ℝ) ^ 1 + ((x - 5) / (3 * (x - 1))) * (n : ℝ) ^ 0 := by
      rw [rawMomentPoly_one]; dsimp only [x]; field_simp [hbm1]
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hn_le 1 le_rfl n) (abs_nonneg (2 / (x - 1)))
    have h0 := mul_le_mul_of_nonneg_left (hn_le 0 (by omega) n)
      (abs_nonneg ((x - 5) / (3 * (x - 1))))
    have hp : 0 ≤ ((n : ℝ) + 1) ^ 1 := by positivity
    linarith
  · let c2 := |4 / (x - 1) ^ 2|
    let c1 := |(2 * x - 6) / (x - 1) ^ 2|
    let c0 := |(x ^ 2 - 8 * x + 9) / (3 * (x - 1) ^ 2)|
    refine ⟨c2 + c1 + c0 + 1, by positivity, fun n ↦ ?_⟩
    dsimp only
    have heq : rawMomentPoly (b : ℝ) 2 (n : ℝ) =
        (4 / (x - 1) ^ 2) * (n : ℝ) ^ 2 + ((2 * x - 6) / (x - 1) ^ 2) * (n : ℝ) ^ 1 +
          ((x ^ 2 - 8 * x + 9) / (3 * (x - 1) ^ 2)) * (n : ℝ) ^ 0 := by
      rw [rawMomentPoly_two]; dsimp only [x]; field_simp [hbm1]
    rw [heq]
    refine (abs_add_step (abs_add_le _ _)).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have h2 := mul_le_mul_of_nonneg_left (hn_le 2 le_rfl n) (abs_nonneg (4 / (x - 1) ^ 2))
    have h1 := mul_le_mul_of_nonneg_left (hn_le 1 (by omega) n)
      (abs_nonneg ((2 * x - 6) / (x - 1) ^ 2))
    have h0 := mul_le_mul_of_nonneg_left (hn_le 0 (by omega) n)
      (abs_nonneg ((x ^ 2 - 8 * x + 9) / (3 * (x - 1) ^ 2)))
    have hp : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
    dsimp only [c2, c1, c0]; linarith
  · let d := (x - 1) ^ 3
    let c3 := |8 / d|; let c2 := |(8 * x - 16) / d|
    let c1 := |(10 * x ^ 2 - 52 * x + 46) / (3 * d)|
    let c0 := |(19 * x ^ 3 - 201 * x ^ 2 + 429 * x - 251) / (45 * d)|
    refine ⟨c3 + c2 + c1 + c0 + 1, by positivity, fun n ↦ ?_⟩
    dsimp only
    have heq : rawMomentPoly (b : ℝ) 3 (n : ℝ) = (8 / d) * (n : ℝ) ^ 3 +
        ((8 * x - 16) / d) * (n : ℝ) ^ 2 + ((10 * x ^ 2 - 52 * x + 46) / (3 * d)) * (n : ℝ) ^ 1 +
        ((19 * x ^ 3 - 201 * x ^ 2 + 429 * x - 251) / (45 * d)) * (n : ℝ) ^ 0 := by
      rw [rawMomentPoly_three]; dsimp only [d, x]; field_simp [hbm1]
    rw [heq]
    refine (abs_add_step (abs_add_step (abs_add_le _ _))).trans ?_
    simp only [abs_mul]
    have hp : 0 ≤ ((n : ℝ) + 1) ^ 3 := by positivity
    linarith [mul_le_mul_of_nonneg_left (hn_le 3 le_rfl n) (abs_nonneg (8 / d)),
      mul_le_mul_of_nonneg_left (hn_le 2 (by omega) n) (abs_nonneg ((8 * x - 16) / d)),
      mul_le_mul_of_nonneg_left (hn_le 1 (by omega) n)
        (abs_nonneg ((10 * x ^ 2 - 52 * x + 46) / (3 * d))),
      mul_le_mul_of_nonneg_left (hn_le 0 (by omega) n)
        (abs_nonneg ((19 * x ^ 3 - 201 * x ^ 2 + 429 * x - 251) / (45 * d)))]
  · let d := (x - 1) ^ 4
    let a4 := 16 / d; let a3 := (80 * x - 112) / (3 * d)
    let a2 := (20 * x ^ 2 - 72 * x + 52) / d
    let a1 := (58 * x ^ 3 - 402 * x ^ 2 + 654 * x - 326) / (9 * d)
    let a0 := (85 * x ^ 4 - 1106 * x ^ 3 + 3354 * x ^ 2 - 3746 * x + 1429) / (135 * d)
    refine ⟨|a4| + |a3| + |a2| + |a1| + |a0| + 1, by positivity, fun n ↦ ?_⟩
    dsimp only
    have heq : rawMomentPoly (b : ℝ) 4 (n : ℝ) = a4 * (n : ℝ) ^ 4 + a3 * (n : ℝ) ^ 3 +
        a2 * (n : ℝ) ^ 2 + a1 * (n : ℝ) ^ 1 + a0 * (n : ℝ) ^ 0 := by
      rw [rawMomentPoly_four]; dsimp only [a4, a3, a2, a1, a0, d, x]; field_simp [hbm1]
    rw [heq]
    refine (abs_add_step (abs_add_step (abs_add_step (abs_add_le _ _)))).trans ?_
    simp only [abs_mul]
    have hp : 0 ≤ ((n : ℝ) + 1) ^ 4 := by positivity
    linarith [mul_le_mul_of_nonneg_left (hn_le 4 le_rfl n) (abs_nonneg a4),
      mul_le_mul_of_nonneg_left (hn_le 3 (by omega) n) (abs_nonneg a3),
      mul_le_mul_of_nonneg_left (hn_le 2 (by omega) n) (abs_nonneg a2),
      mul_le_mul_of_nonneg_left (hn_le 1 (by omega) n) (abs_nonneg a1),
      mul_le_mul_of_nonneg_left (hn_le 0 (by omega) n) (abs_nonneg a0)]
  · let d := (x - 1) ^ 5
    let a5 := 32 / d; let a4 := (80 * x - 80) / d
    let a3 := (280 * x ^ 2 - 720 * x + 440) / (3 * d)
    let a2 := (488 * x ^ 3 - 2352 * x ^ 2 + 3048 * x - 1312) / (9 * d)
    let a1 := (126 * x ^ 4 - 1048 * x ^ 3 + 2352 * x ^ 2 - 2208 * x + 746) / (9 * d)
    let a0 := (195 * x ^ 5 - 3095 * x ^ 4 + 11794 * x ^ 3 - 18726 * x ^ 2 + 13747 * x - 3851) /
      (189 * d)
    refine ⟨|a5| + |a4| + |a3| + |a2| + |a1| + |a0| + 1, by positivity, fun n ↦ ?_⟩
    dsimp only
    have heq : rawMomentPoly (b : ℝ) 5 (n : ℝ) = a5 * (n : ℝ) ^ 5 + a4 * (n : ℝ) ^ 4 +
        a3 * (n : ℝ) ^ 3 + a2 * (n : ℝ) ^ 2 + a1 * (n : ℝ) ^ 1 + a0 * (n : ℝ) ^ 0 := by
      rw [rawMomentPoly_five]; dsimp only [a5, a4, a3, a2, a1, a0, d, x]; field_simp [hbm1]
    rw [heq]
    refine (abs_add_step (abs_add_step (abs_add_step (abs_add_step (abs_add_le _ _))))).trans ?_
    simp only [abs_mul]
    have hp : 0 ≤ ((n : ℝ) + 1) ^ 5 := by positivity
    linarith [mul_le_mul_of_nonneg_left (hn_le 5 le_rfl n) (abs_nonneg a5),
      mul_le_mul_of_nonneg_left (hn_le 4 (by omega) n) (abs_nonneg a4),
      mul_le_mul_of_nonneg_left (hn_le 3 (by omega) n) (abs_nonneg a3),
      mul_le_mul_of_nonneg_left (hn_le 2 (by omega) n) (abs_nonneg a2),
      mul_le_mul_of_nonneg_left (hn_le 1 (by omega) n) (abs_nonneg a1),
      mul_le_mul_of_nonneg_left (hn_le 0 (by omega) n) (abs_nonneg a0)]

/-- Expected `evil-location` asymptotic on `condEvilDigitMeasure`:
`E[X] = 2 / (b - 1) * n + (b - 5) / (3 * (b - 1)) + O(α_b^n)` (`0 < α_b < 1`). -/
theorem theorem3_part_i_digit (b : ℕ) [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |(∫ ω, seqEvilLocReal b n ω ∂(condEvilDigitMeasure b hb n)) -
        (2 / ((b : ℝ) - 1) * (n : ℝ) + ((b : ℝ) - 5) / (3 * ((b : ℝ) - 1)))| ≤ C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, h⟩ := moment_seqEvilLocReal_asymptotic b hb (i := 1) (by omega)
  refine ⟨α, hα0, hα1, C, hC, fun n ↦ ?_⟩
  have h1 := h n
  rw [moment_one, rawMomentPoly_one] at h1
  rwa [show (2 * (n : ℝ) + ((b : ℝ) - 5) / 3) / ((b : ℝ) - 1) =
    2 / ((b : ℝ) - 1) * (n : ℝ) + ((b : ℝ) - 5) / (3 * ((b : ℝ) - 1)) by
      field_simp [sub_one_ne_zero_of_one_lt hb]] at h1

/-- Expected `evil-location` asymptotic on `[1, b)` under `condEvilLebIco1`:
`E[X] = 2 / (b - 1) * n + (b - 5) / (3 * (b - 1)) + O(α_b^n)` (`0 < α_b < 1`). -/
theorem theorem3_part_i_ico1 {b : ℕ} [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |(∫ x, evilLocReal b n x ∂(condEvilLebIco1 b n)) -
        (2 / ((b : ℝ) - 1) * (n : ℝ) + ((b : ℝ) - 5) / (3 * ((b : ℝ) - 1)))| ≤ C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, h⟩ := theorem3_part_i_digit b hb
  exact ⟨α, hα0, hα1, C, hC, fun n ↦ by
    rw [(identDistrib_evilLocReal_ico1 hb n).integral_eq]; exact h n⟩

/-- Expected `evil-location` asymptotic on `[0, 1)` under `condEvilLebIco01`:
`E[X] = 2 / (b - 1) * n + (b - 5) / (3 * (b - 1)) + O(α_b^n)` (`0 < α_b < 1`). -/
theorem theorem3_part_i_ico01 {b : ℕ} [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |(∫ x, evilLocReal b n x ∂(condEvilLebIco01 b n)) -
        (2 / ((b : ℝ) - 1) * (n : ℝ) + ((b : ℝ) - 5) / (3 * ((b : ℝ) - 1)))| ≤ C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, h⟩ := theorem3_part_i_digit b hb
  exact ⟨α, hα0, hα1, C, hC, fun n ↦ by
    rw [(identDistrib_evilLocReal_ico01 hb n).integral_eq]; exact h n⟩

/-- Variance asymptotic of `evil-location` on `condEvilDigitMeasure`:
`Var(X) = 2 * (b + 1) / (3 * (b - 1)^2) * n + (2 * b^2 - 14 * b + 2) / (9 * (b - 1)^2) + O(α_b^n)`.
-/
theorem theorem3_part_ii_digit (b : ℕ) [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) -
        (2 * ((b : ℝ) + 1) / (3 * ((b : ℝ) - 1) ^ 2) * (n : ℝ) +
          (2 * (b : ℝ) ^ 2 - 14 * (b : ℝ) + 2) / (9 * ((b : ℝ) - 1) ^ 2))| ≤ C * α ^ n := by
  have hm1 := approxPoly_moment_digit b hb (i := 1) (by omega)
  have hm2 := approxPoly_moment_digit b hb (i := 2) (by omega)
  obtain ⟨⟨α, hα0, hα1, C, hC, hbound⟩, -⟩ := approxPoly_sub hm2 (approxPoly_pow hm1 2)
  refine ⟨α, hα0, hα1, C, hC, fun n ↦ ?_⟩
  have := isProbabilityMeasure_condEvilDigitMeasure b hb n
  have hn := hbound n; dsimp only at hn
  have hvar : variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) =
      moment (seqEvilLocReal b n) 2 (condEvilDigitMeasure b hb n) -
        moment (seqEvilLocReal b n) 1 (condEvilDigitMeasure b hb n) ^ 2 := by
    rw [← centralMoment_two_eq_variance (measurable_seqEvilLocReal b n).aemeasurable,
      centralMoment_two_eq (memLp_seqEvilLocReal b hb n 2)]
  have hpoly : rawMomentPoly (b : ℝ) 2 (n : ℝ) - rawMomentPoly (b : ℝ) 1 (n : ℝ) ^ 2 =
      2 * ((b : ℝ) + 1) / (3 * ((b : ℝ) - 1) ^ 2) * (n : ℝ) +
        (2 * (b : ℝ) ^ 2 - 14 * (b : ℝ) + 2) / (9 * ((b : ℝ) - 1) ^ 2) := by
    rw [rawMomentPoly_one, rawMomentPoly_two]
    field_simp [sub_one_ne_zero_of_one_lt hb]; ring
  rwa [← hvar, hpoly] at hn

/-- Variance asymptotic of `evil-location` on `[1, b)` under `condEvilLebIco1`. -/
theorem theorem3_part_ii_ico1 {b : ℕ} [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |variance (evilLocReal b n) (condEvilLebIco1 b n) -
        (2 * ((b : ℝ) + 1) / (3 * ((b : ℝ) - 1) ^ 2) * (n : ℝ) +
          (2 * (b : ℝ) ^ 2 - 14 * (b : ℝ) + 2) / (9 * ((b : ℝ) - 1) ^ 2))| ≤ C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, h⟩ := theorem3_part_ii_digit b hb
  exact ⟨α, hα0, hα1, C, hC, fun n ↦ by rw [(variance_evilLocReal_eq_digit hb n).1]; exact h n⟩

/-- Variance asymptotic of `evil-location` on `[0, 1)` under `condEvilLebIco01`. -/
theorem theorem3_part_ii_ico01 {b : ℕ} [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |variance (evilLocReal b n) (condEvilLebIco01 b n) -
        (2 * ((b : ℝ) + 1) / (3 * ((b : ℝ) - 1) ^ 2) * (n : ℝ) +
          (2 * (b : ℝ) ^ 2 - 14 * (b : ℝ) + 2) / (9 * ((b : ℝ) - 1) ^ 2))| ≤ C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, h⟩ := theorem3_part_ii_digit b hb
  exact ⟨α, hα0, hα1, C, hC, fun n ↦ by rw [(variance_evilLocReal_eq_digit hb n).2]; exact h n⟩

/-- Third central moment asymptotic of `evil-location` on `condEvilDigitMeasure`:
`E[(X - μ)^3] = 2 * (b + 1)^2 / (3 * (b - 1)^3) * n
  + 2 * (b + 1) * (11 * b^2 - 95 * b + 11) / (135 * (b - 1)^3) + O(α_b^n)`. -/
theorem theorem3_part_iii_digit (b : ℕ) [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |centralMoment (seqEvilLocReal b n) 3 (condEvilDigitMeasure b hb n) -
        (2 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 3) * (n : ℝ) +
          2 * ((b : ℝ) + 1) * (11 * (b : ℝ) ^ 2 - 95 * (b : ℝ) + 11) /
            (135 * ((b : ℝ) - 1) ^ 3))| ≤ C * α ^ n := by
  have hm1 := approxPoly_moment_digit b hb (i := 1) (by omega)
  have hm2 := approxPoly_moment_digit b hb (i := 2) (by omega)
  have hm3 := approxPoly_moment_digit b hb (i := 3) (by omega)
  obtain ⟨⟨α, hα0, hα1, C, hC, hbound⟩, -⟩ :=
    approxPoly_add (approxPoly_sub hm3 (approxPoly_const_mul 3 (approxPoly_mul hm1 hm2)))
      (approxPoly_const_mul 2 (approxPoly_pow hm1 3))
  refine ⟨α, hα0, hα1, C, hC, fun n ↦ ?_⟩
  have := isProbabilityMeasure_condEvilDigitMeasure b hb n
  have hn := hbound n; dsimp only at hn
  have hc3 := centralMoment_three_eq (memLp_seqEvilLocReal b hb n 3)
  have hpoly : rawMomentPoly (b : ℝ) 3 (n : ℝ) -
      3 * rawMomentPoly (b : ℝ) 1 (n : ℝ) * rawMomentPoly (b : ℝ) 2 (n : ℝ) +
      2 * rawMomentPoly (b : ℝ) 1 (n : ℝ) ^ 3 =
      2 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 3) * (n : ℝ) +
        2 * ((b : ℝ) + 1) * (11 * (b : ℝ) ^ 2 - 95 * (b : ℝ) + 11) /
          (135 * ((b : ℝ) - 1) ^ 3) := by
    rw [rawMomentPoly_one, rawMomentPoly_two, rawMomentPoly_three]
    field_simp [sub_one_ne_zero_of_one_lt hb]; ring
  simp only [← mul_assoc] at hn
  rwa [← hc3, hpoly] at hn

/-- Third central moment asymptotic of `evil-location` on `[1, b)` under `condEvilLebIco1`. -/
theorem theorem3_part_iii_ico1 {b : ℕ} [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |centralMoment (evilLocReal b n) 3 (condEvilLebIco1 b n) -
        (2 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 3) * (n : ℝ) +
          2 * ((b : ℝ) + 1) * (11 * (b : ℝ) ^ 2 - 95 * (b : ℝ) + 11) /
            (135 * ((b : ℝ) - 1) ^ 3))| ≤ C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, h⟩ := theorem3_part_iii_digit b hb
  exact ⟨α, hα0, hα1, C, hC, fun n ↦ by
    rw [(centralMoment_evilLocReal_eq_digit hb n 3).1]; exact h n⟩

/-- Third central moment asymptotic of `evil-location` on `[0, 1)` under `condEvilLebIco01`. -/
theorem theorem3_part_iii_ico01 {b : ℕ} [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |centralMoment (evilLocReal b n) 3 (condEvilLebIco01 b n) -
        (2 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 3) * (n : ℝ) +
          2 * ((b : ℝ) + 1) * (11 * (b : ℝ) ^ 2 - 95 * (b : ℝ) + 11) /
            (135 * ((b : ℝ) - 1) ^ 3))| ≤ C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, h⟩ := theorem3_part_iii_digit b hb
  exact ⟨α, hα0, hα1, C, hC, fun n ↦ by
    rw [(centralMoment_evilLocReal_eq_digit hb n 3).2]; exact h n⟩

/-- Fourth central moment asymptotic of `evil-location` on `condEvilDigitMeasure`:
`E[(X - μ)^4] = 4(b+1)^2/(3(b-1)^4) n^2 + 2(b+1)(13b^2 - 30b + 13)/(15(b-1)^4) n
  + 2(17b^2 - 11b + 17)(b^2 - 10b + 1)/(135(b-1)^4) + O(α_b^n)`. -/
theorem theorem3_part_iv_digit (b : ℕ) [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |centralMoment (seqEvilLocReal b n) 4 (condEvilDigitMeasure b hb n) -
        (4 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) ^ 2 +
          2 * ((b : ℝ) + 1) * (13 * (b : ℝ) ^ 2 - 30 * (b : ℝ) + 13) /
            (15 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) +
          2 * (17 * (b : ℝ) ^ 2 - 11 * (b : ℝ) + 17) * ((b : ℝ) ^ 2 - 10 * (b : ℝ) + 1) /
            (135 * ((b : ℝ) - 1) ^ 4))| ≤ C * α ^ n := by
  have hm1 := approxPoly_moment_digit b hb (i := 1) (by omega)
  have hm2 := approxPoly_moment_digit b hb (i := 2) (by omega)
  have hm3 := approxPoly_moment_digit b hb (i := 3) (by omega)
  have hm4 := approxPoly_moment_digit b hb (i := 4) (by omega)
  obtain ⟨⟨α, hα0, hα1, C, hC, hbound⟩, -⟩ :=
    approxPoly_sub
      (approxPoly_add
        (approxPoly_sub hm4 (approxPoly_const_mul 4 (approxPoly_mul hm1 hm3)))
        (approxPoly_const_mul 6 (approxPoly_mul (approxPoly_pow hm1 2) hm2)))
      (approxPoly_const_mul 3 (approxPoly_pow hm1 4))
  refine ⟨α, hα0, hα1, C, hC, fun n ↦ ?_⟩
  have := isProbabilityMeasure_condEvilDigitMeasure b hb n
  have hn := hbound n; dsimp only at hn
  have hc4 := centralMoment_four_eq (memLp_seqEvilLocReal b hb n 4)
  have hpoly : rawMomentPoly (b : ℝ) 4 (n : ℝ) -
      4 * rawMomentPoly (b : ℝ) 1 (n : ℝ) * rawMomentPoly (b : ℝ) 3 (n : ℝ) +
      6 * rawMomentPoly (b : ℝ) 1 (n : ℝ) ^ 2 * rawMomentPoly (b : ℝ) 2 (n : ℝ) -
      3 * rawMomentPoly (b : ℝ) 1 (n : ℝ) ^ 4 =
      4 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) ^ 2 +
        2 * ((b : ℝ) + 1) * (13 * (b : ℝ) ^ 2 - 30 * (b : ℝ) + 13) /
          (15 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) +
        2 * (17 * (b : ℝ) ^ 2 - 11 * (b : ℝ) + 17) * ((b : ℝ) ^ 2 - 10 * (b : ℝ) + 1) /
          (135 * ((b : ℝ) - 1) ^ 4) := by
    rw [rawMomentPoly_one, rawMomentPoly_two, rawMomentPoly_three, rawMomentPoly_four]
    field_simp [sub_one_ne_zero_of_one_lt hb]; ring
  simp only [← mul_assoc] at hn
  rwa [← hc4, hpoly] at hn

/-- Fourth central moment asymptotic of `evil-location` on `[1, b)` under `condEvilLebIco1`. -/
theorem theorem3_part_iv_ico1 {b : ℕ} [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |centralMoment (evilLocReal b n) 4 (condEvilLebIco1 b n) -
        (4 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) ^ 2 +
          2 * ((b : ℝ) + 1) * (13 * (b : ℝ) ^ 2 - 30 * (b : ℝ) + 13) /
            (15 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) +
          2 * (17 * (b : ℝ) ^ 2 - 11 * (b : ℝ) + 17) * ((b : ℝ) ^ 2 - 10 * (b : ℝ) + 1) /
            (135 * ((b : ℝ) - 1) ^ 4))| ≤ C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, h⟩ := theorem3_part_iv_digit b hb
  exact ⟨α, hα0, hα1, C, hC, fun n ↦ by
    rw [(centralMoment_evilLocReal_eq_digit hb n 4).1]; exact h n⟩

/-- Fourth central moment asymptotic of `evil-location` on `[0, 1)` under `condEvilLebIco01`. -/
theorem theorem3_part_iv_ico01 {b : ℕ} [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |centralMoment (evilLocReal b n) 4 (condEvilLebIco01 b n) -
        (4 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) ^ 2 +
          2 * ((b : ℝ) + 1) * (13 * (b : ℝ) ^ 2 - 30 * (b : ℝ) + 13) /
            (15 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) +
          2 * (17 * (b : ℝ) ^ 2 - 11 * (b : ℝ) + 17) * ((b : ℝ) ^ 2 - 10 * (b : ℝ) + 1) /
            (135 * ((b : ℝ) - 1) ^ 4))| ≤ C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, h⟩ := theorem3_part_iv_digit b hb
  exact ⟨α, hα0, hα1, C, hC, fun n ↦ by
    rw [(centralMoment_evilLocReal_eq_digit hb n 4).2]; exact h n⟩

/-- Fifth central moment asymptotic of `evil-location` on `condEvilDigitMeasure`:
`E[(X - μ)^5] = 40(b+1)^3/(9(b-1)^5) n^2 + 10(31b^2 - 118b + 31)(b+1)^2/(81(b-1)^5) n
  + 2(b+1)(293b^4 - 4291b^3 + 7356b^2 - 4291b + 293)/(1701(b-1)^5) + O(α_b^n)`. -/
theorem theorem3_part_v_digit (b : ℕ) [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |centralMoment (seqEvilLocReal b n) 5 (condEvilDigitMeasure b hb n) -
        (40 * ((b : ℝ) + 1) ^ 3 / (9 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) ^ 2 +
          10 * (31 * (b : ℝ) ^ 2 - 118 * (b : ℝ) + 31) * ((b : ℝ) + 1) ^ 2 /
            (81 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) +
          2 * ((b : ℝ) + 1) *
            (293 * (b : ℝ) ^ 4 - 4291 * (b : ℝ) ^ 3 + 7356 * (b : ℝ) ^ 2 -
              4291 * (b : ℝ) + 293) / (1701 * ((b : ℝ) - 1) ^ 5))| ≤ C * α ^ n := by
  have hm1 := approxPoly_moment_digit b hb (i := 1) (by omega)
  have hm2 := approxPoly_moment_digit b hb (i := 2) (by omega)
  have hm3 := approxPoly_moment_digit b hb (i := 3) (by omega)
  have hm4 := approxPoly_moment_digit b hb (i := 4) (by omega)
  have hm5 := approxPoly_moment_digit b hb (i := 5) (by omega)
  obtain ⟨⟨α, hα0, hα1, C, hC, hbound⟩, -⟩ :=
    approxPoly_add
      (approxPoly_sub
        (approxPoly_add
          (approxPoly_sub hm5 (approxPoly_const_mul 5 (approxPoly_mul hm1 hm4)))
          (approxPoly_const_mul 10 (approxPoly_mul (approxPoly_pow hm1 2) hm3)))
        (approxPoly_const_mul 10 (approxPoly_mul (approxPoly_pow hm1 3) hm2)))
      (approxPoly_const_mul 4 (approxPoly_pow hm1 5))
  refine ⟨α, hα0, hα1, C, hC, fun n ↦ ?_⟩
  have := isProbabilityMeasure_condEvilDigitMeasure b hb n
  have hn := hbound n; dsimp only at hn
  have hc5 := centralMoment_five_eq (memLp_seqEvilLocReal b hb n 5)
  have hpoly : rawMomentPoly (b : ℝ) 5 (n : ℝ) -
      5 * rawMomentPoly (b : ℝ) 1 (n : ℝ) * rawMomentPoly (b : ℝ) 4 (n : ℝ) +
      10 * rawMomentPoly (b : ℝ) 1 (n : ℝ) ^ 2 * rawMomentPoly (b : ℝ) 3 (n : ℝ) -
      10 * rawMomentPoly (b : ℝ) 1 (n : ℝ) ^ 3 * rawMomentPoly (b : ℝ) 2 (n : ℝ) +
      4 * rawMomentPoly (b : ℝ) 1 (n : ℝ) ^ 5 =
      40 * ((b : ℝ) + 1) ^ 3 / (9 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) ^ 2 +
        10 * (31 * (b : ℝ) ^ 2 - 118 * (b : ℝ) + 31) * ((b : ℝ) + 1) ^ 2 /
          (81 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) +
        2 * ((b : ℝ) + 1) *
          (293 * (b : ℝ) ^ 4 - 4291 * (b : ℝ) ^ 3 + 7356 * (b : ℝ) ^ 2 -
            4291 * (b : ℝ) + 293) / (1701 * ((b : ℝ) - 1) ^ 5) := by
    rw [rawMomentPoly_one, rawMomentPoly_two, rawMomentPoly_three, rawMomentPoly_four,
      rawMomentPoly_five]
    field_simp [sub_one_ne_zero_of_one_lt hb]; ring
  simp only [← mul_assoc] at hn
  rwa [← hc5, hpoly] at hn

/-- Fifth central moment asymptotic of `evil-location` on `[1, b)` under `condEvilLebIco1`. -/
theorem theorem3_part_v_ico1 {b : ℕ} [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |centralMoment (evilLocReal b n) 5 (condEvilLebIco1 b n) -
        (40 * ((b : ℝ) + 1) ^ 3 / (9 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) ^ 2 +
          10 * (31 * (b : ℝ) ^ 2 - 118 * (b : ℝ) + 31) * ((b : ℝ) + 1) ^ 2 /
            (81 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) +
          2 * ((b : ℝ) + 1) *
            (293 * (b : ℝ) ^ 4 - 4291 * (b : ℝ) ^ 3 + 7356 * (b : ℝ) ^ 2 -
              4291 * (b : ℝ) + 293) / (1701 * ((b : ℝ) - 1) ^ 5))| ≤ C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, h⟩ := theorem3_part_v_digit b hb
  exact ⟨α, hα0, hα1, C, hC, fun n ↦ by
    rw [(centralMoment_evilLocReal_eq_digit hb n 5).1]; exact h n⟩

/-- Fifth central moment asymptotic of `evil-location` on `[0, 1)` under `condEvilLebIco01`. -/
theorem theorem3_part_v_ico01 {b : ℕ} [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |centralMoment (evilLocReal b n) 5 (condEvilLebIco01 b n) -
        (40 * ((b : ℝ) + 1) ^ 3 / (9 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) ^ 2 +
          10 * (31 * (b : ℝ) ^ 2 - 118 * (b : ℝ) + 31) * ((b : ℝ) + 1) ^ 2 /
            (81 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) +
          2 * ((b : ℝ) + 1) *
            (293 * (b : ℝ) ^ 4 - 4291 * (b : ℝ) ^ 3 + 7356 * (b : ℝ) ^ 2 -
              4291 * (b : ℝ) + 293) / (1701 * ((b : ℝ) - 1) ^ 5))| ≤ C * α ^ n := by
  obtain ⟨α, hα0, hα1, C, hC, h⟩ := theorem3_part_v_digit b hb
  exact ⟨α, hα0, hα1, C, hC, fun n ↦ by
    rw [(centralMoment_evilLocReal_eq_digit hb n 5).2]; exact h n⟩

/-- Unified joint asymptotic theorem on `[1, b)` under `condEvilLebIco1`: for every base `b > 1`,
there exists a single common exponential rate `0 < α_b < 1` simultaneously governing the mean,
variance, and third, fourth, and fifth central moment expansions. -/
theorem theorem3_joint_ico1 {b : ℕ} [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |(∫ x, evilLocReal b n x ∂(condEvilLebIco1 b n)) -
          (2 / ((b : ℝ) - 1) * (n : ℝ) + ((b : ℝ) - 5) / (3 * ((b : ℝ) - 1)))| ≤ C * α ^ n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |variance (evilLocReal b n) (condEvilLebIco1 b n) -
          (2 * ((b : ℝ) + 1) / (3 * ((b : ℝ) - 1) ^ 2) * (n : ℝ) +
            (2 * (b : ℝ) ^ 2 - 14 * (b : ℝ) + 2) / (9 * ((b : ℝ) - 1) ^ 2))| ≤ C * α ^ n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |centralMoment (evilLocReal b n) 3 (condEvilLebIco1 b n) -
          (2 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 3) * (n : ℝ) +
            2 * ((b : ℝ) + 1) * (11 * (b : ℝ) ^ 2 - 95 * (b : ℝ) + 11) /
              (135 * ((b : ℝ) - 1) ^ 3))| ≤ C * α ^ n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |centralMoment (evilLocReal b n) 4 (condEvilLebIco1 b n) -
          (4 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) ^ 2 +
            2 * ((b : ℝ) + 1) * (13 * (b : ℝ) ^ 2 - 30 * (b : ℝ) + 13) /
              (15 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) +
            2 * (17 * (b : ℝ) ^ 2 - 11 * (b : ℝ) + 17) * ((b : ℝ) ^ 2 - 10 * (b : ℝ) + 1) /
              (135 * ((b : ℝ) - 1) ^ 4))| ≤ C * α ^ n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |centralMoment (evilLocReal b n) 5 (condEvilLebIco1 b n) -
          (40 * ((b : ℝ) + 1) ^ 3 / (9 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) ^ 2 +
            10 * (31 * (b : ℝ) ^ 2 - 118 * (b : ℝ) + 31) * ((b : ℝ) + 1) ^ 2 /
              (81 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) +
            2 * ((b : ℝ) + 1) *
              (293 * (b : ℝ) ^ 4 - 4291 * (b : ℝ) ^ 3 + 7356 * (b : ℝ) ^ 2 -
                4291 * (b : ℝ) + 293) / (1701 * ((b : ℝ) - 1) ^ 5))| ≤ C * α ^ n) := by
  obtain ⟨α₁, hα₁0, hα₁1, C₁, hC₁, hb1⟩ := theorem3_part_i_ico1 hb
  obtain ⟨α₂, hα₂0, hα₂1, C₂, hC₂, hb2⟩ := theorem3_part_ii_ico1 hb
  obtain ⟨α₃, hα₃0, hα₃1, C₃, hC₃, hb3⟩ := theorem3_part_iii_ico1 hb
  obtain ⟨α₄, hα₄0, hα₄1, C₄, hC₄, hb4⟩ := theorem3_part_iv_ico1 hb
  obtain ⟨α₅, hα₅0, hα₅1, C₅, hC₅, hb5⟩ := theorem3_part_v_ico1 hb
  let α := max α₁ (max α₂ (max α₃ (max α₄ α₅)))
  have h1le : α₁ ≤ α := le_max_left _ _
  have h2le : α₂ ≤ α := (le_max_left _ _).trans (le_max_right _ _)
  have h3le : α₃ ≤ α := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h4le : α₄ ≤ α :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h5le : α₅ ≤ α :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  refine ⟨α, hα₁0.trans_le h1le,
    max_lt hα₁1 (max_lt hα₂1 (max_lt hα₃1 (max_lt hα₄1 hα₅1))),
    ⟨C₁, hC₁, fun n ↦ (hb1 n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hα₁0.le h1le n) hC₁.le)⟩,
    ⟨C₂, hC₂, fun n ↦ (hb2 n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hα₂0.le h2le n) hC₂.le)⟩,
    ⟨C₃, hC₃, fun n ↦ (hb3 n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hα₃0.le h3le n) hC₃.le)⟩,
    ⟨C₄, hC₄, fun n ↦ (hb4 n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hα₄0.le h4le n) hC₄.le)⟩,
    ⟨C₅, hC₅, fun n ↦ (hb5 n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hα₅0.le h5le n) hC₅.le)⟩⟩

/-- Unified joint asymptotic expansion for `evilLocReal b n` on `[0, 1)` under `condEvilLebIco01`:
there exists a single common exponential rate `0 < α_b < 1` simultaneously governing the mean,
variance, and third, fourth, and fifth central moment expansions. -/
theorem theorem3_joint_ico01 {b : ℕ} [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |(∫ x, evilLocReal b n x ∂(condEvilLebIco01 b n)) -
          (2 / ((b : ℝ) - 1) * (n : ℝ) + ((b : ℝ) - 5) / (3 * ((b : ℝ) - 1)))| ≤ C * α ^ n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |variance (evilLocReal b n) (condEvilLebIco01 b n) -
          (2 * ((b : ℝ) + 1) / (3 * ((b : ℝ) - 1) ^ 2) * (n : ℝ) +
            (2 * (b : ℝ) ^ 2 - 14 * (b : ℝ) + 2) / (9 * ((b : ℝ) - 1) ^ 2))| ≤ C * α ^ n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |centralMoment (evilLocReal b n) 3 (condEvilLebIco01 b n) -
          (2 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 3) * (n : ℝ) +
            2 * ((b : ℝ) + 1) * (11 * (b : ℝ) ^ 2 - 95 * (b : ℝ) + 11) /
              (135 * ((b : ℝ) - 1) ^ 3))| ≤ C * α ^ n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |centralMoment (evilLocReal b n) 4 (condEvilLebIco01 b n) -
          (4 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) ^ 2 +
            2 * ((b : ℝ) + 1) * (13 * (b : ℝ) ^ 2 - 30 * (b : ℝ) + 13) /
              (15 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) +
            2 * (17 * (b : ℝ) ^ 2 - 11 * (b : ℝ) + 17) * ((b : ℝ) ^ 2 - 10 * (b : ℝ) + 1) /
              (135 * ((b : ℝ) - 1) ^ 4))| ≤ C * α ^ n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |centralMoment (evilLocReal b n) 5 (condEvilLebIco01 b n) -
          (40 * ((b : ℝ) + 1) ^ 3 / (9 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) ^ 2 +
            10 * (31 * (b : ℝ) ^ 2 - 118 * (b : ℝ) + 31) * ((b : ℝ) + 1) ^ 2 /
              (81 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) +
            2 * ((b : ℝ) + 1) *
              (293 * (b : ℝ) ^ 4 - 4291 * (b : ℝ) ^ 3 + 7356 * (b : ℝ) ^ 2 -
                4291 * (b : ℝ) + 293) / (1701 * ((b : ℝ) - 1) ^ 5))| ≤ C * α ^ n) := by
  obtain ⟨α, hα0, hα1, ⟨C₁, hC₁, h1⟩, ⟨C₂, hC₂, h2⟩, ⟨C₃, hC₃, h3⟩, ⟨C₄, hC₄, h4⟩,
    ⟨C₅, hC₅, h5⟩⟩ := theorem3_joint_ico1 hb
  refine ⟨α, hα0, hα1, ⟨C₁, hC₁, fun n ↦ ?_⟩, ⟨C₂, hC₂, fun n ↦ ?_⟩, ⟨C₃, hC₃, fun n ↦ ?_⟩,
    ⟨C₄, hC₄, fun n ↦ ?_⟩, ⟨C₅, hC₅, fun n ↦ ?_⟩⟩
  · have hm1 := (moment_evilLocReal_ico1 hb n 1).trans (moment_evilLocReal_ico01 hb n 1).symm
    simp only [moment_one] at hm1
    rw [← hm1]; exact h1 n
  · rw [(variance_evilLocReal_eq_digit hb n).2, ← (variance_evilLocReal_eq_digit hb n).1]
    exact h2 n
  · rw [(centralMoment_evilLocReal_eq_digit hb n 3).2,
      ← (centralMoment_evilLocReal_eq_digit hb n 3).1]
    exact h3 n
  · rw [(centralMoment_evilLocReal_eq_digit hb n 4).2,
      ← (centralMoment_evilLocReal_eq_digit hb n 4).1]
    exact h4 n
  · rw [(centralMoment_evilLocReal_eq_digit hb n 5).2,
      ← (centralMoment_evilLocReal_eq_digit hb n 5).1]
    exact h5 n

/-- Unified joint asymptotic expansion for `seqEvilLocReal b n` under `condEvilDigitMeasure`:
there exists a single common exponential rate `0 < α_b < 1` simultaneously governing the mean,
variance, and third, fourth, and fifth central moment expansions. -/
theorem theorem3_joint_digit (b : ℕ) [NeZero b] (hb : 1 < b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |(∫ ω, seqEvilLocReal b n ω ∂(condEvilDigitMeasure b hb n)) -
          (2 / ((b : ℝ) - 1) * (n : ℝ) + ((b : ℝ) - 5) / (3 * ((b : ℝ) - 1)))| ≤ C * α ^ n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) -
          (2 * ((b : ℝ) + 1) / (3 * ((b : ℝ) - 1) ^ 2) * (n : ℝ) +
            (2 * (b : ℝ) ^ 2 - 14 * (b : ℝ) + 2) / (9 * ((b : ℝ) - 1) ^ 2))| ≤ C * α ^ n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |centralMoment (seqEvilLocReal b n) 3 (condEvilDigitMeasure b hb n) -
          (2 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 3) * (n : ℝ) +
            2 * ((b : ℝ) + 1) * (11 * (b : ℝ) ^ 2 - 95 * (b : ℝ) + 11) /
              (135 * ((b : ℝ) - 1) ^ 3))| ≤ C * α ^ n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |centralMoment (seqEvilLocReal b n) 4 (condEvilDigitMeasure b hb n) -
          (4 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) ^ 2 +
            2 * ((b : ℝ) + 1) * (13 * (b : ℝ) ^ 2 - 30 * (b : ℝ) + 13) /
              (15 * ((b : ℝ) - 1) ^ 4) * (n : ℝ) +
            2 * (17 * (b : ℝ) ^ 2 - 11 * (b : ℝ) + 17) * ((b : ℝ) ^ 2 - 10 * (b : ℝ) + 1) /
              (135 * ((b : ℝ) - 1) ^ 4))| ≤ C * α ^ n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        |centralMoment (seqEvilLocReal b n) 5 (condEvilDigitMeasure b hb n) -
          (40 * ((b : ℝ) + 1) ^ 3 / (9 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) ^ 2 +
            10 * (31 * (b : ℝ) ^ 2 - 118 * (b : ℝ) + 31) * ((b : ℝ) + 1) ^ 2 /
              (81 * ((b : ℝ) - 1) ^ 5) * (n : ℝ) +
            2 * ((b : ℝ) + 1) *
              (293 * (b : ℝ) ^ 4 - 4291 * (b : ℝ) ^ 3 + 7356 * (b : ℝ) ^ 2 -
                4291 * (b : ℝ) + 293) / (1701 * ((b : ℝ) - 1) ^ 5))| ≤ C * α ^ n) := by
  obtain ⟨α, hα0, hα1, ⟨C₁, hC₁, h1⟩, ⟨C₂, hC₂, h2⟩, ⟨C₃, hC₃, h3⟩, ⟨C₄, hC₄, h4⟩,
    ⟨C₅, hC₅, h5⟩⟩ := theorem3_joint_ico1 hb
  refine ⟨α, hα0, hα1, ⟨C₁, hC₁, fun n ↦ ?_⟩, ⟨C₂, hC₂, fun n ↦ ?_⟩, ⟨C₃, hC₃, fun n ↦ ?_⟩,
    ⟨C₄, hC₄, fun n ↦ ?_⟩, ⟨C₅, hC₅, fun n ↦ ?_⟩⟩
  · have hm1' : ∫ ω, seqEvilLocReal b n ω ∂(condEvilDigitMeasure b hb n) =
        ∫ x, evilLocReal b n x ∂(condEvilLebIco1 b n) := by
      have hd := moment_one (seqEvilLocReal b n) (condEvilDigitMeasure b hb n)
      have hi := moment_one (evilLocReal b n) (condEvilLebIco1 b n)
      exact hd.symm.trans ((moment_seqEvilLocReal b hb n 1).trans
        ((moment_evilLocReal_ico1 hb n 1).symm.trans hi))
    rw [hm1']; exact h1 n
  · rw [← (variance_evilLocReal_eq_digit hb n).1]; exact h2 n
  · rw [← (centralMoment_evilLocReal_eq_digit hb n 3).1]; exact h3 n
  · rw [← (centralMoment_evilLocReal_eq_digit hb n 4).1]; exact h4 n
  · rw [← (centralMoment_evilLocReal_eq_digit hb n 5).1]; exact h5 n

/-! ### 4. Asymptotic normality moment limits: skewness `→ 0`, kurtosis `→ 3`, 5th `→ 0` -/

private lemma tendsto_zero_of_abs_le_geom {e : ℕ → ℝ} {α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (he : ∀ n : ℕ, |e n| ≤ C * α ^ n) : Tendsto e atTop (𝓝 0) := by
  have hgeom : Tendsto (fun n : ℕ ↦ C * α ^ n) atTop (𝓝 0) := by
    rw [← mul_zero C]
    exact (tendsto_const_nhds (x := C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1)
  exact squeeze_zero_norm (fun n ↦ by simpa only [Real.norm_eq_abs] using he n) hgeom

private lemma tendsto_linear_div_nat {f : ℕ → ℝ} {A B α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hf : ∀ n : ℕ, |f n - (A * (n : ℝ) + B)| ≤ C * α ^ n) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (𝓝 A) := by
  have he : Tendsto (fun n : ℕ ↦ f n - (A * (n : ℝ) + B)) atTop (𝓝 0) :=
    tendsto_zero_of_abs_le_geom hα0 hα1 hf
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ A + B * (n : ℝ)⁻¹ +
      (f n - (A * (n : ℝ) + B)) * (n : ℝ)⁻¹) atTop (𝓝 A) := by
    have hraw := ((tendsto_const_nhds (x := A)).add ((tendsto_const_nhds (x := B)).mul hinv)).add
      (he.mul hinv)
    rwa [show A + B * 0 + 0 * 0 = A by ring] at hraw
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]; ring

private lemma tendsto_quad_div_nat_sq {f : ℕ → ℝ} {A B D α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hf : ∀ n : ℕ, |f n - (A * (n : ℝ) ^ 2 + B * (n : ℝ) + D)| ≤ C * α ^ n) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ 2) atTop (𝓝 A) := by
  have he : Tendsto (fun n : ℕ ↦ f n - (A * (n : ℝ) ^ 2 + B * (n : ℝ) + D)) atTop (𝓝 0) :=
    tendsto_zero_of_abs_le_geom hα0 hα1 hf
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ A + B * (n : ℝ)⁻¹ + D * ((n : ℝ)⁻¹) ^ 2 +
      (f n - (A * (n : ℝ) ^ 2 + B * (n : ℝ) + D)) * ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 A) := by
    have hraw := (((tendsto_const_nhds (x := A)).add ((tendsto_const_nhds (x := B)).mul hinv)).add
      ((tendsto_const_nhds (x := D)).mul (hinv.pow 2))).add (he.mul (hinv.pow 2))
    rwa [show A + B * 0 + D * 0 ^ 2 + 0 * 0 ^ 2 = A by ring] at hraw
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]; ring

private lemma tendsto_variance_div_nat (b : ℕ) [NeZero b] (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) / (n : ℝ))
      atTop (𝓝 (2 * ((b : ℝ) + 1) / (3 * ((b : ℝ) - 1) ^ 2))) := by
  obtain ⟨α, hα0, hα1, C, _, h⟩ := theorem3_part_ii_digit b hb
  exact tendsto_linear_div_nat hα0 hα1 h

/-- Skewness of `seqEvilLocReal b n` under `condEvilDigitMeasure b hb n` tends to `0` as `n → ∞`.
-/
theorem tendsto_skewness_seqEvilLocReal (b : ℕ) [NeZero b] (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ scaledCentralMoment (seqEvilLocReal b n) 3 (condEvilDigitMeasure b hb n))
      atTop (𝓝 0) := by
  let A : ℝ := 2 * ((b : ℝ) + 1) / (3 * ((b : ℝ) - 1) ^ 2)
  have hA_pos : 0 < A := by
    dsimp only [A]
    exact div_pos (by positivity) (mul_pos (by norm_num)
      (sq_pos_of_ne_zero (sub_one_ne_zero_of_one_lt hb)))
  obtain ⟨α₃, hα₃0, hα₃1, C₃, _, h3⟩ := theorem3_part_iii_digit b hb
  have hnum_lin := tendsto_linear_div_nat hα₃0 hα₃1 h3
  have hsqrt_inv : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hnum : Tendsto (fun n : ℕ ↦
      (centralMoment (seqEvilLocReal b n) 3 (condEvilDigitMeasure b hb n) / (n : ℝ)) *
        Real.sqrt ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
    rw [← mul_zero (2 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 3))]
    exact hnum_lin.mul hsqrt_inv
  have hden : Tendsto (fun n : ℕ ↦
      (Real.sqrt (variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) / (n : ℝ))) ^ 3)
      atTop (𝓝 ((Real.sqrt A) ^ 3)) :=
    ((Real.continuous_sqrt.tendsto A).comp (tendsto_variance_div_nat b hb)).pow 3
  have hden_ne : (Real.sqrt A) ^ 3 ≠ 0 := pow_ne_zero 3 (Real.sqrt_pos.mpr hA_pos).ne'
  have hquot : Tendsto (fun n : ℕ ↦
      ((centralMoment (seqEvilLocReal b n) 3 (condEvilDigitMeasure b hb n) / (n : ℝ)) *
        Real.sqrt ((n : ℝ)⁻¹)) /
      (Real.sqrt (variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) / (n : ℝ))) ^ 3)
      atTop (𝓝 0) := by
    rw [← zero_div ((Real.sqrt A) ^ 3)]
    exact hnum.div hden hden_ne
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [scaledCentralMoment_def, Real.sqrt_inv,
    Real.sqrt_div (variance_nonneg _ _), div_pow]
  have hpow3 : (Real.sqrt (n : ℝ)) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Real.sq_sqrt hn_pos.le]
  rw [hpow3]
  field_simp [hn_pos.ne', hs_pos.ne']

/-- Skewness of `evilLocReal b n` on `[1, b)` under `condEvilLebIco1 b n` tends to `0` as `n → ∞`.
-/
theorem tendsto_skewness_evilLocReal_ico1 {b : ℕ} [NeZero b] (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ scaledCentralMoment (evilLocReal b n) 3 (condEvilLebIco1 b n))
      atTop (𝓝 0) :=
  (tendsto_skewness_seqEvilLocReal b hb).congr fun n ↦
    ((scaledCentralMoment_evilLocReal_eq_digit hb n 3).1).symm

/-- Skewness of `evilLocReal b n` on `[0, 1)` under `condEvilLebIco01 b n` tends to `0` as
`n → ∞`. -/
theorem tendsto_skewness_evilLocReal_ico01 {b : ℕ} [NeZero b] (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ scaledCentralMoment (evilLocReal b n) 3 (condEvilLebIco01 b n))
      atTop (𝓝 0) :=
  (tendsto_skewness_seqEvilLocReal b hb).congr fun n ↦
    ((scaledCentralMoment_evilLocReal_eq_digit hb n 3).2).symm

/-- Kurtosis (scaled central fourth moment) of `seqEvilLocReal b n` under `condEvilDigitMeasure`
tends to `3` as `n → ∞`. -/
theorem tendsto_kurtosis_seqEvilLocReal (b : ℕ) [NeZero b] (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ scaledCentralMoment (seqEvilLocReal b n) 4 (condEvilDigitMeasure b hb n))
      atTop (𝓝 3) := by
  let A : ℝ := 2 * ((b : ℝ) + 1) / (3 * ((b : ℝ) - 1) ^ 2)
  have hA_ne : A ^ 2 ≠ 0 := by
    dsimp only [A]
    exact pow_ne_zero 2 (div_pos (by positivity)
      (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_one_ne_zero_of_one_lt hb)))).ne'
  obtain ⟨α₄, hα₄0, hα₄1, C₄, _, h4⟩ := theorem3_part_iv_digit b hb
  have h4' : ∀ n : ℕ, |centralMoment (seqEvilLocReal b n) 4 (condEvilDigitMeasure b hb n) -
      ((3 * A ^ 2) * (n : ℝ) ^ 2 +
        (2 * ((b : ℝ) + 1) * (13 * (b : ℝ) ^ 2 - 30 * (b : ℝ) + 13) /
          (15 * ((b : ℝ) - 1) ^ 4)) * (n : ℝ) +
        2 * (17 * (b : ℝ) ^ 2 - 11 * (b : ℝ) + 17) * ((b : ℝ) ^ 2 - 10 * (b : ℝ) + 1) /
          (135 * ((b : ℝ) - 1) ^ 4))| ≤ C₄ * α₄ ^ n := fun n ↦ by
    have hlead : 3 * A ^ 2 = 4 * ((b : ℝ) + 1) ^ 2 / (3 * ((b : ℝ) - 1) ^ 4) := by
      dsimp only [A]; field_simp [sub_one_ne_zero_of_one_lt hb]; ring
    rw [hlead]; exact h4 n
  have hnum := tendsto_quad_div_nat_sq hα₄0 hα₄1 h4'
  have hden : Tendsto (fun n : ℕ ↦
      (variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) / (n : ℝ)) ^ 2)
      atTop (𝓝 (A ^ 2)) := (tendsto_variance_div_nat b hb).pow 2
  have hquot : Tendsto (fun n : ℕ ↦
      (centralMoment (seqEvilLocReal b n) 4 (condEvilDigitMeasure b hb n) / (n : ℝ) ^ 2) /
      (variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) / (n : ℝ)) ^ 2)
      atTop (𝓝 3) := by
    rw [show (3 : ℝ) = (3 * A ^ 2) / A ^ 2 from (mul_div_cancel_right₀ 3 hA_ne).symm]
    exact hnum.div hden hA_ne
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [scaledCentralMoment_four_eq, div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hn0)]

/-- Kurtosis (scaled central fourth moment) of `evilLocReal b n` on `[1, b)` under
`condEvilLebIco1` tends to `3` as `n → ∞`. -/
theorem tendsto_kurtosis_evilLocReal_ico1 {b : ℕ} [NeZero b] (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ scaledCentralMoment (evilLocReal b n) 4 (condEvilLebIco1 b n))
      atTop (𝓝 3) :=
  (tendsto_kurtosis_seqEvilLocReal b hb).congr fun n ↦
    ((scaledCentralMoment_evilLocReal_eq_digit hb n 4).1).symm

/-- Kurtosis (scaled central fourth moment) of `evilLocReal b n` on `[0, 1)` under
`condEvilLebIco01` tends to `3` as `n → ∞`. -/
theorem tendsto_kurtosis_evilLocReal_ico01 {b : ℕ} [NeZero b] (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ scaledCentralMoment (evilLocReal b n) 4 (condEvilLebIco01 b n))
      atTop (𝓝 3) :=
  (tendsto_kurtosis_seqEvilLocReal b hb).congr fun n ↦
    ((scaledCentralMoment_evilLocReal_eq_digit hb n 4).2).symm

/-- Pearson kurtosis `E[(X - μ)^4] / Var(X)^2` of `evilLocReal b n` on `[1, b)` tends to `3` as
`n → ∞`. -/
theorem tendsto_centralMoment_four_div_variance_sq_ico1 {b : ℕ} [NeZero b] (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ centralMoment (evilLocReal b n) 4 (condEvilLebIco1 b n) /
      (variance (evilLocReal b n) (condEvilLebIco1 b n)) ^ 2) atTop (𝓝 3) :=
  (tendsto_kurtosis_evilLocReal_ico1 hb).congr fun n ↦
    scaledCentralMoment_four_eq (evilLocReal b n) (condEvilLebIco1 b n)

/-- Scaled central fifth moment of `seqEvilLocReal b n` under `condEvilDigitMeasure` tends to `0`
as `n → ∞`. -/
theorem tendsto_scaledCentralMoment_five_seqEvilLocReal (b : ℕ) [NeZero b] (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ scaledCentralMoment (seqEvilLocReal b n) 5 (condEvilDigitMeasure b hb n))
      atTop (𝓝 0) := by
  let A : ℝ := 2 * ((b : ℝ) + 1) / (3 * ((b : ℝ) - 1) ^ 2)
  have hA_pos : 0 < A := by
    dsimp only [A]
    exact div_pos (by positivity) (mul_pos (by norm_num)
      (sq_pos_of_ne_zero (sub_one_ne_zero_of_one_lt hb)))
  obtain ⟨α₅, hα₅0, hα₅1, C₅, _, h5⟩ := theorem3_part_v_digit b hb
  have hnum_quad := tendsto_quad_div_nat_sq hα₅0 hα₅1 h5
  have hsqrt_inv : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hnum : Tendsto (fun n : ℕ ↦
      (centralMoment (seqEvilLocReal b n) 5 (condEvilDigitMeasure b hb n) / (n : ℝ) ^ 2) *
        Real.sqrt ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
    rw [← mul_zero (40 * ((b : ℝ) + 1) ^ 3 / (9 * ((b : ℝ) - 1) ^ 5))]
    exact hnum_quad.mul hsqrt_inv
  have hden : Tendsto (fun n : ℕ ↦
      (Real.sqrt (variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) / (n : ℝ))) ^ 5)
      atTop (𝓝 ((Real.sqrt A) ^ 5)) :=
    ((Real.continuous_sqrt.tendsto A).comp (tendsto_variance_div_nat b hb)).pow 5
  have hden_ne : (Real.sqrt A) ^ 5 ≠ 0 := pow_ne_zero 5 (Real.sqrt_pos.mpr hA_pos).ne'
  have hquot : Tendsto (fun n : ℕ ↦
      ((centralMoment (seqEvilLocReal b n) 5 (condEvilDigitMeasure b hb n) / (n : ℝ) ^ 2) *
        Real.sqrt ((n : ℝ)⁻¹)) /
      (Real.sqrt (variance (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) / (n : ℝ))) ^ 5)
      atTop (𝓝 0) := by
    rw [← zero_div ((Real.sqrt A) ^ 5)]
    exact hnum.div hden hden_ne
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [scaledCentralMoment_def, Real.sqrt_inv,
    Real.sqrt_div (variance_nonneg _ _), div_pow]
  have hpow5 : (Real.sqrt (n : ℝ)) ^ 5 = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
    rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, pow_add, pow_one, pow_mul, Real.sq_sqrt hn_pos.le]
  rw [hpow5]
  field_simp [hn_pos.ne', hs_pos.ne']

/-- Scaled central fifth moment of `evilLocReal b n` on `[1, b)` under `condEvilLebIco1` tends to
`0` as `n → ∞`. -/
theorem tendsto_scaledCentralMoment_five_evilLocReal_ico1 {b : ℕ} [NeZero b] (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ scaledCentralMoment (evilLocReal b n) 5 (condEvilLebIco1 b n))
      atTop (𝓝 0) :=
  (tendsto_scaledCentralMoment_five_seqEvilLocReal b hb).congr fun n ↦
    ((scaledCentralMoment_evilLocReal_eq_digit hb n 5).1).symm

/-- Scaled central fifth moment of `evilLocReal b n` on `[0, 1)` under `condEvilLebIco01` tends to
`0` as `n → ∞`. -/
theorem tendsto_scaledCentralMoment_five_evilLocReal_ico01 {b : ℕ} [NeZero b] (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ scaledCentralMoment (evilLocReal b n) 5 (condEvilLebIco01 b n))
      atTop (𝓝 0) :=
  (tendsto_scaledCentralMoment_five_seqEvilLocReal b hb).congr fun n ↦
    ((scaledCentralMoment_evilLocReal_eq_digit hb n 5).2).symm

end Papers.arxiv_2510_03940
