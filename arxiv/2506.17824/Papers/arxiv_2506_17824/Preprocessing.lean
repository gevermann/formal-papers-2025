module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Cultice, Md. Saif Hassan Onim,
   Annarita Giani, Himanshu Thapliyal, "Quantum-Hybrid Support Vector Machines for Anomaly
   Detection in Industrial Control Systems", arXiv:2506.17824, https://arxiv.org/abs/2506.17824.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time-Series Moving Average and Z-Score Standardization

Formalizes the data pre-processing transformations from Section IV-A (`main.tex:589-596`,
Equation (3) `\label{std}`) of Cultice, Onim, Giani, and Thapliyal (`arXiv:2506.17824`).

## Main definitions

- `movingAverage`: sliding-window moving average `maₜ = (1 / w) ∑_{i=t-w+1}^{t} xᵢ`
  (`main.tex:590`).
- `sampleMean`, `sampleVariance`, `sampleStd`: empirical sample mean, variance, and standard
  deviation on a finite index set.
- `zScore`: Z-score standardization `x_std = (x - μ) / σ` (Equation (3) `\label{std}`,
  `main.tex:593-596`).

## Main results

- `movingAverage_const`, `movingAverage_le_of_le`, `le_movingAverage_of_le`,
  `movingAverage_succ_sub`: invariance, envelope bounds, linearity, and rolling update law.
- `sampleMean_zScore`: standardized samples have mean `0` (`main.tex:592`).
- `sampleStd_zScore`: non-constant standardized samples have standard deviation `1`
  (`main.tex:592`).
- `sampleStd_pos_iff`: positive standard deviation holds iff the sample is non-constant.
- `zScore_affine`: invariance of Z-score standardization under positive affine rescalings.
-/

namespace Papers.arxiv_2506_17824

public section

section MovingAverage

/-- Sliding-window moving average `maₜ = (1 / w) ∑_{i=t-w+1}^{t} xᵢ` of a real-valued time
series `x : ℤ → ℝ` over a window of length `w` ending at time `t` (`main.tex:590`). -/
noncomputable def movingAverage (x : ℤ → ℝ) (w : ℕ) (t : ℤ) : ℝ :=
  (w : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (t - (w : ℤ) + 1) t, x i

private theorem card_window (w : ℕ) (t : ℤ) :
    (Finset.Icc (t - (w : ℤ) + 1) t).card = w := by
  rw [Int.card_Icc]
  have h : t + 1 - (t - (w : ℤ) + 1) = (w : ℤ) := by omega
  rw [h, Int.toNat_natCast]

/-- Specialization of the moving average to a two-sample window `w = 2`. -/
theorem movingAverage_two (x : ℤ → ℝ) (t : ℤ) :
    movingAverage x 2 t = (x (t - 1) + x t) / 2 := by
  unfold movingAverage
  have hIcc : Finset.Icc (t - (2 : ℕ) + 1) t = {t - 1, t} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIcc, Finset.sum_pair (by omega)]
  norm_num
  ring

/-- Constant time series are preserved by the moving average for any positive window length. -/
theorem movingAverage_const (c : ℝ) {w : ℕ} (hw : 0 < w) (t : ℤ) :
    movingAverage (fun _ ↦ c) w t = c := by
  unfold movingAverage
  rw [Finset.sum_const, card_window, nsmul_eq_mul]
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hw)
  field_simp [hw0]

/-- Additivity of the moving average. -/
theorem movingAverage_add (x y : ℤ → ℝ) (w : ℕ) (t : ℤ) :
    movingAverage (fun i ↦ x i + y i) w t = movingAverage x w t + movingAverage y w t := by
  unfold movingAverage
  rw [Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of the moving average. -/
theorem movingAverage_smul (c : ℝ) (x : ℤ → ℝ) (w : ℕ) (t : ℤ) :
    movingAverage (fun i ↦ c * x i) w t = c * movingAverage x w t := by
  unfold movingAverage
  rw [← Finset.mul_sum]
  ring

/-- Upper envelope preservation for the moving average. -/
theorem movingAverage_le_of_le {x : ℤ → ℝ} {w : ℕ} (hw : 0 < w) {t : ℤ} {M : ℝ}
    (hM : ∀ i ∈ Finset.Icc (t - (w : ℤ) + 1) t, x i ≤ M) :
    movingAverage x w t ≤ M := by
  have hw0 : (0 : ℝ) ≤ (w : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg w)
  calc movingAverage x w t
      ≤ (w : ℝ)⁻¹ * ∑ _i ∈ Finset.Icc (t - (w : ℤ) + 1) t, M := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hM) hw0
    _ = M := movingAverage_const M hw t

/-- Lower envelope preservation for the moving average. -/
theorem le_movingAverage_of_le {x : ℤ → ℝ} {w : ℕ} (hw : 0 < w) {t : ℤ} {m : ℝ}
    (hm : ∀ i ∈ Finset.Icc (t - (w : ℤ) + 1) t, m ≤ x i) :
    m ≤ movingAverage x w t := by
  have hw0 : (0 : ℝ) ≤ (w : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg w)
  calc m = (w : ℝ)⁻¹ * ∑ _i ∈ Finset.Icc (t - (w : ℤ) + 1) t, m :=
        (movingAverage_const m hw t).symm
    _ ≤ movingAverage x w t := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hm) hw0

/-- Rolling update identity for consecutive moving-average windows of length `w > 0`:
`w * (ma_{t+1} - ma_t) = x_{t+1} - x_{t-w+1}`. -/
theorem movingAverage_succ_sub (x : ℤ → ℝ) {w : ℕ} (hw : 0 < w) (t : ℤ) :
    (w : ℝ) * (movingAverage x w (t + 1) - movingAverage x w t) =
      x (t + 1) - x (t - (w : ℤ) + 1) := by
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hw)
  unfold movingAverage
  rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
  have hle : t - (w : ℤ) + 1 ≤ t := by omega
  have h1 :
      Finset.Icc (t + 1 - (w : ℤ) + 1) (t + 1) =
        insert (t + 1) (Finset.Icc (t - (w : ℤ) + 2) t) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2 :
      Finset.Icc (t - (w : ℤ) + 1) t =
        insert (t - (w : ℤ) + 1) (Finset.Icc (t - (w : ℤ) + 2) t) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot1 : t + 1 ∉ Finset.Icc (t - (w : ℤ) + 2) t := by
    simp only [Finset.mem_Icc]
    omega
  have hnot2 : t - (w : ℤ) + 1 ∉ Finset.Icc (t - (w : ℤ) + 2) t := by
    simp only [Finset.mem_Icc]
    omega
  rw [h1, h2, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
  ring

end MovingAverage

section ZScore

variable {ι : Type*} [Fintype ι]

/-- Empirical sample mean `μ = (1 / n) ∑ᵢ xᵢ` (`main.tex:592`). -/
noncomputable def sampleMean (x : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i

/-- Empirical sample variance `σ² = (1 / n) ∑ᵢ (xᵢ - μ)²` (`main.tex:592`). -/
noncomputable def sampleVariance (x : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, (x i - sampleMean x) ^ 2

/-- Empirical sample standard deviation `σ = √(sampleVariance x)` (`main.tex:592`). -/
noncomputable def sampleStd (x : ι → ℝ) : ℝ :=
  Real.sqrt (sampleVariance x)

/-- Z-score standardization `x_std = (x - μ) / σ` (Equation (3) `\label{std}`,
`main.tex:593-596`). -/
noncomputable def zScore (x : ι → ℝ) (i : ι) : ℝ :=
  (x i - sampleMean x) / sampleStd x

/-- Sample variance is always nonnegative. -/
theorem sampleVariance_nonneg (x : ι → ℝ) : 0 ≤ sampleVariance x := by
  unfold sampleVariance
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Sample standard deviation is always nonnegative. -/
theorem sampleStd_nonneg (x : ι → ℝ) : 0 ≤ sampleStd x :=
  Real.sqrt_nonneg _

/-- Squaring `sampleStd` recovers `sampleVariance`. -/
@[simp]
theorem sampleStd_sq (x : ι → ℝ) : sampleStd x ^ 2 = sampleVariance x :=
  Real.sq_sqrt (sampleVariance_nonneg x)

/-- On a nonempty finite index set, the sample variance vanishes iff all observations are equal. -/
theorem sampleVariance_eq_zero_iff [Nonempty ι] (x : ι → ℝ) :
    sampleVariance x = 0 ↔ ∀ i j, x i = x j := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv : (Fintype.card ι : ℝ)⁻¹ ≠ 0 := inv_ne_zero hcard
  constructor
  · intro h i j
    unfold sampleVariance at h
    have hsum : ∑ k : ι, (x k - sampleMean x) ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left hinv
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (x k - sampleMean x)).mp hsum
    have hi : x i - sampleMean x = 0 := sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    have hj : x j - sampleMean x = 0 := sq_eq_zero_iff.mp (hall j (Finset.mem_univ j))
    linarith
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hmean : sampleMean x = x i₀ := by
      unfold sampleMean
      have hconst : ∑ k : ι, x k = ∑ _k : ι, x i₀ :=
        Finset.sum_congr rfl fun k _ ↦ h k i₀
      rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard]
    unfold sampleVariance
    have hzero : ∑ k : ι, (x k - sampleMean x) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hmean, h k i₀, sub_self, zero_pow two_ne_zero]
    rw [hzero, mul_zero]

/-- On a nonempty finite index set, `sampleStd x > 0` iff the sample is non-constant. -/
theorem sampleStd_pos_iff [Nonempty ι] (x : ι → ℝ) :
    0 < sampleStd x ↔ ∃ i j, x i ≠ x j := by
  unfold sampleStd
  rw [Real.sqrt_pos, lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩
    by_contra h
    push Not at h
    exact hne ((sampleVariance_eq_zero_iff x).mpr h).symm
  · intro h
    refine ⟨sampleVariance_nonneg x, fun h0 ↦ ?_⟩
    obtain ⟨i, j, hij⟩ := h
    exact hij ((sampleVariance_eq_zero_iff x).mp h0.symm i j)

/-- Z-score standardization moves the empirical mean to `0` (`main.tex:592`). -/
theorem sampleMean_zScore [Nonempty ι] (x : ι → ℝ) :
    sampleMean (zScore x) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold sampleMean zScore
  rw [← Finset.sum_div]
  have hsum : ∑ i : ι, (x i - sampleMean x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold sampleMean
    field_simp [hcard]
    ring
  rw [hsum, zero_div, mul_zero]

/-- Z-score standardization scales the empirical variance of a non-constant sample to `1`. -/
theorem sampleVariance_zScore [Nonempty ι] {x : ι → ℝ} (hσ : 0 < sampleStd x) :
    sampleVariance (zScore x) = 1 := by
  have hσ0 : sampleStd x ≠ 0 := ne_of_gt hσ
  have hvar : sampleVariance x ≠ 0 := by
    rw [← sampleStd_sq]
    exact pow_ne_zero 2 hσ0
  unfold sampleVariance
  simp_rw [sampleMean_zScore, sub_zero, zScore, div_pow, ← Finset.sum_div]
  rw [mul_div_assoc', show (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (x i - sampleMean x) ^ 2 =
    sampleVariance x from rfl, sampleStd_sq, div_self hvar]

/-- Z-score standardization moves the empirical standard deviation to `1` (`main.tex:592`). -/
theorem sampleStd_zScore [Nonempty ι] {x : ι → ℝ} (hσ : 0 < sampleStd x) :
    sampleStd (zScore x) = 1 := by
  unfold sampleStd
  rw [sampleVariance_zScore hσ, Real.sqrt_one]

/-- Sample mean transforms affinely under `x ↦ a * x + b`. -/
theorem sampleMean_affine [Nonempty ι] (x : ι → ℝ) (a b : ℝ) :
    sampleMean (fun i ↦ a * x i + b) = a * sampleMean x + b := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold sampleMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- Sample standard deviation scales linearly under `x ↦ a * x + b` for `a ≥ 0`. -/
theorem sampleStd_affine [Nonempty ι] (x : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    sampleStd (fun i ↦ a * x i + b) = a * sampleStd x := by
  unfold sampleStd sampleVariance
  have hsum :
      ∑ i : ι, (a * x i + b - sampleMean (fun j ↦ a * x j + b)) ^ 2 =
        a ^ 2 * ∑ i : ι, (x i - sampleMean x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sampleMean_affine]
    ring
  rw [hsum, show (Fintype.card ι : ℝ)⁻¹ * (a ^ 2 * ∑ i : ι, (x i - sampleMean x) ^ 2) =
    a ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (x i - sampleMean x) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- Z-score standardization is invariant under any positive affine rescaling `x ↦ a * x + b`
(`a > 0`), equalizing disparate physical sensor units (`main.tex:592`). -/
theorem zScore_affine [Nonempty ι] (x : ι → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    zScore (fun i ↦ a * x i + b) = zScore x := by
  ext i
  unfold zScore
  rw [sampleMean_affine, sampleStd_affine x (le_of_lt ha) b]
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hnum : a * x i + b - (a * sampleMean x + b) = a * (x i - sampleMean x) := by ring
  rw [hnum, mul_div_mul_left _ _ ha0]

end ZScore

end

end Papers.arxiv_2506_17824
