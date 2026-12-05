module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Difeng Cai, Paulina Sepúlveda,
   "Data-Driven Self-Supervised Learning for the Discovery of Solution Singularity for Partial
   Differential Equations", arXiv:2506.23344 (v1), https://arxiv.org/abs/2506.23344v1. Original
   paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23344.ProbabilisticMLE
public import PaperLib.Statistics.Nonparametric.DensityFiltering

/-!
# Self-Supervised Filtering, Batch Weighting, and Outlier-Robust Singularity Discovery

Formalizes Section 4, Silverman's bandwidth rule, and the Type II variance schedules of Difeng Cai
and Paulina Sepúlveda, *Data-Driven Self-Supervised Learning for the Discovery of Solution
Singularity for Partial Differential Equations* (`arXiv:2506.23344v1`), proved under standard Lean
axioms:
1. **Type II batch variance schedules and label-corruption suppression**:
   exponentially decaying batch standard deviations `expBatchStd b R i`, specializations
   `constBatchStd`, `expTwoBatchStd`, and `expFourBatchStd` matching `\eqref{eq:weights}`,
   monotonic growth of Type II weights `1 / (2 * σ_i ^ 2)`, and strict coarse-batch corruption
   suppression inequalities.
2. **Pretext filtering via KDE and `k`-nearest neighbors**:
   `paperKdeFilter`, `paperKdeSilvermanFilter` (with Silverman's normal-reference bandwidth rule),
   and `paperKnnFilter`, subset inclusion, guaranteed nonemptiness, threshold antitonicity in `γ`,
   and equivalence between self-included and self-excluded `k`NN distance sums.
3. **Full self-supervised learning algorithm, outlier recovery, and non-robust AMR pathology**:
   unit-sphere minimizer sets `sslType1KdeMinimizers`, `sslType1KnnMinimizers`,
   `sslType2TailMinimizers`, and `sslType2AllMinimizers`, agreement under initial-batch inclusion,
   existence of global minimizers, exact outlier-rejection recovery
   (`ssl_outlier_rejection_exact_recovery`), and the planar triple witness for non-robust AMR
   clustering (`nonrobust_amr_spurious_cluster_pathology`).

## Source correspondence

Anchored to `draft.tex` (`arXiv:2506.23344v1`):
* Section 4.1 (, lines 403–421) and `\eqref{eq:weights}` (lines 687–691):
  `expBatchStd`, `constBatchStd`, `expTwoBatchStd`, `expFourBatchStd`, and
  `type2Loss_expFour_lt_expTwo_lt_const_of_corrupted`.
* Section 4.2 (, lines 428–569, Algorithms 2 and 3 ,
  ) and Silverman's rule (line 639): `paperKdeFilter`, `paperKdeSilvermanFilter`,
  `paperKnnFilter`, nonemptiness, threshold antitonicity, and `k`NN convention equivalence.
* Section 4.3 (, lines 573–615, Algorithm 4  and Remark 4.1
  ): `sslType1KdeMinimizers`, `sslType1KnnMinimizers`, `sslType2TailMinimizers`,
  `sslType2AllMinimizers`, `ssl_outlier_rejection_exact_recovery`, and
  `nonrobust_amr_spurious_cluster_pathology`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace
open Function ProbabilityTheory

namespace Papers.arxiv_2506_23344

/-! ### Type II Batch Variance Schedules and Label-Corruption Suppression -/

section BatchSchedules

/-- Exponentially decaying batch standard-deviation schedule
`σ_i = (1 / √2) * b ^ (R - i)` for `i ∈ {0, ..., R}`. -/
noncomputable def expBatchStd (b : ℝ) (R : ℕ) (i : Fin (R + 1)) : ℝ :=
  (1 / Real.sqrt 2) * b ^ (R - i.val)
theorem expBatchStd_def (b : ℝ) (R : ℕ) (i : Fin (R + 1)) :
    expBatchStd b R i = (1 / Real.sqrt 2) * b ^ (R - i.val) := by unfold expBatchStd; rfl
@[simp, grind =] theorem expBatchStd_apply (b : ℝ) (R : ℕ) (i : Fin (R + 1)) :
    expBatchStd b R i = (Real.sqrt 2)⁻¹ * b ^ (R - i.val) := by rw [expBatchStd_def, one_div]

/-- Variance formula `(expBatchStd b R i) ^ 2 = (1 / 2) * b ^ (2 * (R - i))`. -/
theorem expBatchStd_sq (b : ℝ) (R : ℕ) (i : Fin (R + 1)) :
    (expBatchStd b R i) ^ 2 = (1 / 2 : ℝ) * b ^ (2 * (R - i.val)) := by
  rw [expBatchStd_def, mul_pow, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← pow_mul, mul_comm (R - i.val) 2]

/-- Constant batch standard-deviation schedule `σ_i = 1`. -/
def constBatchStd (R : ℕ) (i : Fin (R + 1)) : ℝ :=
  let _ := i
  1
theorem constBatchStd_def (R : ℕ) (i : Fin (R + 1)) : constBatchStd R i = 1 := by
  unfold constBatchStd; rfl
@[simp, grind =] theorem constBatchStd_apply (R : ℕ) (i : Fin (R + 1)) :
    constBatchStd R i = 1 := by unfold constBatchStd; rfl
/-- Constant batch variance `σ_i ^ 2 = 1`. -/
theorem constBatchStd_sq (R : ℕ) (i : Fin (R + 1)) : (constBatchStd R i) ^ 2 = 1 := by simp

/-- Exponential base-`2` batch standard-deviation schedule `σ_i = (1 / √2) * 2 ^ (R - i)`. -/
noncomputable def expTwoBatchStd (R : ℕ) (i : Fin (R + 1)) : ℝ := expBatchStd 2 R i
theorem expTwoBatchStd_def (R : ℕ) (i : Fin (R + 1)) :
    expTwoBatchStd R i = expBatchStd 2 R i := by unfold expTwoBatchStd; rfl
@[simp, grind =] theorem expTwoBatchStd_apply (R : ℕ) (i : Fin (R + 1)) :
    expTwoBatchStd R i = (Real.sqrt 2)⁻¹ * (2 : ℝ) ^ (R - i.val) := by
  rw [expTwoBatchStd_def, expBatchStd_apply]
/-- Exponential base-`2` batch variance `σ_i ^ 2 = (1 / 2) * 2 ^ (2 * (R - i))`. -/
theorem expTwoBatchStd_sq (R : ℕ) (i : Fin (R + 1)) :
    (expTwoBatchStd R i) ^ 2 = (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * (R - i.val)) := by
  rw [expTwoBatchStd_def, expBatchStd_sq]

/-- Exponential base-`4` batch standard-deviation schedule `σ_i = (1 / √2) * 4 ^ (R - i)`. -/
noncomputable def expFourBatchStd (R : ℕ) (i : Fin (R + 1)) : ℝ := expBatchStd 4 R i
theorem expFourBatchStd_def (R : ℕ) (i : Fin (R + 1)) :
    expFourBatchStd R i = expBatchStd 4 R i := by unfold expFourBatchStd; rfl
@[simp, grind =] theorem expFourBatchStd_apply (R : ℕ) (i : Fin (R + 1)) :
    expFourBatchStd R i = (Real.sqrt 2)⁻¹ * (4 : ℝ) ^ (R - i.val) := by
  rw [expFourBatchStd_def, expBatchStd_apply]
/-- Exponential base-`4` batch variance `σ_i ^ 2 = (1 / 2) * 4 ^ (2 * (R - i))`. -/
theorem expFourBatchStd_sq (R : ℕ) (i : Fin (R + 1)) :
    (expFourBatchStd R i) ^ 2 = (1 / 2 : ℝ) * (4 : ℝ) ^ (2 * (R - i.val)) := by
  rw [expFourBatchStd_def, expBatchStd_sq]

/-- Strict positivity of `expBatchStd b R i` for `0 < b`. -/
theorem expBatchStd_pos {b : ℝ} (hb : 0 < b) (R : ℕ) (i : Fin (R + 1)) :
    0 < expBatchStd b R i := by rw [expBatchStd_def]; positivity

/-- Nonvanishing of `expBatchStd b R i` for `0 < b`. -/
theorem expBatchStd_ne_zero {b : ℝ} (hb : 0 < b) (R : ℕ) (i : Fin (R + 1)) :
    expBatchStd b R i ≠ 0 := (expBatchStd_pos hb R i).ne'
/-- Nonvanishing of `constBatchStd R i`. -/
theorem constBatchStd_ne_zero (R : ℕ) (i : Fin (R + 1)) : constBatchStd R i ≠ 0 := by simp
/-- Nonvanishing of `expTwoBatchStd R i`. -/
theorem expTwoBatchStd_ne_zero (R : ℕ) (i : Fin (R + 1)) : expTwoBatchStd R i ≠ 0 := by
  rw [expTwoBatchStd_def]; exact expBatchStd_ne_zero zero_lt_two R i
/-- Nonvanishing of `expFourBatchStd R i`. -/
theorem expFourBatchStd_ne_zero (R : ℕ) (i : Fin (R + 1)) : expFourBatchStd R i ≠ 0 := by
  rw [expFourBatchStd_def]; exact expBatchStd_ne_zero (by norm_num) R i

/-- Strict decrease of `(expBatchStd b R i) ^ 2` in the batch index `i` whenever `1 < b`. -/
theorem expBatchStd_sq_strictAnti {b : ℝ} (hb : 1 < b) (R : ℕ) :
    StrictAnti fun i : Fin (R + 1) ↦ (expBatchStd b R i) ^ 2 := by
  intro i j hij; dsimp only; rw [expBatchStd_sq, expBatchStd_sq]
  have hi : i.val ≤ R := Nat.lt_succ_iff.mp i.isLt
  have hj : j.val ≤ R := Nat.lt_succ_iff.mp j.isLt
  have hij' : i.val < j.val := hij
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hb (by omega)) (by norm_num)

/-- Exact exponential expression for the Type II loss weight `1 / (2 * (expBatchStd b R i) ^ 2)`. -/
theorem expBatchWeight_eq (b : ℝ) (R : ℕ) (i : Fin (R + 1)) :
    1 / (2 * (expBatchStd b R i) ^ 2) = ((b ^ 2)⁻¹) ^ (R - i.val) := by
  rw [expBatchStd_sq, show 2 * ((1 / 2 : ℝ) * b ^ (2 * (R - i.val))) =
    (b ^ 2) ^ (R - i.val) by rw [pow_mul]; ring, one_div, inv_pow]

/-- Strict exponential growth of the Type II loss weight `1 / (2 * (expBatchStd b R i) ^ 2)` in
the batch index `i` whenever `1 < b`. -/
theorem expBatchWeight_strictMono {b : ℝ} (hb : 1 < b) (R : ℕ) :
    StrictMono fun i : Fin (R + 1) ↦ 1 / (2 * (expBatchStd b R i) ^ 2) := by
  intro i j hij; dsimp only
  have hpos : 0 < 2 * (expBatchStd b R j) ^ 2 :=
    mul_pos two_pos (sq_pos_of_pos (expBatchStd_pos (zero_lt_one.trans hb) R j))
  rw [one_div, one_div]
  exact inv_strictAnti₀ hpos (mul_lt_mul_of_pos_left (expBatchStd_sq_strictAnti hb R hij) two_pos)

/-- Type II batch weights for `constBatchStd`, `expTwoBatchStd`, and `expFourBatchStd`. -/
theorem batchWeight_specializations (R : ℕ) (i : Fin (R + 1)) :
    1 / (2 * (constBatchStd R i) ^ 2) = 1 / 2 ∧
      1 / (2 * (expTwoBatchStd R i) ^ 2) = (1 / 4 : ℝ) ^ (R - i.val) ∧
      1 / (2 * (expFourBatchStd R i) ^ 2) = (1 / 16 : ℝ) ^ (R - i.val) := by
  refine ⟨by rw [constBatchStd_sq]; norm_num, ?_, ?_⟩
  · rw [expTwoBatchStd_def, expBatchWeight_eq]; norm_num
  · rw [expFourBatchStd_def, expBatchWeight_eq]; norm_num

private lemma type2Loss_eq_sum_weight_mul {d k R : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (σ : Fin (R + 1) → ℝ)
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin k)) :
    type2Loss φ σ batches c =
      ∑ i : Fin (R + 1), (1 / (2 * (σ i) ^ 2)) * ∑ x ∈ batches i, detectionFun φ c x ^ 2 := by
  rw [type2Loss_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma batch_sum_sq_eq_zero_of_subset_singularitySet {d k : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {X : Finset (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin k)}
    (hX : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ singularitySet Ω (detectionFun φ c)) :
    ∑ x ∈ X, detectionFun φ c x ^ 2 = 0 :=
  Finset.sum_eq_zero fun x hx ↦ by simp [(mem_singularitySet_iff.mp (hX hx)).2]

/-- Quantitative suppression of coarse-batch label corruption: when `batches (Fin.last R)` lies
on `singularitySet Ω (detectionFun φ c)`, `expFourBatchStd` suppresses `type2Loss` by at least
`1 / 4` relative to `expTwoBatchStd`, which suppresses it by at least `1 / 2` relative to
`constBatchStd`. -/
theorem type2Loss_suppression_factors_of_last_subset {d k R : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin k)}
    (hlast : (batches (Fin.last R) : Set (EuclideanSpace ℝ (Fin d))) ⊆
      singularitySet Ω (detectionFun φ c)) :
    type2Loss φ (expFourBatchStd R) batches c ≤
        (1 / 4 : ℝ) * type2Loss φ (expTwoBatchStd R) batches c ∧
      type2Loss φ (expTwoBatchStd R) batches c ≤
        (1 / 2 : ℝ) * type2Loss φ (constBatchStd R) batches c := by
  have hlast_zero : ∑ x ∈ batches (Fin.last R), detectionFun φ c x ^ 2 = 0 :=
    batch_sum_sq_eq_zero_of_subset_singularitySet φ Ω hlast
  rw [type2Loss_eq_sum_weight_mul, type2Loss_eq_sum_weight_mul, type2Loss_eq_sum_weight_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · rcases eq_or_ne i (Fin.last R) with rfl | hne
    · simp [hlast_zero]
    · have hm : 1 ≤ R - i.val := by
        have hlt : i.val < R :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (Fin.val_ne_of_ne hne)
        omega
      rcases batchWeight_specializations R i with ⟨_, hw2, hw4⟩
      rw [hw4, hw2, ← mul_assoc]
      have hpow : (1 / 16 : ℝ) ^ (R - i.val) ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (R - i.val) := by
        have h16 : (1 / 16 : ℝ) ^ (R - i.val) =
            (1 / 4 : ℝ) ^ (R - i.val) * (1 / 4 : ℝ) ^ (R - i.val) := by rw [← mul_pow]; norm_num
        rw [h16, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_eq (pow_one _))
          (by positivity)
      exact mul_le_mul_of_nonneg_right hpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rcases eq_or_ne i (Fin.last R) with rfl | hne
    · simp [hlast_zero]
    · have hm : 1 ≤ R - i.val := by
        have hlt : i.val < R :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (Fin.val_ne_of_ne hne)
        omega
      rcases batchWeight_specializations R i with ⟨hw1, hw2, _⟩
      rw [hw2, hw1, ← mul_assoc]
      have hpow : (1 / 4 : ℝ) ^ (R - i.val) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans (by norm_num)
      exact mul_le_mul_of_nonneg_right hpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Strict coarse-batch corruption suppression: when `batches (Fin.last R)` lies on
`singularitySet Ω (detectionFun φ c)` and at least one coarse batch `i` (`i.val < R`) carries
label corruption (`detectionFun φ c x ≠ 0`), `type2Loss` under `expFourBatchStd` is strictly
smaller than under `expTwoBatchStd`, which is strictly smaller than under `constBatchStd`. -/
theorem type2Loss_expFour_lt_expTwo_lt_const_of_corrupted {d k R : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin k)}
    (hlast : (batches (Fin.last R) : Set (EuclideanSpace ℝ (Fin d))) ⊆
      singularitySet Ω (detectionFun φ c))
    (hcorrupt : ∃ i : Fin (R + 1), i.val < R ∧ ∃ x ∈ batches i, detectionFun φ c x ≠ 0) :
    type2Loss φ (expFourBatchStd R) batches c < type2Loss φ (expTwoBatchStd R) batches c ∧
      type2Loss φ (expTwoBatchStd R) batches c < type2Loss φ (constBatchStd R) batches c := by
  obtain ⟨i₀, _, x₀, hx₀, hfx₀⟩ := hcorrupt
  obtain ⟨h42, h21⟩ := type2Loss_suppression_factors_of_last_subset φ Ω hlast
  have hL2_pos : 0 < type2Loss φ (expTwoBatchStd R) batches c := by
    rw [type2Loss_def]
    refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨x₀, hx₀, ?_⟩⟩
    rw [expTwoBatchStd_def]
    exact div_pos (sq_pos_of_ne_zero hfx₀)
      (mul_pos two_pos (sq_pos_of_pos (expBatchStd_pos zero_lt_two R i₀)))
  have hL1_pos : 0 < type2Loss φ (constBatchStd R) batches c := by linarith
  exact ⟨by linarith, by linarith⟩

end BatchSchedules

/-! ### Pretext Filtering via Kernel Density Estimation and `k`-Nearest Neighbors -/

section PretextFiltering

variable {d : ℕ}

/-- Relative-mode kernel density estimation (KDE) filter on `EuclideanSpace ℝ (Fin d)` using
`stdGaussianDensityKernel d`, bandwidth `h`, and relative threshold `γ`. -/
noncomputable def paperKdeFilter (h γ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  kdeFilteredSet (stdGaussianDensityKernel d) h γ X
theorem paperKdeFilter_def (h γ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    paperKdeFilter h γ X = kdeFilteredSet (stdGaussianDensityKernel d) h γ X := by
  unfold paperKdeFilter; rfl
@[simp, grind =] theorem mem_paperKdeFilter_iff {h γ : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ paperKdeFilter h γ X ↔
      x ∈ X ∧ γ * maxSampleDensity (multivariateKDE (stdGaussianDensityKernel d) h X) X <
        multivariateKDE (stdGaussianDensityKernel d) h X x := by
  rw [paperKdeFilter_def, mem_kdeFilteredSet_iff]

/-- Silverman's normal-reference bandwidth rule `h = (1/4 * |X| * (d + 2)) ^ (-1 / (d + 4))`. -/
theorem paperSilvermanBandwidth_eq (d : ℕ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    silvermanBandwidth d X.card =
      ((1 / 4 : ℝ) * (X.card : ℝ) * ((d : ℝ) + 2)) ^ (-(1 : ℝ) / ((d : ℝ) + 4)) := rfl

/-- Relative-mode KDE filter with Silverman's normal-reference bandwidth rule. -/
noncomputable def paperKdeSilvermanFilter (γ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  paperKdeFilter (silvermanBandwidth d X.card) γ X
theorem paperKdeSilvermanFilter_def (γ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    paperKdeSilvermanFilter γ X = paperKdeFilter (silvermanBandwidth d X.card) γ X := by
  unfold paperKdeSilvermanFilter; rfl
@[simp, grind =] theorem mem_paperKdeSilvermanFilter_iff {γ : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ paperKdeSilvermanFilter γ X ↔
      x ∈ paperKdeFilter (silvermanBandwidth d X.card) γ X := by
  rw [paperKdeSilvermanFilter_def]

/-- Relative-minimum `k`-nearest-neighbor (`k`NN) filter on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def paperKnnFilter (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) (γ : ℝ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  knnFilteredSet X k γ
theorem paperKnnFilter_def (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) (γ : ℝ) :
    paperKnnFilter X k γ = knnFilteredSet X k γ := by unfold paperKnnFilter; rfl
@[simp, grind =] theorem mem_paperKnnFilter_iff {X : Finset (EuclideanSpace ℝ (Fin d))}
    {k : ℕ} {γ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ paperKnnFilter X k γ ↔
      x ∈ X ∧ knnClusterEnergy X k x < minKnnClusterEnergy X k / γ := by
  rw [paperKnnFilter_def, mem_knnFilteredSet_iff]

/-- Every KDE-filtered subset is contained in `X`. -/
theorem paperKdeFilter_subset (h γ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    paperKdeFilter h γ X ⊆ X := by
  rw [paperKdeFilter_def]; exact kdeFilteredSet_subset (stdGaussianDensityKernel d) h γ X

/-- Every Silverman-bandwidth KDE-filtered subset is contained in `X`. -/
theorem paperKdeSilvermanFilter_subset (γ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    paperKdeSilvermanFilter γ X ⊆ X := by
  rw [paperKdeSilvermanFilter_def]; exact paperKdeFilter_subset (silvermanBandwidth d X.card) γ X

/-- Every `k`NN-filtered subset is contained in `X`. -/
theorem paperKnnFilter_subset (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) (γ : ℝ) :
    paperKnnFilter X k γ ⊆ X := by
  rw [paperKnnFilter_def]; exact knnFilteredSet_subset X k γ

/-- Guaranteed nonemptiness of `paperKdeFilter h γ X` for nonempty `X`, `h > 0`, and `γ < 1`. -/
theorem nonempty_paperKdeFilter {h γ : ℝ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.Nonempty) (hh : 0 < h) (hγ : γ < 1) : (paperKdeFilter h γ X).Nonempty := by
  rw [paperKdeFilter_def]
  exact kdeFilteredSet_nonempty hX hh (stdGaussianDensityKernel_nonneg d)
    (stdGaussianDensityKernel_pos d 0) hγ

/-- Guaranteed nonemptiness of `paperKdeSilvermanFilter γ X` for nonempty `X` and `γ < 1`. -/
theorem nonempty_paperKdeSilvermanFilter {γ : ℝ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.Nonempty) (hγ : γ < 1) : (paperKdeSilvermanFilter γ X).Nonempty := by
  rw [paperKdeSilvermanFilter_def]
  exact nonempty_paperKdeFilter hX (silvermanBandwidth_pos hX.card_pos) hγ

/-- Guaranteed nonemptiness of `paperKnnFilter X k γ` for `1 ≤ k`, `k + 1 ≤ X.card`, and
`γ ∈ (0, 1)`. -/
theorem nonempty_paperKnnFilter {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ} {γ : ℝ}
    (hk : 1 ≤ k) (hcard : k + 1 ≤ X.card) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    (paperKnnFilter X k γ).Nonempty := by
  rw [paperKnnFilter_def]; exact knnFilteredSet_nonempty hk hcard hγ

/-- Threshold antitonicity of `paperKdeFilter` in `γ` for nonempty `X` and `h > 0`. -/
theorem paperKdeFilter_anti_threshold {h γ₁ γ₂ : ℝ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.Nonempty) (hh : 0 < h) (hγ : γ₁ ≤ γ₂) :
    paperKdeFilter h γ₂ X ⊆ paperKdeFilter h γ₁ X := by
  rw [paperKdeFilter_def, paperKdeFilter_def]
  exact kdeFilteredSet_anti_threshold hX hh (stdGaussianDensityKernel_nonneg d) hγ

/-- Threshold antitonicity of `paperKdeSilvermanFilter` in `γ` for nonempty `X`. -/
theorem paperKdeSilvermanFilter_anti_threshold {γ₁ γ₂ : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty) (hγ : γ₁ ≤ γ₂) :
    paperKdeSilvermanFilter γ₂ X ⊆ paperKdeSilvermanFilter γ₁ X := by
  rw [paperKdeSilvermanFilter_def, paperKdeSilvermanFilter_def]
  exact paperKdeFilter_anti_threshold hX (silvermanBandwidth_pos hX.card_pos) hγ

/-- Threshold antitonicity of `paperKnnFilter` in `γ` for `1 ≤ k`, `k + 1 ≤ X.card`, and
`0 < γ₁ ≤ γ₂`. -/
theorem paperKnnFilter_anti_threshold {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    {γ₁ γ₂ : ℝ} (hk : 1 ≤ k) (hcard : k + 1 ≤ X.card) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
    paperKnnFilter X k γ₂ ⊆ paperKnnFilter X k γ₁ := by
  rw [paperKnnFilter_def, paperKnnFilter_def]
  exact knnFilteredSet_anti_threshold hk hcard hγ₁ hγ

/-- Equivalence between self-included and self-excluded `k`-nearest-neighbor sets on
`EuclideanSpace ℝ (Fin d)`. -/
theorem paperKnn_self_iff_erase [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    {N_x : Finset (EuclideanSpace ℝ (Fin d))} (hx : x ∈ X) (hk : 1 ≤ k) :
    IsSelfKNearestNeighborSet X x k N_x ↔
      x ∈ N_x ∧ IsKNearestNeighborSet X x (k - 1) (N_x.erase x) :=
  isSelfKNearestNeighborSet_iff_erase hx hk

/-- Euclidean squared-norm sum equality for self-included `k`-nearest-neighbor sets. -/
theorem paperKnn_self_sum_norm_sub_sq_eq [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    {N_x : Finset (EuclideanSpace ℝ (Fin d))} (hx : x ∈ X) (hk : 1 ≤ k)
    (hN : IsSelfKNearestNeighborSet X x k N_x) :
    ∑ z ∈ N_x, ‖x - z‖ ^ 2 = ∑ z ∈ N_x.erase x, ‖x - z‖ ^ 2 ∧
      ∑ z ∈ N_x, ‖x - z‖ ^ 2 = knnClusterEnergy X (k - 1) x := by
  simpa only [dist_eq_norm] using hN.sum_dist_sq_eq hx hk

/-- Membership in `paperKnnFilter X k γ` expressed via self-included `(k + 1)`-nearest neighbor
sets `N y`. -/
theorem mem_paperKnnFilter_iff_of_isSelfKNearestNeighborSet
    {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ} {γ : ℝ}
    {N : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d))}
    (hN : ∀ y ∈ X, IsSelfKNearestNeighborSet X y (k + 1) (N y))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    x ∈ paperKnnFilter X k γ ↔
      (∑ z ∈ N x, ‖x - z‖ ^ 2) <
        sInf ((fun y ↦ ∑ z ∈ N y, ‖y - z‖ ^ 2) '' (X : Set (EuclideanSpace ℝ (Fin d)))) / γ := by
  classical
  have hE : ∀ y ∈ X, ∑ z ∈ N y, ‖y - z‖ ^ 2 = knnClusterEnergy X k y := fun y hy ↦ by
    have h1 := (paperKnn_self_sum_norm_sub_sq_eq hy (Nat.succ_pos k) (hN y hy)).2
    rwa [Nat.succ_sub_one] at h1
  have himg : (fun y ↦ ∑ z ∈ N y, ‖y - z‖ ^ 2) '' (X : Set (EuclideanSpace ℝ (Fin d))) =
      knnClusterEnergy X k '' (X : Set (EuclideanSpace ℝ (Fin d))) := by
    ext r; simp only [Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨y, hy, hr⟩ ↦ ⟨y, hy, (hE y hy).symm.trans hr⟩,
      fun ⟨y, hy, hr⟩ ↦ ⟨y, hy, (hE y hy).trans hr⟩⟩
  rw [mem_paperKnnFilter_iff, hE x hx, minKnnClusterEnergy_def, himg]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

end PretextFiltering

/-! ### Self-Supervised Learning Algorithm, Outlier Recovery, and Non-Robust AMR Pathology -/

section SelfSupervisedLearning

/-- Unit-sphere minimizers of the downstream unweighted quadratic loss on KDE-filtered data. -/
noncomputable def sslType1KdeMinimizers {d k : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (h γ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin k)) :=
  {c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
    IsMinOn (unweightedLoss φ (paperKdeFilter h γ X)) (Metric.sphere 0 1) c}
theorem sslType1KdeMinimizers_def {d k : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (h γ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    sslType1KdeMinimizers φ h γ X =
      {c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
        IsMinOn (unweightedLoss φ (paperKdeFilter h γ X)) (Metric.sphere 0 1) c} := by
  unfold sslType1KdeMinimizers; rfl
@[simp, grind =] theorem mem_sslType1KdeMinimizers_iff {d k : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {h γ : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin k)} :
    c ∈ sslType1KdeMinimizers φ h γ X ↔
      c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ∧
        IsMinOn (unweightedLoss φ (paperKdeFilter h γ X)) (Metric.sphere 0 1) c := by
  rw [sslType1KdeMinimizers_def]; rfl

/-- Unit-sphere minimizers of the downstream unweighted quadratic loss on `k`NN-filtered data. -/
noncomputable def sslType1KnnMinimizers {d k : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (kNbr : ℕ) (γ : ℝ) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
    IsMinOn (unweightedLoss φ (paperKnnFilter X kNbr γ)) (Metric.sphere 0 1) c}
theorem sslType1KnnMinimizers_def {d k : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (kNbr : ℕ) (γ : ℝ) :
    sslType1KnnMinimizers φ X kNbr γ =
      {c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
        IsMinOn (unweightedLoss φ (paperKnnFilter X kNbr γ)) (Metric.sphere 0 1) c} := by
  unfold sslType1KnnMinimizers; rfl
@[simp, grind =] theorem mem_sslType1KnnMinimizers_iff {d k : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {kNbr : ℕ} {γ : ℝ}
    {c : EuclideanSpace ℝ (Fin k)} :
    c ∈ sslType1KnnMinimizers φ X kNbr γ ↔
      c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ∧
        IsMinOn (unweightedLoss φ (paperKnnFilter X kNbr γ)) (Metric.sphere 0 1) c := by
  rw [sslType1KnnMinimizers_def]; rfl

/-- Unit-sphere minimizers on Type II batches merged via `mergeTailBatches`
(`⋃_{i=1}^R X^{(i)}`) and filtered by `filter`. -/
noncomputable def sslType2TailMinimizers {d k R : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (filter : Finset (EuclideanSpace ℝ (Fin d)) → Finset (EuclideanSpace ℝ (Fin d)))
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
    IsMinOn (unweightedLoss φ (filter (mergeTailBatches batches))) (Metric.sphere 0 1) c}
theorem sslType2TailMinimizers_def {d k R : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (filter : Finset (EuclideanSpace ℝ (Fin d)) → Finset (EuclideanSpace ℝ (Fin d)))
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) :
    sslType2TailMinimizers φ filter batches =
      {c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
        IsMinOn (unweightedLoss φ (filter (mergeTailBatches batches))) (Metric.sphere 0 1) c} := by
  unfold sslType2TailMinimizers; rfl
@[simp, grind =] theorem mem_sslType2TailMinimizers_iff {d k R : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ}
    {filter : Finset (EuclideanSpace ℝ (Fin d)) → Finset (EuclideanSpace ℝ (Fin d))}
    {batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin k)} :
    c ∈ sslType2TailMinimizers φ filter batches ↔
      c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ∧
        IsMinOn (unweightedLoss φ (filter (mergeTailBatches batches))) (Metric.sphere 0 1) c := by
  rw [sslType2TailMinimizers_def]; rfl

/-- Unit-sphere minimizers on Type II batches merged via `mergeBatches`
(`⋃_{i=0}^R X^{(i)}`) and filtered by `filter`. -/
noncomputable def sslType2AllMinimizers {d k R : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (filter : Finset (EuclideanSpace ℝ (Fin d)) → Finset (EuclideanSpace ℝ (Fin d)))
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
    IsMinOn (unweightedLoss φ (filter (mergeBatches batches))) (Metric.sphere 0 1) c}
theorem sslType2AllMinimizers_def {d k R : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (filter : Finset (EuclideanSpace ℝ (Fin d)) → Finset (EuclideanSpace ℝ (Fin d)))
    (batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))) :
    sslType2AllMinimizers φ filter batches =
      {c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
        IsMinOn (unweightedLoss φ (filter (mergeBatches batches))) (Metric.sphere 0 1) c} := by
  unfold sslType2AllMinimizers; rfl
@[simp, grind =] theorem mem_sslType2AllMinimizers_iff {d k R : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ}
    {filter : Finset (EuclideanSpace ℝ (Fin d)) → Finset (EuclideanSpace ℝ (Fin d))}
    {batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin k)} :
    c ∈ sslType2AllMinimizers φ filter batches ↔
      c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ∧
        IsMinOn (unweightedLoss φ (filter (mergeBatches batches))) (Metric.sphere 0 1) c := by
  rw [sslType2AllMinimizers_def]; rfl

/-- When `batches 0 ⊆ mergeTailBatches batches`, merging all batches `⋃_{i=0}^R X^{(i)}` agrees
with merging tail batches `⋃_{i=1}^R X^{(i)}` and yields the identical minimizer set. -/
theorem sslType2_mergeBatches_eq_mergeTailBatches_of_subset {d k R : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (filter : Finset (EuclideanSpace ℝ (Fin d)) → Finset (EuclideanSpace ℝ (Fin d)))
    {batches : Fin (R + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : batches 0 ⊆ mergeTailBatches batches) :
    sslType2AllMinimizers φ filter batches = sslType2TailMinimizers φ filter batches := by
  have hmerge : mergeBatches batches = mergeTailBatches batches := by
    rw [mergeBatches_eq_union_mergeTailBatches, Finset.union_eq_right.mpr h0]
  rw [sslType2AllMinimizers_def, sslType2TailMinimizers_def, hmerge]

/-- Existence of a global unit-sphere minimizer for KDE-filtered self-supervised learning when
`[NeZero k]`. -/
theorem exists_mem_sslType1KdeMinimizers {d k : ℕ} [NeZero k]
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (h γ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ c, c ∈ sslType1KdeMinimizers φ h γ X := by
  obtain ⟨c, hc, hmin⟩ := exists_isMinOn_unweightedLoss φ (paperKdeFilter h γ X)
  exact ⟨c, mem_sslType1KdeMinimizers_iff.mpr ⟨hc, hmin⟩⟩

/-- Existence of a global unit-sphere minimizer for `k`NN-filtered self-supervised learning when
`[NeZero k]`. -/
theorem exists_mem_sslType1KnnMinimizers {d k : ℕ} [NeZero k]
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (kNbr : ℕ) (γ : ℝ) :
    ∃ c, c ∈ sslType1KnnMinimizers φ X kNbr γ := by
  obtain ⟨c, hc, hmin⟩ := exists_isMinOn_unweightedLoss φ (paperKnnFilter X kNbr γ)
  exact ⟨c, mem_sslType1KnnMinimizers_iff.mpr ⟨hc, hmin⟩⟩

/-- **Outlier-Rejection Exact Singularity Recovery**:
when raw `X = X_sing ∪ X_out` has `X_sing ⊆ singularitySet Ω (detectionFun φ cStar)` spanning
`cStar ∈ Metric.sphere 0 1`, nonempty `X_out ⊆ closure Ω` disjoint from
`singularitySet Ω (detectionFun φ cStar)`, and a unit vector with strictly smaller raw loss than
`cStar`, baseline optimization on raw `X` has strictly positive loss everywhere on the unit
sphere and rejects `cStar` as a minimizer/maximizer, whereas whenever `filter X = X_sing`,
filtered optimization achieves zero loss at `±cStar` and every unit-sphere minimizer `c`
satisfies `c = cStar ∨ c = -cStar` and recovers `singularitySet Ω (detectionFun φ cStar)`. -/
theorem ssl_outlier_rejection_exact_recovery {d k : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {X X_sing X_out : Finset (EuclideanSpace ℝ (Fin d))} {cStar : EuclideanSpace ℝ (Fin k)}
    (filter : Finset (EuclideanSpace ℝ (Fin d)) → Finset (EuclideanSpace ℝ (Fin d)))
    (hcStar : cStar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (hX : X = X_sing ∪ X_out)
    (hX_sing : (X_sing : Set (EuclideanSpace ℝ (Fin d))) ⊆ singularitySet Ω (detectionFun φ cStar))
    (hspan : ∀ c' : EuclideanSpace ℝ (Fin k),
      (∀ x ∈ X_sing, detectionFun φ c' x = 0) → ∃ α : ℝ, c' = α • cStar)
    (hX_out_ne : X_out.Nonempty)
    (hX_out_Ω : (X_out : Set (EuclideanSpace ℝ (Fin d))) ⊆ closure Ω)
    (hX_out_disj : Disjoint (X_out : Set (EuclideanSpace ℝ (Fin d)))
      (singularitySet Ω (detectionFun φ cStar)))
    (hcorrupt : ∃ c_alt ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      unweightedLoss φ X c_alt < unweightedLoss φ X cStar)
    (hfilter : filter X = X_sing) :
    (∀ c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1, 0 < unweightedLoss φ X c) ∧
      ¬ IsMinOn (unweightedLoss φ X) (Metric.sphere 0 1) cStar ∧
      (∀ {σ : ℝ}, σ ≠ 0 → ¬ IsMaxOn (type1Likelihood φ σ X) (Metric.sphere 0 1) cStar) ∧
      unweightedLoss φ (filter X) cStar = 0 ∧
      IsMinOn (unweightedLoss φ (filter X)) (Metric.sphere 0 1) cStar ∧
      IsMinOn (unweightedLoss φ (filter X)) (Metric.sphere 0 1) (-cStar) ∧
      ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        IsMinOn (unweightedLoss φ (filter X)) (Metric.sphere 0 1) c →
          (c = cStar ∨ c = -cStar) ∧
            singularitySet Ω (detectionFun φ c) = singularitySet Ω (detectionFun φ cStar) := by
  obtain ⟨x_out, hx_out⟩ := hX_out_ne
  have hx_out_ne_zero : detectionFun φ cStar x_out ≠ 0 := fun h0 ↦
    Set.disjoint_left.mp hX_out_disj (Finset.mem_coe.mpr hx_out)
      (mem_singularitySet_iff.mpr ⟨hX_out_Ω (Finset.mem_coe.mpr hx_out), h0⟩)
  have hraw_pos : ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      0 < unweightedLoss φ X c := by
    intro c hc
    refine lt_of_le_of_ne (unweightedLoss_nonneg φ X c) fun heq ↦ ?_
    have hall : ∀ x ∈ X, detectionFun φ c x = 0 := fun x hx ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        (unweightedLoss_def φ X c ▸ heq.symm) x hx)
    obtain ⟨α, hα⟩ := hspan c fun x hx ↦ hall x (hX ▸ Finset.mem_union_left _ hx)
    have hnorm_c : ‖c‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hc
    have hnorm_star : ‖cStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hcStar
    have habs : |α| = 1 := by
      rwa [hα, norm_smul, Real.norm_eq_abs, hnorm_star, mul_one] at hnorm_c
    have hα_ne : α ≠ 0 := by rintro rfl; simp at habs
    have hfx : detectionFun φ c x_out = 0 := hall x_out (hX ▸ Finset.mem_union_right _ hx_out)
    rw [hα, detectionFun_smul, mul_eq_zero] at hfx
    exact hx_out_ne_zero (hfx.resolve_left hα_ne)
  obtain ⟨c_alt, hc_alt, hlt_alt⟩ := hcorrupt
  have hnot_min : ¬ IsMinOn (unweightedLoss φ X) (Metric.sphere 0 1) cStar := fun hmin ↦
    not_lt_of_ge (hmin hc_alt) hlt_alt
  have hnot_max : ∀ {σ : ℝ}, σ ≠ 0 → ¬ IsMaxOn (type1Likelihood φ σ X) (Metric.sphere 0 1) cStar :=
    fun hσ hmax ↦ hnot_min ((isMinOn_type1Loss_iff_isMinOn_unweightedLoss φ hσ X _ cStar).mp
      ((isMaxOn_type1Likelihood_unitSphere_iff φ hσ X cStar).mp hmax))
  have hfilt_star := isMinOn_type1Loss_of_subset_singularitySet φ Ω one_ne_zero hcStar hX_sing
  have hfilt_zero : unweightedLoss φ (filter X) cStar = 0 := by
    rw [hfilter]; have h1 := hfilt_star.2.1
    rw [type1Loss_eq_div_mul_unweightedLoss] at h1; linarith
  have hfilt_min : IsMinOn (unweightedLoss φ (filter X)) (Metric.sphere 0 1) cStar := by
    rw [hfilter]
    exact (isMinOn_type1Loss_iff_isMinOn_unweightedLoss φ one_ne_zero X_sing _ cStar).mp
      hfilt_star.2.2.1
  have hfilt_min_neg : IsMinOn (unweightedLoss φ (filter X)) (Metric.sphere 0 1) (-cStar) := by
    intro c hc; rw [unweightedLoss_neg]; exact hfilt_min hc
  refine ⟨hraw_pos, hnot_min, hnot_max, hfilt_zero, hfilt_min, hfilt_min_neg, fun c hc hmin ↦ ?_⟩
  rw [hfilter] at hmin
  exact noiseless_recovery_of_isMaxOn_type1Likelihood φ Ω one_ne_zero hcStar hX_sing hspan hc
    ((isMaxOn_type1Likelihood_unitSphere_iff φ one_ne_zero X_sing c).mpr
      ((isMinOn_type1Loss_iff_isMinOn_unweightedLoss φ one_ne_zero X_sing _ c).mpr hmin))

private lemma isKNearestNeighborSet_singleton_fin2 {X : Finset (EuclideanSpace ℝ (Fin 2))}
    {x z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ X) (hxz : z₀ ≠ x)
    (hle : ∀ w ∈ X, w ≠ x → w ≠ z₀ → dist x z₀ ^ 2 ≤ dist x w ^ 2) :
    IsKNearestNeighborSet X x 1 {z₀} := by
  classical
  rw [isKNearestNeighborSet_iff]
  refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hxz, hz₀⟩),
    Finset.card_singleton z₀, fun z hz w hw ↦ ?_⟩
  rcases Finset.mem_singleton.mp hz with rfl
  rcases Finset.mem_sdiff.mp hw with ⟨hw_er, hw_not⟩
  rcases Finset.mem_erase.mp hw_er with ⟨hwx, hwX⟩
  nlinarith [hle w hwX hwx (Finset.notMem_singleton.mp hw_not),
    dist_nonneg (x := x) (y := z), dist_nonneg (x := x) (y := w)]

/-- **Non-robust AMR spurious-cluster pathology**: on `X = {(0, 0), (1/2, 0), (4, 0)} ⊆ ℝ²`
where a non-robust error estimator clusters points around `(0, 0)` and `(1/2, 0)` while the true
singularity lies along `x₀ = 4` (containing `(4, 0)`), both `paperKdeFilter 1 (3/4) X` and
`paperKnnFilter X 1 (1/2)` retain only `{(0, 0), (1/2, 0)}` and discard `(4, 0)`. -/
theorem nonrobust_amr_spurious_cluster_pathology :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (cStar : EuclideanSpace ℝ (Fin 2)) (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
      (X : Finset (EuclideanSpace ℝ (Fin 2))),
      p₀ = WithLp.toLp 2 ![(0 : ℝ), 0] ∧
      p₁ = WithLp.toLp 2 ![(1 : ℝ) / 2, 0] ∧
      p₂ = WithLp.toLp 2 ![(4 : ℝ), 0] ∧
      X = {p₀, p₁, p₂} ∧
      cStar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      singularitySet Ω (detectionFun φ cStar) =
        singularitySet Ω (fun x ↦ x.ofLp 0 - 4) ∧
      p₂ ∈ singularitySet Ω (detectionFun φ cStar) ∧
      p₀ ∉ singularitySet Ω (detectionFun φ cStar) ∧
      p₁ ∉ singularitySet Ω (detectionFun φ cStar) ∧
      paperKdeFilter 1 (3 / 4) X = {p₀, p₁} ∧
      paperKnnFilter X 1 (1 / 2) = {p₀, p₁} ∧
      p₂ ∉ paperKdeFilter 1 (3 / 4) X ∧
      p₂ ∉ paperKnnFilter X 1 (1 / 2) := by
  classical
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 5 ∧ x.ofLp 1 ∈ Set.Ioo (-1 : ℝ) 1}
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun | 0 => fun x ↦ x.ofLp 0 | 1 => fun _ ↦ 1
  let vRaw : Fin 2 → ℝ := fun | 0 => 1 | 1 => -4
  let cStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ((Real.sqrt (vRaw ⬝ᵥ vRaw))⁻¹ • vRaw)
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ) / 2, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(4 : ℝ), 0]
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂}
  have hv_dot : vRaw ⬝ᵥ vRaw = 17 := by simp [vRaw, dotProduct, Fin.sum_univ_two]; norm_num
  have hv_ne : vRaw ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [vRaw] at this
  have hcStar : cStar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    PaperLib.Matrix.toLp_mem_sphere_iff_mem_unitDotSphere.mpr
      (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hv_ne)
  have hsqrt_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hf_star : detectionFun φ cStar = fun x ↦ (Real.sqrt 17)⁻¹ * (x.ofLp 0 - 4) := by
    ext x; change ∑ i : Fin 2, ((Real.sqrt (vRaw ⬝ᵥ vRaw))⁻¹ * vRaw i) * φ i x = _
    rw [hv_dot, Fin.sum_univ_two]; dsimp only [vRaw, φ]; ring
  have hsing_eq : singularitySet Ω (detectionFun φ cStar) =
      singularitySet Ω (fun x ↦ x.ofLp 0 - 4) :=
    hf_star ▸ singularitySet_const_mul Ω _ (inv_ne_zero hsqrt_pos.ne')
  have hnorm_sub : ∀ a b : ℝ,
      ‖WithLp.toLp 2 ![a, (0 : ℝ)] - WithLp.toLp 2 ![b, (0 : ℝ)]‖ ^ 2 = (a - b) ^ 2 := by
    intro a b; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  have hp01 : p₀ ≠ p₁ := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h; norm_num [p₀, p₁] at this
  have hp02 : p₀ ≠ p₂ := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h; norm_num [p₀, p₂] at this
  have hp12 : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h; norm_num [p₁, p₂] at this
  have hcard : X.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [p₀, p₁, p₂, hp02]), Finset.card_pair hp12]
  have hkde_eval : ∀ s : ℝ,
      multivariateKDE (stdGaussianDensityKernel 2) 1 X (WithLp.toLp 2 ![s, (0 : ℝ)]) =
        (1 / (2 * Real.pi) ^ ((2 : ℝ) / 2) / 3) * (Real.exp (-s ^ 2 / 2) +
          Real.exp (-(s - 1 / 2) ^ 2 / 2) + Real.exp (-(s - 4) ^ 2 / 2)) := by
    intro s; rw [multivariateKDE_apply, hcard]
    simp only [X, p₀, p₁, p₂, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hp01,
      hp02, hp12, or_self, not_false_eq_true, Finset.sum_singleton, one_pow, div_one, one_mul,
      inv_one, one_smul, stdGaussianDensityKernel_apply, hnorm_sub, sub_zero, Nat.cast_ofNat]
    ring
  let cK : ℝ := 1 / (2 * Real.pi) ^ ((2 : ℝ) / 2)
  have hcK_pos : 0 < cK := by dsimp [cK]; positivity
  have hexp_18 : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8) := by linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
  have hexp_8 : Real.exp (-8) ≤ 1 / 9 := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (8 : ℝ)])).trans_eq
      (by norm_num : ((1 : ℝ) + 8)⁻¹ = 1 / 9)
  have hexp_49 : Real.exp (-49 / 8) ≤ 8 / 57 := by
    have h49 : (-49 : ℝ) / 8 = -(49 / 8) := by ring
    rw [h49, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (49 / 8 : ℝ)])).trans_eq
      (by norm_num : ((1 : ℝ) + 49 / 8)⁻¹ = 8 / 57)
  have hρ0_ge : (cK / 3) * (15 / 8) ≤ multivariateKDE (stdGaussianDensityKernel 2) 1 X p₀ := by
    change (cK / 3) * (15 / 8) ≤ multivariateKDE _ 1 X (WithLp.toLp 2 ![(0 : ℝ), 0])
    rw [hkde_eval 0, show (-(0 : ℝ) ^ 2 / 2) = 0 by norm_num, Real.exp_zero,
      show (-(0 - 1 / 2 : ℝ) ^ 2 / 2) = -1 / 8 by norm_num]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(0 - 4 : ℝ) ^ 2 / 2)])
      (by positivity)
  have hρ0_le : multivariateKDE (stdGaussianDensityKernel 2) 1 X p₀ ≤ (cK / 3) * (9 / 4) := by
    change multivariateKDE _ 1 X (WithLp.toLp 2 ![(0 : ℝ), 0]) ≤ (cK / 3) * (9 / 4)
    rw [hkde_eval 0, show (-(0 : ℝ) ^ 2 / 2) = 0 by norm_num, Real.exp_zero,
      show (-(0 - 4 : ℝ) ^ 2 / 2) = -8 by norm_num]
    have := Real.exp_le_one_iff.mpr (by norm_num : (-(0 - 1 / 2 : ℝ) ^ 2 / 2) ≤ 0)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hρ1_ge : (cK / 3) * (15 / 8) ≤ multivariateKDE (stdGaussianDensityKernel 2) 1 X p₁ := by
    change (cK / 3) * (15 / 8) ≤ multivariateKDE _ 1 X (WithLp.toLp 2 ![(1 : ℝ) / 2, 0])
    rw [hkde_eval (1 / 2), show (-(1 / 2 : ℝ) ^ 2 / 2) = -1 / 8 by norm_num,
      show (-(1 / 2 - 1 / 2 : ℝ) ^ 2 / 2) = 0 by norm_num, Real.exp_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(1 / 2 - 4 : ℝ) ^ 2 / 2)])
      (by positivity)
  have hρ1_le : multivariateKDE (stdGaussianDensityKernel 2) 1 X p₁ ≤ (cK / 3) * (9 / 4) := by
    change multivariateKDE _ 1 X (WithLp.toLp 2 ![(1 : ℝ) / 2, 0]) ≤ (cK / 3) * (9 / 4)
    rw [hkde_eval (1 / 2), show (-(1 / 2 - 1 / 2 : ℝ) ^ 2 / 2) = 0 by norm_num, Real.exp_zero,
      show (-(1 / 2 - 4 : ℝ) ^ 2 / 2) = -49 / 8 by norm_num]
    have := Real.exp_le_one_iff.mpr (by norm_num : (-(1 / 2 : ℝ) ^ 2 / 2) ≤ 0)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hρ2_lt : multivariateKDE (stdGaussianDensityKernel 2) 1 X p₂ <
      (3 / 4 : ℝ) * ((cK / 3) * (15 / 8)) := by
    change multivariateKDE _ 1 X (WithLp.toLp 2 ![(4 : ℝ), 0]) < _
    rw [hkde_eval 4, show (-(4 : ℝ) ^ 2 / 2) = -8 by norm_num,
      show (-(4 - 1 / 2 : ℝ) ^ 2 / 2) = -49 / 8 by norm_num,
      show (-(4 - 4 : ℝ) ^ 2 / 2) = 0 by norm_num, Real.exp_zero]
    exact (mul_le_mul_of_nonneg_left (by linarith : Real.exp (-8) + Real.exp (-49 / 8) + 1 ≤
      214 / 171) (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_left (by norm_num : (214 / 171 : ℝ) < (3 / 4) * (15 / 8))
        (by positivity)).trans_eq (by ring))
  have hM_ge := hρ0_ge.trans (le_maxSampleDensity _ (by simp [X] : p₀ ∈ X))
  have hM_le : maxSampleDensity (multivariateKDE (stdGaussianDensityKernel 2) 1 X) X ≤
      (cK / 3) * (9 / 4) := by
    obtain ⟨y, hy, hmax⟩ := exists_mem_eq_maxSampleDensity _ (⟨p₀, by simp [X]⟩ : X.Nonempty)
    rw [← hmax]; simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;>
      [exact hρ0_le; exact hρ1_le; exact hρ2_lt.le.trans (by nlinarith)]
  have hkde_p0 : p₀ ∈ paperKdeFilter 1 (3 / 4) X :=
    mem_paperKdeFilter_iff.mpr ⟨by simp [X], by nlinarith⟩
  have hkde_p1 : p₁ ∈ paperKdeFilter 1 (3 / 4) X :=
    mem_paperKdeFilter_iff.mpr ⟨by simp [X], by nlinarith⟩
  have hkde_p2 : p₂ ∉ paperKdeFilter 1 (3 / 4) X := fun hm ↦ by
    linarith [(mem_paperKdeFilter_iff.mp hm).2]
  have hd01 : dist p₀ p₁ ^ 2 = 1 / 4 := by rw [dist_eq_norm, hnorm_sub]; norm_num
  have hd02 : dist p₀ p₂ ^ 2 = 16 := by rw [dist_eq_norm, hnorm_sub]; norm_num
  have hd12 : dist p₁ p₂ ^ 2 = 49 / 4 := by rw [dist_eq_norm, hnorm_sub]; norm_num
  have hE0 : knnClusterEnergy X 1 p₀ = 1 / 4 := by
    have hk := isKNearestNeighborSet_singleton_fin2 (by simp [X] : p₁ ∈ X) hp01.symm
      fun w hw hw0 hw1 ↦ by
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;>
          [exact absurd rfl hw0; exact absurd rfl hw1; linarith]
    rw [← hk.sum_dist_sq_eq, Finset.sum_singleton, hd01]
  have hE1 : knnClusterEnergy X 1 p₁ = 1 / 4 := by
    have hk := isKNearestNeighborSet_singleton_fin2 (by simp [X] : p₀ ∈ X) hp01
      fun w hw hw1 hw0 ↦ by
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;>
          [exact absurd rfl hw0; exact absurd rfl hw1; (rw [dist_comm p₁ p₀]; linarith)]
    rw [← hk.sum_dist_sq_eq, Finset.sum_singleton, dist_comm, hd01]
  have hE2 : knnClusterEnergy X 1 p₂ = 49 / 4 := by
    have hk := isKNearestNeighborSet_singleton_fin2 (by simp [X] : p₁ ∈ X) hp12
      fun w hw hw2 hw1 ↦ by
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;>
          [(rw [dist_comm p₂ p₁, dist_comm p₂ p₀]; linarith);
            exact absurd rfl hw1; exact absurd rfl hw2]
    rw [← hk.sum_dist_sq_eq, Finset.sum_singleton, dist_comm, hd12]
  have hminE : minKnnClusterEnergy X 1 = 1 / 4 := by
    refine le_antisymm ((minKnnClusterEnergy_le 1 (by simp [X] : p₀ ∈ X)).trans_eq hE0) ?_
    obtain ⟨y, hy, hymin⟩ :=
      exists_mem_eq_minKnnClusterEnergy (k := 1) (⟨p₀, by simp [X]⟩ : X.Nonempty)
    rw [← hymin]; simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> linarith
  have hknn_p0 : p₀ ∈ paperKnnFilter X 1 (1 / 2) :=
    mem_paperKnnFilter_iff.mpr ⟨by simp [X], by rw [hE0, hminE]; norm_num⟩
  have hknn_p1 : p₁ ∈ paperKnnFilter X 1 (1 / 2) :=
    mem_paperKnnFilter_iff.mpr ⟨by simp [X], by rw [hE1, hminE]; norm_num⟩
  have hknn_p2 : p₂ ∉ paperKnnFilter X 1 (1 / 2) := by
    rw [mem_paperKnnFilter_iff, hE2, hminE]; norm_num
  have hsub_pair : ∀ {S : Finset (EuclideanSpace ℝ (Fin 2))},
      S ⊆ X → p₀ ∈ S → p₁ ∈ S → p₂ ∉ S → S = {p₀, p₁} := by
    intro S hS h0 h1 h2; ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hy3 := hS hy; simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy3 ⊢
      rcases hy3 with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd hy h2]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
  have hp2_sing : p₂ ∈ singularitySet Ω (detectionFun φ cStar) := by
    rw [hsing_eq]; refine mem_singularitySet_iff.mpr ⟨subset_closure ?_, ?_⟩
    · simp [Ω, p₂, Set.mem_Ioo]; norm_num
    · simp [p₂]
  have hp0_nosing : p₀ ∉ singularitySet Ω (detectionFun φ cStar) := by
    rw [hsing_eq, mem_singularitySet_iff]; simp [p₀]
  have hp1_nosing : p₁ ∉ singularitySet Ω (detectionFun φ cStar) := by
    rw [hsing_eq, mem_singularitySet_iff]; simp [p₁]; norm_num
  exact ⟨Ω, φ, cStar, p₀, p₁, p₂, X, rfl, rfl, rfl, rfl, hcStar, hsing_eq, hp2_sing, hp0_nosing,
    hp1_nosing, hsub_pair (paperKdeFilter_subset 1 (3 / 4) X) hkde_p0 hkde_p1 hkde_p2,
    hsub_pair (paperKnnFilter_subset X 1 (1 / 2)) hknn_p0 hknn_p1 hknn_p2, hkde_p2, hknn_p2⟩

end SelfSupervisedLearning

end Papers.arxiv_2506_23344
