module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadisetty Sai Yashwanth, "On the Structure
   of Floating-Point Noise in Batch-Invariant GPU Matrix Multiplication", arXiv:2511.00025,
   https://arxiv.org/abs/2511.00025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Structured Noise Model and Sample Covariance

This module formalizes the structured multivariate Gaussian noise model, sample mean, unbiased
sample covariance matrix, empirical noise measure bridge, and off-diagonal correlation ratio from
Tadisetty Sai Yashwanth, "On the Structure of Floating-Point Noise in Batch-Invariant GPU Matrix
Multiplication" (`arXiv:2511.00025`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_00025.noiseVecs`: pairwise discrepancy vectors between ideal and noisy
  logit outputs.
* `Papers.arxiv_2511_00025.sampleMean` and `Papers.arxiv_2511_00025.sampleCov`: empirical mean
  and unbiased sample covariance matrix `\Sigma`, together with symmetry, Hermitianness,
  positive semidefiniteness, shift/scale equivariance, and rank-one structure under coherent
  shifts (`sampleCov_coherent_shift`).
* `Papers.arxiv_2511_00025.structuredGaussianNoise`: centered multivariate Gaussian distribution
  `\mathcal{N}(0, \Sigma)` on `EuclideanSpace ℝ (Fin K)` and its covariance matrix bridge
  `covMatrix_structuredGaussianNoise` and `covMatrix_empiricalNoiseMeasure_eq`.
* `Papers.arxiv_2511_00025.offDiagRatio`: off-diagonal energy ratio `R_{\mathrm{off}}(\Sigma)`
  measuring inter-logit correlation, bounded in `[0, 1]`, vanishing on diagonal/isotropic
  covariances, and evaluated explicitly on coherent-shift and equicorrelated matrices.

## Source correspondence

* Section 3.2 (Structured Noise Model, Eqs. 5–7) and Appendix D (Estimating the Noise Covariance):
  `noiseVecs`, `sampleMean`, `sampleCov`, `structuredGaussianNoise`, and `offDiagRatio`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace Papers.arxiv_2511_00025

/-! ### Noise Vectors, Sample Mean, and Sample Covariance Matrix -/

/-- Discrepancy vectors `yTilde i - y i` across `N` trials in `K` output coordinates. -/
def noiseVecs {N K : ℕ} (y yTilde : Fin N → Fin K → ℝ) : Fin N → Fin K → ℝ :=
  fun i j ↦ yTilde i j - y i j

/-- Entrywise evaluation of `noiseVecs`. -/
@[simp, grind =]
theorem noiseVecs_apply {N K : ℕ} (y yTilde : Fin N → Fin K → ℝ) (i : Fin N) (j : Fin K) :
    noiseVecs y yTilde i j = yTilde i j - y i j :=
  rfl

/-- Coordinatewise sample mean across `N` observed noise vectors in `ℝ^K`. -/
def sampleMean {N K : ℕ} (η : Fin N → Fin K → ℝ) : Fin K → ℝ :=
  fun j ↦ (1 / (N : ℝ)) * ∑ i : Fin N, η i j

/-- Entrywise evaluation of `sampleMean`. -/
@[simp, grind =]
theorem sampleMean_apply {N K : ℕ} (η : Fin N → Fin K → ℝ) (j : Fin K) :
    sampleMean η j = (1 / (N : ℝ)) * ∑ i : Fin N, η i j :=
  rfl

/-- Unbiased `K × K` sample covariance matrix of `N` noise vectors in `ℝ^K`. -/
def sampleCov {N K : ℕ} (η : Fin N → Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun j k ↦
    (1 / ((N : ℝ) - 1)) * ∑ i : Fin N, (η i j - sampleMean η j) * (η i k - sampleMean η k)

/-- Entrywise evaluation of `sampleCov`. -/
@[simp, grind =]
theorem sampleCov_apply {N K : ℕ} (η : Fin N → Fin K → ℝ) (j k : Fin K) :
    sampleCov η j k =
      (1 / ((N : ℝ) - 1)) * ∑ i : Fin N, (η i j - sampleMean η j) * (η i k - sampleMean η k) :=
  rfl

/-- The sample covariance matrix is symmetric. -/
theorem sampleCov_transpose {N K : ℕ} (η : Fin N → Fin K → ℝ) :
    (sampleCov η)ᵀ = sampleCov η := by
  ext j k
  simp only [Matrix.transpose_apply, sampleCov_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The sample covariance matrix is Hermitian over `ℝ`. -/
theorem isHermitian_sampleCov {N K : ℕ} (η : Fin N → Fin K → ℝ) :
    (sampleCov η).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (sampleCov_transpose η)

/-- For `1 ≤ N`, the unbiased sample covariance matrix is positive semidefinite. -/
theorem posSemidef_sampleCov {N K : ℕ} (hN : 1 ≤ N) (η : Fin N → Fin K → ℝ) :
    (sampleCov η).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_sampleCov η) fun x ↦ ?_
  have hquad : star x ⬝ᵥ (sampleCov η *ᵥ x) =
      (1 / ((N : ℝ) - 1)) * ∑ i : Fin N, (∑ j : Fin K, x j * (η i j - sampleMean η j)) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, sampleCov_apply,
      Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin N,
        (∑ j : Fin K, ∑ k : Fin K,
          x j * (((1 / ((N : ℝ) - 1)) *
            ((η i j - sampleMean η j) * (η i k - sampleMean η k))) * x k)) =
          (1 / ((N : ℝ) - 1)) * (∑ j : Fin K, x j * (η i j - sampleMean η j)) ^ 2 := by
      intro i
      rw [sq, Fintype.sum_mul_sum _ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [hterm]
  rw [hquad]
  have h1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
  positivity

/-- Adding a trial-independent offset vector `c` leaves the sample covariance unchanged. -/
theorem sampleCov_add_const {N K : ℕ} (η : Fin N → Fin K → ℝ) (c : Fin K → ℝ) :
    sampleCov (fun i j ↦ η i j + c j) = sampleCov η := by
  rcases eq_or_ne N 0 with rfl | hN
  · ext j k
    simp [sampleCov_apply]
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hmean : ∀ j : Fin K, sampleMean (fun i j' ↦ η i j' + c j') j = sampleMean η j + c j := by
      intro j
      simp only [sampleMean_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_add]
      congr 1
      field_simp
    ext j k
    simp only [sampleCov_apply, hmean]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Scaling noise vectors by `a` scales the sample covariance matrix by `a ^ 2`. -/
theorem sampleCov_smul {N K : ℕ} (a : ℝ) (η : Fin N → Fin K → ℝ) :
    sampleCov (fun i j ↦ a * η i j) = (a ^ 2) • sampleCov η := by
  have hmean : ∀ j : Fin K, sampleMean (fun i j' ↦ a * η i j') j = a * sampleMean η j := by
    intro j
    simp only [sampleMean_apply, ← Finset.mul_sum]
    ring
  ext j k
  simp only [Matrix.smul_apply, smul_eq_mul, sampleCov_apply, hmean]
  have hterm : ∀ i : Fin N,
      (a * η i j - a * sampleMean η j) * (a * η i k - a * sampleMean η k) =
        a ^ 2 * ((η i j - sampleMean η j) * (η i k - sampleMean η k)) := by
    intro i
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Constant noise vectors across trials have zero sample covariance. -/
theorem sampleCov_eq_zero_of_const {N K : ℕ} (c : Fin K → ℝ) :
    sampleCov (fun (_ : Fin N) j ↦ c j) = 0 := by
  have h : (fun (_ : Fin N) j ↦ c j) = fun i j ↦ (0 : Fin N → Fin K → ℝ) i j + c j := by
    ext i j
    simp
  rw [h, sampleCov_add_const]
  ext j k
  simp [sampleCov_apply, sampleMean_apply]

/-- Unbiased scalar sample variance of `N` real observations. -/
def sampleScalarVar {N : ℕ} (s : Fin N → ℝ) : ℝ :=
  (1 / ((N : ℝ) - 1)) * ∑ i : Fin N, (s i - (1 / (N : ℝ)) * ∑ i' : Fin N, s i') ^ 2

/-- Unfolding identity for `sampleScalarVar`. -/
theorem sampleScalarVar_def {N : ℕ} (s : Fin N → ℝ) :
    sampleScalarVar s =
      (1 / ((N : ℝ) - 1)) * ∑ i : Fin N, (s i - (1 / (N : ℝ)) * ∑ i' : Fin N, s i') ^ 2 :=
  rfl

/-- For `1 ≤ N`, the scalar sample variance is nonnegative. -/
theorem sampleScalarVar_nonneg {N : ℕ} (hN : 1 ≤ N) (s : Fin N → ℝ) :
    0 ≤ sampleScalarVar s := by
  rw [sampleScalarVar_def]
  have h1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
  positivity

/-- Coherent coordinate-independent noise `η i j = s i` produces a rank-one constant sample
covariance matrix proportional to the all-ones matrix. -/
theorem sampleCov_coherent_shift {N K : ℕ} (s : Fin N → ℝ) :
    sampleCov (fun i (_ : Fin K) ↦ s i) =
      sampleScalarVar s • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ)) := by
  ext j k
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, sampleCov_apply,
    sampleMean_apply, sampleScalarVar_def, ← sq]

/-! ### Structured Gaussian Model and `TauCeti.covMatrix` Bridge -/

/-- Centered multivariate Gaussian noise model `\mathcal{N}(0, S)` on
`EuclideanSpace ℝ (Fin K)`. -/
def structuredGaussianNoise {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    Measure (EuclideanSpace ℝ (Fin K)) :=
  ProbabilityTheory.multivariateGaussian 0 S

/-- Unfolding identity for `structuredGaussianNoise`. -/
theorem structuredGaussianNoise_def {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    structuredGaussianNoise S = ProbabilityTheory.multivariateGaussian 0 S :=
  rfl

/-- The structured Gaussian noise measure is a probability measure. -/
instance isProbabilityMeasure_structuredGaussianNoise {K : ℕ}
    (S : Matrix (Fin K) (Fin K) ℝ) :
    IsProbabilityMeasure (structuredGaussianNoise S) := by
  rw [structuredGaussianNoise_def]
  infer_instance

/-- For any positive semidefinite matrix `S`, the coordinate covariance matrix of
`structuredGaussianNoise S` equals `S`. -/
theorem covMatrix_structuredGaussianNoise {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosSemidef) :
    TauCeti.covMatrix (structuredGaussianNoise S) = S := by
  ext i j
  rw [TauCeti.covMatrix_apply, structuredGaussianNoise_def,
    ProbabilityTheory.covariance_eval_multivariateGaussian hS]

/-- For `1 ≤ N`, the coordinate covariance matrix of `structuredGaussianNoise (sampleCov η)`
recovers `sampleCov η`. -/
theorem covMatrix_structuredGaussianNoise_sampleCov {N K : ℕ} (hN : 1 ≤ N)
    (η : Fin N → Fin K → ℝ) :
    TauCeti.covMatrix (structuredGaussianNoise (sampleCov η)) = sampleCov η :=
  covMatrix_structuredGaussianNoise (posSemidef_sampleCov hN η)

/-- Empirical discrete probability measure supported on the `N` embedded noise vectors
`WithLp.toLp 2 (η i)` in `EuclideanSpace ℝ (Fin K)`. -/
def empiricalNoiseMeasure {N K : ℕ} (η : Fin N → Fin K → ℝ) :
    Measure (EuclideanSpace ℝ (Fin K)) :=
  ((N : ℝ≥0)⁻¹) • ∑ i : Fin N, Measure.dirac (WithLp.toLp 2 (η i))

/-- Unfolding identity for `empiricalNoiseMeasure`. -/
theorem empiricalNoiseMeasure_def {N K : ℕ} (η : Fin N → Fin K → ℝ) :
    empiricalNoiseMeasure η =
      ((N : ℝ≥0)⁻¹) • ∑ i : Fin N, Measure.dirac (WithLp.toLp 2 (η i)) :=
  rfl

private lemma integral_empiricalNoiseMeasure {N K : ℕ} (η : Fin N → Fin K → ℝ)
    (f : EuclideanSpace ℝ (Fin K) → ℝ) :
    ∫ z, f z ∂(empiricalNoiseMeasure η) =
      (1 / (N : ℝ)) * ∑ i : Fin N, f (WithLp.toLp 2 (η i)) := by
  rw [empiricalNoiseMeasure_def, integral_smul_nnreal_measure,
    integral_finsetSum_measure (fun i _ ↦ integrable_dirac (by simp))]
  simp only [integral_dirac, NNReal.smul_def, NNReal.coe_inv, NNReal.coe_natCast,
    smul_eq_mul, one_div]

/-- For `0 < N`, the covariance matrix of `empiricalNoiseMeasure η` equals the Bessel-corrected
multiple `((N - 1) / N) • sampleCov η` of the unbiased sample covariance matrix. -/
theorem covMatrix_empiricalNoiseMeasure_eq {N K : ℕ} (hN : 0 < N) (η : Fin N → Fin K → ℝ) :
    TauCeti.covMatrix (empiricalNoiseMeasure η) = (((N : ℝ) - 1) / N) • sampleCov η := by
  ext j k
  rw [TauCeti.covMatrix_apply, ProbabilityTheory.covariance]
  simp_rw [integral_empiricalNoiseMeasure]
  have hj : (1 / (N : ℝ)) * ∑ i : Fin N, (WithLp.toLp 2 (η i)) j = sampleMean η j := rfl
  have hk : (1 / (N : ℝ)) * ∑ i : Fin N, (WithLp.toLp 2 (η i)) k = sampleMean η k := rfl
  rw [hj, hk]
  simp only [Matrix.smul_apply, smul_eq_mul, sampleCov_apply]
  rcases eq_or_ne N 1 with rfl | hN1
  · simp [sampleMean_apply]
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hN1' : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN1)
    rw [← mul_assoc]
    congr 1
    field_simp

/-! ### Off-Diagonal Ratio `R_{\mathrm{off}}` -/

/-- Off-diagonal correlation energy ratio `R_{\mathrm{off}}(S)` of a `K × K` matrix,
defined as the sum of absolute values of off-diagonal entries divided by the sum of absolute
values of all entries. -/
def offDiagRatio {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  (∑ i : Fin K, ∑ j : Fin K, if i ≠ j then |S i j| else 0) /
    (∑ i : Fin K, ∑ j : Fin K, |S i j|)

/-- Unfolding identity for `offDiagRatio`. -/
theorem offDiagRatio_def {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    offDiagRatio S =
      (∑ i : Fin K, ∑ j : Fin K, if i ≠ j then |S i j| else 0) /
        (∑ i : Fin K, ∑ j : Fin K, |S i j|) :=
  rfl

private lemma sum_fin_eq_diag_add_offDiag {K : ℕ} (f : Fin K → ℝ) (i : Fin K) :
    ∑ j : Fin K, f j = f i + ∑ j : Fin K, if i ≠ j then f j else 0 := by
  have h : ∀ j : Fin K, f j = (if i = j then f j else 0) + (if i ≠ j then f j else 0) := by
    intro j
    by_cases hij : i = j <;> simp [hij]
  rw [Finset.sum_congr rfl fun j _ ↦ h j, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

private lemma sum_abs_eq_diag_add_offDiag {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    (∑ i : Fin K, ∑ j : Fin K, |S i j|) =
      (∑ i : Fin K, |S i i|) +
        (∑ i : Fin K, ∑ j : Fin K, if i ≠ j then |S i j| else 0) := by
  have hrow : ∀ i : Fin K,
      (∑ j : Fin K, |S i j|) = |S i i| + ∑ j : Fin K, if i ≠ j then |S i j| else 0 :=
    fun i ↦ sum_fin_eq_diag_add_offDiag (fun j ↦ |S i j|) i
  simp_rw [hrow, Finset.sum_add_distrib]

/-- The off-diagonal ratio is always nonnegative. -/
theorem offDiagRatio_nonneg {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    0 ≤ offDiagRatio S := by
  rw [offDiagRatio_def]
  positivity

/-- The off-diagonal ratio is bounded above by `1`. -/
theorem offDiagRatio_le_one {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    offDiagRatio S ≤ 1 := by
  rw [offDiagRatio_def, sum_abs_eq_diag_add_offDiag]
  have hd : 0 ≤ ∑ i : Fin K, |S i i| := by positivity
  have ho : 0 ≤ ∑ i : Fin K, ∑ j : Fin K, if i ≠ j then |S i j| else 0 := by positivity
  exact div_le_one_of_le₀ (le_add_of_nonneg_left hd) (add_nonneg hd ho)

/-- If `S` has at least one nonzero diagonal entry, its off-diagonal ratio is strictly
less than `1`. -/
theorem offDiagRatio_lt_one_of_diag_ne_zero {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hdiag : ∃ i, S i i ≠ 0) :
    offDiagRatio S < 1 := by
  obtain ⟨i, hi⟩ := hdiag
  rw [offDiagRatio_def, sum_abs_eq_diag_add_offDiag]
  have hdi : 0 < |S i i| := abs_pos.mpr hi
  have hle : |S i i| ≤ ∑ i' : Fin K, |S i' i'| :=
    Finset.single_le_sum (f := fun i' ↦ |S i' i'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hd : 0 < ∑ i' : Fin K, |S i' i'| := lt_of_lt_of_le hdi hle
  have ho : 0 ≤ ∑ i' : Fin K, ∑ j : Fin K, if i' ≠ j then |S i' j| else 0 := by positivity
  exact (div_lt_one (add_pos_of_pos_of_nonneg hd ho)).mpr (lt_add_of_pos_left _ hd)

/-- If `S` has at least one nonzero off-diagonal entry, its off-diagonal ratio is strictly
positive. -/
theorem offDiagRatio_pos_of_offDiag_ne_zero {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hoff : ∃ i j, i ≠ j ∧ S i j ≠ 0) :
    0 < offDiagRatio S := by
  obtain ⟨i, j, hij, hS⟩ := hoff
  rw [offDiagRatio_def, sum_abs_eq_diag_add_offDiag]
  have hij' : 0 < if i ≠ j then |S i j| else 0 := by
    split_ifs
    exact abs_pos.mpr hS
  have hrow_le : (if i ≠ j then |S i j| else 0) ≤
      ∑ j' : Fin K, if i ≠ j' then |S i j'| else 0 :=
    Finset.single_le_sum (f := fun j' ↦ if i ≠ j' then |S i j'| else 0)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  have hrow : 0 < ∑ j' : Fin K, if i ≠ j' then |S i j'| else 0 := lt_of_lt_of_le hij' hrow_le
  have ho_le : (∑ j' : Fin K, if i ≠ j' then |S i j'| else 0) ≤
      ∑ i' : Fin K, ∑ j' : Fin K, if i' ≠ j' then |S i' j'| else 0 :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin K, if i' ≠ j' then |S i' j'| else 0)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  have ho : 0 < ∑ i' : Fin K, ∑ j' : Fin K, if i' ≠ j' then |S i' j'| else 0 :=
    lt_of_lt_of_le hrow ho_le
  have hd : 0 ≤ ∑ i' : Fin K, |S i' i'| := by positivity
  exact div_pos ho (add_pos_of_nonneg_of_pos hd ho)

/-- The off-diagonal ratio vanishes if and only if all off-diagonal entries of `S` are
zero. -/
theorem offDiagRatio_eq_zero_iff {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    offDiagRatio S = 0 ↔ ∀ i j, i ≠ j → S i j = 0 := by
  rw [offDiagRatio_def, sum_abs_eq_diag_add_offDiag, div_eq_zero_iff]
  have hd : 0 ≤ ∑ i : Fin K, |S i i| := by positivity
  have ho : 0 ≤ ∑ i : Fin K, ∑ j : Fin K, if i ≠ j then |S i j| else 0 := by positivity
  have hsum_iff :
      (∑ i : Fin K, ∑ j : Fin K, if i ≠ j then |S i j| else 0) = 0 ∨
          (∑ i : Fin K, |S i i|) +
            (∑ i : Fin K, ∑ j : Fin K, if i ≠ j then |S i j| else 0) = 0 ↔
        (∑ i : Fin K, ∑ j : Fin K, if i ≠ j then |S i j| else 0) = 0 := by
    constructor
    · rintro (h | h)
      · exact h
      · linarith
    · exact Or.inl
  rw [hsum_iff, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_true_left]
    refine forall_congr' fun i ↦ ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg]
    · simp only [Finset.mem_univ, forall_true_left]
      refine forall_congr' fun j ↦ ?_
      split_ifs with hij
      · simp [hij]
      · simp [hij]
    · intro j _
      positivity
  · intro i _
    positivity

/-- Diagonal matrices have zero off-diagonal ratio. -/
@[simp, grind =]
theorem offDiagRatio_diagonal {K : ℕ} (d : Fin K → ℝ) :
    offDiagRatio (Matrix.diagonal d) = 0 := by
  rw [offDiagRatio_eq_zero_iff]
  intro i j hij
  exact Matrix.diagonal_apply_ne d hij

/-- Isotropic scalar multiples `c • 1` of the identity matrix have zero off-diagonal ratio. -/
@[simp, grind =]
theorem offDiagRatio_scalar_mul_one {K : ℕ} (c : ℝ) :
    offDiagRatio (c • (1 : Matrix (Fin K) (Fin K) ℝ)) = 0 := by
  rw [offDiagRatio_eq_zero_iff]
  intro i j hij
  simp [Matrix.one_apply_ne hij]

/-- A covariance matrix with strictly positive off-diagonal ratio cannot be an isotropic
scalar multiple `σ ^ 2 • 1` of the identity matrix. -/
theorem ne_scalar_mul_one_of_offDiagRatio_pos {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hpos : 0 < offDiagRatio S) (σ : ℝ) :
    S ≠ (σ ^ 2) • (1 : Matrix (Fin K) (Fin K) ℝ) := by
  intro h
  rw [h, offDiagRatio_scalar_mul_one] at hpos
  exact lt_irrefl 0 hpos

/-- Nonzero scalar multiplication preserves the off-diagonal ratio. -/
theorem offDiagRatio_smul {K : ℕ} {c : ℝ} (hc : c ≠ 0) (S : Matrix (Fin K) (Fin K) ℝ) :
    offDiagRatio (c • S) = offDiagRatio S := by
  rw [offDiagRatio_def, offDiagRatio_def]
  have hnum : (∑ i : Fin K, ∑ j : Fin K, if i ≠ j then |(c • S) i j| else 0) =
      |c| * ∑ i : Fin K, ∑ j : Fin K, if i ≠ j then |S i j| else 0 := by
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hden : (∑ i : Fin K, ∑ j : Fin K, |(c • S) i j|) =
      |c| * ∑ i : Fin K, ∑ j : Fin K, |S i j| := by
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hc)

/-- For `0 < K` and nonzero scalar variance `v ≠ 0`, a rank-one constant matrix
`v • Matrix.of (fun _ _ ↦ 1)` has off-diagonal ratio `(K - 1) / K`. -/
theorem offDiagRatio_coherent_shift {K : ℕ} (hK : 0 < K) {v : ℝ} (hv : v ≠ 0) :
    offDiagRatio (v • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ))) = ((K : ℝ) - 1) / K := by
  rw [offDiagRatio_smul hv, offDiagRatio_def]
  have hrow_off : ∀ i : Fin K,
      (∑ j : Fin K, if i ≠ j then |(Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ))) i j| else 0) =
        (K : ℝ) - 1 := by
    intro i
    have hsplit := sum_fin_eq_diag_add_offDiag (fun _ : Fin K ↦ (1 : ℝ)) i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hsplit
    simp only [Matrix.of_apply, abs_one]
    linarith
  have hnum :
      (∑ i : Fin K, ∑ j : Fin K,
        if i ≠ j then |(Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ))) i j| else 0) =
        (K : ℝ) * ((K : ℝ) - 1) := by
    simp_rw [hrow_off, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hden :
      (∑ i : Fin K, ∑ j : Fin K, |(Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ))) i j|) =
        (K : ℝ) * (K : ℝ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hK.ne')

/-- For `0 < K` and `0 < v`, an equicorrelated `K × K` matrix with diagonal `v` and off-diagonal
`ρ * v` has off-diagonal ratio `((K - 1) * |ρ|) / (1 + (K - 1) * |ρ|)`. -/
theorem offDiagRatio_equicorrelated {K : ℕ} (hK : 0 < K) {v : ℝ} (hv : 0 < v) (ρ : ℝ) :
    offDiagRatio (Matrix.of fun i j : Fin K ↦ if i = j then v else ρ * v) =
      ((K : ℝ) - 1) * |ρ| / (1 + ((K : ℝ) - 1) * |ρ|) := by
  have hmat :
      (Matrix.of fun i j : Fin K ↦ if i = j then v else ρ * v) =
        v • Matrix.of (fun i j : Fin K ↦ if i = j then (1 : ℝ) else ρ) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hmat, offDiagRatio_smul hv.ne', offDiagRatio_def]
  have hrow_off : ∀ i : Fin K,
      (∑ j : Fin K, if i ≠ j then |if i = j then (1 : ℝ) else ρ| else 0) =
        ((K : ℝ) - 1) * |ρ| := by
    intro i
    have h1 : ∀ j : Fin K,
        (if i ≠ j then |if i = j then (1 : ℝ) else ρ| else 0) =
          (if i ≠ j then |ρ| else 0) := by
      intro j
      split_ifs <;> rfl
    simp_rw [h1]
    have hsplit := sum_fin_eq_diag_add_offDiag (fun _ : Fin K ↦ |ρ|) i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsplit
    linarith
  have hrow_all : ∀ i : Fin K,
      (∑ j : Fin K, |if i = j then (1 : ℝ) else ρ|) = 1 + ((K : ℝ) - 1) * |ρ| := by
    intro i
    rw [sum_fin_eq_diag_add_offDiag (fun j ↦ |if i = j then (1 : ℝ) else ρ|) i]
    simp only [↓reduceIte, abs_one, hrow_off i]
  have hnum :
      (∑ i : Fin K, ∑ j : Fin K,
        if i ≠ j then |(Matrix.of (fun i' j' : Fin K ↦ if i' = j' then (1 : ℝ) else ρ)) i j|
        else 0) =
        (K : ℝ) * (((K : ℝ) - 1) * |ρ|) := by
    simp only [Matrix.of_apply]
    simp_rw [hrow_off, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hden :
      (∑ i : Fin K, ∑ j : Fin K,
        |(Matrix.of (fun i' j' : Fin K ↦ if i' = j' then (1 : ℝ) else ρ)) i j|) =
        (K : ℝ) * (1 + ((K : ℝ) - 1) * |ρ|) := by
    simp only [Matrix.of_apply]
    simp_rw [hrow_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hK.ne')

end Papers.arxiv_2511_00025

end

end
