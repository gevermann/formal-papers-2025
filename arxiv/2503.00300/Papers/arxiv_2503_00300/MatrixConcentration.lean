module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Liao, Deanna Needell, Hayden
   Schaeffer, "Cauchy Random Features for Operator Learning in Sobolev Space", arXiv:2503.00300
   (v2), https://arxiv.org/abs/2503.00300. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00300.CauchyFeatureSpace
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic

import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.Realify
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Concentration of the Cauchy Random Feature Matrix and Moore–Penrose Pseudoinverse Bounds

Formalizes the data-separation setup, random feature Gram matrix concentration inequality (via
`TauCeti`'s `Matrix.realify` complex-to-real Hermitian block embedding), and Moore–Penrose
pseudoinverse spectral norm estimates of Chunyang Liao, Deanna Needell, and Hayden Schaeffer,
*Cauchy Random Features for Operator Learning in Sobolev Space* (`arXiv:2503.00300v2`). All results
are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_00300.euclidVecNormSq`, `Papers.arxiv_2503_00300.euclidVecNorm`,
  `Papers.arxiv_2503_00300.euclidVecNorm_le_l1Norm`,
  `Papers.arxiv_2503_00300.IsSeparatedPoints`, `Papers.arxiv_2503_00300.randomFeatureMatrix`,
  `Papers.arxiv_2503_00300.matrixL2Norm`
- `Papers.arxiv_2503_00300.matrixL2Norm_le_of_isHermitian_gershgorin`
- `Papers.arxiv_2503_00300.probReal_randomFeatureGram_sub_one_gt_le_half_of_twentyFour`,
  `Papers.arxiv_2503_00300.probReal_randomFeatureGram_sub_one_gt_le_of_twentyFour`,
  `Papers.arxiv_2503_00300.probReal_randomFeatureGram_sub_one_gt_le_half_of_fiftySix`,
  `Papers.arxiv_2503_00300.probReal_randomFeatureGram_sub_one_gt_le_of_fiftySix`,
  `Papers.arxiv_2503_00300.probReal_randomFeatureGram_sub_one_gt_le`,
  `Papers.arxiv_2503_00300.abs_eigenvalues_randomFeatureGram_sub_one_le`
- `Papers.arxiv_2503_00300.moorePenroseMatrix`,
  `Papers.arxiv_2503_00300.matrixL2Norm_sq_le_of_gram_close`,
  `Papers.arxiv_2503_00300.isUnit_mul_conjTranspose_of_gram_close`,
  `Papers.arxiv_2503_00300.isMoorePenroseInverse_moorePenroseMatrix`,
  `Papers.arxiv_2503_00300.matrixL2Norm_moorePenroseMatrix_sq_le`,
  `Papers.arxiv_2503_00300.matrixL2Norm_moorePenroseMatrix_mul_sub_one_le`

## Source correspondence

- `main.tex` (`arXiv:2503.00300v2`), Section `\ref{Sec:RF}`:
  - Assumption `\ref{Assmps:data}`: `euclidVecNorm`, `IsSeparatedPoints`, `randomFeatureMatrix`.
  - Theorem `\ref{Thm_concentration}` and Eq. `\eqref{concentration}`:
    `matrixL2Norm_le_of_isHermitian_gershgorin` (together with `TauCeti`'s `Matrix.realify`),
    `probReal_randomFeatureGram_sub_one_gt_le_half_of_twentyFour`,
    `probReal_randomFeatureGram_sub_one_gt_le_of_twentyFour`,
    `probReal_randomFeatureGram_sub_one_gt_le_half_of_fiftySix`,
    `probReal_randomFeatureGram_sub_one_gt_le_of_fiftySix`,
    `probReal_randomFeatureGram_sub_one_gt_le`, `abs_eigenvalues_randomFeatureGram_sub_one_le`.
  - Proof of Theorem `\ref{rf_term2}` (Gram and pseudoinverse operator norm bounds):
    `moorePenroseMatrix`, `matrixL2Norm_sq_le_of_gram_close`,
    `isUnit_mul_conjTranspose_of_gram_close`, `isMoorePenroseInverse_moorePenroseMatrix`,
    `matrixL2Norm_moorePenroseMatrix_sq_le`, `matrixL2Norm_moorePenroseMatrix_mul_sub_one_le`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_00300

/-! ### Euclidean vector norm, separated points, and random feature matrix -/

section Setup

/-- Squared Euclidean norm `∑ j, (x j)²` of `x : Fin d → ℝ`. -/
def euclidVecNormSq {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ j : Fin d, (x j) ^ 2

/-- Definitional expansion of `euclidVecNormSq`. -/
theorem euclidVecNormSq_def {d : ℕ} (x : Fin d → ℝ) :
    euclidVecNormSq x = ∑ j : Fin d, (x j) ^ 2 := by rfl

/-- Nonnegativity of `euclidVecNormSq`. -/
theorem euclidVecNormSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclidVecNormSq x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean `ℓ²` norm `√(∑ j, (x j)²)` of `x : Fin d → ℝ`. -/
noncomputable def euclidVecNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := Real.sqrt (euclidVecNormSq x)

/-- Definitional expansion of `euclidVecNorm`. -/
theorem euclidVecNorm_def {d : ℕ} (x : Fin d → ℝ) :
    euclidVecNorm x = Real.sqrt (euclidVecNormSq x) := by rfl

/-- Nonnegativity of `euclidVecNorm`. -/
theorem euclidVecNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclidVecNorm x := Real.sqrt_nonneg _

/-- Squaring `euclidVecNorm` recovers `euclidVecNormSq`. -/
@[simp, grind =]
theorem euclidVecNorm_sq {d : ℕ} (x : Fin d → ℝ) : euclidVecNorm x ^ 2 = euclidVecNormSq x :=
  Real.sq_sqrt (euclidVecNormSq_nonneg x)

/-- Comparison between Euclidean `ℓ²` and `ℓ¹` vector norms: `‖x‖₂ ≤ ∑ j, |x j|`. -/
theorem euclidVecNorm_le_l1Norm {d : ℕ} (x : Fin d → ℝ) :
    euclidVecNorm x ≤ ∑ j : Fin d, |x j| := by
  rw [euclidVecNorm_def, Real.sqrt_le_left (sum_nonneg fun _ _ ↦ abs_nonneg _), euclidVecNormSq_def]
  calc
    ∑ j : Fin d, (x j) ^ 2 = ∑ j : Fin d, |x j| * |x j| :=
      sum_congr rfl fun j _ ↦ by rw [← sq_abs, sq]
    _ ≤ ∑ j : Fin d, |x j| * ∑ k : Fin d, |x k| :=
      sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun k : Fin d ↦ |x k|) (fun _ _ ↦ abs_nonneg _) (mem_univ j))
        (abs_nonneg _)
    _ = (∑ j : Fin d, |x j|) ^ 2 := by rw [← sum_mul, sq]

/-- Pairwise Euclidean separation condition `‖xs j - xs j'‖₂ ≥ K` for distinct indices `j ≠ j'`. -/
def IsSeparatedPoints {d m : ℕ} (K : ℝ) (xs : Fin m → Fin d → ℝ) : Prop :=
  ∀ j j' : Fin m, j ≠ j' → K ≤ euclidVecNorm (fun r ↦ xs j r - xs j' r)

/-- Unapplied definitional expansion of `IsSeparatedPoints`. -/
theorem isSeparatedPoints_def {d m : ℕ} (K : ℝ) :
    IsSeparatedPoints (d := d) (m := m) K =
      fun xs ↦ ∀ j j' : Fin m, j ≠ j' → K ≤ euclidVecNorm (fun r ↦ xs j r - xs j' r) := by rfl

/-- Characterization of `IsSeparatedPoints`. -/
@[simp, grind =]
theorem isSeparatedPoints_iff {d m : ℕ} {K : ℝ} {xs : Fin m → Fin d → ℝ} :
    IsSeparatedPoints K xs ↔
      ∀ j j' : Fin m, j ≠ j' → K ≤ euclidVecNorm (fun r ↦ xs j r - xs j' r) := by rfl

/-- Random feature matrix `A ∈ ℂ^{m × N}` with entries `A_{j, k} = exp(i ⟨ω_k, x_j⟩)`. -/
noncomputable def randomFeatureMatrix {d m N : ℕ} (xs : Fin m → Fin d → ℝ)
    (ωs : Fin N → Fin d → ℝ) : Matrix (Fin m) (Fin N) ℂ :=
  Matrix.of fun j k ↦ Complex.exp (Complex.I * ∑ r : Fin d, (ωs k r : ℂ) * (xs j r : ℂ))

/-- Definitional expansion of `randomFeatureMatrix`. -/
theorem randomFeatureMatrix_def {d m N : ℕ} (xs : Fin m → Fin d → ℝ) (ωs : Fin N → Fin d → ℝ) :
    randomFeatureMatrix xs ωs =
      Matrix.of fun j k ↦ Complex.exp (Complex.I * ∑ r : Fin d, (ωs k r : ℂ) * (xs j r : ℂ)) := by
  rfl

/-- Entrywise evaluation of `randomFeatureMatrix`. -/
@[simp, grind =]
theorem randomFeatureMatrix_apply {d m N : ℕ} (xs : Fin m → Fin d → ℝ)
    (ωs : Fin N → Fin d → ℝ) (j : Fin m) (k : Fin N) :
    randomFeatureMatrix xs ωs j k =
      Complex.exp (Complex.I * ∑ r : Fin d, (ωs k r : ℂ) * (xs j r : ℂ)) := by rfl

/-- Induced Euclidean `ℓ²` operator norm of `A : Matrix (Fin m) (Fin n) ℂ` on `EuclideanSpace`. -/
noncomputable def matrixL2Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖

/-- Definitional expansion of `matrixL2Norm`. -/
theorem matrixL2Norm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    matrixL2Norm A = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := by rfl

/-- Agreement of `matrixL2Norm` with the scoped `Matrix.Norms.L2Operator` norm. -/
theorem matrixL2Norm_eq_l2OpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    matrixL2Norm A = ‖A‖ := by rfl

/-- Nonnegativity of `matrixL2Norm`. -/
theorem matrixL2Norm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ matrixL2Norm A :=
  norm_nonneg _

/-- Operator norm bound `‖A x‖₂ ≤ matrixL2Norm A * ‖x‖₂` on `EuclideanSpace`. -/
theorem norm_toEuclideanLin_le_matrixL2Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin A x‖ ≤ matrixL2Norm A * ‖x‖ :=
  (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).le_opNorm x

/-- Subadditivity of `matrixL2Norm`. -/
theorem matrixL2Norm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    matrixL2Norm (A + B) ≤ matrixL2Norm A + matrixL2Norm B := norm_add_le A B

/-- Submultiplicativity of `matrixL2Norm`. -/
theorem matrixL2Norm_mul_le {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) :
    matrixL2Norm (A * B) ≤ matrixL2Norm A * matrixL2Norm B := Matrix.l2_opNorm_mul A B

end Setup

/-! ### Complex Hermitian Gershgorin operator norm bound -/

section GershgorinBound

/-- **Complex Hermitian Gershgorin `ℓ²` operator norm bound**: if every absolute row sum of a
complex Hermitian matrix `H` is bounded above by `B ≥ 0`, then `matrixL2Norm H ≤ B`. -/
theorem matrixL2Norm_le_of_isHermitian_gershgorin {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ j : Fin m, ‖H j j‖ + ∑ k ∈ Finset.univ.erase j, ‖H j k‖ ≤ B) :
    matrixL2Norm H ≤ B := by
  rw [matrixL2Norm_eq_l2OpNorm, hH.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun i ↦ ?_
  have hspec : (hH.eigenvalues i : ℂ) ∈ spectrum ℂ H := by
    rw [hH.spectrum_eq_image_range]; exact ⟨hH.eigenvalues i, ⟨i, rfl⟩, rfl⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Matrix.spectrum_subset_iUnion_gershgorinDisc H hspec)
  rw [Matrix.mem_gershgorinDisc_iff] at hj
  rw [← Complex.norm_real]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add_left hj _).trans
    ((add_comm _ _).trans_le (hrow j)))

end GershgorinBound

/-! ### Concentration of the random feature Gram matrix -/

section Concentration

private noncomputable def singleFeatureGram {d m : ℕ} (xs : Fin m → Fin d → ℝ)
    (ω : Fin d → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k ↦
    Complex.exp (Complex.I * ∑ r : Fin d, (ω r : ℂ) * ((xs j r : ℂ) - (xs k r : ℂ)))

private noncomputable def expectedFeatureGram (d : ℕ) (γ : ℝ≥0) {m : ℕ}
    (xs : Fin m → Fin d → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k ↦ (laplaceKernel d γ (xs j) (xs k) : ℂ)

private lemma randomFeatureGram_eq_sum_singleFeatureGram {d m N : ℕ} (xs : Fin m → Fin d → ℝ)
    (ωs : Fin N → Fin d → ℝ) :
    randomFeatureMatrix xs ωs * (randomFeatureMatrix xs ωs)ᴴ =
      ∑ ℓ : Fin N, singleFeatureGram xs (ωs ℓ) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, randomFeatureMatrix_apply,
    Matrix.sum_apply, singleFeatureGram, Matrix.of_apply, RCLike.star_def]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  have hreal : (∑ r : Fin d, (ωs ℓ r : ℂ) * (xs k r : ℂ)) =
      ((∑ r : Fin d, ωs ℓ r * xs k r : ℝ) : ℂ) := by push_cast; rfl
  rw [hreal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← hreal,
    ← Complex.exp_add]
  congr 1; rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, ← sum_sub_distrib]
  exact congrArg (Complex.I * ·) (sum_congr rfl fun r _ ↦ by ring)

private lemma isHermitian_singleFeatureGram {d m : ℕ} (xs : Fin m → Fin d → ℝ) (ω : Fin d → ℝ) :
    (singleFeatureGram xs ω).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, singleFeatureGram, Matrix.of_apply, RCLike.star_def]
  have hreal : (∑ r : Fin d, (ω r : ℂ) * ((xs k r : ℂ) - (xs j r : ℂ))) =
      ((∑ r : Fin d, ω r * (xs k r - xs j r) : ℝ) : ℂ) := by push_cast; rfl
  rw [hreal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← hreal]
  congr 1; rw [neg_mul, ← mul_neg, ← sum_neg_distrib]
  exact congrArg (Complex.I * ·) (sum_congr rfl fun r _ ↦ by ring)

private lemma singleFeatureGram_mul_self {d m : ℕ} (xs : Fin m → Fin d → ℝ) (ω : Fin d → ℝ) :
    singleFeatureGram xs ω * singleFeatureGram xs ω = (m : ℝ) • singleFeatureGram xs ω := by
  ext j k
  simp only [Matrix.mul_apply, singleFeatureGram, Matrix.of_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.ofReal_natCast]
  have hterm : ∀ p : Fin m,
      Complex.exp (Complex.I * ∑ r : Fin d, (ω r : ℂ) * ((xs j r : ℂ) - (xs p r : ℂ))) *
        Complex.exp (Complex.I * ∑ r : Fin d, (ω r : ℂ) * ((xs p r : ℂ) - (xs k r : ℂ))) =
      Complex.exp (Complex.I * ∑ r : Fin d, (ω r : ℂ) * ((xs j r : ℂ) - (xs k r : ℂ))) := fun p ↦ by
    rw [← Complex.exp_add, ← mul_add, ← sum_add_distrib]
    exact congrArg (Complex.exp ∘ (Complex.I * ·)) (sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma isHermitian_expectedFeatureGram {d m : ℕ} (γ : ℝ≥0) (xs : Fin m → Fin d → ℝ) :
    (expectedFeatureGram d γ xs).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, expectedFeatureGram, Matrix.of_apply, RCLike.star_def,
    Complex.conj_ofReal, Complex.ofReal_inj, laplaceKernel_def]
  congr 2; congr 1; exact sum_congr rfl fun r _ ↦ abs_sub_comm (xs k r) (xs j r)

private lemma laplaceKernel_offDiag_le {d m : ℕ} {K η : ℝ} {γ : ℝ≥0} {xs : Fin m → Fin d → ℝ}
    (hm : 0 < m) (hK : 0 < K) (hη0 : 0 < η) (hsep : IsSeparatedPoints K xs)
    (hcondγ : K⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ : ℝ)) {j k : Fin m} (hjk : k ≠ j) :
    laplaceKernel d γ (xs j) (xs k) ≤ η / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdist : K ≤ ∑ r : Fin d, |xs j r - xs k r| :=
    (hsep j k hjk.symm).trans (euclidVecNorm_le_l1Norm fun r ↦ xs j r - xs k r)
  have hlog : Real.log ((m : ℝ) / η) ≤ (γ : ℝ) * K :=
    (show Real.log ((m : ℝ) / η) = K * (K⁻¹ * Real.log ((m : ℝ) / η)) by
      field_simp [hK.ne']).trans_le
      ((mul_le_mul_of_nonneg_left hcondγ hK.le).trans_eq (mul_comm _ _))
  rw [laplaceKernel_def, ← Real.exp_log (div_pos hη0 hm_pos)]
  refine Real.exp_le_exp.mpr ?_
  have h1 := mul_le_mul_of_nonneg_left hdist γ.coe_nonneg
  rw [Real.log_div hη0.ne' hm_pos.ne', ← neg_sub, ← Real.log_div hm_pos.ne' hη0.ne']
  linarith

private lemma matrixL2Norm_expectedFeatureGram_sub_one_le {d m : ℕ} {K η : ℝ} {γ : ℝ≥0}
    {xs : Fin m → Fin d → ℝ} (hm : 0 < m) (hK : 0 < K) (hη0 : 0 < η)
    (hsep : IsSeparatedPoints K xs) (hcondγ : K⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ : ℝ)) :
    matrixL2Norm (expectedFeatureGram d γ xs - 1) ≤ η := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine matrixL2Norm_le_of_isHermitian_gershgorin
    ((isHermitian_expectedFeatureGram γ xs).sub Matrix.isHermitian_one) hη0.le fun j ↦ ?_
  rw [show (expectedFeatureGram d γ xs - 1) j j = 0 by
      simp [expectedFeatureGram, laplaceKernel_def], norm_zero, zero_add]
  refine (sum_le_sum (g := fun _ ↦ η / (m : ℝ)) fun k hk ↦ ?_).trans ?_
  · have hkj : k ≠ j := ne_of_mem_erase hk
    rw [show (expectedFeatureGram d γ xs - 1) j k = (laplaceKernel d γ (xs j) (xs k) : ℂ) by
        simp [expectedFeatureGram, hkj.symm], Complex.norm_real,
      Real.norm_of_nonneg (by rw [laplaceKernel_def]; positivity)]
    exact laplaceKernel_offDiag_le hm hK hη0 hsep hcondγ hkj
  · rw [sum_const, nsmul_eq_mul]
    conv_rhs => rw [← mul_div_cancel₀ η hm_pos.ne']
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hη0.le hm_pos.le)
    exact_mod_cast (card_erase_le (s := (Finset.univ : Finset (Fin m)))).trans_eq (by simp)

private lemma matrixL2Norm_centeredFeatureGram_le {d m : ℕ} {K η : ℝ} {γ : ℝ≥0}
    {xs : Fin m → Fin d → ℝ} (hm : 0 < m) (hK : 0 < K) (hη0 : 0 < η)
    (hsep : IsSeparatedPoints K xs) (hcondγ : K⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ : ℝ))
    (ω : Fin d → ℝ) :
    matrixL2Norm (singleFeatureGram xs ω - expectedFeatureGram d γ xs) ≤ (m : ℝ) + η := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine matrixL2Norm_le_of_isHermitian_gershgorin
    ((isHermitian_singleFeatureGram xs ω).sub (isHermitian_expectedFeatureGram γ xs))
    (by positivity) fun j ↦ ?_
  rw [show (singleFeatureGram xs ω - expectedFeatureGram d γ xs) j j = 0 by
      simp [singleFeatureGram, expectedFeatureGram, laplaceKernel_def], norm_zero, zero_add]
  refine (sum_le_sum (g := fun _ ↦ 1 + η / (m : ℝ)) fun k hk ↦
    (norm_sub_le _ _).trans ?_).trans ?_
  · have hkj : k ≠ j := ne_of_mem_erase hk
    have hunit : ‖singleFeatureGram xs ω j k‖ = 1 := by
      simp only [singleFeatureGram, Matrix.of_apply]
      rw [show (∑ r : Fin d, (ω r : ℂ) * ((xs j r : ℂ) - (xs k r : ℂ))) =
        ((∑ r : Fin d, ω r * (xs j r - xs k r) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp_I_mul_ofReal]
    rw [hunit]; refine add_le_add_right ?_ 1
    simp only [expectedFeatureGram, Matrix.of_apply, Complex.norm_real]
    rw [Real.norm_of_nonneg (by rw [laplaceKernel_def]; positivity)]
    exact laplaceKernel_offDiag_le hm hK hη0 hsep hcondγ hkj
  · rw [sum_const, nsmul_eq_mul, show (m : ℝ) + η = (m : ℝ) * (1 + η / (m : ℝ)) by
      rw [mul_add, mul_one, mul_div_cancel₀ η hm_pos.ne']]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (card_erase_le (s := (Finset.univ : Finset (Fin m)))).trans_eq (by simp)

private lemma measurable_centeredRealBlock {d m : ℕ} (γ : ℝ≥0) (xs : Fin m → Fin d → ℝ) :
    Measurable fun ω : Fin d → ℝ ↦
      (singleFeatureGram xs ω - expectedFeatureGram d γ xs).realify := by
  refine Continuous.measurable (γ := (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → ℝ)
    (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
      Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr, Matrix.sub_apply,
      singleFeatureGram, expectedFeatureGram, Matrix.of_apply, RCLike.re_to_complex,
      RCLike.im_to_complex] <;>
    fun_prop

private lemma integral_centeredRealBlock_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0) (xs : Fin m → Fin d → ℝ) {X : Ω → Fin d → ℝ}
    (hX : HasLaw X (tensorCauchyMeasure d γ) P)
    (hint : Integrable (fun ω ↦
      (singleFeatureGram xs (X ω) - expectedFeatureGram d γ xs).realify) P) :
    (∫ ω, (singleFeatureGram xs (X ω) - expectedFeatureGram d γ xs).realify ∂P) = 0 := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hexp_int : ∀ j k : Fin m,
      Integrable (fun v : Fin d → ℝ ↦ singleFeatureGram xs v j k)
        (tensorCauchyMeasure d γ) := fun j k ↦ by
    refine Integrable.of_bound
      (Continuous.measurable (by simp only [singleFeatureGram, Matrix.of_apply]; fun_prop)
        |>.aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [singleFeatureGram, Matrix.of_apply]
    rw [show (∑ q : Fin d, (v q : ℂ) * ((xs j q : ℂ) - (xs k q : ℂ))) =
      ((∑ q : Fin d, v q * (xs j q - xs k q) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_I_mul_ofReal]
  have hint_sub : ∀ j k : Fin m,
      Integrable (fun ω ↦ singleFeatureGram xs (X ω) j k - expectedFeatureGram d γ xs j k) P :=
    fun j k ↦ (hX.integrable_comp (hexp_int j k)).sub (integrable_const _)
  have hsub_zero : ∀ j k : Fin m,
      (∫ ω, (singleFeatureGram xs (X ω) j k - expectedFeatureGram d γ xs j k) ∂P) = 0 :=
    fun j k ↦ by
      have hexp_eq : (∫ ω, singleFeatureGram xs (X ω) j k ∂P) = expectedFeatureGram d γ xs j k := by
        simpa only [Function.comp_def, singleFeatureGram, expectedFeatureGram, Matrix.of_apply]
          using (hX.integral_comp (hexp_int j k).aestronglyMeasurable).trans
            (integral_exp_inner_sub_tensorCauchyMeasure hγ (xs j) (xs k))
      exact (integral_sub (hX.integrable_comp (hexp_int j k)) (integrable_const _)).trans (by
        dsimp only [Function.comp_apply]
        rw [hexp_eq, integral_const, probReal_univ, one_smul, sub_self])
  ext r s
  let L : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M r s, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [show (∫ ω, (singleFeatureGram xs (X ω) - expectedFeatureGram d γ xs).realify ∂P) r s =
      ∫ ω, ((singleFeatureGram xs (X ω) - expectedFeatureGram d γ xs).realify) r s ∂P from
      (L.integral_comp_comm hint).symm, Matrix.zero_apply]
  rcases r with j | j <;> rcases s with k | k
  · simpa [RCLike.re_to_complex, hsub_zero j k] using
      Complex.reCLM.integral_comp_comm (hint_sub j k)
  · simp only [Matrix.realify_apply_inl_inr, RCLike.im_to_complex]
    rw [integral_neg]
    simpa [hsub_zero j k] using congrArg Neg.neg (Complex.imCLM.integral_comp_comm (hint_sub j k))
  · simpa [RCLike.im_to_complex, hsub_zero j k] using
      Complex.imCLM.integral_comp_comm (hint_sub j k)
  · simpa [RCLike.re_to_complex, hsub_zero j k] using
      Complex.reCLM.integral_comp_comm (hint_sub j k)

private lemma probReal_randomFeatureGram_sub_one_gt_le_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d m N : ℕ} {K η : ℝ} {γ : ℝ≥0} {xs : Fin m → Fin d → ℝ}
    {ωs : Fin N → Ω → (Fin d → ℝ)} (hm : 0 < m) (hN : 0 < N) (hK : 0 < K) (hγ : γ ≠ 0)
    (hη0 : 0 < η) (hη1 : η < 1) (hsep : IsSeparatedPoints K xs)
    (hcondγ : K⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ : ℝ)) (h_indep : iIndepFun ωs P)
    (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
        (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1)} ≤
      8 * (m : ℝ) * Real.exp (-((N : ℝ) * η ^ 2) / (5 * (m : ℝ) + 9)) := by
  let _ : IsProbabilityMeasure P := (h_law ⟨0, hN⟩).isProbabilityMeasure
  let _ : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl ⟨0, hm⟩⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set M := expectedFeatureGram d γ xs
  set RM := M.realify
  set f : (Fin d → ℝ) → Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    fun v ↦ (singleFeatureGram xs v - M).realify
  set Z : Fin N → Ω → Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := fun ℓ ω ↦ f (ωs ℓ ω)
  have hf_meas : Measurable f := measurable_centeredRealBlock γ xs
  have hZ_ind : iIndepFun Z P := h_indep.comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hZ_meas : ∀ ℓ : Fin N, AEMeasurable (Z ℓ) P :=
    fun ℓ ↦ hf_meas.comp_aemeasurable (h_law ℓ).aemeasurable
  set b : ℝ := (m : ℝ) + η
  have hZ_symm : ∀ ℓ ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ ω ∂P, (Z ℓ ω).IsSymm :=
    fun ℓ _ ↦ Filter.Eventually.of_forall fun ω ↦
      ((isHermitian_singleFeatureGram xs (ωs ℓ ω)).sub
        (isHermitian_expectedFeatureGram γ xs)).isSymm_realify
  have hZ_bdd_all : ∀ ℓ : Fin N, ∀ ω : Ω, ‖Z ℓ ω‖ ≤ b := fun ℓ ω ↦ by
    rw [show ‖Z ℓ ω‖ = matrixL2Norm (singleFeatureGram xs (ωs ℓ ω) - M) from
      (Matrix.l2_opNorm_realify _).trans (matrixL2Norm_eq_l2OpNorm _).symm]
    exact matrixL2Norm_centeredFeatureGram_le hm hK hη0 hsep hcondγ (ωs ℓ ω)
  have hZ_bdd : ∀ ℓ ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ ω ∂P, ‖Z ℓ ω‖ ≤ b :=
    fun ℓ _ ↦ Filter.Eventually.of_forall (hZ_bdd_all ℓ)
  have hZ_int : ∀ ℓ : Fin N, Integrable (Z ℓ) P := fun ℓ ↦
    Integrable.of_bound (hZ_meas ℓ).aestronglyMeasurable b
      (Filter.Eventually.of_forall (hZ_bdd_all ℓ))
  have hZ_mean : ∀ ℓ ∈ (Finset.univ : Finset (Fin N)), ∫ ω, Z ℓ ω ∂P = 0 :=
    fun ℓ _ ↦ integral_centeredRealBlock_eq_zero hγ xs (h_law ℓ) (hZ_int ℓ)
  have hM_sub : matrixL2Norm (M - 1) ≤ η :=
    matrixL2Norm_expectedFeatureGram_sub_one_le hm hK hη0 hsep hcondγ
  have hRM_norm : ‖RM‖ ≤ 1 + η := by
    rw [show ‖RM‖ = matrixL2Norm M from
        (Matrix.l2_opNorm_realify M).trans (matrixL2Norm_eq_l2OpNorm M).symm,
      show M = (M - 1) + 1 by abel]
    exact (matrixL2Norm_add_le _ _).trans
      ((add_le_add hM_sub Matrix.l2_opNorm_one_le).trans_eq (add_comm _ _))
  have hRM_symm : RM.IsSymm := (isHermitian_expectedFeatureGram γ xs).isSymm_realify
  have hRM_le : RM ≤ (1 + η) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :=
    (hRM_symm.lambdaMax_le_iff_le_smul_one (1 + η)).mp (hRM_symm.lambdaMax_le_norm.trans hRM_norm)
  set v0 : ℝ := (m : ℝ) * (1 + η) + (1 + η) ^ 2
  set v : ℝ := (N : ℝ) * v0
  have hv_pos : 0 < v := mul_pos hN_pos (by positivity)
  set V : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := v • 1
  have hV_psd : V.PosSemidef := Matrix.PosSemidef.one.smul hv_pos.le
  have hV_term : ∀ ℓ : Fin N, (∫ ω, (Z ℓ ω) ^ 2 ∂P) = (m : ℝ) • RM - RM ^ 2 := fun ℓ ↦ by
    set RW : Ω → Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
      fun ω ↦ (singleFeatureGram xs (ωs ℓ ω)).realify
    have hRW_int : Integrable RW P := by
      rw [show RW = fun ω ↦ Z ℓ ω + RM from
        funext fun ω ↦ by simp [RW, Z, f, RM, sub_eq_add_neg]]
      exact (hZ_int ℓ).add (integrable_const RM)
    have hRW_mean : ∫ ω, RW ω ∂P = RM := by
      rw [show RW = fun ω ↦ Z ℓ ω + RM from
          funext fun ω ↦ by simp [RW, Z, f, RM, sub_eq_add_neg],
        integral_add (hZ_int ℓ) (integrable_const RM), hZ_mean ℓ (mem_univ ℓ), zero_add,
        integral_const, probReal_univ, one_smul]
    let LmulR : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ →L[ℝ]
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ X * RM, map_add' := fun X Y ↦ add_mul X Y RM,
        map_smul' := fun c X ↦ smul_mul_assoc c X RM }
    let RmulL : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ →L[ℝ]
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ RM * X, map_add' := fun X Y ↦ mul_add RM X Y,
        map_smul' := fun c X ↦ mul_smul_comm c RM X }
    have hsq_expand : ∀ ω, (Z ℓ ω) ^ 2 =
        (((m : ℝ) • RW ω - LmulR (RW ω)) - RmulL (RW ω)) + RM ^ 2 := fun ω ↦ by
      have hc : (singleFeatureGram xs (ωs ℓ ω) - M) * (singleFeatureGram xs (ωs ℓ ω) - M) =
          (m : ℝ) • singleFeatureGram xs (ωs ℓ ω) - singleFeatureGram xs (ωs ℓ ω) * M -
            M * singleFeatureGram xs (ωs ℓ ω) + M * M := by
        rw [mul_sub, sub_mul, sub_mul, singleFeatureGram_mul_self]; abel
      rw [sq, ← Matrix.realify_mul, hc]
      simp only [LmulR, RmulL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, sub_eq_add_neg, Matrix.realify_add, Matrix.realify_neg, Matrix.realify_smul,
        sq, Matrix.realify_mul, RW, RM]
    have h1 : Integrable (fun ω ↦ (m : ℝ) • RW ω) P := hRW_int.smul (m : ℝ)
    have h2 : Integrable (fun ω ↦ LmulR (RW ω)) P := LmulR.integrable_comp hRW_int
    have h3 : Integrable (fun ω ↦ RmulL (RW ω)) P := RmulL.integrable_comp hRW_int
    have h12 : Integrable (fun ω ↦ (m : ℝ) • RW ω - LmulR (RW ω)) P := h1.sub h2
    have h123 : Integrable (fun ω ↦ ((m : ℝ) • RW ω - LmulR (RW ω)) - RmulL (RW ω)) P :=
      h12.sub h3
    rw [show (fun ω ↦ (Z ℓ ω) ^ 2) =
        fun ω ↦ (((m : ℝ) • RW ω - LmulR (RW ω)) - RmulL (RW ω)) + RM ^ 2 from funext hsq_expand,
      integral_add h123 (integrable_const _), integral_sub h12 h3, integral_sub h1 h2,
      integral_smul, LmulR.integral_comp_comm hRW_int, RmulL.integral_comp_comm hRW_int,
      hRW_mean, integral_const, probReal_univ, one_smul]
    simp only [LmulR, RmulL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, ← sq]
    abel
  have hV_le : ∑ ℓ ∈ (Finset.univ : Finset (Fin N)), ∫ ω, (Z ℓ ω) ^ 2 ∂P ≤ V := by
    simp_rw [hV_term]
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    have hsingle : (v0 • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) -
        ((m : ℝ) • RM - RM ^ 2)).PosSemidef := by
      have hdecomp : v0 • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) -
          ((m : ℝ) • RM - RM ^ 2) =
          (m : ℝ) • ((1 + η) • 1 - RM) + RMᴴ * RM + (1 + η) ^ 2 • 1 := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hRM_symm.eq, ← sq]
        simp only [v0, add_smul, mul_smul, smul_sub]; abel
      rw [hdecomp]
      exact (((Matrix.le_iff.mp hRM_le).smul hm_pos.le).add
        (Matrix.posSemidef_conjTranspose_mul_self RM)).add
        (Matrix.PosSemidef.one.smul (sq_nonneg _))
    rw [Matrix.le_iff, show V - (N : ℝ) • ((m : ℝ) • RM - RM ^ 2) =
      (N : ℝ) • (v0 • 1 - ((m : ℝ) • RM - RM ^ 2)) by simp only [V, v, mul_smul, smul_sub]]
    exact hsingle.smul hN_pos.le
  set s : ℝ := (N : ℝ) * η
  have hs_pos : 0 < s := mul_pos hN_pos hη0
  have hbern := Matrix.intrinsic_matrix_bernstein_norm hZ_ind hZ_meas (by positivity) hZ_symm
    hZ_mean hZ_bdd hV_psd hV_le hs_pos.le (Or.inl hs_pos)
  have hsubset :
      {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
        (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
          (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1)} ⊆
      {ω | s ≤ ‖∑ ℓ ∈ (Finset.univ : Finset (Fin N)), Z ℓ ω‖} := fun ω hω ↦ by
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    have hsplit : (N : ℂ)⁻¹ • (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
        (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1 =
        (N : ℝ)⁻¹ • (∑ ℓ : Fin N, (singleFeatureGram xs (ωs ℓ ω) - M)) + (M - 1) := by
      rw [randomFeatureGram_eq_sum_singleFeatureGram, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ hN_pos.ne', one_smul]
      ext j k; simp [Complex.real_smul]
    have hnorm_sum : ‖∑ ℓ : Fin N, Z ℓ ω‖ =
        matrixL2Norm (∑ ℓ : Fin N, (singleFeatureGram xs (ωs ℓ ω) - M)) := by
      have hsum : (∑ ℓ : Fin N, Z ℓ ω) =
          (∑ ℓ : Fin N, (singleFeatureGram xs (ωs ℓ ω) - M)).realify := by
        simpa [Z, f] using
          (map_sum (Matrix.realifyLinearMap (Fin m) (Fin m) ℂ)
            (fun ℓ ↦ singleFeatureGram xs (ωs ℓ ω) - M) Finset.univ).symm
      rw [hsum, Matrix.l2_opNorm_realify, matrixL2Norm_eq_l2OpNorm]
    have htri : matrixL2Norm ((N : ℂ)⁻¹ • (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
        (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1) ≤
        (N : ℝ)⁻¹ * ‖∑ ℓ : Fin N, Z ℓ ω‖ + η := by
      rw [hsplit]
      refine (matrixL2Norm_add_le _ _).trans (add_le_add ?_ hM_sub)
      rw [matrixL2Norm_eq_l2OpNorm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le),
        hnorm_sum, matrixL2Norm_eq_l2OpNorm]
    exact (mul_le_mul_of_nonneg_left (by linarith : η ≤ (N : ℝ)⁻¹ * ‖∑ ℓ : Fin N, Z ℓ ω‖)
      hN_pos.le).trans_eq (mul_inv_cancel_left₀ hN_pos.ne' _)
  have hdim : V.intrinsicDim = 2 * (m : ℝ) := by
    rw [Matrix.intrinsicDim_smul_of_pos _ hv_pos, Matrix.intrinsicDim_one]
    simp [Fintype.card_sum, Fintype.card_fin, two_mul]
  have hV_norm : ‖V‖ ≤ v := by
    rw [show ‖V‖ = |v| * ‖(1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)‖ from norm_smul v 1,
      abs_of_pos hv_pos]
    exact (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hv_pos.le).trans_eq (mul_one v)
  have hexp_le : -(s ^ 2 / 2) / (‖V‖ + b * s / 3) ≤
      -((N : ℝ) * η ^ 2) / (5 * (m : ℝ) + 9) := by
    have hden_pos : 0 < ‖V‖ + b * s / 3 :=
      add_pos_of_nonneg_of_pos (norm_nonneg V) (by positivity)
    have hden_le : 2 * (‖V‖ + b * s / 3) ≤ (N : ℝ) * (5 * (m : ℝ) + 9) := by
      have h1 : 2 * (v + b * s / 3) ≤ (N : ℝ) * (5 * (m : ℝ) + 9) := by
        simp only [v, v0, b, s]; nlinarith [hη0, hη1, hm_pos, hN_pos]
      linarith
    rw [neg_div, neg_div, neg_le_neg_iff,
      div_le_div_iff₀ (by positivity : 0 < 5 * (m : ℝ) + 9) hden_pos,
      show s ^ 2 / 2 = (N : ℝ) ^ 2 * η ^ 2 / 2 by simp [s, mul_pow]]
    nlinarith [hden_le, sq_nonneg η, hN_pos]
  refine (measureReal_mono hsubset).trans (hbern.trans ?_)
  rw [hdim, show 4 * (2 * (m : ℝ)) = 8 * (m : ℝ) by ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)

private lemma eight_mul_exp_neg_four_log_le_half {m : ℕ} {δ : ℝ} (hm : 0 < m)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    8 * (m : ℝ) * Real.exp (-(4 * Real.log (2 * (m : ℝ) / δ))) ≤ δ / 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  set u : ℝ := 2 * (m : ℝ) / δ
  have hu_pos : 0 < u := div_pos (by positivity) hδ0
  calc
    8 * (m : ℝ) * Real.exp (-(4 * Real.log u))
      = δ ^ 4 / (2 * (m : ℝ) ^ 3) := by
          rw [Real.exp_neg, show (4 : ℝ) * Real.log u = Real.log (u ^ 4) by
            rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hu_pos 4)]
          simp only [u]; field_simp [hm_pos.ne', hδ0.ne']; ring
    _ ≤ δ / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]
          have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
          have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
          nlinarith [mul_le_mul_of_nonneg_right hδ3 hδ0.le,
            mul_le_mul_of_nonneg_left hm3 hδ0.le]

/-- **Concentration of the random feature Gram matrix (half-`δ` bound for `C = 24`, `9 ≤ m`)**:
under `IsSeparatedPoints K xs`, `24 η⁻² m log(2 m / δ) ≤ N`, and `K⁻¹ log(m / η) ≤ γ`,
`P(‖N⁻¹ A A* - I_m‖₂ > 2 η) ≤ δ / 2`. -/
theorem probReal_randomFeatureGram_sub_one_gt_le_half_of_twentyFour
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m N : ℕ} {K δ η : ℝ} {γ : ℝ≥0} {xs : Fin m → Fin d → ℝ}
    {ωs : Fin N → Ω → (Fin d → ℝ)}
    (hm : 9 ≤ m) (hN : 0 < N) (hK : 0 < K) (hγ : γ ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) (hsep : IsSeparatedPoints K xs)
    (hcondN : 24 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγ : K⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ : ℝ))
    (h_indep : iIndepFun ωs P) (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
        (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1)} ≤ δ / 2 := by
  have hm9 : (9 : ℝ) ≤ m := by exact_mod_cast hm
  set u : ℝ := 2 * (m : ℝ) / δ
  have hu_gt1 : 1 < u := by rw [one_lt_div hδ0]; linarith
  have hlog_pos : 0 < Real.log u := Real.log_pos hu_gt1
  have hNη : 24 * (m : ℝ) * Real.log u ≤ (N : ℝ) * η ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hcondN (sq_nonneg η)
    have hη2 : η⁻¹ ^ 2 * η ^ 2 = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hη0.ne')]
    rwa [show 24 * η⁻¹ ^ 2 * (m : ℝ) * Real.log u * η ^ 2 =
      24 * (m : ℝ) * Real.log u * (η⁻¹ ^ 2 * η ^ 2) by ring, hη2, mul_one] at hmul
  have hquot : 4 * Real.log u ≤ ((N : ℝ) * η ^ 2) / (5 * (m : ℝ) + 9) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  refine (probReal_randomFeatureGram_sub_one_gt_le_exp (by omega) hN hK hγ hη0 hη1 hsep hcondγ
    h_indep h_law).trans ?_
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; linarith))
    (by positivity)).trans (eight_mul_exp_neg_four_log_le_half (by omega) hδ0 hδ1)

/-- **Concentration of the random feature Gram matrix (explicit constant `24` for `9 ≤ m`)**:
under `IsSeparatedPoints K xs`, `24 η⁻² m log(2 m / δ) ≤ N`, and `K⁻¹ log(m / η) ≤ γ`,
`P(‖N⁻¹ A A* - I_m‖₂ > 2 η) ≤ δ`. -/
theorem probReal_randomFeatureGram_sub_one_gt_le_of_twentyFour
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m N : ℕ} {K δ η : ℝ} {γ : ℝ≥0} {xs : Fin m → Fin d → ℝ}
    {ωs : Fin N → Ω → (Fin d → ℝ)}
    (hm : 9 ≤ m) (hN : 0 < N) (hK : 0 < K) (hγ : γ ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) (hsep : IsSeparatedPoints K xs)
    (hcondN : 24 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγ : K⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ : ℝ))
    (h_indep : iIndepFun ωs P) (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
        (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1)} ≤ δ :=
  (probReal_randomFeatureGram_sub_one_gt_le_half_of_twentyFour hm hN hK hγ hδ0 hδ1 hη0 hη1
    hsep hcondN hcondγ h_indep h_law).trans (by linarith)

/-- **Concentration of the random feature Gram matrix (half-`δ` bound for `C = 56`, all `m`)**:
under `IsSeparatedPoints K xs`, `56 η⁻² m log(2 m / δ) ≤ N`, and `K⁻¹ log(m / η) ≤ γ`,
`P(‖N⁻¹ A A* - I_m‖₂ > 2 η) ≤ δ / 2`. -/
theorem probReal_randomFeatureGram_sub_one_gt_le_half_of_fiftySix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m N : ℕ} {K δ η : ℝ} {γ : ℝ≥0} {xs : Fin m → Fin d → ℝ}
    {ωs : Fin N → Ω → (Fin d → ℝ)}
    (hN : 0 < N) (hK : 0 < K) (hγ : γ ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) (hsep : IsSeparatedPoints K xs)
    (hcondN : 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγ : K⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ : ℝ))
    (h_indep : iIndepFun ωs P) (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
        (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1)} ≤ δ / 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hempty : {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
        (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
          (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at hω
      rw [Subsingleton.elim ((N : ℂ)⁻¹ • (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
        (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1) 0,
        matrixL2Norm_eq_l2OpNorm, norm_zero] at hω
      linarith
    rw [hempty, measureReal_empty]
    positivity
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    set u : ℝ := 2 * (m : ℝ) / δ
    have hu_gt1 : 1 < u := by rw [one_lt_div hδ0]; linarith
    have hlog_pos : 0 < Real.log u := Real.log_pos hu_gt1
    have hNη : 56 * (m : ℝ) * Real.log u ≤ (N : ℝ) * η ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hcondN (sq_nonneg η)
      have hη2 : η⁻¹ ^ 2 * η ^ 2 = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hη0.ne')]
      rwa [show 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log u * η ^ 2 =
        56 * (m : ℝ) * Real.log u * (η⁻¹ ^ 2 * η ^ 2) by ring, hη2, mul_one] at hmul
    have hquot : 4 * Real.log u ≤ ((N : ℝ) * η ^ 2) / (5 * (m : ℝ) + 9) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    refine (probReal_randomFeatureGram_sub_one_gt_le_exp hm hN hK hγ hη0 hη1 hsep hcondγ
      h_indep h_law).trans ?_
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; linarith))
      (by positivity)).trans (eight_mul_exp_neg_four_log_le_half hm hδ0 hδ1)

/-- **Concentration of the random feature Gram matrix (explicit constant `56`, all `m`)**:
under `IsSeparatedPoints K xs`, `56 η⁻² m log(2 m / δ) ≤ N`, and `K⁻¹ log(m / η) ≤ γ`,
`P(‖N⁻¹ A A* - I_m‖₂ > 2 η) ≤ δ`. -/
theorem probReal_randomFeatureGram_sub_one_gt_le_of_fiftySix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m N : ℕ} {K δ η : ℝ} {γ : ℝ≥0} {xs : Fin m → Fin d → ℝ}
    {ωs : Fin N → Ω → (Fin d → ℝ)}
    (hN : 0 < N) (hK : 0 < K) (hγ : γ ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) (hsep : IsSeparatedPoints K xs)
    (hcondN : 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγ : K⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ : ℝ))
    (h_indep : iIndepFun ωs P) (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
        (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1)} ≤ δ :=
  (probReal_randomFeatureGram_sub_one_gt_le_half_of_fiftySix hN hK hγ hδ0 hδ1 hη0 hη1
    hsep hcondN hcondγ h_indep h_law).trans (by linarith)

/-- **Concentration property of the Cauchy random feature matrix (universal constant form)**:
there exists a universal constant `C > 0` independent of `d, m, N, K, γ, δ, η` such that whenever
`0 < N`, `0 < K`, `γ ≠ 0`, `δ, η ∈ (0, 1)`, `IsSeparatedPoints K xs`,
`C η⁻² m log(2 m / δ) ≤ N`, and `K⁻¹ log(m / η) ≤ γ`, `‖N⁻¹ A A* - I_m‖₂ ≤ 2 η` holds with
probability at least `1 - δ`. -/
theorem probReal_randomFeatureGram_sub_one_gt_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {d m N : ℕ} {K δ η : ℝ} {γ : ℝ≥0} {xs : Fin m → Fin d → ℝ}
      {ωs : Fin N → Ω → (Fin d → ℝ)},
      0 < N → 0 < K → γ ≠ 0 → 0 < δ → δ < 1 → 0 < η → η < 1 →
      IsSeparatedPoints K xs →
      C * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ) →
      K⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ : ℝ) →
      iIndepFun ωs P →
      (∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) →
      P.real {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
        (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
          (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1)} ≤ δ :=
  ⟨56, by positivity, fun hN hK hγ hδ0 hδ1 hη0 hη1 hsep hcondN hcondγ h_indep h_law ↦
    probReal_randomFeatureGram_sub_one_gt_le_of_fiftySix hN hK hγ hδ0 hδ1 hη0 hη1 hsep
      hcondN hcondγ h_indep h_law⟩

end Concentration

/-! ### Eigenvalue, Moore–Penrose pseudoinverse, and projection operator norm bounds -/

section MoorePenroseBounds

/-- Hermitianness of the normalized Gram matrix `N⁻¹ A A*`. -/
theorem isHermitian_scaledGram {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℂ) :
    ((N : ℂ)⁻¹ • (A * Aᴴ)).IsHermitian := by
  rw [show (N : ℂ)⁻¹ • (A * Aᴴ) = (N : ℝ)⁻¹ • (A * Aᴴ) by ext; simp [Complex.real_smul]]
  exact IsSelfAdjoint.smul (IsSelfAdjoint.all _) (Matrix.isHermitian_mul_conjTranspose_self A)

/-- Deterministic eigenvalue localization: if `‖N⁻¹ A A* - I_m‖₂ ≤ 2 η`, then every eigenvalue
`λ_k(N⁻¹ A A*)` lies within `2 η` of `1`. -/
theorem abs_eigenvalues_randomFeatureGram_sub_one_le {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℂ}
    {η : ℝ} (hgram : matrixL2Norm ((N : ℂ)⁻¹ • (A * A.conjTranspose) - 1) ≤ 2 * η) (k : Fin m) :
    |(isHermitian_scaledGram A).eigenvalues k - 1| ≤ 2 * η := by
  let u := (isHermitian_scaledGram A).eigenvectorBasis k
  have hu_norm : ‖u‖ = 1 := (isHermitian_scaledGram A).eigenvectorBasis.orthonormal.1 k
  have happly : (((N : ℂ)⁻¹ • (A * Aᴴ) - 1).toEuclideanLin) u =
      (((isHermitian_scaledGram A).eigenvalues k - 1 : ℝ) : ℂ) • u := by
    rw [map_sub, LinearMap.sub_apply,
      Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis (isHermitian_scaledGram A) k,
      Matrix.toLpLin_one, LinearMap.id_apply, Complex.ofReal_sub, Complex.ofReal_one, sub_smul,
      one_smul]; rfl
  calc
    |(isHermitian_scaledGram A).eigenvalues k - 1| =
        ‖(((N : ℂ)⁻¹ • (A * Aᴴ) - 1).toEuclideanLin) u‖ := by
      rw [happly, norm_smul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
    _ ≤ matrixL2Norm ((N : ℂ)⁻¹ • (A * Aᴴ) - 1) * ‖u‖ := norm_toEuclideanLin_le_matrixL2Norm _ u
    _ ≤ 2 * η := by rw [hu_norm, mul_one]; exact hgram

/-- Right Moore–Penrose pseudoinverse `A† = A* (A A*)⁻¹` for `A : Matrix (Fin m) (Fin N) ℂ`. -/
noncomputable def moorePenroseMatrix {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℂ) :
    Matrix (Fin N) (Fin m) ℂ :=
  A.conjTranspose * (A * A.conjTranspose)⁻¹

/-- Definitional expansion of `moorePenroseMatrix`. -/
theorem moorePenroseMatrix_def {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℂ) :
    moorePenroseMatrix A = A.conjTranspose * (A * A.conjTranspose)⁻¹ := by rfl

private lemma pos_N_of_gram_close {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℂ} {η : ℝ}
    (hm : 0 < m) (hη1 : 2 * η < 1)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ • (A * A.conjTranspose) - 1) ≤ 2 * η) : 0 < N := by
  by_contra hN0
  obtain rfl := Nat.eq_zero_of_not_pos hN0
  have heig := abs_eigenvalues_randomFeatureGram_sub_one_le hgram ⟨0, hm⟩
  have hzero : (isHermitian_scaledGram A).eigenvalues ⟨0, hm⟩ = 0 := by
    simp [Matrix.IsHermitian.eigenvalues_eq]
  rw [hzero] at heig; norm_num at heig; linarith

/-- Squared operator norm upper bound `‖A‖₂² ≤ N (1 + 2 η)` whenever `‖N⁻¹ A A* - I_m‖₂ ≤ 2 η`. -/
theorem matrixL2Norm_sq_le_of_gram_close {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℂ} {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : 2 * η < 1)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ • (A * A.conjTranspose) - 1) ≤ 2 * η) :
    matrixL2Norm A ^ 2 ≤ (N : ℝ) * (1 + 2 * η) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hA0 : matrixL2Norm A = 0 := by
      rw [matrixL2Norm_def]
      exact ContinuousLinearMap.opNorm_eq_of_bounds le_rfl
        (fun x ↦ by simp [Subsingleton.elim (LinearMap.toContinuousLinearMap _ x)
          (0 : EuclideanSpace ℂ (Fin 0))])
        (fun _ hB _ ↦ hB)
    rw [hA0, zero_pow two_ne_zero]; positivity
  · have hN : 0 < N := pos_N_of_gram_close hm hη1 hgram
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    set G : Matrix (Fin m) (Fin m) ℂ := (N : ℂ)⁻¹ • (A * Aᴴ)
    have hAA : A * Aᴴ = (N : ℝ) • G := by
      ext i j
      simp [G, Complex.real_smul, mul_inv_cancel_left₀ ((Nat.cast_ne_zero (R := ℂ)).mpr hN.ne')]
    have hG_norm : ‖G‖ ≤ 1 + 2 * η := by
      rw [show G = (G - 1) + 1 by abel]
      exact (norm_add_le _ _).trans
        ((add_le_add hgram Matrix.l2_opNorm_one_le).trans_eq (add_comm _ _))
    calc
      matrixL2Norm A ^ 2 = ‖Aᴴ‖ * ‖Aᴴ‖ := by
        rw [sq, Matrix.l2_opNorm_conjTranspose, matrixL2Norm_eq_l2OpNorm]
      _ = ‖A * Aᴴ‖ := by simpa using (Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ).symm
      _ = (N : ℝ) * ‖G‖ := by rw [hAA, norm_smul, Real.norm_of_nonneg hN_pos.le]
      _ ≤ (N : ℝ) * (1 + 2 * η) := mul_le_mul_of_nonneg_left hG_norm hN_pos.le

/-- Invertibility of `A A*` whenever `‖N⁻¹ A A* - I_m‖₂ ≤ 2 η < 1`. -/
theorem isUnit_mul_conjTranspose_of_gram_close {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℂ} {η : ℝ}
    (hη1 : 2 * η < 1)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ • (A * A.conjTranspose) - 1) ≤ 2 * η) :
    IsUnit (A * A.conjTranspose) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim (A * Aᴴ) 1]; exact isUnit_one
  · have hN : 0 < N := pos_N_of_gram_close hm hη1 hgram
    have hdetG : ((N : ℂ)⁻¹ • (A * Aᴴ)).det ≠ 0 := by
      rw [(isHermitian_scaledGram A).det_eq_prod_eigenvalues]
      refine prod_ne_zero_iff.mpr fun k _ ↦ Complex.ofReal_ne_zero.mpr ?_
      have hk := abs_lt.mp ((abs_eigenvalues_randomFeatureGram_sub_one_le hgram k).trans_lt hη1)
      intro h0
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at h0
      linarith
    have hAA : A * Aᴴ = (N : ℂ) • ((N : ℂ)⁻¹ • (A * Aᴴ)) := by
      rw [smul_smul, mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℂ)).mpr hN.ne'), one_smul]
    have hdetAA : (A * Aᴴ).det ≠ 0 := by
      rw [hAA, Matrix.det_smul, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero m ((Nat.cast_ne_zero (R := ℂ)).mpr hN.ne')) hdetG
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdetAA)

/-- Whenever `‖N⁻¹ A A* - I_m‖₂ ≤ 2 η < 1`, `moorePenroseMatrix A = A* (A A*)⁻¹` represents the
true Moore–Penrose pseudoinverse of `A` on `EuclideanSpace`. -/
theorem isMoorePenroseInverse_moorePenroseMatrix {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℂ} {η : ℝ}
    (hη1 : 2 * η < 1)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ • (A * A.conjTranspose) - 1) ≤ 2 * η) :
    LinearMap.IsMoorePenroseInverse (Matrix.toEuclideanLin A)
      (Matrix.toEuclideanLin (moorePenroseMatrix A)) := by
  have hdet : IsUnit (A * Aᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_conjTranspose_of_gram_close hη1 hgram)
  have hCD : A * moorePenroseMatrix A = 1 := by
    rw [moorePenroseMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]
  have hinv_herm : ((A * Aᴴ)⁻¹).IsHermitian :=
    (Matrix.posSemidef_self_mul_conjTranspose A).inv.isHermitian
  refine Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose
    (by rw [hCD, Matrix.one_mul]) (by rw [Matrix.mul_assoc, hCD, Matrix.mul_one])
    (by rw [hCD]; exact Matrix.isHermitian_one) ?_
  rw [moorePenroseMatrix_def]; exact Matrix.isHermitian_conjTranspose_mul_mul A hinv_herm

/-- Squared operator norm upper bound `‖A†‖₂² ≤ (N (1 - 2 η))⁻¹` for `A† = A* (A A*)⁻¹` whenever
`‖N⁻¹ A A* - I_m‖₂ ≤ 2 η < 1`. -/
theorem matrixL2Norm_moorePenroseMatrix_sq_le {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℂ} {η : ℝ}
    (hη1 : 2 * η < 1)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ • (A * A.conjTranspose) - 1) ≤ 2 * η) :
    matrixL2Norm (moorePenroseMatrix A) ^ 2 ≤ ((N : ℝ) * (1 - 2 * η))⁻¹ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hD0 : matrixL2Norm (moorePenroseMatrix A) = 0 := by
      rw [matrixL2Norm_def]
      exact ContinuousLinearMap.opNorm_eq_of_bounds le_rfl
        (fun x ↦ by simp [Subsingleton.elim x (0 : EuclideanSpace ℂ (Fin 0))]) (fun _ hB _ ↦ hB)
    rw [hD0, zero_pow two_ne_zero]
    exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) (by linarith))
  · have hN : 0 < N := pos_N_of_gram_close hm hη1 hgram
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hdet : IsUnit (A * Aᴴ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_conjTranspose_of_gram_close hη1 hgram)
    have hinv_herm : ((A * Aᴴ)⁻¹).IsHermitian :=
      (Matrix.posSemidef_self_mul_conjTranspose A).inv.isHermitian
    have hDD : (moorePenroseMatrix A)ᴴ * moorePenroseMatrix A = (A * Aᴴ)⁻¹ := by
      rw [moorePenroseMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hinv_herm.eq, Matrix.mul_assoc, ← Matrix.mul_assoc A Aᴴ, Matrix.mul_nonsing_inv _ hdet,
        Matrix.mul_one]
    let G : Matrix (Fin m) (Fin m) ℂ := (N : ℂ)⁻¹ • (A * Aᴴ)
    have hdetG : IsUnit G.det := IsUnit.mk0 _ <| by
      rw [(isHermitian_scaledGram A).det_eq_prod_eigenvalues]
      refine prod_ne_zero_iff.mpr fun k _ ↦ Complex.ofReal_ne_zero.mpr ?_
      have hk := abs_lt.mp ((abs_eigenvalues_randomFeatureGram_sub_one_le hgram k).trans_lt hη1)
      intro h0
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at h0
      linarith
    have hAA_inv : (A * Aᴴ)⁻¹ = (N : ℝ)⁻¹ • G⁻¹ := by
      have hN_ne : (N : ℂ) ≠ 0 := (Nat.cast_ne_zero (R := ℂ)).mpr hN.ne'
      have hmul : ((N : ℂ) • G) * ((N : ℂ)⁻¹ • G⁻¹) = 1 := by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hN_ne, one_smul, Matrix.mul_nonsing_inv _ hdetG]
      rw [show A * Aᴴ = (N : ℂ) • G by simp [G, smul_smul, mul_inv_cancel₀ hN_ne],
        Matrix.inv_eq_right_inv hmul]
      ext i j; simp [Complex.real_smul]
    let U := (isHermitian_scaledGram A).eigenvectorUnitary
    have hGinv_spectral : G⁻¹ =
        (U : Matrix (Fin m) (Fin m) ℂ) *
          Matrix.diagonal (fun k ↦ (((isHermitian_scaledGram A).eigenvalues k : ℂ))⁻¹) *
          (star U : Matrix (Fin m) (Fin m) ℂ) := by
      have hG_eq : G = (U : Matrix (Fin m) (Fin m) ℂ) *
          Matrix.diagonal (Complex.ofReal ∘ (isHermitian_scaledGram A).eigenvalues) *
          star (U : Matrix (Fin m) (Fin m) ℂ) := by
        simpa [Unitary.conjStarAlgAut_apply, U] using (isHermitian_scaledGram A).spectral_theorem
      have hdiag_mul : Matrix.diagonal (Complex.ofReal ∘ (isHermitian_scaledGram A).eigenvalues) *
          Matrix.diagonal (fun k ↦ (((isHermitian_scaledGram A).eigenvalues k : ℂ))⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext k
        have hk := abs_lt.mp ((abs_eigenvalues_randomFeatureGram_sub_one_le hgram k).trans_lt hη1)
        exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith))
      refine Matrix.inv_eq_right_inv ?_
      rw [hG_eq]
      have hstarU : star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ) = 1 := by
        simp
      have hUstar : (U : Matrix (Fin m) (Fin m) ℂ) * star (U : Matrix (Fin m) (Fin m) ℂ) = 1 := by
        simp
      calc
        (U : Matrix (Fin m) (Fin m) ℂ) *
            Matrix.diagonal (Complex.ofReal ∘ (isHermitian_scaledGram A).eigenvalues) *
            star (U : Matrix (Fin m) (Fin m) ℂ) *
            ((U : Matrix (Fin m) (Fin m) ℂ) *
              Matrix.diagonal (fun k ↦ (((isHermitian_scaledGram A).eigenvalues k : ℂ))⁻¹) *
              star (U : Matrix (Fin m) (Fin m) ℂ))
          = (U : Matrix (Fin m) (Fin m) ℂ) *
              Matrix.diagonal (Complex.ofReal ∘ (isHermitian_scaledGram A).eigenvalues) *
              (star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)) *
              Matrix.diagonal (fun k ↦ (((isHermitian_scaledGram A).eigenvalues k : ℂ))⁻¹) *
              star (U : Matrix (Fin m) (Fin m) ℂ) := by simp only [mul_assoc]
        _ = 1 := by rw [hstarU, mul_one, mul_assoc (U : Matrix (Fin m) (Fin m) ℂ), hdiag_mul,
            mul_one, hUstar]
    have hGinv_norm : ‖G⁻¹‖ ≤ (1 - 2 * η)⁻¹ := by
      rw [hGinv_spectral, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
        CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (by linarith))).mpr fun k ↦ ?_
      have hk := abs_le.mp (abs_eigenvalues_randomFeatureGram_sub_one_le hgram k)
      have hk_ge : 1 - 2 * η ≤ (isHermitian_scaledGram A).eigenvalues k := by linarith
      have hk_pos : 0 < 1 - 2 * η := by linarith
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hk_pos.le.trans hk_ge)]
      exact inv_anti₀ hk_pos hk_ge
    calc
      matrixL2Norm (moorePenroseMatrix A) ^ 2
        = ‖(moorePenroseMatrix A)ᴴ * moorePenroseMatrix A‖ := by
            rw [sq, matrixL2Norm_eq_l2OpNorm, ← Matrix.l2_opNorm_conjTranspose_mul_self]
      _ = (N : ℝ)⁻¹ * ‖G⁻¹‖ := by
            rw [hDD, hAA_inv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      _ ≤ (N : ℝ)⁻¹ * (1 - 2 * η)⁻¹ :=
            mul_le_mul_of_nonneg_left hGinv_norm (inv_nonneg.mpr hN_pos.le)
      _ = ((N : ℝ) * (1 - 2 * η))⁻¹ := (mul_inv (N : ℝ) (1 - 2 * η)).symm

/-- Orthogonal-projection operator norm bound `‖A† A - I_N‖₂ ≤ 1`: when `A A*` is invertible,
`I_N - A† A` is a Hermitian idempotent projection; otherwise `(A A*)⁻¹ = 0` and
`A† A - I_N = -I_N`. -/
theorem matrixL2Norm_moorePenroseMatrix_mul_sub_one_le {m N : ℕ}
    (A : Matrix (Fin m) (Fin N) ℂ) :
    matrixL2Norm (moorePenroseMatrix A * A - 1) ≤ 1 := by
  by_cases hdet : IsUnit (A * Aᴴ).det
  · set Q : Matrix (Fin N) (Fin N) ℂ := 1 - moorePenroseMatrix A * A
    have hinv_herm : ((A * Aᴴ)⁻¹).IsHermitian :=
      (Matrix.posSemidef_self_mul_conjTranspose A).inv.isHermitian
    have hP_herm : (moorePenroseMatrix A * A).IsHermitian := by
      rw [moorePenroseMatrix_def]; exact Matrix.isHermitian_conjTranspose_mul_mul A hinv_herm
    have hQ_herm : Q.IsHermitian := Matrix.isHermitian_one.sub hP_herm
    have hP_idem : (moorePenroseMatrix A * A) * (moorePenroseMatrix A * A) =
        moorePenroseMatrix A * A := by
      rw [moorePenroseMatrix_def]
      calc
        (Aᴴ * (A * Aᴴ)⁻¹ * A) * (Aᴴ * (A * Aᴴ)⁻¹ * A)
          = Aᴴ * (((A * Aᴴ)⁻¹ * (A * Aᴴ)) * (A * Aᴴ)⁻¹) * A := by simp only [Matrix.mul_assoc]
        _ = Aᴴ * (A * Aᴴ)⁻¹ * A := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    have hQ_idem : Q * Q = Q := by simp only [Q, mul_sub, sub_mul, mul_one, one_mul, hP_idem]; abel
    have hnorm_idem : ‖Q‖ * ‖Q‖ = ‖Q‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hQ_herm.eq, hQ_idem]
    have hQ_le : ‖Q‖ ≤ 1 := by
      rcases mul_eq_zero.mp (show (‖Q‖ - 1) * ‖Q‖ = 0 by linarith) with h1 | h0 <;> linarith
    simpa only [Q, matrixL2Norm_eq_l2OpNorm, ← neg_sub (1 : Matrix (Fin N) (Fin N) ℂ), norm_neg]
      using hQ_le
  · have hzero : moorePenroseMatrix A = 0 := by
      rw [moorePenroseMatrix_def, Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.mul_zero]
    rw [hzero, Matrix.zero_mul, zero_sub, matrixL2Norm_eq_l2OpNorm, norm_neg]
    exact Matrix.l2_opNorm_one_le

end MoorePenroseBounds

end Papers.arxiv_2503_00300
