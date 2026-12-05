module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Feng Yang,
   Meixia Tao, Xiaodong Xu, Wenjun Zhang, Ping Zhang, "ICDM: Interference Cancellation Diffusion
   Models for Wireless Semantic Communications", arXiv:2505.19983 (v1),
   https://arxiv.org/abs/2505.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19983.ChannelModel
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# MAP Joint Estimation Error Bounds for Interference Cancellation

This module formalizes Assumptions 1–2, Theorem 1, and Proposition 1 from Section II.B of
Tong Wu et al., *ICDM: Interference Cancellation Diffusion Models for Wireless Semantic
Communications* (`arXiv:2505.19983v1`).

## Main declarations

- `Papers.arxiv_2505_19983.jointChannelMatrix`: the concatenated `2k × 4k` channel matrix
  `W = [√P_x W_x, √P_z W_z]`.
- `Papers.arxiv_2505_19983.precisionWeightMatrix`,
  `Papers.arxiv_2505_19983.noiseSensitivityMatrix`: the Fisher precision matrix
  `Ω = (2 / σ^2) Wᵀ (W_n^2)^{-1}` and noise-sensitivity matrix `Σ = (2 / σ^2) Wᵀ W_n^{-1}`.
- `Papers.arxiv_2505_19983.minEigenvalue`: minimum real eigenvalue `λ_min` of a real
  Hermitian matrix, together with its Rayleigh-quotient lower bound
  `minEigenvalue_mul_norm_sq_le` and nonnegativity for positive semidefinite matrices.
- `Papers.arxiv_2505_19983.posSemidef_precisionWeightMatrix_mul_W`: positive semidefiniteness of
  `Ω W` for any symmetric invertible `W_n` (and explicitly for Rayleigh MMSE and AWGN).
- `Papers.arxiv_2505_19983.map_joint_estimation_error_bound`: **Theorem 1** (`ICDM-v1.tex:192`),
  bounding `(ξ + λ_min) √(‖x̂ - x*‖^2 + ‖ẑ - z*‖^2) ≤ ‖Σ n‖`.
- `Papers.arxiv_2505_19983.map_joint_estimation_sq_error_bound`: **Proposition 1**
  (`ICDM-v1.tex:276`), bounding `‖x̂ - x*‖^2 + ‖ẑ - z*‖^2 ≤ (1 / (ξ + λ_min)^2) ‖Σ n‖^2`.
- `Papers.arxiv_2505_19983.joint_hypotheses_inhabited_rayleigh`: intended-domain non-vacuity
  witness on a non-degenerate Rayleigh fading channel.

## Source correspondence

- `ICDM-v1.tex` (`arXiv:2505.19983v1`):
  - `\label{independent_assum}` (`ICDM-v1.tex:183-185`): additive log-prior decomposition
    `logPriorX x + logPriorZ z`.
  - `\label{local_optmum}` (`ICDM-v1.tex:187-189`): `StrongConcaveOn` local strong concavity
    of the log-priors (`-log p` strongly convex) and stationarity at `(x*, z*)`.
  - Theorem 1 (`ICDM-v1.tex:192-274`, eq. (4)): `map_joint_estimation_error_bound`.
  - Proposition 1 (`ICDM-v1.tex:276-292`, eq. (14)): `map_joint_estimation_sq_error_bound`.

## Formalization Notes

None. (In `ICDM-v1.tex:188,233`, the authors describe bell-shaped log-priors around their local
maxima `x*, z*` as "locally strongly convex" and omit a minus sign when transferring Eq. (5) to
Eq. (9); the two signs cancel so Theorem 1 and Proposition 1 hold verbatim for locally strongly
concave log-priors `StrongConcaveOn`.)
-/

@[expose] public section

open Matrix InnerProductSpace Set Filter
open scoped RealInnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2505_19983

section JointVectors

variable {ι : Type*} [Fintype ι]

/-- Concatenate signal and interference real vectors `x, z ∈ ℝ^{2k}` into a joint vector
`v = [x; z] ∈ ℝ^{4k}` (`ICDM-v1.tex:206`). -/
noncomputable def concatVec (x z : EuclideanSpace ℝ (ι ⊕ ι)) :
    EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm (x, z)

/-- Left (`x`) block projection of a joint vector `v ∈ ℝ^{4k}`. -/
noncomputable def fstVec (v : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) v).1

/-- Right (`z`) block projection of a joint vector `v ∈ ℝ^{4k}`. -/
noncomputable def sndVec (v : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) v).2

@[simp] theorem fstVec_concatVec (x z : EuclideanSpace ℝ (ι ⊕ ι)) :
    fstVec (concatVec x z) = x := by simp [fstVec, concatVec]

@[simp] theorem sndVec_concatVec (x z : EuclideanSpace ℝ (ι ⊕ ι)) :
    sndVec (concatVec x z) = z := by simp [sndVec, concatVec]

@[simp] theorem concatVec_inl (x z : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι ⊕ ι) :
    concatVec x z (Sum.inl i) = x i := by simp [concatVec, EuclideanSpace.sumEquivProd]

@[simp] theorem concatVec_inr (x z : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι ⊕ ι) :
    concatVec x z (Sum.inr i) = z i := by simp [concatVec, EuclideanSpace.sumEquivProd]

@[simp]
theorem concatVec_fstVec_sndVec (v : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    concatVec (fstVec v) (sndVec v) = v := by
  ext a
  rcases a with a | a <;> simp [fstVec, sndVec, concatVec, EuclideanSpace.sumEquivProd]

@[simp]
theorem concatVec_sub (x₁ z₁ x₂ z₂ : EuclideanSpace ℝ (ι ⊕ ι)) :
    concatVec x₁ z₁ - concatVec x₂ z₂ = concatVec (x₁ - x₂) (z₁ - z₂) := by
  ext a
  rcases a with a | a <;> simp [concatVec, EuclideanSpace.sumEquivProd]

/-- Squared Euclidean norm of `concatVec x z` equals `‖x‖^2 + ‖z‖^2`. -/
theorem norm_sq_concatVec (x z : EuclideanSpace ℝ (ι ⊕ ι)) :
    ‖concatVec x z‖ ^ 2 = ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type]
  rfl

/-- Euclidean norm of `concatVec x z` equals `√(‖x‖^2 + ‖z‖^2)`. -/
theorem norm_concatVec (x z : EuclideanSpace ℝ (ι ⊕ ι)) :
    ‖concatVec x z‖ = Real.sqrt (‖x‖ ^ 2 + ‖z‖ ^ 2) := by
  rw [← norm_sq_concatVec, Real.sqrt_sq (norm_nonneg _)]

/-- Inner product of concatenated vectors decomposes additively across the `x` and `z` blocks. -/
theorem inner_concatVec (x₁ z₁ x₂ z₂ : EuclideanSpace ℝ (ι ⊕ ι)) :
    ⟪concatVec x₁ z₁, concatVec x₂ z₂⟫ = ⟪x₁, x₂⟫ + ⟪z₁, z₂⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_sum_type]
  rfl

end JointVectors

section ChannelOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Concatenated `2k × 4k` channel matrix `W = [√P_x W_x, √P_z W_z]` (`ICDM-v1.tex:197`). -/
noncomputable def jointChannelMatrix (P_x P_z : ℝ)
    (W_x W_z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ :=
  fun i j ↦ Sum.elim (fun j₁ ↦ Real.sqrt P_x * W_x i j₁) (fun j₂ ↦ Real.sqrt P_z * W_z i j₂) j

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem jointChannelMatrix_apply (P_x P_z : ℝ)
    (W_x W_z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (i : ι ⊕ ι) (j : (ι ⊕ ι) ⊕ (ι ⊕ ι)) :
    jointChannelMatrix P_x P_z W_x W_z i j =
      Sum.elim (fun j₁ ↦ Real.sqrt P_x * W_x i j₁)
        (fun j₂ ↦ Real.sqrt P_z * W_z i j₂) j := rfl

/-- Action of `jointChannelMatrix` on `concatVec x z` equals `√P_x W_x x + √P_z W_z z`. -/
theorem jointChannelMatrix_mulVec_concatVec (P_x P_z : ℝ)
    (W_x W_z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (x z : EuclideanSpace ℝ (ι ⊕ ι)) :
    (jointChannelMatrix P_x P_z W_x W_z).toEuclideanLin (concatVec x z) =
      Real.sqrt P_x • W_x.toEuclideanLin x + Real.sqrt P_z • W_z.toEuclideanLin z := by
  ext a
  change ((jointChannelMatrix P_x P_z W_x W_z) *ᵥ (concatVec x z).ofLp) a =
    Real.sqrt P_x * (W_x *ᵥ x.ofLp) a + Real.sqrt P_z * (W_z *ᵥ z.ofLp) a
  simp only [jointChannelMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, concatVec_inl, concatVec_inr, mul_add, Finset.mul_sum, mul_assoc]

/-- Precision weight operator `Ω = (2 / σ^2) Wᵀ (W_n^2)^{-1}` (`ICDM-v1.tex:242`). -/
noncomputable def precisionWeightMatrix (σ : ℝ)
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    (W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) (ι ⊕ ι) ℝ :=
  (2 / σ ^ 2) • (Wᵀ * (W_n ^ 2)⁻¹)

/-- Noise-sensitivity matrix `Σ = (2 / σ^2) Wᵀ W_n^{-1}` (`ICDM-v1.tex:197`). -/
noncomputable def noiseSensitivityMatrix (σ : ℝ)
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    (W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) (ι ⊕ ι) ℝ :=
  (2 / σ ^ 2) • (Wᵀ * W_n⁻¹)

/-- Right-multiplying `Ω` by `W_n` yields `Σ = (2 / σ^2) Wᵀ W_n^{-1}` whenever `W_n` is
invertible (`ICDM-v1.tex:266`). -/
theorem precisionWeightMatrix_mul_Wn (σ : ℝ)
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    {W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hWn : IsUnit W_n) :
    precisionWeightMatrix σ W W_n * W_n = noiseSensitivityMatrix σ W W_n := by
  have hsq : IsUnit (W_n ^ 2) := hWn.pow 2
  have hinv : (W_n ^ 2)⁻¹ * W_n = W_n⁻¹ := by
    apply hsq.mul_left_cancel
    calc
      W_n ^ 2 * ((W_n ^ 2)⁻¹ * W_n) = (W_n ^ 2 * (W_n ^ 2)⁻¹) * W_n := by rw [Matrix.mul_assoc]
      _ = W_n := by
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hsq), Matrix.one_mul]
      _ = W_n ^ 2 * W_n⁻¹ := by
        rw [sq, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hWn), Matrix.mul_one]
  simp only [precisionWeightMatrix, noiseSensitivityMatrix, Matrix.smul_mul, Matrix.mul_assoc,
    hinv]

/-- For symmetric invertible `W_n`, `Ω W` factors as `(2 / σ^2) • ((W_n⁻¹ * W)ᵀ * (W_n⁻¹ * W))`. -/
theorem precisionWeightMatrix_mul_W_eq_gram (σ : ℝ)
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    {W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hSymm : W_n.IsHermitian) (_hWn : IsUnit W_n) :
    precisionWeightMatrix σ W W_n * W =
      (2 / σ ^ 2) • ((W_n⁻¹ * W)ᵀ * (W_n⁻¹ * W)) := by
  have hWnT : W_nᵀ = W_n := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSymm
  have hinvT : (W_n⁻¹)ᵀ = W_n⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hWnT]
  have hsq : (W_n ^ 2)⁻¹ = (W_n⁻¹)ᵀ * W_n⁻¹ := by
    rw [hinvT, sq, Matrix.mul_inv_rev]
  simp only [precisionWeightMatrix, Matrix.smul_mul, Matrix.mul_assoc, hsq, Matrix.transpose_mul]

/-- `Ω W` is Hermitian (symmetric) whenever `W_n` is symmetric and invertible
(`ICDM-v1.tex:254`). -/
theorem isHermitian_precisionWeightMatrix_mul_W (σ : ℝ)
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    {W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hSymm : W_n.IsHermitian) (hWn : IsUnit W_n) :
    (precisionWeightMatrix σ W W_n * W).IsHermitian := by
  rw [precisionWeightMatrix_mul_W_eq_gram σ W hSymm hWn]
  have hgram : ((W_n⁻¹ * W)ᵀ * (W_n⁻¹ * W)).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self (W_n⁻¹ * W)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hgram.eq]

/-- `Ω W` is positive semidefinite whenever `W_n` is symmetric and invertible
(`ICDM-v1.tex:283`). -/
theorem posSemidef_precisionWeightMatrix_mul_W (σ : ℝ)
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    {W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hSymm : W_n.IsHermitian) (hWn : IsUnit W_n) :
    (precisionWeightMatrix σ W W_n * W).PosSemidef := by
  rw [precisionWeightMatrix_mul_W_eq_gram σ W hSymm hWn]
  have hgram : ((W_n⁻¹ * W)ᵀ * (W_n⁻¹ * W)).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (W_n⁻¹ * W)
  exact hgram.smul (by positivity)

/-- Specialization of `posSemidef_precisionWeightMatrix_mul_W` to Rayleigh fading with MMSE
equalization (`∀ i, h_x i ≠ 0`, `σ ≠ 0`). -/
theorem posSemidef_precisionWeightMatrix_mul_W_rayleigh (P_x P_z : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {h_x : ι → ℂ} (hh : ∀ i, h_x i ≠ 0) :
    (precisionWeightMatrix σ
      (jointChannelMatrix P_x P_z (rayleighWx h_x σ) (rayleighWz h_x σ))
      (rayleighWn h_x σ) *
      jointChannelMatrix P_x P_z (rayleighWx h_x σ) (rayleighWz h_x σ)).PosSemidef :=
  posSemidef_precisionWeightMatrix_mul_W σ _ (isHermitian_rayleighWn h_x σ)
    (isUnit_rayleighWn hh hσ)

/-- Specialization of `posSemidef_precisionWeightMatrix_mul_W` to the AWGN channel. -/
theorem posSemidef_precisionWeightMatrix_mul_W_awgn (P_x P_z σ : ℝ) :
    (precisionWeightMatrix σ
      (jointChannelMatrix P_x P_z (awgnWx (ι := ι)) (awgnWz (ι := ι)))
      (awgnWn (ι := ι)) *
      jointChannelMatrix P_x P_z (awgnWx (ι := ι)) (awgnWz (ι := ι))).PosSemidef :=
  posSemidef_precisionWeightMatrix_mul_W σ _ Matrix.isHermitian_one isUnit_one

end ChannelOperators

section SpectralBound

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]

/-- Minimum real eigenvalue `λ_min` of a real Hermitian matrix `A` (`ICDM-v1.tex:197`). -/
noncomputable def minEigenvalue {A : Matrix m m ℝ} (hA : A.IsHermitian) : ℝ :=
  ⨅ i, hA.eigenvalues i

omit [Nonempty m] in
/-- `minEigenvalue hA` is bounded above by every eigenvalue `hA.eigenvalues i`. -/
theorem minEigenvalue_le {A : Matrix m m ℝ} (hA : A.IsHermitian) (i : m) :
    minEigenvalue hA ≤ hA.eigenvalues i :=
  ciInf_le (Set.finite_range _).bddBelow i

/-- Every positive semidefinite real matrix has `minEigenvalue ≥ 0` (`ICDM-v1.tex:283`). -/
theorem minEigenvalue_nonneg_of_posSemidef {A : Matrix m m ℝ} (hA : A.PosSemidef) :
    0 ≤ minEigenvalue hA.isHermitian :=
  le_ciInf fun i ↦ hA.eigenvalues_nonneg i

omit [Nonempty m] in
/-- **Rayleigh quotient lower bound**: for any real Hermitian matrix `A` and vector `v`,
`λ_min ‖v‖^2 ≤ ⟪A v, v⟫` (`ICDM-v1.tex:257`). -/
theorem minEigenvalue_mul_norm_sq_le {A : Matrix m m ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ m) :
    minEigenvalue hA * ‖v‖ ^ 2 ≤ ⟪A.toEuclideanLin v, v⟫ := by
  let b := hA.eigenvectorBasis
  have hv : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
  have hnorm : ‖v‖ ^ 2 = ∑ i, (b.repr v i) ^ 2 := by
    rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hAv : A.toEuclideanLin v = ∑ i, (hA.eigenvalues i * b.repr v i) • b i := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    have heig : A.toEuclideanLin (b i) = hA.eigenvalues i • b i := by
      ext j
      simpa [Matrix.toLpLin_apply] using congr_fun (hA.mulVec_eigenvectorBasis i) j
    rw [heig, smul_smul, mul_comm]
  have hinner : ⟪A.toEuclideanLin v, v⟫ = ∑ i, hA.eigenvalues i * (b.repr v i) ^ 2 := by
    calc
      ⟪A.toEuclideanLin v, v⟫ =
          ⟪∑ i, (hA.eigenvalues i * b.repr v i) • b i, ∑ j, b.repr v j • b j⟫ := by
        rw [hAv]
        nth_rw 2 [hv]
      _ = ∑ i, ∑ j, (hA.eigenvalues i * b.repr v i) * (b.repr v j * ⟪b i, b j⟫) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, inner_smul_right]
        simp only [conj_trivial, mul_assoc]
      _ = ∑ i, hA.eigenvalues i * (b.repr v i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [b.orthonormal.1 i, sq, mul_assoc]
        · intro j _ hji
          have horth : @inner ℝ (EuclideanSpace ℝ m) _ (b i) (b j) = 0 :=
            b.orthonormal.2 (Ne.symm hji)
          simp only [horth, mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
  rw [hnorm, hinner, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (minEigenvalue_le hA i) (sq_nonneg _)

end SpectralBound

section CalculusHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order gradient monotonicity for a convex function on a convex set. -/
private lemma convexOn_gradient_monotone {s : Set E} {φ : E → ℝ}
    (hφ : ConvexOn ℝ s φ) {x x_star g g_star : E} (hx : x ∈ s) (hx_star : x_star ∈ s)
    (hg : HasGradientAt φ g x) (hg_star : HasGradientAt φ g_star x_star) :
    0 ≤ ⟪g - g_star, x - x_star⟫ := by
  have h_subgrad : ∀ {u v du : E}, u ∈ s → v ∈ s → HasGradientAt φ du u →
      ⟪du, v - u⟫ ≤ φ v - φ u := by
    intro u v du hu hv hdu
    have hderiv : HasDerivAt (fun t : ℝ ↦ φ (u + t • (v - u))) ⟪du, v - u⟫ 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v - u)).const_add u
      have hdu0 : HasFDerivAt φ (toDual ℝ E du) (u + (0 : ℝ) • (v - u)) := by
        simpa using hdu.hasFDerivAt
      simpa [Function.comp_def] using (hdu0.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
    have hslope : ∀ {t : ℝ}, 0 < t → t ≤ 1 →
        (φ (u + t • (v - u)) - φ u) / t ≤ φ v - φ u := by
      intro t ht0 ht1
      have hcomb : u + t • (v - u) = (1 - t) • u + t • v := by
        rw [smul_sub, sub_smul, one_smul]
        abel
      rw [hcomb]
      have hineq := hφ.2 hu hv (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hineq
      rw [div_le_iff₀ ht0]
      linarith
    have ht_lim : Tendsto (fun t : ℝ ↦ (φ (u + t • (v - u)) - φ u) / t)
        (𝓝[>] 0) (𝓝 ⟪du, v - u⟫) := by
      simpa [sub_zero, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] using
        hderiv.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ (h : _ ∈ Ioi 0) ↦ ne_of_gt h)
    refine le_of_tendsto ht_lim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hslope ht.1 ht.2.le
  have h1 := h_subgrad hx_star hx hg_star
  have h2 := h_subgrad hx hx_star hg
  have h2' : ⟪g, x - x_star⟫ ≥ φ x - φ x_star := by
    have : x_star - x = -(x - x_star) := (neg_sub x x_star).symm
    rw [this, inner_neg_right] at h2
    linarith
  rw [inner_sub_left]
  linarith

/-- Gradient monotonicity for a locally `m`-strongly concave log-prior `f` (`StrongConcaveOn s m f`)
around a stationary local maximum `x_star` (`HasGradientAt f 0 x_star`):
`m * ‖x - x_star‖ ^ 2 ≤ ⟪-g, x - x_star⟫` (`ICDM-v1.tex:233`). -/
theorem strongConcaveOn_gradient_bound {s : Set E} (_hs : Convex ℝ s) {m : ℝ} {f : E → ℝ}
    (hf : StrongConcaveOn s m f) {x x_star g : E} (hx : x ∈ s) (hx_star : x_star ∈ s)
    (hg : HasGradientAt f g x) (hg_star : HasGradientAt f 0 x_star) :
    m * ‖x - x_star‖ ^ 2 ≤ ⟪-g, x - x_star⟫ := by
  have hconv : ConvexOn ℝ s (fun y ↦ -f y - (m / 2) * ‖y‖ ^ 2) := by
    have h1 := (strongConcaveOn_iff_convex.mp hf).neg
    convert h1 using 1
    ext y
    simp only [Pi.neg_apply]
    ring
  have hgrad_norm : ∀ y : E, HasGradientAt (fun z : E ↦ (m / 2) * ‖z‖ ^ 2) (m • y) y := by
    intro y
    rw [hasGradientAt_iff_hasFDerivAt]
    have hnorm : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2)
        (fderivInnerCLM ℝ (y, y) ∘L
          (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) y := by
      simpa only [real_inner_self_eq_norm_sq, id_eq] using
        (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
    exact (hnorm.const_mul (m / 2)).congr_fderiv (by
      ext w
      change (m / 2) * (⟪y, w⟫ + ⟪w, y⟫) = ⟪m • y, w⟫
      rw [real_inner_smul_left, real_inner_comm]
      ring)
  have hφ_x : HasGradientAt (fun y ↦ -f y - (m / 2) * ‖y‖ ^ 2) (-g - m • x) x :=
    (hg.hasFDerivAt.neg.sub (hgrad_norm x).hasFDerivAt).congr_fderiv (by
      rw [← map_neg, ← map_sub])
  have hφ_star : HasGradientAt (fun y ↦ -f y - (m / 2) * ‖y‖ ^ 2) (-0 - m • x_star) x_star :=
    (hg_star.hasFDerivAt.neg.sub (hgrad_norm x_star).hasFDerivAt).congr_fderiv (by
      rw [← map_neg, ← map_sub])
  have hmono := convexOn_gradient_monotone hconv hx hx_star hφ_x hφ_star
  have hident : ⟪(-g - m • x) - (-0 - m • x_star), x - x_star⟫ =
      ⟪-g, x - x_star⟫ - m * ‖x - x_star‖ ^ 2 := by
    have hdiff : (-g - m • x) - (-0 - m • x_star) = -g - m • (x - x_star) := by
      rw [smul_sub]
      abel
    rw [hdiff, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

end CalculusHelpers

section LikelihoodGradient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gaussian log-likelihood objective `-(1 / σ^2) ⟪y - W v, (W_n^2)^{-1} (y - W v)⟫` up to
additive normalization constants (`ICDM-v1.tex:214`). -/
noncomputable def gaussianLogLikelihood (σ : ℝ)
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    (W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (y : EuclideanSpace ℝ (ι ⊕ ι))
    (v : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) : ℝ :=
  -(1 / σ ^ 2) *
    ⟪y - W.toEuclideanLin v, ((W_n ^ 2)⁻¹).toEuclideanLin (y - W.toEuclideanLin v)⟫

/-- Exact gradient of `gaussianLogLikelihood`:
`∇_v log p(y | v, h_x) = Ω (y - W v)` (`ICDM-v1.tex:220`, Eq. (8)). -/
theorem hasGradientAt_gaussianLogLikelihood (σ : ℝ)
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    {W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hSymm : W_n.IsHermitian)
    (y : EuclideanSpace ℝ (ι ⊕ ι))
    (v : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    HasGradientAt (gaussianLogLikelihood σ W W_n y)
      ((precisionWeightMatrix σ W W_n).toEuclideanLin (y - W.toEuclideanLin v)) v := by
  let A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := (W_n ^ 2)⁻¹
  have hA_symm : A.IsHermitian := by
    have hsq : (W_n ^ 2).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, sq,
        Matrix.transpose_mul]
      have hWnT : W_nᵀ = W_n := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSymm
      rw [hWnT]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_nonsing_inv]
    have hsqT : (W_n ^ 2)ᵀ = W_n ^ 2 := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsq
    rw [hsqT]
  let L : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
    W.toEuclideanLin.toContinuousLinearMap
  let M : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hquad : ∀ u : EuclideanSpace ℝ (ι ⊕ ι),
      HasFDerivAt (fun z ↦ ⟪z, M z⟫) _ u := fun u ↦
    (hasFDerivAt_id u).inner ℝ M.hasFDerivAt
  have hres : HasFDerivAt (fun w ↦ y - L w) (0 - L) v :=
    (hasFDerivAt_const y v).sub L.hasFDerivAt
  have hcomp := (hquad (y - L v)).comp v hres
  have hscaled := hcomp.const_mul (-(1 / σ ^ 2))
  have hadj1 : ∀ δ, ⟪(precisionWeightMatrix σ W W_n).toEuclideanLin (y - W.toEuclideanLin v), δ⟫ =
      (2 / σ ^ 2) *
        ⟪((W_n ^ 2)⁻¹).toEuclideanLin (y - W.toEuclideanLin v), W.toEuclideanLin δ⟫ := by
    intro δ
    simp only [precisionWeightMatrix, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      ← Matrix.mulVec_mulVec, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.transpose_apply]
    ring
  have hadj2 : ∀ δ, ⟪y - W.toEuclideanLin v, ((W_n ^ 2)⁻¹).toEuclideanLin (W.toEuclideanLin δ)⟫ =
      ⟪((W_n ^ 2)⁻¹).toEuclideanLin (y - W.toEuclideanLin v), W.toEuclideanLin δ⟫ := by
    intro δ
    have hA_T : ((W_n ^ 2)⁻¹)ᵀ = (W_n ^ 2)⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA_symm
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      Matrix.dotProduct_mulVec]
    rw [← Matrix.vecMul_transpose, hA_T]
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hscaled.congr_fderiv (by
    ext δ
    simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      zero_sub, smul_eq_mul, id_eq, L, M, A]
    change -(1 / σ ^ 2) *
        (⟪y - W.toEuclideanLin v, ((W_n ^ 2)⁻¹).toEuclideanLin (-(W.toEuclideanLin δ))⟫ +
         ⟪-(W.toEuclideanLin δ), ((W_n ^ 2)⁻¹).toEuclideanLin (y - W.toEuclideanLin v)⟫) =
      ⟪(precisionWeightMatrix σ W W_n).toEuclideanLin (y - W.toEuclideanLin v), δ⟫
    rw [map_neg, inner_neg_right, inner_neg_left, real_inner_comm _ (W.toEuclideanLin δ),
      hadj1, hadj2]
    ring)

end LikelihoodGradient

section MainTheorems

private lemma toEuclideanLin_mul_apply {q r : Type*} [Fintype q] [Fintype r]
    [DecidableEq q] [DecidableEq r] {p : Type*}
    (A : Matrix p q ℝ) (B : Matrix q r ℝ) (w : EuclideanSpace ℝ r) :
    (A * B).toEuclideanLin w = A.toEuclideanLin (B.toEuclideanLin w) := by
  ext j
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
/-- **Theorem 1** (`ICDM-v1.tex:192-198`, Eq. (4)):
Under independent priors, local strong concavity parameters
`μ > 0, ν > 0` around stationary ground-truth modes `(x*, z*)`,
observation equation `y = √P_x W_x x* + √P_z W_z z* + W_n n`, and MAP stationarity of `(x̂, ẑ)`,
the joint estimation error satisfies
`(ξ + λ_min) √(‖x̂ - x*‖^2 + ‖ẑ - z*‖^2) ≤ ‖Σ n‖`
where `ξ = min μ ν` and `λ_min` is the minimum eigenvalue of `Ω W`. -/
theorem map_joint_estimation_error_bound
    {P_x P_z σ μ ν : ℝ}
    {W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hWnSymm : W_n.IsHermitian) (hWnUnit : IsUnit W_n)
    {s_x s_z : Set (EuclideanSpace ℝ (ι ⊕ ι))}
    (hs_x : Convex ℝ s_x) (hs_z : Convex ℝ s_z)
    {logPriorX logPriorZ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ}
    (hconcX : StrongConcaveOn s_x μ logPriorX)
    (hconcZ : StrongConcaveOn s_z ν logPriorZ)
    {x_star z_star x_hat z_hat : EuclideanSpace ℝ (ι ⊕ ι)}
    (hx_star : x_star ∈ s_x) (hz_star : z_star ∈ s_z)
    (hx_hat : x_hat ∈ s_x) (hz_hat : z_hat ∈ s_z)
    (hgradX_star : HasGradientAt logPriorX 0 x_star)
    (hgradZ_star : HasGradientAt logPriorZ 0 z_star)
    {gx_hat gz_hat : EuclideanSpace ℝ (ι ⊕ ι)}
    (hgradX_hat : HasGradientAt logPriorX gx_hat x_hat)
    (hgradZ_hat : HasGradientAt logPriorZ gz_hat z_hat)
    {y n : EuclideanSpace ℝ (ι ⊕ ι)}
    (hobs : y = Real.sqrt P_x • W_x.toEuclideanLin x_star +
      Real.sqrt P_z • W_z.toEuclideanLin z_star + W_n.toEuclideanLin n)
    (hmap : HasGradientAt
      (fun v ↦ logPriorX (fstVec v) + logPriorZ (sndVec v) +
        gaussianLogLikelihood σ (jointChannelMatrix P_x P_z W_x W_z) W_n y v)
      0 (concatVec x_hat z_hat)) :
    (min μ ν +
      minEigenvalue (isHermitian_precisionWeightMatrix_mul_W σ
        (jointChannelMatrix P_x P_z W_x W_z) hWnSymm hWnUnit)) *
      Real.sqrt (‖x_hat - x_star‖ ^ 2 + ‖z_hat - z_star‖ ^ 2) ≤
      ‖(noiseSensitivityMatrix σ (jointChannelMatrix P_x P_z W_x W_z) W_n).toEuclideanLin n‖ := by
  let W := jointChannelMatrix P_x P_z W_x W_z
  let Ω := precisionWeightMatrix σ W W_n
  let S_mat := noiseSensitivityMatrix σ W W_n
  let v_star := concatVec x_star z_star
  let v_hat := concatVec x_hat z_hat
  let hΩW := isHermitian_precisionWeightMatrix_mul_W σ W hWnSymm hWnUnit
  -- Step 1: Prior gradient at `v_hat` equals `concatVec gx_hat gz_hat`.
  have hfst_grad : HasGradientAt (fun v ↦ logPriorX (fstVec v)) (concatVec gx_hat 0) v_hat := by
    rw [hasGradientAt_iff_hasFDerivAt]
    let P1 : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (ι ⊕ ι)) (EuclideanSpace ℝ (ι ⊕ ι))).comp
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).toContinuousLinearMap
    have hcomp := hgradX_hat.hasFDerivAt.comp v_hat P1.hasFDerivAt
    exact hcomp.congr_fderiv (by
      ext δ
      change ⟪gx_hat, P1 δ⟫ = ⟪concatVec gx_hat 0, δ⟫
      rw [← concatVec_fstVec_sndVec δ, inner_concatVec, inner_zero_left, add_zero]
      rfl)
  have hsnd_grad : HasGradientAt (fun v ↦ logPriorZ (sndVec v)) (concatVec 0 gz_hat) v_hat := by
    rw [hasGradientAt_iff_hasFDerivAt]
    let P2 : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (ι ⊕ ι)) (EuclideanSpace ℝ (ι ⊕ ι))).comp
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).toContinuousLinearMap
    have hcomp := hgradZ_hat.hasFDerivAt.comp v_hat P2.hasFDerivAt
    exact hcomp.congr_fderiv (by
      ext δ
      change ⟪gz_hat, P2 δ⟫ = ⟪concatVec 0 gz_hat, δ⟫
      rw [← concatVec_fstVec_sndVec δ, inner_concatVec, inner_zero_left, zero_add]
      rfl)
  have hprior_grad : HasGradientAt (fun v ↦ logPriorX (fstVec v) + logPriorZ (sndVec v))
      (concatVec gx_hat gz_hat) v_hat := by
    refine (hfst_grad.hasFDerivAt.add hsnd_grad.hasFDerivAt).congr_fderiv ?_
    rw [← map_add]
    congr 1
    ext a
    rcases a with a | a <;> simp [concatVec, EuclideanSpace.sumEquivProd]
  have hlik_grad := hasGradientAt_gaussianLogLikelihood σ W hWnSymm y v_hat
  have htotal_grad : HasGradientAt
      (fun v ↦ logPriorX (fstVec v) + logPriorZ (sndVec v) +
        gaussianLogLikelihood σ W W_n y v)
      (concatVec gx_hat gz_hat + Ω.toEuclideanLin (y - W.toEuclideanLin v_hat)) v_hat :=
    (hprior_grad.hasFDerivAt.add hlik_grad.hasFDerivAt).congr_fderiv
      (map_add (toDual ℝ _) _ _).symm
  have hstat : concatVec gx_hat gz_hat + Ω.toEuclideanLin (y - W.toEuclideanLin v_hat) = 0 :=
    htotal_grad.unique hmap
  have hΩ_res : Ω.toEuclideanLin (y - W.toEuclideanLin v_hat) = -concatVec gx_hat gz_hat :=
    eq_neg_of_add_eq_zero_right hstat
  -- Step 2: Strong concavity monotonicity on `x` and `z` blocks (Eq. (10)–(11)).
  have hmonX := strongConcaveOn_gradient_bound hs_x hconcX hx_hat hx_star hgradX_hat hgradX_star
  have hmonZ := strongConcaveOn_gradient_bound hs_z hconcZ hz_hat hz_star hgradZ_hat hgradZ_star
  have hmonV : min μ ν * ‖v_hat - v_star‖ ^ 2 ≤
      ⟪Ω.toEuclideanLin (y - W.toEuclideanLin v_hat), v_hat - v_star⟫ := by
    rw [hΩ_res]
    have hneg : -concatVec gx_hat gz_hat = concatVec (-gx_hat) (-gz_hat) := by
      ext a
      rcases a with a | a <;> simp [concatVec, EuclideanSpace.sumEquivProd]
    rw [hneg]
    change ⟪concatVec (-gx_hat) (-gz_hat), concatVec x_hat z_hat - concatVec x_star z_star⟫ ≥ _
    rw [concatVec_sub, inner_concatVec, norm_sq_concatVec, mul_add]
    exact add_le_add
      (le_trans (mul_le_mul_of_nonneg_right (min_le_left μ ν) (sq_nonneg _)) hmonX)
      (le_trans (mul_le_mul_of_nonneg_right (min_le_right μ ν) (sq_nonneg _)) hmonZ)
  -- Step 3: Decompose `Ω (y - W v*) = Ω (y - W v̂) + Ω W (v̂ - v*)` and apply Rayleigh bound.
  have hdecomp : Ω.toEuclideanLin (y - W.toEuclideanLin v_star) =
      Ω.toEuclideanLin (y - W.toEuclideanLin v_hat) +
        (Ω * W).toEuclideanLin (v_hat - v_star) := by
    have hdiff : y - W.toEuclideanLin v_star =
        (y - W.toEuclideanLin v_hat) + W.toEuclideanLin (v_hat - v_star) := by
      rw [map_sub]
      abel
    rw [hdiff, map_add, toEuclideanLin_mul_apply]
  have hrayleigh := minEigenvalue_mul_norm_sq_le hΩW (v_hat - v_star)
  have hlower : (min μ ν + minEigenvalue hΩW) * ‖v_hat - v_star‖ ^ 2 ≤
      ⟪Ω.toEuclideanLin (y - W.toEuclideanLin v_star), v_hat - v_star⟫ := by
    rw [hdecomp, inner_add_left, add_mul]
    exact add_le_add hmonV hrayleigh
  -- Step 4: Identify `Ω (y - W v*) = Σ n` and apply Cauchy-Schwarz.
  have hnoise_id : Ω.toEuclideanLin (y - W.toEuclideanLin v_star) = S_mat.toEuclideanLin n := by
    have hy : y - W.toEuclideanLin v_star = W_n.toEuclideanLin n := by
      rw [hobs, show W.toEuclideanLin v_star =
        Real.sqrt P_x • W_x.toEuclideanLin x_star + Real.sqrt P_z • W_z.toEuclideanLin z_star
        from jointChannelMatrix_mulVec_concatVec P_x P_z W_x W_z x_star z_star]
      abel
    rw [hy, ← toEuclideanLin_mul_apply, precisionWeightMatrix_mul_Wn σ W hWnUnit]
  have hcs : ⟪Ω.toEuclideanLin (y - W.toEuclideanLin v_star), v_hat - v_star⟫ ≤
      ‖S_mat.toEuclideanLin n‖ * ‖v_hat - v_star‖ := by
    rw [hnoise_id]
    exact real_inner_le_norm _ _
  have hcombined : (min μ ν + minEigenvalue hΩW) * ‖v_hat - v_star‖ ^ 2 ≤
      ‖S_mat.toEuclideanLin n‖ * ‖v_hat - v_star‖ :=
    le_trans hlower hcs
  have hnorm_v : ‖v_hat - v_star‖ = Real.sqrt (‖x_hat - x_star‖ ^ 2 + ‖z_hat - z_star‖ ^ 2) := by
    change ‖concatVec x_hat z_hat - concatVec x_star z_star‖ = _
    rw [concatVec_sub, norm_concatVec]
  rw [← hnorm_v]
  rcases eq_or_lt_of_le (norm_nonneg (v_hat - v_star)) with hzero | hpos
  · simp [← hzero]
  · nlinarith

/-- **Proposition 1** (`ICDM-v1.tex:276-292`, Eq. (14)):
Under either an AWGN channel or a non-deep-fade Rayleigh fading channel with MMSE equalization
(in general, whenever `W_n` is symmetric and invertible and `μ > 0, ν > 0`), `Ω W` is positive
semidefinite so `λ_min ≥ 0`, `ξ + λ_min > 0`, and
`‖x̂ - x*‖^2 + ‖ẑ - z*‖^2 ≤ (1 / (ξ + λ_min)^2) ‖Σ n‖^2`. -/
theorem map_joint_estimation_sq_error_bound
    {P_x P_z σ μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    {W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hWnSymm : W_n.IsHermitian) (hWnUnit : IsUnit W_n)
    {s_x s_z : Set (EuclideanSpace ℝ (ι ⊕ ι))}
    (hs_x : Convex ℝ s_x) (hs_z : Convex ℝ s_z)
    {logPriorX logPriorZ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ}
    (hconcX : StrongConcaveOn s_x μ logPriorX)
    (hconcZ : StrongConcaveOn s_z ν logPriorZ)
    {x_star z_star x_hat z_hat : EuclideanSpace ℝ (ι ⊕ ι)}
    (hx_star : x_star ∈ s_x) (hz_star : z_star ∈ s_z)
    (hx_hat : x_hat ∈ s_x) (hz_hat : z_hat ∈ s_z)
    (hgradX_star : HasGradientAt logPriorX 0 x_star)
    (hgradZ_star : HasGradientAt logPriorZ 0 z_star)
    {gx_hat gz_hat : EuclideanSpace ℝ (ι ⊕ ι)}
    (hgradX_hat : HasGradientAt logPriorX gx_hat x_hat)
    (hgradZ_hat : HasGradientAt logPriorZ gz_hat z_hat)
    {y n : EuclideanSpace ℝ (ι ⊕ ι)}
    (hobs : y = Real.sqrt P_x • W_x.toEuclideanLin x_star +
      Real.sqrt P_z • W_z.toEuclideanLin z_star + W_n.toEuclideanLin n)
    (hmap : HasGradientAt
      (fun v ↦ logPriorX (fstVec v) + logPriorZ (sndVec v) +
        gaussianLogLikelihood σ (jointChannelMatrix P_x P_z W_x W_z) W_n y v)
      0 (concatVec x_hat z_hat)) :
    ‖x_hat - x_star‖ ^ 2 + ‖z_hat - z_star‖ ^ 2 ≤
      (1 / (min μ ν +
        minEigenvalue (isHermitian_precisionWeightMatrix_mul_W σ
          (jointChannelMatrix P_x P_z W_x W_z) hWnSymm hWnUnit)) ^ 2) *
        ‖(noiseSensitivityMatrix σ
          (jointChannelMatrix P_x P_z W_x W_z) W_n).toEuclideanLin n‖ ^ 2 := by
  let hΩW := isHermitian_precisionWeightMatrix_mul_W σ
    (jointChannelMatrix P_x P_z W_x W_z) hWnSymm hWnUnit
  have hpsd : (precisionWeightMatrix σ
      (jointChannelMatrix P_x P_z W_x W_z) W_n *
      jointChannelMatrix P_x P_z W_x W_z).PosSemidef :=
    posSemidef_precisionWeightMatrix_mul_W σ _ hWnSymm hWnUnit
  have hlmin : 0 ≤ minEigenvalue hΩW := minEigenvalue_nonneg_of_posSemidef hpsd
  have hpos : 0 < min μ ν + minEigenvalue hΩW := by
    have hξ : 0 < min μ ν := lt_min hμ hν
    linarith
  have hthm := map_joint_estimation_error_bound hWnSymm hWnUnit hs_x hs_z hconcX hconcZ
    hx_star hz_star hx_hat hz_hat hgradX_star hgradZ_star hgradX_hat hgradZ_hat hobs hmap
  have hsq : ((min μ ν + minEigenvalue hΩW) *
      Real.sqrt (‖x_hat - x_star‖ ^ 2 + ‖z_hat - z_star‖ ^ 2)) ^ 2 ≤
      ‖(noiseSensitivityMatrix σ
        (jointChannelMatrix P_x P_z W_x W_z) W_n).toEuclideanLin n‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hthm 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  rw [one_div, inv_mul_eq_div, le_div_iff₀' (pow_pos hpos 2)]
  exact hsq

/-- **Intended-domain non-vacuity witness**:
On a non-degenerate `2`-subcarrier Rayleigh fading channel (`ι = Fin 2`, `h_x 0 = 1 + I`,
`h_x 1 = 2 - I`, `P_x = 1`, `P_z = 1`, `σ = 1`) with strongly concave Gaussian log-priors
(`μ = 2`, `ν = 3`) centered at nonzero modes `(x*, z*)` and zero realized noise `n = 0`,
`(x*, z*)` itself is a genuine MAP stationary point and all hypotheses of Theorem 1 and
Proposition 1 are jointly satisfied. -/
theorem joint_hypotheses_inhabited_rayleigh :
    let h_x : Fin 2 → ℂ := ![1 + Complex.I, 2 - Complex.I]
    let W_x := rayleighWx h_x 1
    let W_z := rayleighWz h_x 1
    let W_n := rayleighWn h_x 1
    let x_star : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
      TauCeti.complexToRealEuclidean (Fin 2) ![1, Complex.I]
    let z_star : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
      TauCeti.complexToRealEuclidean (Fin 2) ![Complex.I, -1]
    let y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
      Real.sqrt 1 • W_x.toEuclideanLin x_star + Real.sqrt 1 • W_z.toEuclideanLin z_star +
        W_n.toEuclideanLin 0
    let logPriorX : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℝ :=
      fun x ↦ -((2 : ℝ) / 2) * ‖x - x_star‖ ^ 2
    let logPriorZ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℝ :=
      fun z ↦ -((3 : ℝ) / 2) * ‖z - z_star‖ ^ 2
    W_n.IsHermitian ∧ IsUnit W_n ∧
      StrongConcaveOn univ 2 logPriorX ∧ StrongConcaveOn univ 3 logPriorZ ∧
      HasGradientAt logPriorX 0 x_star ∧ HasGradientAt logPriorZ 0 z_star ∧
      HasGradientAt
        (fun v ↦ logPriorX (fstVec v) + logPriorZ (sndVec v) +
          gaussianLogLikelihood 1 (jointChannelMatrix 1 1 W_x W_z) W_n y v)
        0 (concatVec x_star z_star) := by
  intro h_x W_x W_z W_n x_star z_star y logPriorX logPriorZ
  have hh : ∀ i : Fin 2, h_x i ≠ 0 := by
    intro i
    fin_cases i <;> simp [h_x, Complex.ext_iff]
  have hgrad_quad : ∀ (m : ℝ) (c u : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)),
      HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ -(m / 2) * ‖w - c‖ ^ 2)
        (-(m • (u - c))) u := by
    intro m c u
    rw [hasGradientAt_iff_hasFDerivAt]
    have hshift : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ w - c)
        (ContinuousLinearMap.id ℝ _) u :=
      (hasFDerivAt_id u).sub_const c
    have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ ‖w - c‖ ^ 2)
        (fderivInnerCLM ℝ (u - c, u - c) ∘L
          (ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)) u := by
      simpa only [real_inner_self_eq_norm_sq] using hshift.inner ℝ hshift
    exact (hnorm.const_mul (-(m / 2))).congr_fderiv (by
      ext δ
      change -(m / 2) * (⟪u - c, δ⟫ + ⟪δ, u - c⟫) = ⟪-(m • (u - c)), δ⟫
      rw [inner_neg_left, real_inner_smul_left, real_inner_comm]
      ring)
  have hconc_quad : ∀ (m : ℝ) (c : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)),
      StrongConcaveOn univ m
        (fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ -(m / 2) * ‖w - c‖ ^ 2) := by
    intro m c
    rw [strongConcaveOn_iff_convex]
    have haff : (fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
        -(m / 2) * ‖w - c‖ ^ 2 + m / 2 * ‖w‖ ^ 2) =
        fun w ↦ m * ⟪w, c⟫ - (m / 2) * ‖c‖ ^ 2 := by
      ext w
      rw [norm_sub_sq_real]
      ring
    rw [haff]
    refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    dsimp only
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [smul_eq_mul]
    have hid : a * (m * ⟪u, c⟫ - (m / 2) * ‖c‖ ^ 2) + b * (m * ⟪v, c⟫ - (m / 2) * ‖c‖ ^ 2) =
        m * (a * ⟪u, c⟫ + b * ⟪v, c⟫) - (a + b) * ((m / 2) * ‖c‖ ^ 2) := by ring
    rw [hid, hab, one_mul]
  refine ⟨isHermitian_rayleighWn h_x 1, isUnit_rayleighWn hh one_ne_zero,
    hconc_quad 2 x_star, hconc_quad 3 z_star, ?_, ?_, ?_⟩
  · simpa [logPriorX] using hgrad_quad 2 x_star x_star
  · simpa [logPriorZ] using hgrad_quad 3 z_star z_star
  · have hgx : HasGradientAt (fun v ↦ logPriorX (fstVec v)) 0 (concatVec x_star z_star) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      let P1 : EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) →L[ℝ]
          EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
          (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))).comp
          (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).toContinuousLinearMap
      have h0 : HasGradientAt logPriorX 0 (fstVec (concatVec x_star z_star)) := by
        simpa [logPriorX] using hgrad_quad 2 x_star x_star
      have hcomp := h0.hasFDerivAt.comp (concatVec x_star z_star) P1.hasFDerivAt
      exact hcomp.congr_fderiv (by
        ext δ
        simp)
    have hgz : HasGradientAt (fun v ↦ logPriorZ (sndVec v)) 0 (concatVec x_star z_star) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      let P2 : EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) →L[ℝ]
          EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
          (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))).comp
          (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).toContinuousLinearMap
      have h0 : HasGradientAt logPriorZ 0 (sndVec (concatVec x_star z_star)) := by
        simpa [logPriorZ] using hgrad_quad 3 z_star z_star
      have hcomp := h0.hasFDerivAt.comp (concatVec x_star z_star) P2.hasFDerivAt
      exact hcomp.congr_fderiv (by
        ext δ
        simp)
    have hgl := hasGradientAt_gaussianLogLikelihood 1
      (jointChannelMatrix 1 1 W_x W_z) (isHermitian_rayleighWn h_x 1) y (concatVec x_star z_star)
    have hres_zero :
        y - (jointChannelMatrix 1 1 W_x W_z).toEuclideanLin (concatVec x_star z_star) = 0 := by
      rw [jointChannelMatrix_mulVec_concatVec]
      simp [y]
    rw [hres_zero, map_zero] at hgl
    exact ((hgx.hasFDerivAt.add hgz.hasFDerivAt).add hgl.hasFDerivAt).congr_fderiv (by
      rw [← map_add, ← map_add, add_zero, add_zero])
end MainTheorems
end Papers.arxiv_2505_19983
