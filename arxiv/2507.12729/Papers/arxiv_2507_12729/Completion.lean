module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alex Dunbar, Elizabeth Newman, "Tensor-Tensor Products, Group Representations, and Semidefinite
Programming", arXiv:2507.12729 (2025-07-17), https://arxiv.org/abs/2507.12729. Original paper
copyright (c) 2025 Alex Dunbar and Elizabeth Newman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2507.12729/README.md. -/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2507_12729.SemidefiniteBasics
public import Papers.arxiv_2507_12729.TensorSVD

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# $\star_M$-Nuclear Norm $M$-SDP Formulation and Low-Rank Tensor Completion

Formalization of the $\star_M$-nuclear norm, its $M$-semidefinite programming ($M$-SDP)
representation, low-rank order-3 tensor completion via $M$-SDP, the tubally sparse tensor
completion decoupling algorithm, and the relative max-norm error metric from
`main.tex` (`arXiv:2507.12729v1`), verified under standard Lean
axioms.

## Main declarations

* **$\star_M$-Nuclear Norm**: `starMNuclearNorm`, `starMNuclearNorm_eq_sum_singularValues`,
  `IsOrderedStarMSVD.starMNuclearNorm_eq`, `starMNuclearNorm_nonneg`, `starMNuclearNorm_zero`,
  `starMNuclearNorm_eq_zero_iff`, `starMNuclearNorm_smul`, `starMNuclearNorm_add_le`.
* **Matrix Nuclear Norm Primal-Dual SDPs**: `isGreatest_nnPrimalSDP_nuclearNorm`,
  `isLeast_nnDualSDP_nuclearNorm`, `nnPrimalSDP_sSup_eq_nnDualSDP_sInf`.
* **Block Tensors & $M$-SDP Nuclear Norm**: `fromBlockTensors`, `starMBlockTensor`,
  `starMBlockId`, `frontalSlice_mode3Prod_starMBlockTensor_submatrix`,
  `isStarMPSD_starMBlockTensor_iff`, `half_tensorInner_starMBlockId_starMBlockTensor`,
  `exists_nnMSDP_optimal`, `isLeast_nnMSDP_starMNuclearNorm`, `starMNuclearNorm_eq_sInf_nnMSDP`.
* **Tensor Completion Equivalence**: `AgreesOnEntries`, `IsMRECOptimal`, `IsFixedMNNSDPOptimal`,
  `isLeast_mrec_iff_isLeast_fixedMNNSDP`, `sInf_mrec_eq_sInf_fixedMNNSDP`,
  `mrec_optimal_iff_exists_fixedMNNSDP_optimal`.
* **Tubally Sparse Tensor Completion & Max-Norm Metric**: `AgreesOnTubes`,
  `agreesOnTubes_iff_agreesOnEntries`, `agreesOnTubes_iff_forall_frontalSlice_mode3Prod`,
  `IsSliceCompletionSDPOptimal`, `tubalCompletion_optimal_of_slice_sdp_optimal`,
  `slice_sdp_optimal_of_tubalCompletion_optimal`, `tensorMaxNorm`, `relativeMaxError`.

## Source correspondence

* `main.tex` (`arXiv:2507.12729v1`, Sections
  `\label{sec:TensorCompletion}` and `\label{sec:Completion_Experiments}`):
  * $\star_M$-nuclear norm (`\label{eq:M_Nuclear_Norm}`): `starMNuclearNorm`,
    `starMNuclearNorm_eq_sum_singularValues`, `starMNuclearNorm_eq_zero_iff`,
    `starMNuclearNorm_smul`, `starMNuclearNorm_add_le`.
  * Matrix nuclear norm primal-dual SDP (`\label{eq:NN_SDP}`):
    `isGreatest_nnPrimalSDP_nuclearNorm`, `isLeast_nnDualSDP_nuclearNorm`.
  * $M$-SDP formulation of $\|\mathcal{A}\|_{M,*}$ (`\label{prop:MNN_as_p_SDP}`,
    `\label{eq:NN_MSDP}`): `starMBlockTensor`, `starMBlockId`, `exists_nnMSDP_optimal`,
    `isLeast_nnMSDP_starMNuclearNorm`.
  * Tensor completion $M$-SDP (`\label{eq:MREC}`, `\label{eq:Fixed_M_NNSDP}`):
    `AgreesOnEntries`, `isLeast_mrec_iff_isLeast_fixedMNNSDP`,
    `mrec_optimal_iff_exists_fixedMNNSDP_optimal`.
  * Tubally sparse completion algorithm and max-norm error
    (`\label{alg:msdp_tensor_completion}`, `\label{sec:Completion_Experiments}`):
    `AgreesOnTubes`, `tubalCompletion_optimal_of_slice_sdp_optimal`, `tensorMaxNorm`,
    `relativeMaxError`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2507_12729

private lemma isUnit_of_mem_orthogonalGroup {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) : IsUnit M :=
  ⟨⟨M, Mᵀ, (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM,
    (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM⟩, rfl⟩

private lemma frontalSlice_mode3Prod_reconstruct {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (Xk : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (k : Fin n₃) :
    frontalSlice (mode3Prod (mode3Prod (fun i j l ↦ Xk l i j) Mᵀ) M) k = Xk k := by
  ext i j
  simp [mode3Prod_inv_cancel _ ((Matrix.mem_orthogonalGroup_iff (A := M)).mp hM)]

/-! ### 1. The $\star_M$-Nuclear Norm -/

section StarMNuclearNorm

variable {n₁ n₂ n₃ : ℕ}

/-- The nuclear norm of an $n_1 \times n_2$ real matrix equals the sum of its first
$\min(n_1, n_2)$ singular values. -/
theorem matrix_nuclearNorm_eq_sum_min_singularValues (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.nuclearNorm A =
      ∑ i : Fin (min n₁ n₂), (Matrix.toEuclideanLin A).singularValues i := by
  have hcard : ∑ i : Fin (Fintype.card (Fin n₂)), (Matrix.toEuclideanLin A).singularValues i =
      ∑ i : Fin n₂, (Matrix.toEuclideanLin A).singularValues i :=
    Finset.sum_equiv (finCongr (Fintype.card_fin n₂)) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  rw [Matrix.nuclearNorm_eq_sum_singularValues, hcard]
  have hr_le : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) ≤ min n₁ n₂ := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact le_min (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using A.rank_le_card_width)
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image (Fin.castLE (min_le_right n₁ n₂))))]
  · exact Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective (min_le_right n₁ n₂) h
  · intro j _ hj
    have hge : min n₁ n₂ ≤ (j : ℕ) := by
      by_contra hlt
      exact hj (Finset.mem_image.mpr
        ⟨⟨j.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    by_contra hne
    change (Matrix.toEuclideanLin A).singularValues j ≠ 0 at hne
    rw [← LinearMap.singularValues_pos_iff_ne_zero,
      LinearMap.singularValues_pos_iff_lt_finrank_range] at hne
    omega

/-- The $\star_M$-nuclear norm $\|\mathcal{X}\|_{M,*} =
\sum_{k=1}^{n_3} \|(\mathcal{X} \times_3 M)_{:,:,k}\|_*$ of a real order-3 tensor. -/
noncomputable def starMNuclearNorm (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (X : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) : ℝ :=
  ∑ k : Fin n₃, Matrix.nuclearNorm (frontalSlice (mode3Prod X M) k)

theorem starMNuclearNorm_def (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (X : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    starMNuclearNorm M X = ∑ k : Fin n₃, Matrix.nuclearNorm (frontalSlice (mode3Prod X M) k) := by
  rfl

/-- Singular-value expansion of `starMNuclearNorm` over `Fin n₃` and `Fin (min n₁ n₂)`. -/
theorem starMNuclearNorm_eq_sum_singularValues (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (X : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    starMNuclearNorm M X = ∑ k : Fin n₃, ∑ i : Fin (min n₁ n₂),
      (Matrix.toEuclideanLin (frontalSlice (mode3Prod X M) k)).singularValues i := by
  rw [starMNuclearNorm_def]
  exact Finset.sum_congr rfl fun k _ ↦
    matrix_nuclearNorm_eq_sum_min_singularValues (frontalSlice (mode3Prod X M) k)

/-- In any ordered $\star_M$-SVD $(\mathcal{U}, \mathcal{S}, \mathcal{V})$ of $\mathcal{X}$ with
invertible $M$, $\|\mathcal{X}\|_{M,*}$ equals the sum of the diagonal entries of
$\mathcal{S} \times_3 M$. -/
theorem IsOrderedStarMSVD.starMNuclearNorm_eq {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : IsUnit M)
    {X : Fin n₁ → Fin n₂ → Fin n₃ → ℝ} {U : Fin n₁ → Fin n₁ → Fin n₃ → ℝ}
    {S : Fin n₁ → Fin n₂ → Fin n₃ → ℝ} {V : Fin n₂ → Fin n₂ → Fin n₃ → ℝ}
    (hSVD : IsOrderedStarMSVD M X U S V) :
    starMNuclearNorm M X = ∑ k : Fin n₃, ∑ i : Fin (min n₁ n₂),
      frontalSlice (mode3Prod S M) k
        (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i) := by
  rw [starMNuclearNorm_eq_sum_singularValues]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    (hSVD.singularValues_eq hM k i).symm

/-- The $\star_M$-nuclear norm is nonnegative. -/
theorem starMNuclearNorm_nonneg (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (X : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) : 0 ≤ starMNuclearNorm M X := by
  rw [starMNuclearNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ Matrix.nuclearNorm_nonneg _

@[simp, grind =] theorem starMNuclearNorm_zero (M : Matrix (Fin n₃) (Fin n₃) ℝ) :
    starMNuclearNorm M (0 : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) = 0 := by simp [starMNuclearNorm_def]

@[simp, grind =] theorem starMNuclearNorm_neg (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (X : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) : starMNuclearNorm M (-X) = starMNuclearNorm M X := by
  rw [starMNuclearNorm_def, starMNuclearNorm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show frontalSlice (mode3Prod (-X) M) k = -frontalSlice (mode3Prod X M) k by ext; simp,
    Matrix.nuclearNorm_neg]

/-- When $M$ is invertible, `starMNuclearNorm M X = 0` if and only if `X = 0`. -/
theorem starMNuclearNorm_eq_zero_iff {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : IsUnit M)
    {X : Fin n₁ → Fin n₂ → Fin n₃ → ℝ} : starMNuclearNorm M X = 0 ↔ X = 0 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [starMNuclearNorm_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Matrix.nuclearNorm_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, Matrix.nuclearNorm_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hinv := congrArg (fun T ↦ mode3Prod T M⁻¹)
    (show mode3Prod X M = 0 by ext i j k; exact congrFun (congrFun (h k) i) j)
  rwa [mode3Prod_inv_cancel _ (Matrix.nonsing_inv_mul M hdet), mode3Prod_zero] at hinv

/-- When $M \in \mathrm{O}_{n_3}(\mathbb{R})$, `starMNuclearNorm M X = 0` iff `X = 0`. -/
theorem starMNuclearNorm_eq_zero_iff_of_mem_orthogonalGroup {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) {X : Fin n₁ → Fin n₂ → Fin n₃ → ℝ} :
    starMNuclearNorm M X = 0 ↔ X = 0 :=
  starMNuclearNorm_eq_zero_iff (isUnit_of_mem_orthogonalGroup hM)

/-- Absolute homogeneity of `starMNuclearNorm`. -/
@[simp, grind =] theorem starMNuclearNorm_smul (M : Matrix (Fin n₃) (Fin n₃) ℝ) (c : ℝ)
    (X : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    starMNuclearNorm M (c • X) = |c| * starMNuclearNorm M X := by
  rw [starMNuclearNorm_def, starMNuclearNorm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [mode3Prod_smul, frontalSlice_smul, Matrix.nuclearNorm_smul]

/-- Triangle inequality (subadditivity) for `starMNuclearNorm`. -/
theorem starMNuclearNorm_add_le (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (X Y : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    starMNuclearNorm M (X + Y) ≤ starMNuclearNorm M X + starMNuclearNorm M Y := by
  rw [starMNuclearNorm_def, starMNuclearNorm_def, starMNuclearNorm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ by
    rw [mode3Prod_add, frontalSlice_add]; exact Matrix.nuclearNorm_add_le _ _

/-- Invariance of `starMNuclearNorm` under $\star_M$-transpose when $M$ is invertible. -/
theorem starMNuclearNorm_starMConjTranspose {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : IsUnit M)
    (X : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    starMNuclearNorm M (starMConjTranspose M X) = starMNuclearNorm M X := by
  rw [starMNuclearNorm_def, starMNuclearNorm_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [frontalSlice_mode3Prod_starMConjTranspose hM,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.nuclearNorm_transpose]

end StarMNuclearNorm

/-! ### 2. Matrix Nuclear Norm Primal-Dual Semidefinite Programs -/

section MatrixNuclearNormSDP

variable {n₁ n₂ : ℕ}

/-- Primal SDP characterization of the matrix nuclear norm: `Matrix.nuclearNorm A` is the greatest
value of `(Aᵀ * Y).trace` subject to `(Matrix.fromBlocks 1 Y Yᵀ 1).PosSemidef`. -/
theorem isGreatest_nnPrimalSDP_nuclearNorm (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsGreatest {t : ℝ | ∃ Y : Matrix (Fin n₁) (Fin n₂) ℝ,
      (Matrix.fromBlocks (1 : Matrix (Fin n₁) (Fin n₁) ℝ) Y Yᵀ
        (1 : Matrix (Fin n₂) (Fin n₂) ℝ)).PosSemidef ∧ t = (Aᵀ * Y).trace}
      (Matrix.nuclearNorm A) := by
  open scoped Matrix.Norms.L2Operator in
  suffices hset : {t : ℝ | ∃ Y : Matrix (Fin n₁) (Fin n₂) ℝ,
      (Matrix.fromBlocks (1 : Matrix (Fin n₁) (Fin n₁) ℝ) Y Yᵀ
        (1 : Matrix (Fin n₂) (Fin n₂) ℝ)).PosSemidef ∧ t = (Aᵀ * Y).trace} =
      {t : ℝ | ∃ Y : Matrix (Fin n₁) (Fin n₂) ℝ, ‖Y‖ ≤ 1 ∧ t = (Yᵀ * A).trace} by
    rw [hset]; exact Matrix.isGreatest_trace_unitBall_nuclearNorm A
  ext t
  refine exists_congr fun Y ↦ and_congr (Matrix.posSemidef_fromBlocks_one_iff_opNorm_le_one Y) ?_
  rw [← Matrix.trace_transpose (Aᵀ * Y), Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Dual SDP characterization of the matrix nuclear norm: `Matrix.nuclearNorm A` is the least
value of `(W₁.trace + W₂.trace) / 2` subject to `(Matrix.fromBlocks W₁ A Aᵀ W₂).PosSemidef`. -/
theorem isLeast_nnDualSDP_nuclearNorm (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsLeast {t : ℝ | ∃ (W₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₂) ℝ),
      (Matrix.fromBlocks W₁ A Aᵀ W₂).PosSemidef ∧ t = (W₁.trace + W₂.trace) / 2}
      (Matrix.nuclearNorm A) := by
  refine ⟨?_, fun _ ⟨_, _, hpsd, ht⟩ ↦
    ht ▸ Matrix.nuclearNorm_le_half_trace_add_of_posSemidef_fromBlocks hpsd⟩
  obtain ⟨W₁, W₂, hpsd, htr⟩ := Matrix.exists_posSemidef_fromBlocks_half_trace_eq_nuclearNorm A
  exact ⟨W₁, W₂, hpsd, htr.symm⟩

/-- Strong duality between the primal and dual SDPs for `Matrix.nuclearNorm A`. -/
theorem nnPrimalSDP_sSup_eq_nnDualSDP_sInf (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    sSup {t : ℝ | ∃ Y : Matrix (Fin n₁) (Fin n₂) ℝ,
      (Matrix.fromBlocks (1 : Matrix (Fin n₁) (Fin n₁) ℝ) Y Yᵀ
        (1 : Matrix (Fin n₂) (Fin n₂) ℝ)).PosSemidef ∧ t = (Aᵀ * Y).trace} =
    sInf {t : ℝ | ∃ (W₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₂) ℝ),
      (Matrix.fromBlocks W₁ A Aᵀ W₂).PosSemidef ∧ t = (W₁.trace + W₂.trace) / 2} := by
  rw [(isGreatest_nnPrimalSDP_nuclearNorm A).csSup_eq,
    (isLeast_nnDualSDP_nuclearNorm A).csInf_eq]

end MatrixNuclearNormSDP

/-! ### 3. Block Order-3 Tensors and $M$-SDP Formulation of $\|\mathcal{A}\|_{M,*}$ -/

section BlockTensorsAndMSDP

variable {n₁ n₂ n₃ : ℕ}

/-- Assembles four order-3 tensors into an $(n_1 + n_2) \times (n_1 + n_2) \times n_3$ block
tensor slicewise along `finSumFinEquiv`. -/
def fromBlockTensors {𝕜 : Type*} (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (B : Fin n₂ → Fin n₁ → Fin n₃ → 𝕜)
    (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜) : Fin (n₁ + n₂) → Fin (n₁ + n₂) → Fin n₃ → 𝕜 :=
  fun i j k ↦ Matrix.fromBlocks (frontalSlice W₁ k) (frontalSlice A k)
    (frontalSlice B k) (frontalSlice W₂ k) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
theorem fromBlockTensors_def {𝕜 : Type*} (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (B : Fin n₂ → Fin n₁ → Fin n₃ → 𝕜)
    (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜) :
    fromBlockTensors W₁ A B W₂ = fun i j k ↦
      Matrix.fromBlocks (frontalSlice W₁ k) (frontalSlice A k) (frontalSlice B k)
        (frontalSlice W₂ k) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by rfl
@[simp, grind =] theorem fromBlockTensors_apply {𝕜 : Type*} (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (B : Fin n₂ → Fin n₁ → Fin n₃ → 𝕜)
    (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜) (i j : Fin (n₁ + n₂)) (k : Fin n₃) :
    fromBlockTensors W₁ A B W₂ i j k =
      Matrix.fromBlocks (frontalSlice W₁ k) (frontalSlice A k) (frontalSlice B k)
        (frontalSlice W₂ k) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by rfl

@[simp] theorem frontalSlice_fromBlockTensors_submatrix {𝕜 : Type*}
    (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (B : Fin n₂ → Fin n₁ → Fin n₃ → 𝕜) (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜) (k : Fin n₃) :
    (frontalSlice (fromBlockTensors W₁ A B W₂) k).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (frontalSlice W₁ k) (frontalSlice A k)
        (frontalSlice B k) (frontalSlice W₂ k) := by ext p q; simp

theorem frontalSlice_fromBlockTensors {𝕜 : Type*} (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (B : Fin n₂ → Fin n₁ → Fin n₃ → 𝕜)
    (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜) (k : Fin n₃) :
    frontalSlice (fromBlockTensors W₁ A B W₂) k =
      (Matrix.fromBlocks (frontalSlice W₁ k) (frontalSlice A k) (frontalSlice B k)
        (frontalSlice W₂ k)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by ext i j; simp

/-- Mode-3 transformation distributes into each block of `fromBlockTensors`. -/
theorem mode3Prod_fromBlockTensors {𝕜 : Type*} [Semiring 𝕜] {p : ℕ}
    (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (B : Fin n₂ → Fin n₁ → Fin n₃ → 𝕜) (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜)
    (N : Matrix (Fin p) (Fin n₃) 𝕜) :
    mode3Prod (fromBlockTensors W₁ A B W₂) N =
      fromBlockTensors (mode3Prod W₁ N) (mode3Prod A N) (mode3Prod B N) (mode3Prod W₂ N) := by
  ext i j l
  obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;> simp [fromBlockTensors_apply]

/-- The symmetric $2 \times 2$ block tensor
$\begin{bmatrix} \mathcal{W}_1 & \mathcal{A} \\ \mathcal{A}^H & \mathcal{W}_2 \end{bmatrix}$. -/
noncomputable def starMBlockTensor {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜) :
    Fin (n₁ + n₂) → Fin (n₁ + n₂) → Fin n₃ → 𝕜 :=
  fromBlockTensors W₁ A (starMConjTranspose M A) W₂
theorem starMBlockTensor_def {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜) :
    starMBlockTensor M W₁ A W₂ = fromBlockTensors W₁ A (starMConjTranspose M A) W₂ := by rfl
@[simp, grind =] theorem starMBlockTensor_apply {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜)
    (i j : Fin (n₁ + n₂)) (k : Fin n₃) :
    starMBlockTensor M W₁ A W₂ i j k =
      fromBlockTensors W₁ A (starMConjTranspose M A) W₂ i j k := by rfl

/-- The block $\star_M$-identity tensor
$\begin{bmatrix} \mathcal{I}_M & 0 \\ 0 & \mathcal{I}_M \end{bmatrix}$. -/
noncomputable def starMBlockId {𝕜 : Type*} [CommRing 𝕜] (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (n₁ n₂ : ℕ) : Fin (n₁ + n₂) → Fin (n₁ + n₂) → Fin n₃ → 𝕜 :=
  fromBlockTensors (starMId M n₁) 0 0 (starMId M n₂)
theorem starMBlockId_def {𝕜 : Type*} [CommRing 𝕜] (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (n₁ n₂ : ℕ) : starMBlockId M n₁ n₂ = fromBlockTensors (starMId M n₁) 0 0 (starMId M n₂) := by
  rfl
@[simp, grind =] theorem starMBlockId_apply {𝕜 : Type*} [CommRing 𝕜]
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (n₁ n₂ : ℕ) (i j : Fin (n₁ + n₂)) (k : Fin n₃) :
    starMBlockId M n₁ n₂ i j k = fromBlockTensors (starMId M n₁) 0 0 (starMId M n₂) i j k := by
  rfl

/-- The block $\star_M$-identity tensor agrees with `starMId M (n₁ + n₂)`. -/
theorem starMBlockId_eq_starMId {𝕜 : Type*} [CommRing 𝕜] (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (n₁ n₂ : ℕ) : starMBlockId M n₁ n₂ = starMId M (n₁ + n₂) := by
  ext i j k
  obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp only [starMBlockId_apply, fromBlockTensors_apply, starMId_apply, Equiv.symm_apply_apply,
      Equiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      frontalSlice_apply, frontalSlice_zero, Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq] <;>
    simp

/-- In the transform domain, each frontal slice of `starMBlockTensor M W₁ A W₂` is congruent via
`finSumFinEquiv` to the $2 \times 2$ block matrix of transformed frontal slices. -/
theorem frontalSlice_mode3Prod_starMBlockTensor_submatrix {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → ℝ)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → ℝ) (k : Fin n₃) :
    (frontalSlice (mode3Prod (starMBlockTensor M W₁ A W₂) M) k).submatrix
        finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (frontalSlice (mode3Prod W₁ M) k) (frontalSlice (mode3Prod A M) k)
        (frontalSlice (mode3Prod A M) k)ᵀ (frontalSlice (mode3Prod W₂ M) k) := by
  rw [starMBlockTensor_def, mode3Prod_fromBlockTensors, frontalSlice_fromBlockTensors_submatrix,
    frontalSlice_mode3Prod_starMConjTranspose (isUnit_of_mem_orthogonalGroup hM),
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Explicit submatrix form of the $k$-th transformed frontal slice of
`starMBlockTensor M W₁ A W₂`. -/
theorem frontalSlice_mode3Prod_starMBlockTensor {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → ℝ)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → ℝ) (k : Fin n₃) :
    frontalSlice (mode3Prod (starMBlockTensor M W₁ A W₂) M) k =
      (Matrix.fromBlocks (frontalSlice (mode3Prod W₁ M) k) (frontalSlice (mode3Prod A M) k)
        (frontalSlice (mode3Prod A M) k)ᵀ (frontalSlice (mode3Prod W₂ M) k)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [← frontalSlice_mode3Prod_starMBlockTensor_submatrix hM W₁ A W₂ k]; ext i j; simp

private lemma posSemidef_submatrix_equiv_iff {α β : Type*} (e : α ≃ β) (P : Matrix β β ℝ) :
    (P.submatrix e e).PosSemidef ↔ P.PosSemidef :=
  ⟨fun h ↦ by
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using
      h.submatrix e.symm, fun h ↦ h.submatrix e⟩

/-- Transform-domain PSD characterization of `starMBlockTensor`: for
$M \in \mathrm{O}_{n_3}(\mathbb{R})$, `starMBlockTensor M W₁ A W₂` is $\star_M$-PSD if and only
if every transformed block frontal slice is positive semidefinite. -/
theorem isStarMPSD_starMBlockTensor_iff {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → ℝ)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → ℝ) :
    IsStarMPSD M (starMBlockTensor M W₁ A W₂) ↔ ∀ k : Fin n₃,
      (Matrix.fromBlocks (frontalSlice (mode3Prod W₁ M) k) (frontalSlice (mode3Prod A M) k)
        (frontalSlice (mode3Prod A M) k)ᵀ (frontalSlice (mode3Prod W₂ M) k)).PosSemidef := by
  rw [isStarMPSD_iff_forall_posSemidef_frontalSlice hM]
  exact forall_congr' fun k ↦ by
    rw [frontalSlice_mode3Prod_starMBlockTensor hM,
      posSemidef_submatrix_equiv_iff finSumFinEquiv.symm]

/-- For $M \in \mathrm{O}_{n_3}(\mathbb{R})$, half the Frobenius inner product of `starMBlockId`
with `starMBlockTensor M W₁ A W₂` equals the sum of half-traces of the transformed frontal slices
of `W₁` and `W₂`. -/
theorem half_tensorInner_starMBlockId_starMBlockTensor {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → ℝ)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → ℝ) :
    (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂) =
      ∑ k : Fin n₃,
        ((frontalSlice (mode3Prod W₁ M) k).trace + (frontalSlice (mode3Prod W₂ M) k).trace) /
          2 := by
  rw [← tensorInner_mode3Prod_orthogonal hM (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂),
    starMBlockId_eq_starMId, mode3Prod_starMId (isUnit_of_mem_orthogonalGroup hM),
    tensorInner_eq_sum_frontalSlice, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frontalSlice_faceId, Matrix.conjTranspose_one, Matrix.one_mul,
    frontalSlice_mode3Prod_starMBlockTensor hM]
  let B := Matrix.fromBlocks (frontalSlice (mode3Prod W₁ M) k) (frontalSlice (mode3Prod A M) k)
    (frontalSlice (mode3Prod A M) k)ᵀ (frontalSlice (mode3Prod W₂ M) k)
  have htr : (B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm).trace =
      (frontalSlice (mode3Prod W₁ M) k).trace + (frontalSlice (mode3Prod W₂ M) k).trace :=
    (Fintype.sum_equiv finSumFinEquiv.symm _ (fun p ↦ B p p) (fun _ ↦ rfl)).trans
      (Fintype.sum_sum_type _)
  rw [htr]; ring

/-- Lower bound for the $M$-SDP nuclear norm program: any $\star_M$-PSD block extension
`(W₁, W₂)` of `A` has objective at least `starMNuclearNorm M A`. -/
theorem starMNuclearNorm_le_nnMSDP_obj {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) {W₁ : Fin n₁ → Fin n₁ → Fin n₃ → ℝ}
    {A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ} {W₂ : Fin n₂ → Fin n₂ → Fin n₃ → ℝ}
    (hPSD : IsStarMPSD M (starMBlockTensor M W₁ A W₂)) :
    starMNuclearNorm M A ≤
      (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂) := by
  rw [starMNuclearNorm_def, half_tensorInner_starMBlockId_starMBlockTensor hM]
  exact Finset.sum_le_sum fun k _ ↦ Matrix.nuclearNorm_le_half_trace_add_of_posSemidef_fromBlocks
    ((isStarMPSD_starMBlockTensor_iff hM W₁ A W₂).mp hPSD k)

/-- Attainment for the $M$-SDP nuclear norm program: for $M \in \mathrm{O}_{n_3}(\mathbb{R})$ and
any $\mathcal{A}$, there exist $\mathcal{W}_1, \mathcal{W}_2$ such that
`starMBlockTensor M W₁ A W₂` is $\star_M$-PSD and attains `starMNuclearNorm M A`. -/
theorem exists_nnMSDP_optimal {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    ∃ (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → ℝ) (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → ℝ),
      IsStarMPSD M (starMBlockTensor M W₁ A W₂) ∧
        (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂) =
          starMNuclearNorm M A := by
  choose W₁k W₂k hPSD_k htr_k using fun k : Fin n₃ ↦
    Matrix.exists_posSemidef_fromBlocks_half_trace_eq_nuclearNorm (frontalSlice (mode3Prod A M) k)
  refine ⟨mode3Prod (fun i j k ↦ W₁k k i j) Mᵀ, mode3Prod (fun i j k ↦ W₂k k i j) Mᵀ,
    (isStarMPSD_starMBlockTensor_iff hM _ A _).mpr fun k ↦ ?_, ?_⟩
  · rw [frontalSlice_mode3Prod_reconstruct hM W₁k k, frontalSlice_mode3Prod_reconstruct hM W₂k k]
    exact hPSD_k k
  · rw [half_tensorInner_starMBlockId_starMBlockTensor hM, starMNuclearNorm_def]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [frontalSlice_mode3Prod_reconstruct hM W₁k k,
        frontalSlice_mode3Prod_reconstruct hM W₂k k, htr_k k]

/-- For $M \in \mathrm{O}_{n_3}(\mathbb{R})$ and $\mathcal{A} \in \mathbb{R}^{n_1 \times n_2
\times n_3}$, `starMNuclearNorm M A` is the least value of the $M$-SDP objective over
$\star_M$-PSD block extensions `starMBlockTensor M W₁ A W₂`. -/
theorem isLeast_nnMSDP_starMNuclearNorm {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    IsLeast {t : ℝ | ∃ W₁ W₂, IsStarMPSD M (starMBlockTensor M W₁ A W₂) ∧
      t = (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂)}
      (starMNuclearNorm M A) := by
  refine ⟨?_, fun _ ⟨_, _, hPSD, ht⟩ ↦ ht ▸ starMNuclearNorm_le_nnMSDP_obj hM hPSD⟩
  obtain ⟨W₁, W₂, hPSD, hobj⟩ := exists_nnMSDP_optimal hM A
  exact ⟨W₁, W₂, hPSD, hobj.symm⟩

/-- Infimum formulation of the $M$-SDP representation of `starMNuclearNorm M A`. -/
theorem starMNuclearNorm_eq_sInf_nnMSDP {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    starMNuclearNorm M A = sInf {t : ℝ | ∃ W₁ W₂, IsStarMPSD M (starMBlockTensor M W₁ A W₂) ∧
      t = (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂)} :=
  (isLeast_nnMSDP_starMNuclearNorm hM A).csInf_eq.symm

end BlockTensorsAndMSDP

/-! ### 4. Low-Rank Tensor Completion via $M$-SDP -/

section TensorCompletion

variable {n₁ n₂ n₃ : ℕ}

/-- Entrywise agreement of two order-3 tensors $\mathcal{A}$ and $\mathcal{Y}$ on an observed
index subset $\Omega \subseteq [n_1] \times [n_2] \times [n_3]$. -/
def AgreesOnEntries {𝕜 : Type*} (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (A Y : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) : Prop :=
  ∀ i j k, (i, j, k) ∈ Ω → A i j k = Y i j k
theorem agreesOnEntries_def {𝕜 : Type*} (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (A Y : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    AgreesOnEntries Ω A Y = (∀ i j k, (i, j, k) ∈ Ω → A i j k = Y i j k) := by rfl
@[simp, grind =] theorem agreesOnEntries_iff {𝕜 : Type*} (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (A Y : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    AgreesOnEntries Ω A Y ↔ ∀ i j k, (i, j, k) ∈ Ω → A i j k = Y i j k := by rfl

/-- Any partially specified tensor $\mathcal{Y}$ agrees with itself on $\Omega$ (feasibility). -/
theorem agreesOnEntries_refl {𝕜 : Type*} (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (Y : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) : AgreesOnEntries Ω Y Y := by exact fun _ _ _ _ ↦ rfl

theorem AgreesOnEntries.symm {𝕜 : Type*} {Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)}
    {A Y : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜} (h : AgreesOnEntries Ω A Y) : AgreesOnEntries Ω Y A := by
  exact fun i j k hΩ ↦ (h i j k hΩ).symm

theorem AgreesOnEntries.trans {𝕜 : Type*} {Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)}
    {A B C : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜} (hAB : AgreesOnEntries Ω A B)
    (hBC : AgreesOnEntries Ω B C) : AgreesOnEntries Ω A C := by
  exact fun i j k hΩ ↦ (hAB i j k hΩ).trans (hBC i j k hΩ)

/-- Optimality of $\mathcal{A}$ for the $\star_M$-nuclear norm completion program minimizing
`starMNuclearNorm M A` over `AgreesOnEntries Ω A Y`. -/
def IsMRECOptimal (M : Matrix (Fin n₃) (Fin n₃) ℝ) (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (Y A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) : Prop :=
  AgreesOnEntries Ω A Y ∧
    ∀ A', AgreesOnEntries Ω A' Y → starMNuclearNorm M A ≤ starMNuclearNorm M A'
theorem isMRECOptimal_def (M : Matrix (Fin n₃) (Fin n₃) ℝ) (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (Y A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    IsMRECOptimal M Ω Y A = (AgreesOnEntries Ω A Y ∧
      ∀ A', AgreesOnEntries Ω A' Y → starMNuclearNorm M A ≤ starMNuclearNorm M A') := by rfl
@[simp, grind =] theorem isMRECOptimal_iff (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)) (Y A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    IsMRECOptimal M Ω Y A ↔ AgreesOnEntries Ω A Y ∧
      ∀ A', AgreesOnEntries Ω A' Y → starMNuclearNorm M A ≤ starMNuclearNorm M A' := by rfl

/-- Optimality of $(\mathcal{A}, \mathcal{W}_1, \mathcal{W}_2)$ for the $M$-SDP tensor completion
program minimizing `(1 / 2) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂)`
subject to `AgreesOnEntries Ω A Y` and `IsStarMPSD M (starMBlockTensor M W₁ A W₂)`. -/
def IsFixedMNNSDPOptimal (M : Matrix (Fin n₃) (Fin n₃) ℝ) (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (Y A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → ℝ)
    (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → ℝ) : Prop :=
  AgreesOnEntries Ω A Y ∧ IsStarMPSD M (starMBlockTensor M W₁ A W₂) ∧
    ∀ A' W₁' W₂', AgreesOnEntries Ω A' Y → IsStarMPSD M (starMBlockTensor M W₁' A' W₂') →
      (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂) ≤
        (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁' A' W₂')
theorem isFixedMNNSDPOptimal_def (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)) (Y A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ)
    (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → ℝ) (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → ℝ) :
    IsFixedMNNSDPOptimal M Ω Y A W₁ W₂ =
      (AgreesOnEntries Ω A Y ∧ IsStarMPSD M (starMBlockTensor M W₁ A W₂) ∧
        ∀ A' W₁' W₂', AgreesOnEntries Ω A' Y → IsStarMPSD M (starMBlockTensor M W₁' A' W₂') →
          (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂) ≤
            (1 / 2 : ℝ) *
              tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁' A' W₂')) := by rfl
@[simp, grind =] theorem isFixedMNNSDPOptimal_iff (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)) (Y A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ)
    (W₁ : Fin n₁ → Fin n₁ → Fin n₃ → ℝ) (W₂ : Fin n₂ → Fin n₂ → Fin n₃ → ℝ) :
    IsFixedMNNSDPOptimal M Ω Y A W₁ W₂ ↔
      AgreesOnEntries Ω A Y ∧ IsStarMPSD M (starMBlockTensor M W₁ A W₂) ∧
        ∀ A' W₁' W₂', AgreesOnEntries Ω A' Y → IsStarMPSD M (starMBlockTensor M W₁' A' W₂') →
          (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂) ≤
            (1 / 2 : ℝ) *
              tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁' A' W₂') := by rfl

/-- Feasibility of the $M$-SDP tensor completion problem for any $\Omega$ and $\mathcal{Y}$. -/
theorem exists_fixedMNNSDP_feasible {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (Y : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    ∃ A W₁ W₂, AgreesOnEntries Ω A Y ∧ IsStarMPSD M (starMBlockTensor M W₁ A W₂) := by
  obtain ⟨W₁, W₂, hPSD, _⟩ := exists_nnMSDP_optimal hM Y
  exact ⟨Y, W₁, W₂, agreesOnEntries_refl Ω Y, hPSD⟩

/-- Exact equivalence of `IsLeast` optimal values between the $\star_M$-nuclear norm tensor
completion problem and its $M$-SDP reformulation. -/
theorem isLeast_mrec_iff_isLeast_fixedMNNSDP {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (Y : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) (v : ℝ) :
    IsLeast {t : ℝ | ∃ A, AgreesOnEntries Ω A Y ∧ t = starMNuclearNorm M A} v ↔
      IsLeast {t : ℝ | ∃ A W₁ W₂, AgreesOnEntries Ω A Y ∧
        IsStarMPSD M (starMBlockTensor M W₁ A W₂) ∧
        t = (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂)} v := by
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, hlb⟩
    obtain ⟨W₁, W₂, hPSD, hobj⟩ := exists_nnMSDP_optimal hM A
    refine ⟨⟨A, W₁, W₂, hA, hPSD, hobj.symm⟩, fun _ ⟨A', _, _, hA', hPSD', ht⟩ ↦
      ht ▸ (hlb ⟨A', hA', rfl⟩).trans (starMNuclearNorm_le_nnMSDP_obj hM hPSD')⟩
  · rintro ⟨⟨A, W₁, W₂, hA, hPSD, rfl⟩, hlb⟩
    have hlb₁ : ∀ t ∈ {t : ℝ | ∃ A', AgreesOnEntries Ω A' Y ∧ t = starMNuclearNorm M A'},
        (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂) ≤ t := by
      rintro _ ⟨A', hA', rfl⟩
      obtain ⟨W₁', W₂', hPSD', hobj'⟩ := exists_nnMSDP_optimal hM A'
      exact hlb ⟨A', W₁', W₂', hA', hPSD', hobj'.symm⟩
    exact ⟨⟨A, hA, le_antisymm (hlb₁ _ ⟨A, hA, rfl⟩)
      (starMNuclearNorm_le_nnMSDP_obj hM hPSD)⟩, hlb₁⟩

/-- Equality of infimum objective values between $\star_M$-nuclear norm completion and its
$M$-SDP reformulation. -/
theorem sInf_mrec_eq_sInf_fixedMNNSDP {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (Y : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    sInf {t : ℝ | ∃ A, AgreesOnEntries Ω A Y ∧ t = starMNuclearNorm M A} =
      sInf {t : ℝ | ∃ A W₁ W₂, AgreesOnEntries Ω A Y ∧
        IsStarMPSD M (starMBlockTensor M W₁ A W₂) ∧
        t = (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂)} := by
  let S₁ := {t : ℝ | ∃ A, AgreesOnEntries Ω A Y ∧ t = starMNuclearNorm M A}
  let S₂ := {t : ℝ | ∃ A W₁ W₂, AgreesOnEntries Ω A Y ∧
    IsStarMPSD M (starMBlockTensor M W₁ A W₂) ∧
    t = (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂)}
  have hne₁ : S₁.Nonempty := ⟨starMNuclearNorm M Y, Y, agreesOnEntries_refl Ω Y, rfl⟩
  obtain ⟨W₁₀, W₂₀, hPSD₀, hobj₀⟩ := exists_nnMSDP_optimal hM Y
  have hne₂ : S₂.Nonempty :=
    ⟨starMNuclearNorm M Y, Y, W₁₀, W₂₀, agreesOnEntries_refl Ω Y, hPSD₀, hobj₀.symm⟩
  have hb₁ : BddBelow S₁ := ⟨0, fun _ ⟨A, _, ht⟩ ↦ ht ▸ starMNuclearNorm_nonneg M A⟩
  have hb₂ : BddBelow S₂ := ⟨0, fun _ ⟨A, _, _, _, hPSD, ht⟩ ↦
    ht ▸ (starMNuclearNorm_nonneg M A).trans (starMNuclearNorm_le_nnMSDP_obj hM hPSD)⟩
  refine le_antisymm
    (le_csInf hne₂ fun _ ⟨A, _, _, hA, hPSD, ht⟩ ↦
      (csInf_le hb₁ ⟨A, hA, rfl⟩).trans (ht ▸ starMNuclearNorm_le_nnMSDP_obj hM hPSD))
    (le_csInf hne₁ fun _ ⟨A, hA, ht⟩ ↦ ?_)
  obtain ⟨W₁, W₂, hPSD, hobj⟩ := exists_nnMSDP_optimal hM A
  exact csInf_le hb₂ ⟨A, W₁, W₂, hA, hPSD, ht.trans hobj.symm⟩

/-- At any optimal triple `(A, W₁, W₂)` of the $M$-SDP completion problem, the $M$-SDP objective
equals `starMNuclearNorm M A`. -/
theorem IsFixedMNNSDPOptimal.obj_eq_starMNuclearNorm {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) {Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)}
    {Y A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ} {W₁ : Fin n₁ → Fin n₁ → Fin n₃ → ℝ}
    {W₂ : Fin n₂ → Fin n₂ → Fin n₃ → ℝ} (hOpt : IsFixedMNNSDPOptimal M Ω Y A W₁ W₂) :
    (1 / 2 : ℝ) * tensorInner (starMBlockId M n₁ n₂) (starMBlockTensor M W₁ A W₂) =
      starMNuclearNorm M A := by
  rw [isFixedMNNSDPOptimal_iff] at hOpt; rcases hOpt with ⟨hA, hPSD, hmin⟩
  obtain ⟨W₁', W₂', hPSD', hobj'⟩ := exists_nnMSDP_optimal hM A
  exact le_antisymm ((hmin A W₁' W₂' hA hPSD').trans_eq hobj')
    (starMNuclearNorm_le_nnMSDP_obj hM hPSD)

/-- Exact equivalence of optimal solutions between $\star_M$-nuclear norm tensor completion and
its $M$-SDP reformulation. -/
theorem mrec_optimal_iff_exists_fixedMNNSDP_optimal {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (Y A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    IsMRECOptimal M Ω Y A ↔ ∃ W₁ W₂, IsFixedMNNSDPOptimal M Ω Y A W₁ W₂ := by
  rw [isMRECOptimal_iff]
  constructor
  · rintro ⟨hA, hmin⟩
    obtain ⟨W₁, W₂, hPSD, hobj⟩ := exists_nnMSDP_optimal hM A
    refine ⟨W₁, W₂, (isFixedMNNSDPOptimal_iff M Ω Y A W₁ W₂).mpr
      ⟨hA, hPSD, fun A' _ _ hA' hPSD' ↦ ?_⟩⟩
    rw [hobj]; exact (hmin A' hA').trans (starMNuclearNorm_le_nnMSDP_obj hM hPSD')
  · rintro ⟨W₁, W₂, hOpt⟩
    have hobj := hOpt.obj_eq_starMNuclearNorm hM
    rw [isFixedMNNSDPOptimal_iff] at hOpt; rcases hOpt with ⟨hA, _, hmin⟩
    refine ⟨hA, fun A' hA' ↦ ?_⟩
    obtain ⟨W₁', W₂', hPSD', hobj'⟩ := exists_nnMSDP_optimal hM A'
    rw [← hobj, ← hobj']; exact hmin A' W₁' W₂' hA' hPSD'

end TensorCompletion

/-! ### 5. Tubally Sparse Tensor Completion Algorithm and Max-Norm Error Metric -/

section TuballySparseAndMetrics

variable {n₁ n₂ n₃ : ℕ}

/-- Tubal agreement $\mathcal{A}_{i,j,:} = \mathcal{Y}_{i,j,:}$ for all observed tubal indices
$(i, j) \in \Omega \subseteq [n_1] \times [n_2]$. -/
def AgreesOnTubes {𝕜 : Type*} (Ω : Set (Fin n₁ × Fin n₂))
    (A Y : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) : Prop :=
  ∀ i j, (i, j) ∈ Ω → tubeOf A i j = tubeOf Y i j
theorem agreesOnTubes_def {𝕜 : Type*} (Ω : Set (Fin n₁ × Fin n₂))
    (A Y : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    AgreesOnTubes Ω A Y = (∀ i j, (i, j) ∈ Ω → tubeOf A i j = tubeOf Y i j) := by rfl
@[simp, grind =] theorem agreesOnTubes_iff {𝕜 : Type*} (Ω : Set (Fin n₁ × Fin n₂))
    (A Y : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    AgreesOnTubes Ω A Y ↔ ∀ i j, (i, j) ∈ Ω → tubeOf A i j = tubeOf Y i j := by rfl
theorem agreesOnTubes_refl {𝕜 : Type*} (Ω : Set (Fin n₁ × Fin n₂))
    (Y : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) : AgreesOnTubes Ω Y Y := by exact fun _ _ _ ↦ rfl

/-- Tubal agreement on $\Omega \subseteq [n_1] \times [n_2]$ is equivalent to entrywise agreement
on the cylindrical index set $\{(i, j, k) \mid (i, j) \in \Omega\}$. -/
theorem agreesOnTubes_iff_agreesOnEntries {𝕜 : Type*} (Ω : Set (Fin n₁ × Fin n₂))
    (A Y : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    AgreesOnTubes Ω A Y ↔
      AgreesOnEntries {p : Fin n₁ × Fin n₂ × Fin n₃ | (p.1, p.2.1) ∈ Ω} A Y := by
  rw [agreesOnTubes_iff, agreesOnEntries_iff]
  exact ⟨fun h i j k hΩ ↦ congrFun (congrFun (congrFun (h i j hΩ) 0) 0) k,
    fun h i j hΩ ↦ by ext a b k; exact h i j k hΩ⟩

/-- Each transformed entry $(\mathcal{Y} \times_3 M)_{i,j,k}$ depends only on the $(i, j)$-th
tube $\mathcal{Y}_{i,j,:}$. -/
theorem frontalSlice_mode3Prod_eq_mulVec_tubeOf {𝕜 : Type*} [Semiring 𝕜] {p : ℕ}
    (Y : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (M : Matrix (Fin p) (Fin n₃) 𝕜)
    (k : Fin p) (i : Fin n₁) (j : Fin n₂) :
    frontalSlice (mode3Prod Y M) k i j = (M *ᵥ vec (tubeOf Y i j)) k := by rfl

/-- For $M \in \mathrm{O}_{n_3}(\mathbb{R})$, tubal agreement on $\Omega$ is equivalent to
agreement on $\Omega$ in every transformed frontal slice. -/
theorem agreesOnTubes_iff_forall_frontalSlice_mode3Prod {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (Ω : Set (Fin n₁ × Fin n₂))
    (A Y : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    AgreesOnTubes Ω A Y ↔ ∀ k : Fin n₃, ∀ i j, (i, j) ∈ Ω →
      frontalSlice (mode3Prod A M) k i j = frontalSlice (mode3Prod Y M) k i j := by
  have hMTM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM
  rw [agreesOnTubes_iff]
  refine ⟨fun h k i j hΩ ↦ ?_, fun h i j hΩ ↦ ?_⟩
  · rw [frontalSlice_mode3Prod_eq_mulVec_tubeOf, frontalSlice_mode3Prod_eq_mulVec_tubeOf,
      h i j hΩ]
  · have hvec := congrArg (Mᵀ *ᵥ ·)
      (funext fun k ↦ h k i j hΩ : M *ᵥ (fun s ↦ A i j s) = M *ᵥ (fun s ↦ Y i j s))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMTM, Matrix.one_mulVec,
      Matrix.one_mulVec] at hvec
    ext a b k; exact congrFun hvec k

/-- Optimality of `(W₁, W₂, X)` for an independent $(n_1 + n_2) \times (n_1 + n_2)$ matrix
completion SDP slice minimizing `W₁.trace + W₂.trace` subject to
`(Matrix.fromBlocks W₁ X Xᵀ W₂).PosSemidef` and agreement of `X` with `Yhat_k` on `Ω`. -/
def IsSliceCompletionSDPOptimal (Ω : Set (Fin n₁ × Fin n₂)) (Yhat_k : Matrix (Fin n₁) (Fin n₂) ℝ)
    (W₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  (Matrix.fromBlocks W₁ X Xᵀ W₂).PosSemidef ∧ (∀ i j, (i, j) ∈ Ω → X i j = Yhat_k i j) ∧
    ∀ W₁' W₂' X', (Matrix.fromBlocks W₁' X' X'ᵀ W₂').PosSemidef →
      (∀ i j, (i, j) ∈ Ω → X' i j = Yhat_k i j) → W₁.trace + W₂.trace ≤ W₁'.trace + W₂'.trace
theorem isSliceCompletionSDPOptimal_def (Ω : Set (Fin n₁ × Fin n₂))
    (Yhat_k : Matrix (Fin n₁) (Fin n₂) ℝ) (W₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsSliceCompletionSDPOptimal Ω Yhat_k W₁ W₂ X =
      ((Matrix.fromBlocks W₁ X Xᵀ W₂).PosSemidef ∧ (∀ i j, (i, j) ∈ Ω → X i j = Yhat_k i j) ∧
        ∀ W₁' W₂' X', (Matrix.fromBlocks W₁' X' X'ᵀ W₂').PosSemidef →
          (∀ i j, (i, j) ∈ Ω → X' i j = Yhat_k i j) →
          W₁.trace + W₂.trace ≤ W₁'.trace + W₂'.trace) := by rfl
@[simp, grind =] theorem isSliceCompletionSDPOptimal_iff (Ω : Set (Fin n₁ × Fin n₂))
    (Yhat_k : Matrix (Fin n₁) (Fin n₂) ℝ) (W₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsSliceCompletionSDPOptimal Ω Yhat_k W₁ W₂ X ↔
      (Matrix.fromBlocks W₁ X Xᵀ W₂).PosSemidef ∧ (∀ i j, (i, j) ∈ Ω → X i j = Yhat_k i j) ∧
        ∀ W₁' W₂' X', (Matrix.fromBlocks W₁' X' X'ᵀ W₂').PosSemidef →
          (∀ i j, (i, j) ∈ Ω → X' i j = Yhat_k i j) →
          W₁.trace + W₂.trace ≤ W₁'.trace + W₂'.trace := by rfl

/-- Correctness of the decoupled $M$-SDP algorithm for tubally sparse tensor completion: if for
each $k \in [n_3]$, `(W₁k k, W₂k k, Xk k)` solves the $k$-th transformed $(n_1 + n_2) \times
(n_1 + n_2)$ matrix SDP, then inverse-transforming via $M^\top$ yields `AgreesOnTubes Ω A Y`,
optimality of `A` for tubally sparse $\star_M$-nuclear norm completion, and optimality of
`(A, W₁, W₂)` for tubally sparse $M$-SDP completion. -/
theorem tubalCompletion_optimal_of_slice_sdp_optimal {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (Ω : Set (Fin n₁ × Fin n₂))
    (Y : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) (W₁k : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (W₂k : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ) (Xk : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (hOpt : ∀ k : Fin n₃,
      IsSliceCompletionSDPOptimal Ω (frontalSlice (mode3Prod Y M) k) (W₁k k) (W₂k k) (Xk k)) :
    let A := mode3Prod (fun i j k ↦ Xk k i j) Mᵀ
    let W₁ := mode3Prod (fun i j k ↦ W₁k k i j) Mᵀ
    let W₂ := mode3Prod (fun i j k ↦ W₂k k i j) Mᵀ
    AgreesOnTubes Ω A Y ∧ IsMRECOptimal M {p | (p.1, p.2.1) ∈ Ω} Y A ∧
      IsFixedMNNSDPOptimal M {p | (p.1, p.2.1) ∈ Ω} Y A W₁ W₂ := by
  let A := mode3Prod (fun i j k ↦ Xk k i j) Mᵀ
  let W₁ := mode3Prod (fun i j k ↦ W₁k k i j) Mᵀ
  let W₂ := mode3Prod (fun i j k ↦ W₂k k i j) Mᵀ
  have hOpt_iff (k : Fin n₃) := (isSliceCompletionSDPOptimal_iff _ _ _ _ _).mp (hOpt k)
  have hTubes : AgreesOnTubes Ω A Y :=
    (agreesOnTubes_iff_forall_frontalSlice_mode3Prod hM Ω A Y).mpr fun k i j hΩ ↦ by
      rw [frontalSlice_mode3Prod_reconstruct hM Xk k]; exact (hOpt_iff k).2.1 i j hΩ
  have hPSD : IsStarMPSD M (starMBlockTensor M W₁ A W₂) :=
    (isStarMPSD_starMBlockTensor_iff hM W₁ A W₂).mpr fun k ↦ by
      rw [frontalSlice_mode3Prod_reconstruct hM W₁k k,
        frontalSlice_mode3Prod_reconstruct hM Xk k,
        frontalSlice_mode3Prod_reconstruct hM W₂k k]; exact (hOpt_iff k).1
  have hFixed : IsFixedMNNSDPOptimal M {p | (p.1, p.2.1) ∈ Ω} Y A W₁ W₂ := by
    rw [isFixedMNNSDPOptimal_iff]
    refine ⟨(agreesOnTubes_iff_agreesOnEntries Ω A Y).mp hTubes, hPSD,
      fun A' W₁' W₂' hEntries' hPSD' ↦ ?_⟩
    have hsl_ag' := (agreesOnTubes_iff_forall_frontalSlice_mode3Prod hM Ω A' Y).mp
      ((agreesOnTubes_iff_agreesOnEntries Ω A' Y).mpr hEntries')
    have hsl_psd' := (isStarMPSD_starMBlockTensor_iff hM W₁' A' W₂').mp hPSD'
    rw [half_tensorInner_starMBlockId_starMBlockTensor hM,
      half_tensorInner_starMBlockId_starMBlockTensor hM]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [frontalSlice_mode3Prod_reconstruct hM W₁k k, frontalSlice_mode3Prod_reconstruct hM W₂k k]
    linarith [(hOpt_iff k).2.2 (frontalSlice (mode3Prod W₁' M) k)
      (frontalSlice (mode3Prod W₂' M) k) (frontalSlice (mode3Prod A' M) k)
      (hsl_psd' k) (hsl_ag' k)]
  exact ⟨hTubes, (mrec_optimal_iff_exists_fixedMNNSDP_optimal hM _ Y A).mpr ⟨W₁, W₂, hFixed⟩,
    hFixed⟩

/-- Converse decoupling property: any optimal solution `(A, W₁, W₂)` of the tubally sparse
$M$-SDP completion problem induces an optimal slice solution on every transformed frontal slice
$k \in [n_3]$. -/
theorem slice_sdp_optimal_of_tubalCompletion_optimal {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (Ω : Set (Fin n₁ × Fin n₂))
    {Y A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ} {W₁ : Fin n₁ → Fin n₁ → Fin n₃ → ℝ}
    {W₂ : Fin n₂ → Fin n₂ → Fin n₃ → ℝ}
    (hOpt : IsFixedMNNSDPOptimal M {p | (p.1, p.2.1) ∈ Ω} Y A W₁ W₂) (k : Fin n₃) :
    IsSliceCompletionSDPOptimal Ω (frontalSlice (mode3Prod Y M) k)
      (frontalSlice (mode3Prod W₁ M) k) (frontalSlice (mode3Prod W₂ M) k)
      (frontalSlice (mode3Prod A M) k) := by
  rw [isFixedMNNSDPOptimal_iff] at hOpt; rcases hOpt with ⟨hEntries, hPSD, hmin⟩
  have hsl_ag := (agreesOnTubes_iff_forall_frontalSlice_mode3Prod hM Ω A Y).mp
    ((agreesOnTubes_iff_agreesOnEntries Ω A Y).mpr hEntries)
  have hsl_psd := (isStarMPSD_starMBlockTensor_iff hM W₁ A W₂).mp hPSD
  rw [isSliceCompletionSDPOptimal_iff]
  refine ⟨hsl_psd k, hsl_ag k, fun W₁' W₂' X' hPSD' hAg' ↦ ?_⟩
  let A_sl (l : Fin n₃) := if l = k then X' else frontalSlice (mode3Prod A M) l
  let W₁_sl (l : Fin n₃) := if l = k then W₁' else frontalSlice (mode3Prod W₁ M) l
  let W₂_sl (l : Fin n₃) := if l = k then W₂' else frontalSlice (mode3Prod W₂ M) l
  let A' := mode3Prod (fun i j l ↦ A_sl l i j) Mᵀ
  let W₁'' := mode3Prod (fun i j l ↦ W₁_sl l i j) Mᵀ
  let W₂'' := mode3Prod (fun i j l ↦ W₂_sl l i j) Mᵀ
  have hAg'' : AgreesOnEntries {p | (p.1, p.2.1) ∈ Ω} A' Y := by
    rw [← agreesOnTubes_iff_agreesOnEntries, agreesOnTubes_iff_forall_frontalSlice_mode3Prod hM]
    intro l i j hΩ; rw [frontalSlice_mode3Prod_reconstruct hM A_sl l]
    by_cases hlk : l = k
    · subst hlk; simpa [A_sl] using hAg' i j hΩ
    · simpa [A_sl, hlk] using hsl_ag l i j hΩ
  have hPSD'' : IsStarMPSD M (starMBlockTensor M W₁'' A' W₂'') := by
    rw [isStarMPSD_starMBlockTensor_iff hM]; intro l
    rw [frontalSlice_mode3Prod_reconstruct hM W₁_sl l,
      frontalSlice_mode3Prod_reconstruct hM A_sl l,
      frontalSlice_mode3Prod_reconstruct hM W₂_sl l]
    by_cases hlk : l = k
    · subst hlk; simpa [W₁_sl, A_sl, W₂_sl] using hPSD'
    · simpa [W₁_sl, A_sl, W₂_sl, hlk] using hsl_psd l
  have hle := hmin A' W₁'' W₂'' hAg'' hPSD''
  rw [half_tensorInner_starMBlockId_starMBlockTensor hM,
    half_tensorInner_starMBlockId_starMBlockTensor hM,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k),
    show ∑ l ∈ Finset.univ.erase k,
        ((frontalSlice (mode3Prod W₁'' M) l).trace +
          (frontalSlice (mode3Prod W₂'' M) l).trace) / 2 =
      ∑ l ∈ Finset.univ.erase k,
        ((frontalSlice (mode3Prod W₁ M) l).trace +
          (frontalSlice (mode3Prod W₂ M) l).trace) / 2 from
      Finset.sum_congr rfl fun l hl ↦ by
        rw [frontalSlice_mode3Prod_reconstruct hM W₁_sl l,
          frontalSlice_mode3Prod_reconstruct hM W₂_sl l]
        simp [W₁_sl, W₂_sl, Finset.ne_of_mem_erase hl],
    frontalSlice_mode3Prod_reconstruct hM W₁_sl k,
    frontalSlice_mode3Prod_reconstruct hM W₂_sl k] at hle
  simp only [W₁_sl, W₂_sl, ↓reduceIte] at hle; linarith

/-- Entrywise max-norm $\|\mathcal{B}\|_{\max} = \max_{i,j,k} |\mathcal{B}_{i,j,k}|$ of a real
order-3 tensor, defined via `Finset.sup` in `NNReal` so it is total and `0`-valued on empty index
types. -/
def tensorMaxNorm (B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) : ℝ :=
  Subtype.val (Finset.univ.sup fun p : Fin n₁ × Fin n₂ × Fin n₃ ↦
    (⟨|B p.1 p.2.1 p.2.2|, abs_nonneg _⟩ : NNReal))
theorem tensorMaxNorm_def (B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    tensorMaxNorm B = Subtype.val (Finset.univ.sup fun p : Fin n₁ × Fin n₂ × Fin n₃ ↦
      (⟨|B p.1 p.2.1 p.2.2|, abs_nonneg _⟩ : NNReal)) := by rfl

/-- Nonnegativity of `tensorMaxNorm`. -/
theorem tensorMaxNorm_nonneg (B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) : 0 ≤ tensorMaxNorm B := by
  rw [tensorMaxNorm_def]
  exact (Finset.univ.sup fun p : Fin n₁ × Fin n₂ × Fin n₃ ↦
    (⟨|B p.1 p.2.1 p.2.2|, abs_nonneg _⟩ : NNReal)).2

/-- Every entry's absolute value is bounded above by `tensorMaxNorm B`. -/
theorem abs_apply_le_tensorMaxNorm (B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) : |B i j k| ≤ tensorMaxNorm B := by
  rw [tensorMaxNorm_def]
  exact Finset.le_sup (f := fun p : Fin n₁ × Fin n₂ × Fin n₃ ↦
    (⟨|B p.1 p.2.1 p.2.2|, abs_nonneg _⟩ : NNReal)) (Finset.mem_univ (i, j, k))

/-- Least-upper-bound characterization of `tensorMaxNorm`. -/
theorem tensorMaxNorm_le_iff (B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    tensorMaxNorm B ≤ c ↔ ∀ i j k, |B i j k| ≤ c := by
  rw [tensorMaxNorm_def]
  change (Finset.univ.sup fun p : Fin n₁ × Fin n₂ × Fin n₃ ↦
      (⟨|B p.1 p.2.1 p.2.2|, abs_nonneg _⟩ : NNReal)) ≤ (⟨c, hc⟩ : NNReal) ↔
    ∀ i j k, |B i j k| ≤ c
  rw [Finset.sup_le_iff]
  exact ⟨fun h i j k ↦ h (i, j, k) (Finset.mem_univ _), fun h ⟨i, j, k⟩ _ ↦ h i j k⟩

/-- On nonempty dimensions, `tensorMaxNorm B` equals `Finset.sup'` of `|B i j k|` over all
indices `(i, j, k)`. -/
theorem tensorMaxNorm_eq_sup' [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    tensorMaxNorm B = (Finset.univ : Finset (Fin n₁ × Fin n₂ × Fin n₃)).sup' Finset.univ_nonempty
      (fun p ↦ |B p.1 p.2.1 p.2.2|) := by
  have hsup : 0 ≤ (Finset.univ : Finset (Fin n₁ × Fin n₂ × Fin n₃)).sup' Finset.univ_nonempty
      (fun p ↦ |B p.1 p.2.1 p.2.2|) :=
    (abs_nonneg (B 0 0 0)).trans (Finset.le_sup'
      (fun p : Fin n₁ × Fin n₂ × Fin n₃ ↦ |B p.1 p.2.1 p.2.2|) (Finset.mem_univ (0, 0, 0)))
  exact le_antisymm
    ((tensorMaxNorm_le_iff B hsup).mpr fun i j k ↦ Finset.le_sup'
      (fun p : Fin n₁ × Fin n₂ × Fin n₃ ↦ |B p.1 p.2.1 p.2.2|) (Finset.mem_univ (i, j, k)))
    (Finset.sup'_le Finset.univ_nonempty _ fun ⟨i, j, k⟩ _ ↦ abs_apply_le_tensorMaxNorm B i j k)

@[simp, grind =] theorem tensorMaxNorm_zero :
    tensorMaxNorm (0 : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) = 0 := by
  refine le_antisymm ((tensorMaxNorm_le_iff _ le_rfl).mpr fun _ _ _ ↦ ?_) (tensorMaxNorm_nonneg _)
  simp

/-- Definiteness of `tensorMaxNorm`: `tensorMaxNorm B = 0 ↔ B = 0`. -/
@[simp] theorem tensorMaxNorm_eq_zero_iff {B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ} :
    tensorMaxNorm B = 0 ↔ B = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact tensorMaxNorm_zero⟩
  ext i j k
  exact abs_eq_zero.mp (le_antisymm ((abs_apply_le_tensorMaxNorm B i j k).trans_eq h)
    (abs_nonneg _))

theorem tensorMaxNorm_pos_iff {B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ} :
    0 < tensorMaxNorm B ↔ B ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, hne⟩ h0 ↦ hne (by simp [h0]),
    fun hne ↦ ⟨tensorMaxNorm_nonneg B, fun h0 ↦ hne (tensorMaxNorm_eq_zero_iff.mp h0.symm)⟩⟩

@[simp, grind =] theorem tensorMaxNorm_neg (B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    tensorMaxNorm (-B) = tensorMaxNorm B := by simp [tensorMaxNorm_def]

@[simp, grind =] theorem tensorMaxNorm_smul (c : ℝ) (B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    tensorMaxNorm (c • B) = |c| * tensorMaxNorm B := by
  refine le_antisymm ?_ ?_
  · rw [tensorMaxNorm_le_iff _ (mul_nonneg (abs_nonneg c) (tensorMaxNorm_nonneg B))]
    intro i j k; rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_tensorMaxNorm B i j k) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hc_pos,
        tensorMaxNorm_le_iff _ (div_nonneg (tensorMaxNorm_nonneg _) hc_pos.le)]
      intro i j k; rw [le_div_iff₀' hc_pos, ← abs_mul]
      simpa only [Pi.smul_apply, smul_eq_mul] using abs_apply_le_tensorMaxNorm (c • B) i j k

/-- Triangle inequality for `tensorMaxNorm`. -/
theorem tensorMaxNorm_add_le (A B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    tensorMaxNorm (A + B) ≤ tensorMaxNorm A + tensorMaxNorm B := by
  rw [tensorMaxNorm_le_iff _ (add_nonneg (tensorMaxNorm_nonneg A) (tensorMaxNorm_nonneg B))]
  exact fun i j k ↦ (abs_add_le (A i j k) (B i j k)).trans
    (add_le_add (abs_apply_le_tensorMaxNorm A i j k) (abs_apply_le_tensorMaxNorm B i j k))

/-- On nonempty dimensions, `tensorMaxNorm B` is attained at some entry `(i, j, k)`. -/
theorem exists_abs_eq_tensorMaxNorm [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    ∃ (i : Fin n₁) (j : Fin n₂) (k : Fin n₃), |B i j k| = tensorMaxNorm B := by
  rw [tensorMaxNorm_eq_sup']
  obtain ⟨⟨i, j, k⟩, _, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Fin n₁ × Fin n₂ × Fin n₃ ↦ |B p.1 p.2.1 p.2.2|)
  exact ⟨i, j, k, heq.symm⟩

/-- Relative max-norm error $\|\mathcal{A} - \mathcal{Y}\|_{\max} / \|\mathcal{Y}\|_{\max}$
between a completed tensor $\mathcal{A}$ and ground-truth tensor $\mathcal{Y}$. -/
noncomputable def relativeMaxError (A Y : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) : ℝ :=
  tensorMaxNorm (A - Y) / tensorMaxNorm Y
theorem relativeMaxError_def (A Y : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    relativeMaxError A Y = tensorMaxNorm (A - Y) / tensorMaxNorm Y := by rfl

theorem relativeMaxError_nonneg (A Y : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    0 ≤ relativeMaxError A Y := by
  rw [relativeMaxError_def]; exact div_nonneg (tensorMaxNorm_nonneg _) (tensorMaxNorm_nonneg _)

@[simp] theorem relativeMaxError_self (Y : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    relativeMaxError Y Y = 0 := by simp [relativeMaxError_def]

/-- For a nonzero ground-truth tensor $\mathcal{Y} \neq 0$, the relative max-norm error vanishes
if and only if $\mathcal{A} = \mathcal{Y}$. -/
theorem relativeMaxError_eq_zero_iff {A Y : Fin n₁ → Fin n₂ → Fin n₃ → ℝ} (hY : Y ≠ 0) :
    relativeMaxError A Y = 0 ↔ A = Y := by
  have hY_pos : 0 < tensorMaxNorm Y := tensorMaxNorm_pos_iff.mpr hY
  rw [relativeMaxError_def, div_eq_zero_iff, or_iff_left hY_pos.ne', tensorMaxNorm_eq_zero_iff,
    sub_eq_zero]

/-- Entrywise error bound in terms of `relativeMaxError A Y` for $\mathcal{Y} \neq 0$. -/
theorem abs_sub_le_relativeMaxError_mul (A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ)
    {Y : Fin n₁ → Fin n₂ → Fin n₃ → ℝ} (hY : Y ≠ 0) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    |A i j k - Y i j k| ≤ relativeMaxError A Y * tensorMaxNorm Y := by
  have hY_pos : 0 < tensorMaxNorm Y := tensorMaxNorm_pos_iff.mpr hY
  rw [relativeMaxError_def, div_mul_cancel₀ _ hY_pos.ne']
  exact abs_apply_le_tensorMaxNorm (A - Y) i j k

end TuballySparseAndMetrics

end Papers.arxiv_2507_12729
