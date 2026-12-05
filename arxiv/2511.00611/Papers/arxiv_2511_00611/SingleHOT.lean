module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Zhu, Yanhao Zhang, Yong Xia, "From
   Generality to Specificity: Prior-Driven Optimal Sparse Transformation in Compressed Sensing",
   arXiv:2511.00611, https://arxiv.org/abs/2511.00611. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00611.Defs
public import PaperLib.LinearAlgebra.Matrix.Spark

import Mathlib.Algebra.Ring.GeomSum

/-!
# Single-Reference Householder Optimal Transformation (HOT)

This module establishes the foundational unitary, Frobenius-norm, and rank-one matrix identities,
together with the core single-reference theoretical results from Zhihan Zhu, Yanhao Zhang, and Yong
Xia, *From Generality to Specificity: Prior-Driven Optimal Sparse Transformation in Compressed
Sensing* (`arXiv:2511.00611`):

- **Unitary & algebraic helpers**: `unitary_mul_conjTranspose_self`,
  `unitary_conjTranspose_mul_self`, `conjTranspose_mem_unitaryGroup`,
  `colVec_eq_toEuclideanLin_stdBasis`, `norm_toEuclideanLin_of_mem_unitaryGroup`,
  `norm_colVec_of_mem_unitaryGroup`, `inner_colVec_eq`, `frobenius_norm_sq_eq_sum`,
  `frobenius_norm_sq_of_mem_unitaryGroup`, `rank_vecMulVec_le_one`, `rank_smul_vecMulVec_le_one`,
  and `householder_toEuclideanLin_hot`.
- **Corollary 1** (`hotMatrix_eq_mul_householder`): Householder product factorization
  `D_post = D_prior * H(w - α e_j)`.
- **Theorem 1** (`theorem_hot_optimal`): global rank-optimality and explicit solution of `(POST)`.
- **Remark 1** (`hotMatrix_real_optimal`, `hotMatrix_map_ofReal`): real-valued domain adaptability.
- **Theorem 2** (`theorem_generalization`): generalization bounds `ℰ ≤ 2 / √N` and
  `ρ ≥ 1 - 2 / N`.
- **Theorem 4 & Remarks 7–8** (`theorem_selection_equiv_l2`, `theorem_selection_optimal`,
  `remark_selection_identifies_case_a`, `remark_selection_inner_ne_zero`): optimal index selection
  `j* = argmax_j |rᴴ D_{prior, j}|`.
- **Introduction eq. (4)** (`dftMatrix_conjTranspose_mul_ones`): `D_DFTᴴ (1,...,1)ᵀ = √N e_0` on
  canonical `Matrix.dftMatrix`.
-/

namespace Papers.arxiv_2511_00611

open scoped Matrix ComplexOrder
open Matrix

public section

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}

/-! ### 1. Unitary, Inner-Product, Frobenius-Norm, Rank, and Householder Helpers -/

/-- Unitary matrix right-inverse identity `D * Dᴴ = 1`. -/
theorem unitary_mul_conjTranspose_self {D : Matrix (Fin N) (Fin N) 𝕜}
    (hD : D ∈ Matrix.unitaryGroup (Fin N) 𝕜) : D * Dᴴ = 1 :=
  star_eq_conjTranspose D ▸ Matrix.mem_unitaryGroup_iff.mp hD

/-- Unitary matrix left-inverse identity `Dᴴ * D = 1`. -/
theorem unitary_conjTranspose_mul_self {D : Matrix (Fin N) (Fin N) 𝕜}
    (hD : D ∈ Matrix.unitaryGroup (Fin N) 𝕜) : Dᴴ * D = 1 :=
  star_eq_conjTranspose D ▸ Matrix.mem_unitaryGroup_iff'.mp hD

/-- The conjugate transpose of a unitary matrix is unitary. -/
theorem conjTranspose_mem_unitaryGroup {D : Matrix (Fin N) (Fin N) 𝕜}
    (hD : D ∈ Matrix.unitaryGroup (Fin N) 𝕜) : Dᴴ ∈ Matrix.unitaryGroup (Fin N) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact unitary_mul_conjTranspose_self hD

/-- Column `j` of a matrix `D` equals `D.toEuclideanLin (stdBasis j)`. -/
theorem colVec_eq_toEuclideanLin_stdBasis (D : Matrix (Fin N) (Fin N) 𝕜) (j : Fin N) :
    colVec D j = D.toEuclideanLin (stdBasis j) := by
  ext i; simp [colVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, stdBasis_apply]

/-- Unitary matrices preserve the Euclidean inner product under `toEuclideanLin`. -/
theorem inner_toEuclideanLin_of_mem_unitaryGroup {D : Matrix (Fin N) (Fin N) 𝕜}
    (hD : D ∈ Matrix.unitaryGroup (Fin N) 𝕜) (x y : EuclideanSpace 𝕜 (Fin N)) :
    @inner 𝕜 _ _ (D.toEuclideanLin x) (D.toEuclideanLin y) = @inner 𝕜 _ _ x y := by
  have hL (u v : EuclideanSpace 𝕜 (Fin N)) : @inner 𝕜 _ _ u v = star u.ofLp ⬝ᵥ v.ofLp := by
    rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  rw [hL, hL, Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    unitary_conjTranspose_mul_self hD, Matrix.vecMul_one]

/-- Unitary matrices preserve Euclidean norms under `toEuclideanLin`. -/
theorem norm_toEuclideanLin_of_mem_unitaryGroup {D : Matrix (Fin N) (Fin N) 𝕜}
    (hD : D ∈ Matrix.unitaryGroup (Fin N) 𝕜) (x : EuclideanSpace 𝕜 (Fin N)) :
    ‖D.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖D.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq 𝕜 _ _ _ _ (D.toEuclideanLin x),
      ← @inner_self_eq_norm_sq 𝕜 _ _ _ _ x, inner_toEuclideanLin_of_mem_unitaryGroup hD]
  nlinarith [norm_nonneg (D.toEuclideanLin x), norm_nonneg x]

/-- Conjugate transpose of a unitary matrix preserves Euclidean norms under `toEuclideanLin`. -/
theorem norm_conjTranspose_toEuclideanLin_of_mem_unitaryGroup {D : Matrix (Fin N) (Fin N) 𝕜}
    (hD : D ∈ Matrix.unitaryGroup (Fin N) 𝕜) (x : EuclideanSpace 𝕜 (Fin N)) :
    ‖Dᴴ.toEuclideanLin x‖ = ‖x‖ :=
  norm_toEuclideanLin_of_mem_unitaryGroup (conjTranspose_mem_unitaryGroup hD) x

/-- Left-multiplying `Dᴴ.toEuclideanLin` and `D.toEuclideanLin` cancels for unitary `D`. -/
theorem toEuclideanLin_conjTranspose_toEuclideanLin_of_mem_unitaryGroup
    {D : Matrix (Fin N) (Fin N) 𝕜} (hD : D ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin N)) : D.toEuclideanLin (Dᴴ.toEuclideanLin x) = x := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, unitary_mul_conjTranspose_self hD]

/-- Left-multiplying `D.toEuclideanLin` and `Dᴴ.toEuclideanLin` cancels for unitary `D`. -/
theorem conjTranspose_toEuclideanLin_toEuclideanLin_of_mem_unitaryGroup
    {D : Matrix (Fin N) (Fin N) 𝕜} (hD : D ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin N)) : Dᴴ.toEuclideanLin (D.toEuclideanLin x) = x := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    toEuclideanLin_conjTranspose_toEuclideanLin_of_mem_unitaryGroup
      (conjTranspose_mem_unitaryGroup hD) x

/-- Every column of a unitary matrix has unit Euclidean norm. -/
theorem norm_colVec_of_mem_unitaryGroup {D : Matrix (Fin N) (Fin N) 𝕜}
    (hD : D ∈ Matrix.unitaryGroup (Fin N) 𝕜) (j : Fin N) : ‖colVec D j‖ = 1 := by
  rw [colVec_eq_toEuclideanLin_stdBasis, norm_toEuclideanLin_of_mem_unitaryGroup hD, norm_stdBasis]

/-- Inner product of two matrix columns equals the `(j, k)` entry of `Aᴴ * B`. -/
theorem inner_colVec_colVec_eq (A B : Matrix (Fin N) (Fin N) 𝕜) (j k : Fin N) :
    @inner 𝕜 _ _ (colVec A j) (colVec B k) = (Aᴴ * B) j k := by
  rw [PiLp.inner_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
    simp [RCLike.inner_apply, colVec_apply, Matrix.conjTranspose_apply, mul_comm]

/-- Inner product of `j`-th columns of `A` and `B` equals `(Aᴴ * B) j j`. -/
theorem inner_colVec_eq (A B : Matrix (Fin N) (Fin N) 𝕜) (j : Fin N) :
    @inner 𝕜 _ _ (colVec A j) (colVec B j) = (Aᴴ * B) j j := inner_colVec_colVec_eq A B j j

/-- Inner product of `r` with `D`'s `j`-th column equals `star ((Dᴴ.toEuclideanLin r).ofLp j)`. -/
theorem inner_vec_colVec_eq (D : Matrix (Fin N) (Fin N) 𝕜)
    (r : EuclideanSpace 𝕜 (Fin N)) (j : Fin N) :
    @inner 𝕜 _ _ r (colVec D j) = star ((Dᴴ.toEuclideanLin r).ofLp j) := by
  rw [PiLp.inner_apply, Matrix.toLpLin_apply]
  simp only [colVec_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
    star_mul', star_star]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, RCLike.star_def]

/-- Squared Frobenius norm of a matrix equals the sum of squared entry norms. -/
theorem frobenius_norm_sq_eq_sum (A : Matrix (Fin N) (Fin N) 𝕜) :
    @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm A ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin N) (n := Fin N) (α := 𝕜)
  have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ (2 : ℝ) := by positivity
  rw [Matrix.frobenius_norm_def A, ← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num

/-- Squared Frobenius norm embedded into `𝕜` equals `trace (Aᴴ * A)`. -/
theorem frobenius_norm_sq_eq_trace_conjTranspose_mul (A : Matrix (Fin N) (Fin N) 𝕜) :
    ((@Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm A ^ 2 : ℝ) : 𝕜) =
      (Aᴴ * A).trace := by
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]; simp [Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]

/-- Squared Frobenius norm of a unitary matrix of size `N` equals `N`. -/
theorem frobenius_norm_sq_of_mem_unitaryGroup {D : Matrix (Fin N) (Fin N) 𝕜}
    (hD : D ∈ Matrix.unitaryGroup (Fin N) 𝕜) :
    @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm D ^ 2 = (N : ℝ) := by
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
  have hcol (j : Fin N) : ∑ i : Fin N, ‖D i j‖ ^ 2 = 1 := by
    have hsq : ‖colVec D j‖ ^ 2 = 1 := by rw [norm_colVec_of_mem_unitaryGroup hD j, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [colVec_apply] using hsq
  simp [hcol]

/-- Frobenius norm of a unitary matrix of size `N` equals `√N`. -/
theorem frobenius_norm_of_mem_unitaryGroup {D : Matrix (Fin N) (Fin N) 𝕜}
    (hD : D ∈ Matrix.unitaryGroup (Fin N) 𝕜) :
    @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm D = Real.sqrt N := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin N) (n := Fin N) (α := 𝕜)
  rw [← Real.sqrt_sq (norm_nonneg D), frobenius_norm_sq_of_mem_unitaryGroup hD]

/-- Left multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobenius_norm_unitary_mul {D : Matrix (Fin N) (Fin N) 𝕜}
    (hD : D ∈ Matrix.unitaryGroup (Fin N) 𝕜) (B : Matrix (Fin N) (Fin N) 𝕜) :
    @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm (D * B) =
      @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm B := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin N) (n := Fin N) (α := 𝕜)
  have hsq : ‖D * B‖ ^ 2 = ‖B‖ ^ 2 := RCLike.ofReal_injective (by
    rw [frobenius_norm_sq_eq_trace_conjTranspose_mul, frobenius_norm_sq_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ,
      unitary_conjTranspose_mul_self hD, Matrix.one_mul])
  nlinarith [norm_nonneg (D * B), norm_nonneg B]

/-- Squared Frobenius norm of a rank-one outer product `vecMulVec u (star v)`. -/
theorem frobenius_norm_sq_vecMulVec_star (u v : EuclideanSpace 𝕜 (Fin N)) :
    @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm
        (Matrix.vecMulVec u.ofLp (star v.ofLp)) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum]; simp only [Matrix.vecMulVec_apply, Pi.star_apply, norm_mul,
    norm_star, mul_pow]; rw [← Finset.sum_mul_sum, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]

/-- Rank of `Matrix.vecMulVec u v` is at most `1`. -/
theorem rank_vecMulVec_le_one (u v : Fin N → 𝕜) : (Matrix.vecMulVec u v).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le u v

/-- Rank of a scaled outer product `c • Matrix.vecMulVec u v` is at most `1`. -/
theorem rank_smul_vecMulVec_le_one (c : 𝕜) (u v : Fin N → 𝕜) :
    (c • Matrix.vecMulVec u v).rank ≤ 1 := by
  rw [← Matrix.smul_vecMulVec]; exact Matrix.rank_vecMulVec_le (c • u) v

private lemma rank_pos_of_entry_ne_zero {A : Matrix (Fin N) (Fin N) 𝕜}
    {i j : Fin N} (hij : A i j ≠ 0) : 1 ≤ A.rank := by
  rw [Matrix.rank, Nat.succ_le_iff, Module.finrank_pos_iff]
  refine ⟨⟨A.toLin' (Pi.single j 1), LinearMap.mem_range_self _ _⟩, 0, fun hzero ↦ hij ?_⟩
  have hcol : A *ᵥ Pi.single j 1 = 0 := Matrix.toLin'_apply A _ ▸ congrArg Subtype.val hzero
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hcol i

/-- Rank of a nonzero scaled outer product `c • Matrix.vecMulVec u v` is `1`. -/
theorem rank_smul_vecMulVec_eq_one {c : 𝕜} {u v : Fin N → 𝕜}
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) : (c • Matrix.vecMulVec u v).rank = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  exact le_antisymm (rank_smul_vecMulVec_le_one c u v) (rank_pos_of_entry_ne_zero (i := i)
    (j := j) (by simpa [Matrix.vecMulVec_apply] using mul_ne_zero hc (mul_ne_zero hi hj)))

/-- If `‖α‖ = ‖w‖` and `Im(α * star (w_j)) = 0`, then `H(w - α e_j) w = α e_j`. -/
theorem householder_toEuclideanLin_hot (w : EuclideanSpace 𝕜 (Fin N)) (j : Fin N) (α : 𝕜)
    (hnorm : ‖α‖ = ‖w‖) (him : RCLike.im (α * star (w.ofLp j)) = 0) :
    (Matrix.householder (w - α • stdBasis j)).toEuclideanLin w = α • stdBasis j := by
  set u : EuclideanSpace 𝕜 (Fin N) := w - α • stdBasis j
  by_cases hu : u = 0
  · rw [hu, Matrix.householder_zero, Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero.mp hu]
  · set z : 𝕜 := α * star (w.ofLp j)
    have hre_eq : star α * w.ofLp j = ((RCLike.re z : ℝ) : 𝕜) := by
      rw [show star α * w.ofLp j = star z by simp [z, star_mul, mul_comm]]
      apply RCLike.ext <;> simp [him]
    have hinner_w_e : @inner 𝕜 _ _ w (α • stdBasis j) = z := by
      rw [inner_smul_right, PiLp.inner_apply]; simp [z, stdBasis_apply, RCLike.inner_apply,
        RCLike.star_def]
    have hinner_e_w : @inner 𝕜 _ _ (α • stdBasis j) w = star α * w.ofLp j := by
      rw [inner_smul_left, PiLp.inner_apply]; simp [stdBasis_apply, RCLike.inner_apply,
        RCLike.star_def]
    have hu_sq : ‖u‖ ^ 2 = 2 * ‖w‖ ^ 2 - 2 * RCLike.re z := by
      dsimp [u]; rw [@norm_sub_sq 𝕜, norm_smul, norm_stdBasis, mul_one, hnorm, hinner_w_e]; ring
    have hu_dot : star u.ofLp ⬝ᵥ w.ofLp = ((‖u‖ ^ 2 / 2 : ℝ) : 𝕜) := by
      rw [show star u.ofLp ⬝ᵥ w.ofLp = @inner 𝕜 _ _ u w by
        rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]]
      dsimp [u]; rw [inner_sub_left, @inner_self_eq_norm_sq_to_K 𝕜, hinner_e_w, hre_eq, hu_sq]
      push_cast; ring
    have hu_sq0 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    ext i
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.householder_of_ne_zero hu,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hu_dot]
    simp only [Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [RCLike.real_smul_eq_coe_mul, mul_left_comm, ← RCLike.ofReal_mul,
      show 2 / ‖u‖ ^ 2 * (‖u‖ ^ 2 / 2) = 1 by field_simp, RCLike.ofReal_one, mul_one]; simp [u]

/-! ### 2. Corollary 1, Theorem 1, and Remark 1 -/

private lemma rank_neg_matrix (A : Matrix (Fin N) (Fin N) 𝕜) : (-A).rank = A.rank :=
  neg_one_smul 𝕜 A ▸ Matrix.rank_smul_of_mem_nonZeroDivisors A
    (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero))

private lemma real_smul_matrix_eq (a : ℝ) (A : Matrix (Fin N) (Fin N) 𝕜) :
    a • A = (a : 𝕜) • A := by ext i j; simp [RCLike.real_smul_eq_coe_mul]

private lemma hotVec_eq_zero_iff {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) (r : EuclideanSpace 𝕜 (Fin N))
    (j : Fin N) (α : 𝕜) :
    Dpriorᴴ.toEuclideanLin r - α • stdBasis j = 0 ↔ r = α • colVec Dprior j := by
  have hDu : Dprior.toEuclideanLin (Dpriorᴴ.toEuclideanLin r - α • stdBasis j) =
      r - α • colVec Dprior j := by
    rw [map_sub, map_smul, toEuclideanLin_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hD,
      colVec_eq_toEuclideanLin_stdBasis]
  refine ⟨fun h0 ↦ sub_eq_zero.mp (by rw [h0, map_zero] at hDu; exact hDu.symm), fun hcase ↦ ?_⟩
  have h0 : Dprior.toEuclideanLin (Dpriorᴴ.toEuclideanLin r - α • stdBasis j) = 0 := by
    rw [hDu, hcase, sub_self]
  simpa [conjTranspose_toEuclideanLin_toEuclideanLin_of_mem_unitaryGroup hD] using
    congrArg (Matrix.toEuclideanLin Dpriorᴴ) h0

/-- Householder factorization of the HOT posterior transform: for every unitary prior `Dprior`,
`hotMatrix Dprior r j α = Dprior * Matrix.householder (Dpriorᴴ.toEuclideanLin r - α • stdBasis j)`,
holding uniformly in both the aligned and non-aligned cases. -/
theorem hotMatrix_eq_mul_householder {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) (r : EuclideanSpace 𝕜 (Fin N))
    (j : Fin N) (α : 𝕜) :
    hotMatrix Dprior r j α =
      Dprior * Matrix.householder (Dpriorᴴ.toEuclideanLin r - α • stdBasis j) := by
  set u : EuclideanSpace 𝕜 (Fin N) := Dpriorᴴ.toEuclideanLin r - α • stdBasis j
  by_cases hcase : r = α • colVec Dprior j
  · have hu0 : u = 0 := (hotVec_eq_zero_iff hD r j α).mpr hcase
    rw [hotMatrix_of_eq hcase, hu0, Matrix.householder_zero, Matrix.mul_one]
  · have hu0 : u ≠ 0 := fun h0 ↦ hcase ((hotVec_eq_zero_iff hD r j α).mp h0)
    have hDu : Dprior *ᵥ u.ofLp = (r - α • colVec Dprior j).ofLp := by
      rw [← show Dprior.toEuclideanLin u = r - α • colVec Dprior j by
        dsimp [u]; rw [map_sub, map_smul,
          toEuclideanLin_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hD,
          colVec_eq_toEuclideanLin_stdBasis], Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [hotMatrix_of_ne hcase, Matrix.householder_of_ne_zero hu0, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec, hDu]

/-- The HOT posterior transform matrix is always unitary when `Dprior` is unitary. -/
theorem hotMatrix_mem_unitaryGroup {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) (r : EuclideanSpace 𝕜 (Fin N))
    (j : Fin N) (α : 𝕜) : hotMatrix Dprior r j α ∈ Matrix.unitaryGroup (Fin N) 𝕜 := by
  rw [hotMatrix_eq_mul_householder hD]
  exact Submonoid.mul_mem _ hD (Matrix.householder_mem_unitaryGroup _)

/-- Under `ValidHotAlpha`, `hotMatrix` maps `r` via its conjugate transpose to `α • stdBasis j`. -/
theorem hotMatrix_conjTranspose_toEuclideanLin {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) {r : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜} (hα : ValidHotAlpha Dprior r j α) :
    (hotMatrix Dprior r j α)ᴴ.toEuclideanLin r = α • stdBasis j := by
  rw [validHotAlpha_iff] at hα
  rw [hotMatrix_eq_mul_householder hD, Matrix.conjTranspose_mul, Matrix.conjTranspose_householder,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  exact householder_toEuclideanLin_hot (Dpriorᴴ.toEuclideanLin r) j α
    (by rw [norm_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hD]; exact hα.1) hα.2

/-- The HOT posterior transform matrix satisfies `PostFeasible` under `ValidHotAlpha`. -/
theorem hotMatrix_postFeasible {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) {r : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜} (hα : ValidHotAlpha Dprior r j α) :
    PostFeasible r j α (hotMatrix Dprior r j α) :=
  postFeasible_iff.mpr
    ⟨hotMatrix_conjTranspose_toEuclideanLin hD hα, hotMatrix_mem_unitaryGroup hD r j α⟩

/-- The rank of `hotMatrix Dprior r j α - Dprior` is at most `1`. -/
theorem rank_hotMatrix_sub_le_one (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (r : EuclideanSpace 𝕜 (Fin N)) (j : Fin N) (α : 𝕜) :
    (hotMatrix Dprior r j α - Dprior).rank ≤ 1 := by
  by_cases hcase : r = α • colVec Dprior j
  · rw [hotMatrix_of_eq hcase, sub_self, Matrix.rank_zero]; exact Nat.zero_le 1
  · rw [hotMatrix_of_ne hcase, sub_sub_cancel_left, rank_neg_matrix, real_smul_matrix_eq]
    exact rank_smul_vecMulVec_le_one _ _ _

/-- In the aligned case (`r = α • colVec Dprior j`), `hotMatrix - Dprior` has rank `0`. -/
theorem rank_hotMatrix_sub_of_eq {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    {r : EuclideanSpace 𝕜 (Fin N)} {j : Fin N} {α : 𝕜} (h : r = α • colVec Dprior j) :
    (hotMatrix Dprior r j α - Dprior).rank = 0 := by
  rw [hotMatrix_of_eq h, sub_self, Matrix.rank_zero]

/-- In the non-aligned case (`r ≠ α • colVec Dprior j`), when `Dprior` is unitary,
`hotMatrix - Dprior` has rank `1`. -/
theorem rank_hotMatrix_sub_of_ne {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) {r : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜} (h : r ≠ α • colVec Dprior j) :
    (hotMatrix Dprior r j α - Dprior).rank = 1 := by
  set u : EuclideanSpace 𝕜 (Fin N) := Dpriorᴴ.toEuclideanLin r - α • stdBasis j
  have hu0 : u ≠ 0 := fun h0 ↦ h ((hotVec_eq_zero_iff hD r j α).mp h0)
  have hc : ((2 / ‖u‖ ^ 2 : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (div_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)))
  rw [hotMatrix_of_ne h, sub_sub_cancel_left, rank_neg_matrix, real_smul_matrix_eq]
  exact rank_smul_vecMulVec_eq_one hc (fun h0 ↦ sub_ne_zero.mpr h (by ext i; exact congrFun h0 i))
    (fun h0 ↦ hu0 (by ext i; exact star_eq_zero.mp (congrFun h0 i)))

/-- Global rank-optimality of single-reference HOT: `hotMatrix Dprior r j α` is feasible for
`PostFeasible`, minimizes `rank (D - Dprior)` over all feasible unitary matrices `D`, and satisfies
the explicit aligned and rank-one update formulas. -/
theorem theorem_hot_optimal {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) (r : EuclideanSpace 𝕜 (Fin N))
    (j : Fin N) {α : 𝕜} (hα : ValidHotAlpha Dprior r j α) :
    PostFeasible r j α (hotMatrix Dprior r j α) ∧
      (∀ D : Matrix (Fin N) (Fin N) 𝕜,
        PostFeasible r j α D → (hotMatrix Dprior r j α - Dprior).rank ≤ (D - Dprior).rank) ∧
      (r = α • colVec Dprior j → hotMatrix Dprior r j α = Dprior) ∧
      (r ≠ α • colVec Dprior j →
        hotMatrix Dprior r j α =
          Dprior - ((2 / ‖Dpriorᴴ.toEuclideanLin r - α • stdBasis j‖ ^ 2 : ℝ) •
            Matrix.vecMulVec (r - α • colVec Dprior j).ofLp
              (star (Dpriorᴴ.toEuclideanLin r - α • stdBasis j).ofLp))) := by
  refine ⟨hotMatrix_postFeasible hD hα, fun D hDfeas ↦ ?_, hotMatrix_of_eq, hotMatrix_of_ne⟩
  by_cases hcase : r = α • colVec Dprior j
  · rw [rank_hotMatrix_sub_of_eq hcase]; exact Nat.zero_le _
  · rw [rank_hotMatrix_sub_of_ne hD hcase]
    have hDne : D ≠ Dprior := fun heq ↦ hcase (by
      subst heq; have h1 := congrArg (Matrix.toEuclideanLin D) (postFeasible_iff.mp hDfeas).1
      rwa [toEuclideanLin_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hD, map_smul,
        ← colVec_eq_toEuclideanLin_stdBasis] at h1)
    obtain ⟨i, j', hij⟩ : ∃ i j', (D - Dprior) i j' ≠ 0 := by
      by_contra hall; push Not at hall; exact sub_ne_zero.mpr hDne (Matrix.ext hall)
    exact rank_pos_of_entry_ne_zero hij

/-- Real-valued phase condition: over `ℝ`, `ValidHotAlpha` reduces to `|α| = ‖r‖`. -/
theorem validHotAlpha_real_iff (Dprior : Matrix (Fin N) (Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) (j : Fin N) (α : ℝ) :
    ValidHotAlpha Dprior r j α ↔ |α| = ‖r‖ := by simp [validHotAlpha_iff, Real.norm_eq_abs]

/-- Real-valued domain adaptability: when `Dprior`, `r`, and `α` are real-valued with `|α| = ‖r‖`,
`hotMatrix Dprior r j α` stays real-valued and is globally rank-optimal over `ℝ`. -/
theorem hotMatrix_real_optimal {Dprior : Matrix (Fin N) (Fin N) ℝ}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) ℝ) (r : EuclideanSpace ℝ (Fin N))
    (j : Fin N) {α : ℝ} (hα : |α| = ‖r‖) :
    PostFeasible r j α (hotMatrix Dprior r j α) ∧
      (∀ D : Matrix (Fin N) (Fin N) ℝ,
        PostFeasible r j α D → (hotMatrix Dprior r j α - Dprior).rank ≤ (D - Dprior).rank) :=
  let h := theorem_hot_optimal hD r j ((validHotAlpha_real_iff Dprior r j α).mpr hα); ⟨h.1, h.2.1⟩

/-- Embedding real HOT into `ℂ`: mapping a real `hotMatrix` via `Complex.ofReal` agrees with
computing `hotMatrix` over `ℂ` on the embedded real data. -/
theorem hotMatrix_map_ofReal (Dprior : Matrix (Fin N) (Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) (j : Fin N) (α : ℝ) :
    (hotMatrix Dprior r j α).map Complex.ofReal =
      hotMatrix (Dprior.map Complex.ofReal)
        (WithLp.toLp 2 fun i ↦ (r.ofLp i : ℂ)) j (α : ℂ) := by
  let rC : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i ↦ (r.ofLp i : ℂ)
  let DC : Matrix (Fin N) (Fin N) ℂ := Dprior.map Complex.ofReal
  have hcol (k i : Fin N) : (colVec DC k).ofLp i = ((colVec Dprior k).ofLp i : ℂ) := by
    simp [DC, colVec_apply]
  have hw (i : Fin N) :
      (DCᴴ.toEuclideanLin rC).ofLp i = ((Dpriorᴴ.toEuclideanLin r).ofLp i : ℂ) := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, DC, rC]
  have hr_sub (i : Fin N) : (rC - (α : ℂ) • colVec DC j).ofLp i =
      (((r - α • colVec Dprior j).ofLp i : ℝ) : ℂ) := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      rC, hcol]; push_cast; rfl
  have hu_sub (i : Fin N) : (DCᴴ.toEuclideanLin rC - (α : ℂ) • stdBasis j).ofLp i =
      (((Dpriorᴴ.toEuclideanLin r - α • stdBasis j).ofLp i : ℝ) : ℂ) := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hw, stdBasis_apply]; split_ifs <;> push_cast <;> rfl
  have heq_iff : r = α • colVec Dprior j ↔ rC = (α : ℂ) • colVec DC j := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := rC), WithLp.ext_iff, WithLp.ext_iff]
    simp only [funext_iff, WithLp.ofLp_zero, Pi.zero_apply, hr_sub, Complex.ofReal_eq_zero]
  have hu_norm : ‖DCᴴ.toEuclideanLin rC - (α : ℂ) • stdBasis j‖ =
      ‖Dpriorᴴ.toEuclideanLin r - α • stdBasis j‖ := by
    have hsq : ‖DCᴴ.toEuclideanLin rC - (α : ℂ) • stdBasis j‖ ^ 2 =
        ‖Dpriorᴴ.toEuclideanLin r - α • stdBasis j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hu_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (DCᴴ.toEuclideanLin rC - (α : ℂ) • stdBasis j),
      norm_nonneg (Dpriorᴴ.toEuclideanLin r - α • stdBasis j)]
  by_cases hcase : r = α • colVec Dprior j
  · rw [hotMatrix_of_eq hcase, hotMatrix_of_eq (heq_iff.mp hcase)]
  · rw [hotMatrix_of_ne hcase, hotMatrix_of_ne (fun h ↦ hcase (heq_iff.mpr h))]; ext a b
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Complex.ofReal_sub, Complex.real_smul, hu_norm, hr_sub, hu_sub,
      Complex.star_def, Complex.conj_ofReal, smul_eq_mul]; push_cast; rfl

/-! ### 3. Theorem 2: Generalization Bounds -/

/-- Exact relative error in Case (a) (`r = α • colVec Dprior j`) is `0`. -/
theorem theorem_generalization_relativeError_of_eq {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    {r : EuclideanSpace 𝕜 (Fin N)} {j : Fin N} {α : 𝕜} (h : r = α • colVec Dprior j) :
    relativeError (hotMatrix Dprior r j α) Dprior = 0 := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin N) (n := Fin N) (α := 𝕜)
  rw [relativeError_def, hotMatrix_of_eq h, sub_self, norm_zero, zero_div]

/-- Exact relative error in Case (b) (`r ≠ α • colVec Dprior j`) is `2 / √N`. -/
theorem theorem_generalization_relativeError_of_ne {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) {r : EuclideanSpace 𝕜 (Fin N)} {j : Fin N}
    {α : 𝕜} (h : r ≠ α • colVec Dprior j) :
    relativeError (hotMatrix Dprior r j α) Dprior = 2 / Real.sqrt N := by
  set u : EuclideanSpace 𝕜 (Fin N) := Dpriorᴴ.toEuclideanLin r - α • stdBasis j
  have hu0 : u ≠ 0 := fun h0 ↦ h ((hotVec_eq_zero_iff hD r j α).mp h0)
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin N) (n := Fin N) (α := 𝕜)
  let _ := Matrix.frobeniusNormedSpace (R := 𝕜) (m := Fin N) (n := Fin N) (α := 𝕜)
  let _ := Matrix.frobeniusNormSMulClass (R := 𝕜) (m := Fin N) (n := Fin N) (α := 𝕜)
  have hnum_sq : ‖hotMatrix Dprior r j α - Dprior‖ ^ 2 = 4 := by
    rw [show hotMatrix Dprior r j α - Dprior = Dprior * (-((2 / ‖u‖ ^ 2 : ℝ) •
      Matrix.vecMulVec u.ofLp (star u.ofLp))) by
        rw [hotMatrix_eq_mul_householder hD, Matrix.householder_of_ne_zero hu0]
        simp [Matrix.mul_sub],
      frobenius_norm_unitary_mul hD, real_smul_matrix_eq, norm_neg, norm_smul, RCLike.norm_ofReal,
      mul_pow, frobenius_norm_sq_vecMulVec_star, abs_of_nonneg (by positivity)]
    have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0); field_simp; ring
  rw [relativeError_def, show ‖hotMatrix Dprior r j α - Dprior‖ = 2 by
      nlinarith [norm_nonneg (hotMatrix Dprior r j α - Dprior)],
    frobenius_norm_of_mem_unitaryGroup hD]

/-- Generalization bound on relative Frobenius error: `ℰ(D_post, D_prior) ≤ 2 / √N`. -/
theorem theorem_generalization_relativeError {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) (r : EuclideanSpace 𝕜 (Fin N))
    (j : Fin N) (α : 𝕜) :
    relativeError (hotMatrix Dprior r j α) Dprior ≤ 2 / Real.sqrt N := by
  by_cases hcase : r = α • colVec Dprior j
  · rw [theorem_generalization_relativeError_of_eq hcase]; positivity
  · rw [theorem_generalization_relativeError_of_ne hD hcase]

/-- Exact columnwise correlation in Case (a) (`r = α • colVec Dprior j`) is `1` for `0 < N`. -/
theorem theorem_generalization_correlation_of_eq (hN : 0 < N)
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    {r : EuclideanSpace 𝕜 (Fin N)} {j : Fin N} {α : 𝕜} (h : r = α • colVec Dprior j) :
    domainCorrelation (hotMatrix Dprior r j α) Dprior = 1 := by
  rw [domainCorrelation_def, hotMatrix_of_eq h]
  have hterm (k : Fin N) : ‖@inner 𝕜 _ _ (colVec Dprior k) (colVec Dprior k)‖ /
      (‖colVec Dprior k‖ * ‖colVec Dprior k‖) = 1 := by
    rw [norm_colVec_of_mem_unitaryGroup hD k, mul_one, div_one, inner_colVec_eq,
      unitary_conjTranspose_mul_self hD, Matrix.one_apply_eq, norm_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne')

/-- Generalization bound on columnwise correlation:
`ρ(D_post, D_prior) ≥ 1 - 2 / N` for `0 < N`. -/
theorem theorem_generalization_correlation (hN : 0 < N)
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (r : EuclideanSpace 𝕜 (Fin N)) (j : Fin N) (α : 𝕜) :
    1 - 2 / (N : ℝ) ≤ domainCorrelation (hotMatrix Dprior r j α) Dprior := by
  by_cases hcase : r = α • colVec Dprior j
  · rw [theorem_generalization_correlation_of_eq hN hD hcase]
    linarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (Nat.cast_pos.mpr hN).le]
  · set Dpost := hotMatrix Dprior r j α
    have hDpost : Dpost ∈ Matrix.unitaryGroup (Fin N) 𝕜 := hotMatrix_mem_unitaryGroup hD r j α
    set u : EuclideanSpace 𝕜 (Fin N) := Dpriorᴴ.toEuclideanLin r - α • stdBasis j
    have hu0 : u ≠ 0 := fun h0 ↦ hcase ((hotVec_eq_zero_iff hD r j α).mp h0)
    have hterm_ge (k : Fin N) : 1 - 2 * ‖u.ofLp k‖ ^ 2 / ‖u‖ ^ 2 ≤
        ‖@inner 𝕜 _ _ (colVec Dpost k) (colVec Dprior k)‖ /
          (‖colVec Dpost k‖ * ‖colVec Dprior k‖) := by
      have hinner :
          @inner 𝕜 _ _ (colVec Dpost k) (colVec Dprior k) = (Matrix.householder u) k k := by
        dsimp [Dpost]; rw [inner_colVec_eq, hotMatrix_eq_mul_householder hD r j α,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_householder, Matrix.mul_assoc,
          unitary_conjTranspose_mul_self hD, Matrix.mul_one]
      rw [norm_colVec_of_mem_unitaryGroup hDpost k, norm_colVec_of_mem_unitaryGroup hD k,
        mul_one, div_one, hinner, Matrix.householder_apply,
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hu0), Matrix.one_apply_eq,
        show (1 : 𝕜) - (2 / ‖u‖ ^ 2 : ℝ) • (u.ofLp k * star (u.ofLp k)) =
          ((1 - 2 * ‖u.ofLp k‖ ^ 2 / ‖u‖ ^ 2 : ℝ) : 𝕜) by
          rw [RCLike.real_smul_eq_coe_mul, RCLike.star_def, RCLike.mul_conj]; push_cast; ring,
        RCLike.norm_ofReal]; exact le_abs_self _
    have hsum_u : ∑ k : Fin N, (1 - 2 * ‖u.ofLp k‖ ^ 2 / ‖u‖ ^ 2) = (N : ℝ) - 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, show ∑ k : Fin N, 2 * ‖u.ofLp k‖ ^ 2 / ‖u‖ ^ 2 =
          (2 / ‖u‖ ^ 2) * ∑ k : Fin N, ‖u.ofLp k‖ ^ 2 from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        ← EuclideanSpace.norm_sq_eq]
      have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0); field_simp
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [domainCorrelation_def]
    calc 1 - 2 / (N : ℝ) = (1 / (N : ℝ)) * ((N : ℝ) - 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (hsum_u ▸ Finset.sum_le_sum fun k _ ↦ hterm_ge k) (by positivity)

/-- Generalization bounds for single-reference HOT: for `0 < N` and unitary `Dprior`, the HOT
posterior transform satisfies `ℰ(D_post, D_prior) ≤ 2 / √N` and `ρ(D_post, D_prior) ≥ 1 - 2 / N`. -/
theorem theorem_generalization (hN : 0 < N) {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) (r : EuclideanSpace 𝕜 (Fin N))
    (j : Fin N) (α : 𝕜) :
    relativeError (hotMatrix Dprior r j α) Dprior ≤ 2 / Real.sqrt N ∧
      1 - 2 / (N : ℝ) ≤ domainCorrelation (hotMatrix Dprior r j α) Dprior :=
  ⟨theorem_generalization_relativeError hD r j α, theorem_generalization_correlation hN hD r j α⟩

/-! ### 4. Theorem 4 and Remarks 7–8: Optimal Index Selection -/

/-- Squared Euclidean distance identity for the positive-phase scalar `posPhaseAlpha`:
`‖r - posPhaseAlpha Dprior r j • D_{prior, j}‖² = 2 ‖r‖² - 2 ‖r‖ |⟪r, D_{prior, j}⟫|`. -/
theorem dist_sq_posPhaseAlpha {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) (r : EuclideanSpace 𝕜 (Fin N)) (j : Fin N) :
    ‖r - posPhaseAlpha Dprior r j • colVec Dprior j‖ ^ 2 =
      2 * ‖r‖ ^ 2 - 2 * ‖r‖ * ‖@inner 𝕜 _ _ r (colVec Dprior j)‖ := by
  have hα := validHotAlpha_iff.mp (validHotAlpha_posPhaseAlpha Dprior r j)
  set wj : 𝕜 := (Dpriorᴴ.toEuclideanLin r).ofLp j
  have hinner_eq : @inner 𝕜 _ _ r (posPhaseAlpha Dprior r j • colVec Dprior j) =
      ((‖wj‖ * ‖r‖ : ℝ) : 𝕜) := by
    rw [inner_smul_right, inner_vec_colVec_eq, posPhaseAlpha_def,
      show Matrix.householderPhase wj * (‖r‖ : 𝕜) * star wj =
        (star wj * Matrix.householderPhase wj) * (‖r‖ : 𝕜) by ring,
      Matrix.star_mul_householderPhase]; push_cast; rfl
  rw [@norm_sub_sq 𝕜, norm_smul, hα.1, norm_colVec_of_mem_unitaryGroup hD j, mul_one,
    hinner_eq, RCLike.ofReal_re, inner_vec_colVec_eq, norm_star]; ring

/-- Equivalence between maximal correlation and minimal $\ell_2$ distance: for `r ≠ 0`,
`j*` maximizes `|⟪r, D_{prior, j}⟫|` iff `j*` minimizes `‖r - α_j D_{prior, j}‖` for `α_j` given by
`posPhaseAlpha`. -/
theorem theorem_selection_equiv_l2 {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) {r : EuclideanSpace 𝕜 (Fin N)} (hr : r ≠ 0)
    (jStar : Fin N) :
    (∀ j : Fin N, ‖@inner 𝕜 _ _ r (colVec Dprior j)‖ ≤ ‖@inner 𝕜 _ _ r (colVec Dprior jStar)‖) ↔
      (∀ j : Fin N, ‖r - posPhaseAlpha Dprior r jStar • colVec Dprior jStar‖ ≤
          ‖r - posPhaseAlpha Dprior r j • colVec Dprior j‖) := by
  have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  refine ⟨fun hmax j ↦ ?_, fun hmin j ↦ ?_⟩
  · have hsq : ‖r - posPhaseAlpha Dprior r jStar • colVec Dprior jStar‖ ^ 2 ≤
        ‖r - posPhaseAlpha Dprior r j • colVec Dprior j‖ ^ 2 := by
      rw [dist_sq_posPhaseAlpha hD r jStar, dist_sq_posPhaseAlpha hD r j]; nlinarith [hmax j]
    nlinarith [norm_nonneg (r - posPhaseAlpha Dprior r jStar • colVec Dprior jStar),
      norm_nonneg (r - posPhaseAlpha Dprior r j • colVec Dprior j)]
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (hmin j) 2
    rw [dist_sq_posPhaseAlpha hD r jStar, dist_sq_posPhaseAlpha hD r j] at hsq; nlinarith [hrpos]

/-- Joint optimality of maximal-correlation index selection: an index `j*` maximizing
`|⟪r, D_{prior, j}⟫|` jointly minimizes both the rank objective `rank (D_post - D_prior)` and
the relative Frobenius error `ℰ(D_post, D_prior)`. -/
theorem theorem_selection_optimal {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) (r : EuclideanSpace 𝕜 (Fin N))
    (jStar : Fin N)
    (hjStar : ∀ j : Fin N,
      ‖@inner 𝕜 _ _ r (colVec Dprior j)‖ ≤ ‖@inner 𝕜 _ _ r (colVec Dprior jStar)‖) :
    (∀ (j : Fin N) (α : 𝕜), ValidHotAlpha Dprior r j α →
      (hotMatrix Dprior r jStar (posPhaseAlpha Dprior r jStar) - Dprior).rank ≤
        (hotMatrix Dprior r j α - Dprior).rank) ∧
    (∀ (j : Fin N) (α : 𝕜), ValidHotAlpha Dprior r j α →
      relativeError (hotMatrix Dprior r jStar (posPhaseAlpha Dprior r jStar)) Dprior ≤
        relativeError (hotMatrix Dprior r j α) Dprior) := by
  have hcase_a (j : Fin N) (α : 𝕜) (hr_eq : r = α • colVec Dprior j) :
      r = posPhaseAlpha Dprior r jStar • colVec Dprior jStar := by
    have hcol : ‖colVec Dprior j‖ = 1 := norm_colVec_of_mem_unitaryGroup hD j
    have hinner_j : ‖@inner 𝕜 _ _ r (colVec Dprior j)‖ = ‖r‖ := by
      have hnorm_α : ‖α‖ = ‖r‖ := by rw [hr_eq, norm_smul, hcol, mul_one]
      conv_lhs => rw [hr_eq, inner_smul_left, @inner_self_eq_norm_sq_to_K 𝕜, hcol]
      simp [hnorm_α]
    have hinner_jStar : ‖@inner 𝕜 _ _ r (colVec Dprior jStar)‖ = ‖r‖ := le_antisymm
      (by simpa [norm_colVec_of_mem_unitaryGroup hD jStar] using
        norm_inner_le_norm r (colVec Dprior jStar)) (hinner_j ▸ hjStar j)
    set w := Dpriorᴴ.toEuclideanLin r
    have hw_norm : ‖w‖ = ‖r‖ := norm_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hD r
    have hw_jStar : ‖w.ofLp jStar‖ = ‖w‖ := by
      rw [hw_norm, ← hinner_jStar, inner_vec_colVec_eq, norm_star]
    have hw_zero (k : Fin N) (hk : k ≠ jStar) : w.ofLp k = 0 := by
      have hrest : ∑ m ∈ Finset.univ.erase jStar, ‖w.ofLp m‖ ^ 2 = 0 := by
        linarith [Finset.add_sum_erase Finset.univ (fun m ↦ ‖w.ofLp m‖ ^ 2)
          (Finset.mem_univ jStar), EuclideanSpace.norm_sq_eq w, congrArg (· ^ 2) hw_jStar]
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hrest
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        (hrest k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)))
    have hw_eq : w = posPhaseAlpha Dprior r jStar • stdBasis jStar := by
      ext k; by_cases hk : k = jStar
      · subst hk; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, stdBasis_apply,
          ↓reduceIte, mul_one, posPhaseAlpha_def]
        by_cases hw0 : w.ofLp k = 0
        · simp [hw0, show ‖r‖ = 0 by rw [← hw_norm, ← hw_jStar, hw0, norm_zero]]
        · rw [Matrix.householderPhase_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hw0),
            ← hw_norm, ← hw_jStar, div_mul_cancel₀]
          exact RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
      · simp [hw_zero k hk, stdBasis_apply, hk]
    simpa [w, toEuclideanLin_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hD,
      colVec_eq_toEuclideanLin_stdBasis] using congrArg (Matrix.toEuclideanLin Dprior) hw_eq
  refine ⟨fun j α _ ↦ ?_, fun j α _ ↦ ?_⟩
  · by_cases hc : r = α • colVec Dprior j
    · rw [rank_hotMatrix_sub_of_eq (hcase_a j α hc)]; exact Nat.zero_le _
    · rw [rank_hotMatrix_sub_of_ne hD hc]; exact rank_hotMatrix_sub_le_one Dprior r jStar _
  · by_cases hc : r = α • colVec Dprior j
    · rw [theorem_generalization_relativeError_of_eq (hcase_a j α hc),
        theorem_generalization_relativeError_of_eq hc]
    · rw [theorem_generalization_relativeError_of_ne hD hc]
      exact theorem_generalization_relativeError hD r jStar _

/-- Whenever `r` is a scalar multiple of some column of `Dprior`, a maximal-correlation index
`j*` identifies the aligned column and eliminates any modification (`hotMatrix = Dprior`). -/
theorem remark_selection_identifies_case_a {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) (r : EuclideanSpace 𝕜 (Fin N)) (jStar : Fin N)
    (hjStar : ∀ j : Fin N,
      ‖@inner 𝕜 _ _ r (colVec Dprior j)‖ ≤ ‖@inner 𝕜 _ _ r (colVec Dprior jStar)‖)
    (hAligned : ∃ (j₀ : Fin N) (α₀ : 𝕜), r = α₀ • colVec Dprior j₀) :
    hotMatrix Dprior r jStar (posPhaseAlpha Dprior r jStar) = Dprior := by
  obtain ⟨j₀, α₀, hr₀⟩ := hAligned
  have hvalid : ValidHotAlpha Dprior r j₀ α₀ := by
    rw [validHotAlpha_iff]
    refine ⟨?_, ?_⟩
    · have hnr := congrArg norm hr₀
      rw [norm_smul, norm_colVec_of_mem_unitaryGroup hD j₀, mul_one] at hnr
      exact hnr.symm
    · have hw : (Dpriorᴴ.toEuclideanLin r).ofLp j₀ = α₀ := by
        rw [hr₀, map_smul, colVec_eq_toEuclideanLin_stdBasis,
          conjTranspose_toEuclideanLin_toEuclideanLin_of_mem_unitaryGroup hD]
        simp
      rw [hw, ← starRingEnd_apply, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_im]
  have hrank := (theorem_selection_optimal hD r jStar hjStar).1 j₀ α₀ hvalid
  rw [rank_hotMatrix_sub_of_eq hr₀, Nat.le_zero] at hrank
  by_cases hcase : r = posPhaseAlpha Dprior r jStar • colVec Dprior jStar
  · exact hotMatrix_of_eq hcase
  · exfalso
    rw [rank_hotMatrix_sub_of_ne hD hcase] at hrank
    exact Nat.one_ne_zero hrank

/-- For `r ≠ 0`, a maximal-correlation index `j*` always satisfies
`⟪r, D_{prior, j*}⟫ ≠ 0`. -/
theorem remark_selection_inner_ne_zero {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) {r : EuclideanSpace 𝕜 (Fin N)} (hr : r ≠ 0)
    (jStar : Fin N)
    (hjStar : ∀ j : Fin N,
      ‖@inner 𝕜 _ _ r (colVec Dprior j)‖ ≤ ‖@inner 𝕜 _ _ r (colVec Dprior jStar)‖) :
    @inner 𝕜 _ _ r (colVec Dprior jStar) ≠ 0 := by
  intro h0
  have hw0 : Dpriorᴴ.toEuclideanLin r = 0 := by
    ext j; exact norm_eq_zero.mp (by simpa [inner_vec_colVec_eq, h0] using hjStar j)
  exact hr (norm_eq_zero.mp (by
    rw [← norm_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hD r, hw0, norm_zero]))

/-! ### 5. Introduction Eq. (4): DFT Energy Compaction Identity -/

/-- For `0 < N`, the conjugate transpose of the canonical DFT matrix `Matrix.dftMatrix N` maps
the all-ones vector `(1, …, 1)ᵀ` to `√N • e₀`. -/
theorem dftMatrix_conjTranspose_mul_ones (hN : 0 < N) :
    (Matrix.dftMatrix N)ᴴ.toEuclideanLin (WithLp.toLp 2 fun _ : Fin N ↦ (1 : ℂ)) =
      (Real.sqrt N : ℂ) • stdBasis ⟨0, hN⟩ := by
  ext k
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    stdBasis_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_one,
    Matrix.dftMatrix_apply]
  set ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (k.1 : ℝ) / (N : ℝ)))
  have hstar (n : Fin N) :
      star (((Real.sqrt N : ℂ)⁻¹) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ))) =
      ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ζ ^ n.1 := by
    rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj :
        (starRingEnd ℂ) (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)) =
          (n.1 : ℕ) * (Complex.I * (2 * Real.pi * (k.1 : ℝ) / (N : ℝ))) := by
      simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
        map_natCast]
      push_cast
      ring
    rw [hconj, Complex.exp_nat_mul]
  simp_rw [hstar, ← Finset.mul_sum]
  have hsqrt : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  by_cases hk : k = ⟨0, hN⟩
  · subst hk; simp only [show ζ = 1 by simp [ζ], one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
    rw [← show ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = (N : ℂ) by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N), ← mul_assoc, inv_mul_cancel₀ hsqrt,
      one_mul]
  · simp only [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hk), mul_zero]
    have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
    have hζ_ne : ζ ≠ 1 := by
      intro h1; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have him := congrArg Complex.im hm
      rw [show Complex.I * (2 * Real.pi * (k.1 : ℝ) / (N : ℝ)) =
          ((2 * Real.pi * (k.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show (m : ℂ) * (2 * Real.pi * Complex.I) =
          (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at him
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero] at him
      have hkm : (k.1 : ℝ) / N = m := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
        (by linarith [show 2 * Real.pi * ((k.1 : ℝ) / N) = 2 * Real.pi * (k.1 : ℝ) / N by ring])
      have : (0 : ℤ) < m := by exact_mod_cast hkm ▸ (by positivity : (0 : ℝ) < (k.1 : ℝ) / N)
      have : m < 1 := by
        exact_mod_cast hkm ▸ (div_lt_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_lt.mpr k.2)
      omega
    have hζN : ζ ^ N = 1 := by
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [show ζ ^ N = Complex.exp ((k.1 : ℂ) * (2 * Real.pi * Complex.I)) by
        rw [← Complex.exp_nat_mul]; congr 1; dsimp [ζ]; field_simp,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hg := geom_sum_mul ζ N; rw [hζN, sub_self, mul_eq_zero] at hg
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ ζ ^ n), hg.resolve_right (sub_ne_zero.mpr hζ_ne),
      mul_zero]

end

end Papers.arxiv_2511_00611
