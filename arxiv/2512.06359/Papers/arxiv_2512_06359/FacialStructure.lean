module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh, "A
   Low-rank Augmented Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of
   Polynomial Optimization", arXiv:2512.06359 (v1), https://arxiv.org/abs/2512.06359, DOI:
   https://doi.org/10.1007/s10107-026-02395-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06359.Defs
public import PaperLib.Optimization.VariationalAnalysis.ConvexPartlySmooth
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Facial Structure of Polyhedral-SDP and Moment-SOS Relaxations

This module formalizes Section 2.3 (`\label{subsec-FR}`, `main.tex:1032-1213`) together with the
kernel-basis inverse formula `\eqref{eq-X-Theta}` (`main.tex:1450-1458`) of `arXiv:2512.06359v1`
inside `namespace Papers.arxiv_2512_06359` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Exposed-face equivalence (`\eqref{eq-FR}`, `main.tex:1035-1046`)**:
   `gramSymm`, `facial_psd_tfae`, `mem_facialSubspace_iff_inner_gramSymm_eq_zero`,
   `inner_eq_zero_iff_mem_facialSubspace_of_eq_gramSymm`, and
   `exists_fullRowRank_gramSymm_eq_of_mem_psdCone`.
2. **Kernel-basis facial parameterization (`\eqref{eq-AX-reduce}` & `\eqref{eq-X-Theta}`,
   `main.tex:1055-1063, 1450-1458`)**:
   `IsKernelBasisMatrix`, orthonormal kernel basis existence `orthonormalKernelBasisMatrix`
   (`U * Uᵀ = 1` and `Uᵀ * U = nullProjMatrix A` under full row rank), `facialLiftMap`,
   `facialInvMap`, `toMatrix_adjoint_facialLiftMap`, `range_facialLiftMap`,
   `image_facialLiftMap_psdCone`, `facial_reduce_tfae`, and `rank_toMatrix_facialLiftMap`.
3. **Tangent cone and normal cone formulas (`main.tex:1066`, `\eqref{eq-normal-cone}`,
   `main.tex:1071-1076`)**:
   `bouligandTangentCone_image_linearMap`, `bouligandTangentCone_facial_inter_psdCone`,
   `normalCone_psdCone`, and all three equalities of `\eqref{eq-normal-cone}`:
   `normalCone_facial_inter_psdCone_eq_preimage_adjoint`,
   `normalCone_facial_inter_psdCone_eq_theta`, and `normalCone_facial_inter_psdCone_eq_mul`.
4. **RLT constraints (`\label{fig:RLT-constraints}`, `main.tex:1088-1129`), Moment-SOS
   coefficient matrices (`main.tex:1134-1158`), and Example 1 (`main.tex:1162-1208`)**:
   `rltConstraintMatrix`, `rlt_constraints_tfae`, `momentSosCoeffMatrix`,
   `momentSosStackedMatrix`, `momentSosCoeffMatrix_mul_momentMatrix_eval`, and the nonnegative
   quadratic programming polyhedral-SDP relaxation (`nnqpConstraintMatrix`, `nnqpObjMatrix`,
   `nnqp_liftedMonomialMatrix_feasible_and_obj`, `nnqp_relaxation_le_infObjVal`).
-/

public section

namespace Papers.arxiv_2512_06359

open scoped Matrix NNReal

private theorem matrix_eq_of_mulVec_eq {m n : Type*} [Fintype n] {M N : Matrix m n ℝ}
    (h : ∀ v : n → ℝ, M *ᵥ v = N *ᵥ v) : M = N := by
  classical
  ext i j
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (h (Pi.single j 1)) i

/-! ### 1. Exposed-Face Equivalence for Facial Constraints -/

/-- The symmetric Gram matrix $A^\top A \in \mathbb{S}^\iota$ associated with a constraint matrix
`A : Matrix m ι ℝ`. -/
def gramSymm {m ι : Type*} [Fintype m] (A : Matrix m ι ℝ) : Matrix.SymmFrobenius ι :=
  Matrix.SymmFrobenius.ofIsSymm (Aᵀ * A) (by ext i j; simp [Matrix.mul_apply, mul_comm])

/-- Definitional formula for `gramSymm`. -/
theorem gramSymm_def {m ι : Type*} [Fintype m] (A : Matrix m ι ℝ) :
    gramSymm A =
      Matrix.SymmFrobenius.ofIsSymm (Aᵀ * A) (by ext i j; simp [Matrix.mul_apply, mul_comm]) := by
  dsimp [gramSymm]

/-- Underlying matrix of `gramSymm A` is `Aᵀ * A`. -/
@[simp] theorem toMatrix_gramSymm {m ι : Type*} [Fintype m] (A : Matrix m ι ℝ) :
    (gramSymm A).toMatrix = Aᵀ * A :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

/-- For any real matrix `A`, `gramSymm A` belongs to the positive semidefinite cone. -/
theorem gramSymm_mem_psdCone {m ι : Type*} [Fintype m] [Fintype ι] (A : Matrix m ι ℝ) :
    gramSymm A ∈ ProperCone.psdCone ι := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_gramSymm]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

private theorem transpose_mul_self_mul_eq_zero_iff {m ι κ : Type*} [Fintype m] [Fintype ι]
    (A : Matrix m ι ℝ) (M : Matrix ι κ ℝ) :
    (Aᵀ * A) * M = 0 ↔ A * M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [Matrix.mul_assoc, h, Matrix.mul_zero]⟩
  have hsq : (A * M)ᵀ * (A * M) = 0 := by
    calc (A * M)ᵀ * (A * M)
        _ = (Mᵀ * Aᵀ) * (A * M) := by rw [Matrix.transpose_mul]
        _ = Mᵀ * ((Aᵀ * A) * M) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h, Matrix.mul_zero]
  ext i j
  have hdiag : ((A * M)ᵀ * (A * M)) j j = 0 := by rw [hsq]; rfl
  rw [Matrix.mul_apply] at hdiag
  have hsum : ∑ r : m, (A * M) r j ^ 2 = 0 := by
    simpa only [Matrix.transpose_apply, sq] using hdiag
  have hzero : (A * M) i j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hzero

/-- For a positive semidefinite matrix `X`, membership in `facialSubspace A` is equivalent to
orthogonality against `gramSymm A`. -/
theorem mem_facialSubspace_iff_inner_gramSymm_eq_zero {m ι : Type*} [Fintype m] [Fintype ι]
    {A : Matrix m ι ℝ} {X : Matrix.SymmFrobenius ι} (hX : X ∈ ProperCone.psdCone ι) :
    X ∈ facialSubspace A ↔ inner ℝ (gramSymm A) X = 0 := by
  rw [ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone (gramSymm_mem_psdCone A) hX,
    toMatrix_gramSymm, transpose_mul_self_mul_eq_zero_iff, mem_facialSubspace_iff]

/-- For a positive semidefinite matrix `X`, membership in `facialSubspace A` is equivalent to
membership in the orthogonal complement `(Submodule.span ℝ {gramSymm A})ᗮ`. -/
theorem mem_facialSubspace_iff_mem_orthogonal_gramSymm {m ι : Type*} [Fintype m] [Fintype ι]
    {A : Matrix m ι ℝ} {X : Matrix.SymmFrobenius ι} (hX : X ∈ ProperCone.psdCone ι) :
    X ∈ facialSubspace A ↔
      X ∈ (Submodule.span ℝ ({gramSymm A} : Set (Matrix.SymmFrobenius ι)))ᗮ := by
  rw [mem_facialSubspace_iff_inner_gramSymm_eq_zero hX,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- Three-way exposed-face equivalence for positive semidefinite matrices:
`A X = 0 ∧ X ⪰ 0`, `⟪Aᵀ A, X⟫ = 0 ∧ X ⪰ 0`, and `X ∈ (Aᵀ A)ᗮ ∩ S_+^ι`. -/
theorem facial_psd_tfae {m ι : Type*} [Fintype m] [Fintype ι]
    (A : Matrix m ι ℝ) (X : Matrix.SymmFrobenius ι) :
    List.TFAE
      [ X ∈ facialSubspace A ∧ X ∈ ProperCone.psdCone ι,
        inner ℝ (gramSymm A) X = 0 ∧ X ∈ ProperCone.psdCone ι,
        X ∈ ((Submodule.span ℝ ({gramSymm A} : Set (Matrix.SymmFrobenius ι)))ᗮ :
            Set (Matrix.SymmFrobenius ι)) ∩
          (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)) ] := by
  tfae_have 1 ↔ 2 :=
    ⟨fun ⟨hF, hP⟩ ↦ ⟨(mem_facialSubspace_iff_inner_gramSymm_eq_zero hP).mp hF, hP⟩,
     fun ⟨hI, hP⟩ ↦ ⟨(mem_facialSubspace_iff_inner_gramSymm_eq_zero hP).mpr hI, hP⟩⟩
  tfae_have 1 ↔ 3 :=
    ⟨fun ⟨hF, hP⟩ ↦ ⟨(mem_facialSubspace_iff_mem_orthogonal_gramSymm hP).mp hF, hP⟩,
     fun ⟨hO, hP⟩ ↦ ⟨(mem_facialSubspace_iff_mem_orthogonal_gramSymm hP).mpr hO, hP⟩⟩
  tfae_finish

/-- If `Q = gramSymm B`, then for every `X ∈ ProperCone.psdCone ι`, the homogeneous scalar
constraint `inner ℝ Q X = 0` is equivalent to the linear facial constraint
`X ∈ facialSubspace B`. -/
theorem inner_eq_zero_iff_mem_facialSubspace_of_eq_gramSymm {m ι : Type*} [Fintype m] [Fintype ι]
    {Q X : Matrix.SymmFrobenius ι} {B : Matrix m ι ℝ} (hQ : Q = gramSymm B)
    (hX : X ∈ ProperCone.psdCone ι) :
    inner ℝ Q X = 0 ↔ X ∈ facialSubspace B := by
  rw [hQ, ← mem_facialSubspace_iff_inner_gramSymm_eq_zero hX]

/-- Every positive semidefinite matrix `Q ∈ ProperCone.psdCone ι` admits a full-row-rank factor
`B` (`Function.Surjective B.mulVecLin`) such that `gramSymm B = Q`, so `inner ℝ Q X = 0` on
`ProperCone.psdCone ι` is equivalent to `X ∈ facialSubspace B`. -/
theorem exists_fullRowRank_gramSymm_eq_of_mem_psdCone {ι : Type*} [Fintype ι]
    {Q : Matrix.SymmFrobenius ι} (hQ : Q ∈ ProperCone.psdCone ι) :
    ∃ (r : ℕ) (B : Matrix (Fin r) ι ℝ),
      Function.Surjective B.mulVecLin ∧ gramSymm B = Q ∧
      ∀ X ∈ ProperCone.psdCone ι, inner ℝ Q X = 0 ↔ X ∈ facialSubspace B := by
  classical
  have hHerm : Q.toMatrix.IsHermitian := Q.isHermitian_toMatrix
  have hPsd : Q.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hQ
  let PosIdx := {j : ι // 0 < hHerm.eigenvalues j}
  let ePos : Fin (Fintype.card PosIdx) ≃ PosIdx := (Fintype.equivFin PosIdx).symm
  let B : Matrix (Fin (Fintype.card PosIdx)) ι ℝ :=
    Matrix.of fun i k ↦
      √(hHerm.eigenvalues (ePos i).1) * (hHerm.eigenvectorBasis (ePos i).1).ofLp k
  have hBBt : B * Bᵀ = Matrix.diagonal (fun i ↦ hHerm.eigenvalues (ePos i).1) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have horth : inner ℝ (hHerm.eigenvectorBasis (ePos i).1)
        (hHerm.eigenvectorBasis (ePos j).1) = if (ePos i).1 = (ePos j).1 then 1 else 0 :=
      orthonormal_iff_ite.mp hHerm.eigenvectorBasis.orthonormal (ePos i).1 (ePos j).1
    have hsum : ∑ k : ι,
        (hHerm.eigenvectorBasis (ePos i).1).ofLp k * (hHerm.eigenvectorBasis (ePos j).1).ofLp k =
        if i = j then 1 else 0 := by
      rw [PiLp.inner_apply] at horth
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm, Subtype.ext_iff.symm,
        ePos.injective.eq_iff] using horth
    calc ∑ k : ι, B i k * Bᵀ k j
        _ = (√(hHerm.eigenvalues (ePos i).1) * √(hHerm.eigenvalues (ePos j).1)) *
            ∑ k : ι, (hHerm.eigenvectorBasis (ePos i).1).ofLp k *
              (hHerm.eigenvectorBasis (ePos j).1).ofLp k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [B, Matrix.of_apply, Matrix.transpose_apply]
          ring
        _ = if i = j then hHerm.eigenvalues (ePos i).1 else 0 := by
          rw [hsum]
          by_cases hij : i = j
          · subst hij
            simp [Real.mul_self_sqrt (le_of_lt (ePos i).2)]
          · simp [hij]
  have hsurj : Function.Surjective B.mulVecLin := by
    intro y
    let w : Fin (Fintype.card PosIdx) → ℝ := fun i ↦ (hHerm.eigenvalues (ePos i).1)⁻¹ * y i
    refine ⟨Bᵀ *ᵥ w, ?_⟩
    change B *ᵥ (Bᵀ *ᵥ w) = y
    rw [Matrix.mulVec_mulVec, hBBt]
    ext i
    rw [Matrix.mulVec_diagonal]
    exact mul_inv_cancel_left₀ (ne_of_gt (ePos i).2) (y i)
  have hBtB : gramSymm B = Q := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [toMatrix_gramSymm]
    apply Matrix.toEuclideanLin.injective
    refine hHerm.eigenvectorBasis.toBasis.ext fun j ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis]
    have hQapp : Matrix.toEuclideanLin Q.toMatrix (hHerm.eigenvectorBasis j) =
        (hHerm.eigenvalues j) • hHerm.eigenvectorBasis j := by
      ext k
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul]
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hHerm.mulVec_eigenvectorBasis j) k
    rw [hQapp]
    ext k
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul]
    have hBv : B *ᵥ (hHerm.eigenvectorBasis j).ofLp =
        fun i ↦ if (ePos i).1 = j then √(hHerm.eigenvalues j) else 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct]
      have horth : inner ℝ (hHerm.eigenvectorBasis (ePos i).1) (hHerm.eigenvectorBasis j) =
          if (ePos i).1 = j then 1 else 0 :=
        orthonormal_iff_ite.mp hHerm.eigenvectorBasis.orthonormal (ePos i).1 j
      rw [PiLp.inner_apply] at horth
      calc ∑ x : ι, B i x * (hHerm.eigenvectorBasis j).ofLp x
          _ = √(hHerm.eigenvalues (ePos i).1) *
              ∑ x : ι, (hHerm.eigenvectorBasis (ePos i).1).ofLp x *
                (hHerm.eigenvectorBasis j).ofLp x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [B, Matrix.of_apply, mul_assoc]
          _ = if (ePos i).1 = j then √(hHerm.eigenvalues j) else 0 := by
            have hsum' : ∑ x : ι, (hHerm.eigenvectorBasis (ePos i).1).ofLp x *
                (hHerm.eigenvectorBasis j).ofLp x = if (ePos i).1 = j then 1 else 0 := by
              simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using horth
            rw [hsum']
            by_cases hij : (ePos i).1 = j <;> simp [hij]
    rw [← Matrix.mulVec_mulVec, hBv, Matrix.mulVec, dotProduct]
    by_cases hjpos : 0 < hHerm.eigenvalues j
    · let i₀ : Fin (Fintype.card PosIdx) := ePos.symm ⟨j, hjpos⟩
      have hi₀ : (ePos i₀).1 = j := by simp [i₀]
      rw [Finset.sum_eq_single i₀]
      · simp only [B, Matrix.transpose_apply, Matrix.of_apply, hi₀, ↓reduceIte]
        rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt (le_of_lt hjpos)]
      · intro i _ hne
        have hne' : (ePos i).1 ≠ j :=
          fun h ↦ hne (ePos.injective (Subtype.ext (h.trans hi₀.symm)))
        simp [hne']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
    · have hj0 : hHerm.eigenvalues j = 0 :=
        le_antisymm (not_lt.mp hjpos) (hPsd.eigenvalues_nonneg j)
      rw [hj0, zero_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (ePos i).1 ≠ j := fun h ↦ hjpos (h ▸ (ePos i).2)
      simp [hne]
  exact ⟨Fintype.card PosIdx, B, hsurj, hBtB,
    fun X hX ↦ inner_eq_zero_iff_mem_facialSubspace_of_eq_gramSymm hBtB.symm hX⟩

/-! ### 2. Kernel-Basis Facial Parameterization -/

/-- A matrix `U : Matrix k ι ℝ` is a row-basis matrix for `ker A` if the rows of `U` are linearly
independent (`Function.Injective Uᵀ.mulVecLin`) and span `ker A`
(`LinearMap.range Uᵀ.mulVecLin = LinearMap.ker A.mulVecLin`). -/
def IsKernelBasisMatrix {m k ι : Type*} [Fintype k] [Fintype ι]
    (A : Matrix m ι ℝ) (U : Matrix k ι ℝ) : Prop :=
  Function.Injective Uᵀ.mulVecLin ∧ LinearMap.range Uᵀ.mulVecLin = LinearMap.ker A.mulVecLin

/-- Definitional formula for `IsKernelBasisMatrix`. -/
theorem isKernelBasisMatrix_def {m k ι : Type*} [Fintype k] [Fintype ι]
    (A : Matrix m ι ℝ) (U : Matrix k ι ℝ) :
    IsKernelBasisMatrix A U =
      (Function.Injective Uᵀ.mulVecLin ∧
        LinearMap.range Uᵀ.mulVecLin = LinearMap.ker A.mulVecLin) := by
  dsimp [IsKernelBasisMatrix]

/-- Unfolding equivalence for `IsKernelBasisMatrix`. -/
@[simp] theorem isKernelBasisMatrix_iff {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} :
    IsKernelBasisMatrix A U ↔
      Function.Injective Uᵀ.mulVecLin ∧
        LinearMap.range Uᵀ.mulVecLin = LinearMap.ker A.mulVecLin := Iff.rfl

/-- Every kernel-basis matrix `U` of `A` satisfies `A * Uᵀ = 0`. -/
theorem IsKernelBasisMatrix.mul_transpose_eq_zero {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U) :
    A * Uᵀ = 0 := by
  apply matrix_eq_of_mulVec_eq
  intro w
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  have hmem : Uᵀ *ᵥ w ∈ LinearMap.ker A.mulVecLin := by
    rw [← hU.2]
    exact ⟨w, rfl⟩
  exact hmem

/-- Every kernel-basis matrix `U` of `A` satisfies `U * Aᵀ = 0`. -/
theorem IsKernelBasisMatrix.mul_transpose_left_eq_zero {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U) :
    U * Aᵀ = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_zero]
  exact hU.mul_transpose_eq_zero

/-- If `IsKernelBasisMatrix A U`, then `U * Uᵀ` is positive definite. -/
theorem IsKernelBasisMatrix.posDef_mul_transpose {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U) :
    (U * Uᵀ).PosDef := by
  have hHerm : (U * Uᵀ).IsHermitian := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hUx : Uᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| hU.1 <| by
    change Uᵀ *ᵥ x = Uᵀ *ᵥ 0
    rw [Matrix.mulVec_zero]
    exact h0
  have hdot : star x ⬝ᵥ ((U * Uᵀ) *ᵥ x) = ∑ j : ι, (Uᵀ *ᵥ x) j ^ 2 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct]
    simp only [sq]
  rw [hdot]
  obtain ⟨j₀, hj₀⟩ : ∃ j : ι, (Uᵀ *ᵥ x) j ≠ 0 := Function.ne_iff.mp hUx
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩

/-- If `IsKernelBasisMatrix A U`, then `det (U * Uᵀ)` is a unit in `ℝ`. -/
theorem IsKernelBasisMatrix.isUnit_det_mul_transpose {m k ι : Type*}
    [Fintype k] [DecidableEq k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U) :
    IsUnit (U * Uᵀ).det :=
  isUnit_iff_ne_zero.mpr (ne_of_gt hU.posDef_mul_transpose.det_pos)

/-- If `IsKernelBasisMatrix A U`, then `U.mulVecLin` is surjective. -/
theorem IsKernelBasisMatrix.surjective_mulVecLin {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U) :
    Function.Surjective U.mulVecLin := by
  classical
  intro y
  refine ⟨Uᵀ *ᵥ ((U * Uᵀ)⁻¹ *ᵥ y), ?_⟩
  change U *ᵥ (Uᵀ *ᵥ ((U * Uᵀ)⁻¹ *ᵥ y)) = y
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hU.isUnit_det_mul_transpose, Matrix.one_mulVec]

/-- When `A` has full row rank (`Function.Surjective A.mulVecLin`) and `IsKernelBasisMatrix A U`,
the row count of `U` equals `Fintype.card ι - Fintype.card m`. -/
theorem IsKernelBasisMatrix.card_eq_sub {m k ι : Type*} [Fintype m] [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U)
    (hA : Function.Surjective A.mulVecLin) :
    Fintype.card k = Fintype.card ι - Fintype.card m := by
  have hker : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card k := by
    rw [← hU.2, LinearMap.finrank_range_of_inj hU.1, Module.finrank_fintype_fun_eq_card]
  have hran : Module.finrank ℝ (LinearMap.range A.mulVecLin) = Fintype.card m := by
    rw [LinearMap.range_eq_top.mpr hA, finrank_top, Module.finrank_fintype_fun_eq_card]
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, hran, hker] at hrn
  omega

private def kerEuclidSubmodule {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  (LinearMap.ker A.mulVecLin).comap (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

private theorem finrank_kerEuclidSubmodule {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) :
    Module.finrank ℝ (kerEuclidSubmodule A) = Module.finrank ℝ (LinearMap.ker A.mulVecLin) :=
  ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).ofSubmodules
    (kerEuclidSubmodule A) (LinearMap.ker A.mulVecLin)
    (Submodule.map_comap_eq_of_surjective
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).surjective _)).finrank_eq

private noncomputable def kerOrthonormalBasis {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (LinearMap.ker A.mulVecLin))) ℝ
      (kerEuclidSubmodule A) :=
  (stdOrthonormalBasis ℝ (kerEuclidSubmodule A)).reindex
    (finCongr (finrank_kerEuclidSubmodule A))

/-- Canonical orthonormal-row kernel-basis matrix of `A : Matrix m ι ℝ`, constructed from an
orthonormal basis of `ker A` in `EuclideanSpace ℝ ι`. -/
noncomputable def orthonormalKernelBasisMatrix {m ι : Type*} [Fintype ι]
    (A : Matrix m ι ℝ) :
    Matrix (Fin (Module.finrank ℝ (LinearMap.ker A.mulVecLin))) ι ℝ :=
  Matrix.of fun i j ↦ ((kerOrthonormalBasis A i : kerEuclidSubmodule A) :
    EuclideanSpace ℝ ι).ofLp j

private theorem orthonormalKernelBasisMatrix_apply {m ι : Type*} [Fintype ι]
    (A : Matrix m ι ℝ) (i : Fin (Module.finrank ℝ (LinearMap.ker A.mulVecLin))) (j : ι) :
    orthonormalKernelBasisMatrix A i j =
      ((kerOrthonormalBasis A i : kerEuclidSubmodule A) : EuclideanSpace ℝ ι).ofLp j := by
  dsimp [orthonormalKernelBasisMatrix]

/-- The canonical `orthonormalKernelBasisMatrix A` has orthonormal rows (`U * Uᵀ = 1`), spans
`ker A` (`IsKernelBasisMatrix A U`), and satisfies `Uᵀ * U = nullProjMatrix A` whenever `A` has
full row rank. -/
theorem isKernelBasisMatrix_orthonormalKernelBasisMatrix {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) :
    let U := orthonormalKernelBasisMatrix A
    IsKernelBasisMatrix A U ∧ U * Uᵀ = 1 ∧
      (Function.Surjective A.mulVecLin → Uᵀ * U = nullProjMatrix A) := by
  let b := kerOrthonormalBasis A
  let U := orthonormalKernelBasisMatrix A
  have hUUt : U * Uᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have horth : inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal i j
    have horth' : inner ℝ ((b i : kerEuclidSubmodule A) : EuclideanSpace ℝ ι)
        ((b j : kerEuclidSubmodule A) : EuclideanSpace ℝ ι) =
        if i = j then 1 else 0 := horth
    rw [PiLp.inner_apply] at horth'
    have hsum : ∑ l : ι, U i l * Uᵀ l j =
        ∑ l : ι, ((b j : kerEuclidSubmodule A) : EuclideanSpace ℝ ι).ofLp l *
          ((b i : kerEuclidSubmodule A) : EuclideanSpace ℝ ι).ofLp l := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [U, b]
      rw [Matrix.transpose_apply, orthonormalKernelBasisMatrix_apply,
        orthonormalKernelBasisMatrix_apply, mul_comm]
    rw [hsum]
    simpa only [RCLike.inner_apply, conj_trivial] using horth'
  have hinj : Function.Injective Uᵀ.mulVecLin := by
    intro x y hxy
    have hmul : U *ᵥ (Uᵀ *ᵥ x) = U *ᵥ (Uᵀ *ᵥ y) := congrArg (U *ᵥ ·) hxy
    simpa only [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec] using hmul
  have hle : LinearMap.range Uᵀ.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    change A *ᵥ (Uᵀ *ᵥ c) = 0
    have hsum : Uᵀ *ᵥ c = ∑ i, c i • ((b i : kerEuclidSubmodule A) :
        EuclideanSpace ℝ ι).ofLp := by
      ext j
      dsimp only [U, b]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        orthonormalKernelBasisMatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm]
    rw [hsum, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.mulVec_smul]
    have hbi : A *ᵥ ((b i : kerEuclidSubmodule A) : EuclideanSpace ℝ ι).ofLp = 0 := (b i).2
    rw [hbi, smul_zero]
  have hfin : Module.finrank ℝ (LinearMap.range Uᵀ.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hKB : IsKernelBasisMatrix A U := ⟨hinj, Submodule.eq_of_le_of_finrank_eq hle hfin⟩
  refine ⟨hKB, hUUt, fun hA ↦ ?_⟩
  have hAAt_pos : (A * Aᵀ).PosDef := by
    have hHerm : (A * Aᵀ).IsHermitian := by ext i j; simp [Matrix.mul_apply, mul_comm]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun y hy ↦ ?_
    have hAty : Aᵀ *ᵥ y ≠ 0 := by
      intro h0
      obtain ⟨z, rfl⟩ := hA y
      change Aᵀ *ᵥ (A *ᵥ z) = 0 at h0
      have hsq0 : (A *ᵥ z) ⬝ᵥ (A *ᵥ z) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h0, zero_dotProduct]
      obtain ⟨r, hr⟩ := Function.ne_iff.mp hy
      have hpos : 0 < ∑ s : m, (A *ᵥ z) s ^ 2 :=
        Finset.sum_pos' (fun s _ ↦ sq_nonneg _) ⟨r, Finset.mem_univ r, sq_pos_of_ne_zero hr⟩
      simp only [dotProduct, sq] at hsq0 hpos
      linarith
    have hdot : star y ⬝ᵥ ((A * Aᵀ) *ᵥ y) = ∑ j : ι, (Aᵀ *ᵥ y) j ^ 2 := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, dotProduct]
      simp only [sq]
    rw [hdot]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hAty
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  have hAAt_unit : IsUnit (A * Aᵀ).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hAAt_pos.det_pos)
  have hAJ : A * nullProjMatrix A = 0 := by
    rw [nullProjMatrix_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAAt_unit, Matrix.one_mul, sub_self]
  apply matrix_eq_of_mulVec_eq
  intro x
  let w : ι → ℝ := nullProjMatrix A *ᵥ x
  let z : ι → ℝ := Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ x))
  have hdecomp : x = w + z := by
    dsimp [w, z]
    rw [nullProjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    abel
  have hw_ker : w ∈ LinearMap.ker A.mulVecLin := by
    change A *ᵥ (nullProjMatrix A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, hAJ, Matrix.zero_mulVec]
  obtain ⟨c, hc⟩ : ∃ c, Uᵀ.mulVecLin c = w := LinearMap.mem_range.mp (hKB.2.symm ▸ hw_ker)
  change Uᵀ *ᵥ c = w at hc
  have hUw : (Uᵀ * U) *ᵥ w = w := by
    rw [← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec c U Uᵀ, hUUt, Matrix.one_mulVec]
  have hJw : nullProjMatrix A *ᵥ w = w := by
    rw [nullProjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have hAw : A *ᵥ w = 0 := hw_ker
    rw [hAw, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
  have hUz : (Uᵀ * U) *ᵥ z = 0 := by
    dsimp [z]
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ U Aᵀ, hKB.mul_transpose_left_eq_zero,
      Matrix.zero_mulVec, Matrix.mulVec_zero]
  have hJz : nullProjMatrix A *ᵥ z = 0 := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, nullProjMatrix_def, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc (Aᵀ * (A * Aᵀ)⁻¹) A Aᵀ, Matrix.mul_assoc Aᵀ (A * Aᵀ)⁻¹ (A * Aᵀ),
      Matrix.nonsing_inv_mul _ hAAt_unit, Matrix.mul_one, sub_self, Matrix.zero_mulVec]
  rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_add, hUw, hUz, hJw, hJz, add_zero]

/-- The linear facial lifting map $\Phi_U : \mathbb{S}^k \to \mathbb{S}^\iota$ sending
$\Theta \mapsto U^\top \Theta U$. -/
def facialLiftMap {k ι : Type*} [Fintype k] (U : Matrix k ι ℝ) :
    Matrix.SymmFrobenius k →ₗ[ℝ] Matrix.SymmFrobenius ι where
  toFun Θ := Matrix.SymmFrobenius.ofIsSymm (Uᵀ * Θ.toMatrix * U) (by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Θ.transpose_toMatrix, Matrix.mul_assoc])
  map_add' Θ₁ Θ₂ := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Θ := by ext i j; simp

/-- Definitional formula for `facialLiftMap`. -/
theorem facialLiftMap_def {k ι : Type*} [Fintype k] (U : Matrix k ι ℝ)
    (Θ : Matrix.SymmFrobenius k) :
    facialLiftMap U Θ = Matrix.SymmFrobenius.ofIsSymm (Uᵀ * Θ.toMatrix * U) (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Θ.transpose_toMatrix, Matrix.mul_assoc]) := by
  dsimp [facialLiftMap]

/-- Underlying matrix of `facialLiftMap U Θ` is `Uᵀ * Θ.toMatrix * U`. -/
@[simp] theorem toMatrix_facialLiftMap {k ι : Type*} [Fintype k] (U : Matrix k ι ℝ)
    (Θ : Matrix.SymmFrobenius k) :
    (facialLiftMap U Θ).toMatrix = Uᵀ * Θ.toMatrix * U := by
  dsimp [facialLiftMap]

/-- Underlying matrix of the Hilbert-space adjoint `(LinearMap.adjoint (facialLiftMap U)) S`
is `U * S.toMatrix * Uᵀ`. -/
@[simp] theorem toMatrix_adjoint_facialLiftMap {k ι : Type*} [Fintype k] [Fintype ι]
    (U : Matrix k ι ℝ) (S : Matrix.SymmFrobenius ι) :
    (LinearMap.adjoint (facialLiftMap U) S).toMatrix = U * S.toMatrix * Uᵀ := by
  let comp : Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius k :=
    { toFun := fun Z ↦ Matrix.SymmFrobenius.ofIsSymm (U * Z.toMatrix * Uᵀ) (by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Z.transpose_toMatrix, Matrix.mul_assoc])
      map_add' := fun Z₁ Z₂ ↦ by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Z ↦ by ext i j; simp }
  have hadj : comp = LinearMap.adjoint (facialLiftMap U) := by
    rw [LinearMap.eq_adjoint_iff]
    intro Z Θ
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.inner_eq_trace_mul]
    change ((U * Z.toMatrix * Uᵀ) * Θ.toMatrix).trace =
      (Z.toMatrix * (Uᵀ * Θ.toMatrix * U)).trace
    calc ((U * Z.toMatrix * Uᵀ) * Θ.toMatrix).trace
        _ = (U * (Z.toMatrix * Uᵀ * Θ.toMatrix)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Z.toMatrix * Uᵀ * Θ.toMatrix) * U).trace := Matrix.trace_mul_comm _ _
        _ = (Z.toMatrix * (Uᵀ * Θ.toMatrix * U)).trace := by simp only [Matrix.mul_assoc]
  rw [← hadj]
  dsimp [comp]

/-- The linear inverse map $\Phi_U^{-1} : \mathbb{S}^\iota \to \mathbb{S}^k$ on `facialSubspace A`,
sending $X \mapsto (U U^\top)^{-1} U X U^\top (U U^\top)^{-1}$. -/
noncomputable def facialInvMap {k ι : Type*} [Fintype k] [DecidableEq k] [Fintype ι]
    (U : Matrix k ι ℝ) :
    Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius k where
  toFun X := Matrix.SymmFrobenius.ofIsSymm ((U * Uᵀ)⁻¹ * U * X.toMatrix * Uᵀ * (U * Uᵀ)⁻¹) (by
    have hsym : (U * Uᵀ).IsSymm := by ext i j; simp [Matrix.mul_apply, mul_comm]
    have hinv : ((U * Uᵀ)⁻¹).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym.eq]
    rw [Matrix.IsSymm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, X.transpose_toMatrix, hinv.eq,
      Matrix.mul_assoc])
  map_add' X₁ X₂ := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by ext i j; simp

/-- Definitional formula for `facialInvMap`. -/
theorem facialInvMap_def {k ι : Type*} [Fintype k] [DecidableEq k] [Fintype ι]
    (U : Matrix k ι ℝ) (X : Matrix.SymmFrobenius ι) :
    facialInvMap U X =
      Matrix.SymmFrobenius.ofIsSymm ((U * Uᵀ)⁻¹ * U * X.toMatrix * Uᵀ * (U * Uᵀ)⁻¹) (by
        have hsym : (U * Uᵀ).IsSymm := by ext i j; simp [Matrix.mul_apply, mul_comm]
        have hinv : ((U * Uᵀ)⁻¹).IsSymm := by
          rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym.eq]
        rw [Matrix.IsSymm]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, X.transpose_toMatrix, hinv.eq,
          Matrix.mul_assoc]) := by
  dsimp [facialInvMap]

/-- Underlying matrix of `facialInvMap U X` is
`(U * Uᵀ)⁻¹ * U * X.toMatrix * Uᵀ * (U * Uᵀ)⁻¹`. -/
@[simp] theorem toMatrix_facialInvMap {k ι : Type*} [Fintype k] [DecidableEq k] [Fintype ι]
    (U : Matrix k ι ℝ) (X : Matrix.SymmFrobenius ι) :
    (facialInvMap U X).toMatrix = (U * Uᵀ)⁻¹ * U * X.toMatrix * Uᵀ * (U * Uᵀ)⁻¹ := by
  dsimp [facialInvMap]

/-- Left-inverse identity `facialInvMap U (facialLiftMap U Θ) = Θ` when
`IsKernelBasisMatrix A U`. -/
theorem facialInvMap_facialLiftMap {m k ι : Type*} [Fintype k] [DecidableEq k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U)
    (Θ : Matrix.SymmFrobenius k) :
    facialInvMap U (facialLiftMap U Θ) = Θ := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  have hunit := hU.isUnit_det_mul_transpose
  calc (facialInvMap U (facialLiftMap U Θ)).toMatrix
      _ = ((U * Uᵀ)⁻¹ * (U * Uᵀ)) * Θ.toMatrix * ((U * Uᵀ) * (U * Uᵀ)⁻¹) := by
        simp only [toMatrix_facialInvMap, toMatrix_facialLiftMap, Matrix.mul_assoc]
      _ = Θ.toMatrix := by
        rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul,
          Matrix.mul_one]

/-- When `IsKernelBasisMatrix A U`, `facialLiftMap U` is injective. -/
theorem facialLiftMap_injective {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U) :
    Function.Injective (facialLiftMap U) := by
  classical
  exact Function.LeftInverse.injective (facialInvMap_facialLiftMap hU)

/-- Right-inverse identity on `facialSubspace A`: for `X ∈ facialSubspace A`,
`facialLiftMap U (facialInvMap U X) = X`. -/
theorem facialLiftMap_facialInvMap_of_mem_facialSubspace {m k ι : Type*}
    [Fintype k] [DecidableEq k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U)
    {X : Matrix.SymmFrobenius ι} (hX : X ∈ facialSubspace A) :
    facialLiftMap U (facialInvMap U X) = X := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  let PU : Matrix ι ι ℝ := Uᵀ * (U * Uᵀ)⁻¹ * U
  have hPU_symm : PU.IsSymm := by
    have hsym : (U * Uᵀ).IsSymm := by ext i j; simp [Matrix.mul_apply, mul_comm]
    have hinv : ((U * Uᵀ)⁻¹).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym.eq]
    rw [Matrix.IsSymm]
    simp only [PU, Matrix.transpose_mul, Matrix.transpose_transpose, hinv.eq, Matrix.mul_assoc]
  have hPU_X : PU * X.toMatrix = X.toMatrix := by
    apply matrix_eq_of_mulVec_eq
    intro v
    have hv_ker : X.toMatrix *ᵥ v ∈ LinearMap.ker A.mulVecLin := by
      change A *ᵥ (X.toMatrix *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec, mem_facialSubspace_iff.mp hX, Matrix.zero_mulVec]
    obtain ⟨c, hc⟩ : ∃ c, Uᵀ.mulVecLin c = X.toMatrix *ᵥ v :=
      LinearMap.mem_range.mp (hU.2.symm ▸ hv_ker)
    change Uᵀ *ᵥ c = X.toMatrix *ᵥ v at hc
    rw [← Matrix.mulVec_mulVec, ← hc]
    dsimp [PU]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Uᵀ * (U * Uᵀ)⁻¹) U Uᵀ,
      Matrix.mul_assoc Uᵀ (U * Uᵀ)⁻¹ (U * Uᵀ),
      Matrix.nonsing_inv_mul _ hU.isUnit_det_mul_transpose, Matrix.mul_one]
  have hX_PU : X.toMatrix * PU = X.toMatrix := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, hPU_symm.eq, X.transpose_toMatrix, hPU_X]
  calc (facialLiftMap U (facialInvMap U X)).toMatrix
      _ = (PU * X.toMatrix) * PU := by
        simp only [PU, toMatrix_facialLiftMap, toMatrix_facialInvMap, Matrix.mul_assoc]
      _ = X.toMatrix := by rw [hPU_X, hX_PU]

/-- When `IsKernelBasisMatrix A U`, the linear range of `facialLiftMap U` equals
`facialSubspace A`. -/
theorem range_facialLiftMap {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U) :
    LinearMap.range (facialLiftMap U) = facialSubspace A := by
  classical
  ext X
  refine ⟨?_, fun hX ↦ ⟨facialInvMap U X, facialLiftMap_facialInvMap_of_mem_facialSubspace hU hX⟩⟩
  rintro ⟨Θ, rfl⟩
  rw [mem_facialSubspace_iff, toMatrix_facialLiftMap, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hU.mul_transpose_eq_zero, Matrix.zero_mul, Matrix.zero_mul]

/-- Equivalence between `X = facialLiftMap U Θ` and `Θ = facialInvMap U X` for
`X ∈ facialSubspace A`. -/
theorem eq_facialLiftMap_iff_eq_facialInvMap {m k ι : Type*} [Fintype k] [DecidableEq k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U)
    {X : Matrix.SymmFrobenius ι} (hX : X ∈ facialSubspace A) {Θ : Matrix.SymmFrobenius k} :
    X = facialLiftMap U Θ ↔ Θ = facialInvMap U X := by
  refine ⟨fun h ↦ by rw [h, facialInvMap_facialLiftMap hU],
    fun h ↦ by rw [h, facialLiftMap_facialInvMap_of_mem_facialSubspace hU hX]⟩

/-- When `IsKernelBasisMatrix A U`, `facialLiftMap U Θ` is positive semidefinite if and only if
`Θ` is positive semidefinite. -/
theorem facialLiftMap_mem_psdCone_iff {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U)
    {Θ : Matrix.SymmFrobenius k} :
    facialLiftMap U Θ ∈ ProperCone.psdCone ι ↔ Θ ∈ ProperCone.psdCone k := by
  classical
  refine ⟨fun hX ↦ ?_, fun hΘ ↦ ?_⟩
  · rw [← facialInvMap_facialLiftMap hU Θ, ProperCone.mem_psdCone_iff, toMatrix_facialInvMap]
    let W : Matrix ι k ℝ := Uᵀ * (U * Uᵀ)⁻¹
    have hsym : (U * Uᵀ).IsSymm := by ext i j; simp [Matrix.mul_apply, mul_comm]
    have hinv : ((U * Uᵀ)⁻¹).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym.eq]
    have hWt : Wᴴ = (U * Uᵀ)⁻¹ * U := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, hinv.eq]
    have heq : (U * Uᵀ)⁻¹ * U * (facialLiftMap U Θ).toMatrix * Uᵀ * (U * Uᵀ)⁻¹ =
        Wᴴ * (facialLiftMap U Θ).toMatrix * W := by
      rw [hWt]
      simp only [W, Matrix.mul_assoc]
    rw [heq]
    exact (ProperCone.mem_psdCone_iff.mp hX).conjTranspose_mul_mul_same W
  · rw [ProperCone.mem_psdCone_iff, toMatrix_facialLiftMap]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (ProperCone.mem_psdCone_iff.mp hΘ).conjTranspose_mul_mul_same U

/-- The image of `ProperCone.psdCone k` under `facialLiftMap U` is the exposed face
`(facialSubspace A) ∩ (ProperCone.psdCone ι)`. -/
theorem image_facialLiftMap_psdCone {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U) :
    facialLiftMap U '' (ProperCone.psdCone k : Set (Matrix.SymmFrobenius k)) =
      (facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
        (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)) := by
  ext X
  refine ⟨?_, ?_⟩
  · rintro ⟨Θ, hΘ, rfl⟩
    refine ⟨?_, (facialLiftMap_mem_psdCone_iff hU).mpr hΘ⟩
    rw [← range_facialLiftMap hU]
    exact ⟨Θ, rfl⟩
  · rintro ⟨hXF, hXP⟩
    have hrange : X ∈ LinearMap.range (facialLiftMap U) := by
      rw [range_facialLiftMap hU]
      exact hXF
    obtain ⟨Θ, rfl⟩ := hrange
    exact ⟨Θ, (facialLiftMap_mem_psdCone_iff hU).mp hXP, rfl⟩

/-- Four-way facial reduction equivalence for `X ∈ ProperCone.psdCone ι` given
`IsKernelBasisMatrix A U`: `X ∈ facialSubspace A`, `inner ℝ (gramSymm A) X = 0`,
`∃ Θ : SymmFrobenius k, X = facialLiftMap U Θ`, and
`∃ Θ ∈ ProperCone.psdCone k, X = facialLiftMap U Θ`. -/
theorem facial_reduce_tfae {m k ι : Type*} [Fintype m] [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U)
    {X : Matrix.SymmFrobenius ι} (hX : X ∈ ProperCone.psdCone ι) :
    List.TFAE
      [ X ∈ facialSubspace A,
        inner ℝ (gramSymm A) X = 0,
        ∃ Θ : Matrix.SymmFrobenius k, X = facialLiftMap U Θ,
        ∃ Θ ∈ ProperCone.psdCone k, X = facialLiftMap U Θ ] := by
  tfae_have 1 ↔ 2 := mem_facialSubspace_iff_inner_gramSymm_eq_zero hX
  tfae_have 1 ↔ 3 := by
    rw [← range_facialLiftMap hU, LinearMap.mem_range]
    exact ⟨fun ⟨Θ, hΘ⟩ ↦ ⟨Θ, hΘ.symm⟩, fun ⟨Θ, hΘ⟩ ↦ ⟨Θ, hΘ.symm⟩⟩
  tfae_have 3 ↔ 4 :=
    ⟨fun ⟨Θ, hΘ⟩ ↦ ⟨Θ, (facialLiftMap_mem_psdCone_iff hU).mp (hΘ ▸ hX), hΘ⟩,
     fun ⟨Θ, _, hΘ⟩ ↦ ⟨Θ, hΘ⟩⟩
  tfae_finish

/-- Rank preservation under `facialLiftMap U`: for any `Θ : Matrix.SymmFrobenius k`,
`(facialLiftMap U Θ).toMatrix.rank = Θ.toMatrix.rank`. -/
theorem rank_toMatrix_facialLiftMap {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U)
    (Θ : Matrix.SymmFrobenius k) :
    (facialLiftMap U Θ).toMatrix.rank = Θ.toMatrix.rank := by
  classical
  refine le_antisymm ?_ ?_
  · rw [toMatrix_facialLiftMap]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [← facialInvMap_facialLiftMap hU Θ, toMatrix_facialInvMap]
    have hassoc : (U * Uᵀ)⁻¹ * U * (facialLiftMap U Θ).toMatrix * Uᵀ * (U * Uᵀ)⁻¹ =
        ((U * Uᵀ)⁻¹ * U) * ((facialLiftMap U Θ).toMatrix * (Uᵀ * (U * Uᵀ)⁻¹)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    exact le_trans (Matrix.rank_mul_le_right _ _) (Matrix.rank_mul_le_left _ _)

/-! ### 3. Tangent Cone and Normal Cone of the Exposed Face -/

/-- Bouligand tangent cone pushforward under an injective linear map from a finite-dimensional
real inner product space into a real inner product space. -/
theorem bouligandTangentCone_image_linearMap
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : E →ₗ[ℝ] H) (hΦ : Function.Injective Φ) (Ω : Set E) (θ : E) :
    Optimization.bouligandTangentCone (Φ '' Ω) (Φ θ) =
      Φ '' Optimization.bouligandTangentCone Ω θ := by
  let R : Submodule ℝ H := LinearMap.range Φ
  let eΦ : E ≃ₗ[ℝ] R := LinearEquiv.ofInjective Φ hΦ
  let P : H →L[ℝ] R := R.orthogonalProjectionOnto
  let Ψ : H →L[ℝ] E := eΦ.symm.toContinuousLinearMap.comp P
  have hΨΦ : ∀ u : E, Ψ (Φ u) = u := fun u ↦ by
    have hP : P (Φ u) = eΦ u := by
      apply Subtype.ext
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self Φ u)
    dsimp [Ψ]
    rw [hP, eΦ.symm_apply_apply]
  let Φc : E →L[ℝ] H := Φ.toContinuousLinearMap
  ext w
  refine ⟨?_, ?_⟩
  · intro hw
    rcases Optimization.mem_bouligandTangentCone_iff_exists_seq.mp hw with ⟨c, v, hv0, hmem, hlim⟩
    let u : ℕ → E := fun n ↦ Ψ (v n)
    have hu0 : Filter.Tendsto u Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, map_zero, u] using (Ψ.continuous.tendsto 0).comp hv0
    have hev : ∀ᶠ n in Filter.atTop, θ + u n ∈ Ω ∧ Φ (u n) = v n := by
      refine hmem.mono fun n hn ↦ ?_
      rcases hn with ⟨z, hz, hEq⟩
      have hΨeq : θ + u n = z := by
        calc θ + u n
            _ = Ψ (Φ θ) + Ψ (v n) := by rw [hΨΦ θ]
            _ = Ψ (Φ θ + v n) := (map_add Ψ _ _).symm
            _ = Ψ (Φ z) := by rw [← hEq]
            _ = z := hΨΦ z
      refine ⟨hΨeq.symm ▸ hz, ?_⟩
      calc Φ (u n)
          _ = Φ (z - θ) := by rw [← hΨeq, add_sub_cancel_left]
          _ = Φ z - Φ θ := map_sub Φ z θ
          _ = v n := by rw [hEq, add_sub_cancel_left]
    have hculim : Filter.Tendsto (fun n ↦ c n • u n) Filter.atTop (nhds (Ψ w)) := by
      have hcomp := (Ψ.continuous.tendsto w).comp hlim
      refine hcomp.congr fun n ↦ ?_
      change Ψ ((c n : ℝ) • v n) = (c n : ℝ) • Ψ (v n)
      exact map_smul Ψ (c n : ℝ) (v n)
    have hΨw_mem : Ψ w ∈ Optimization.bouligandTangentCone Ω θ :=
      Optimization.mem_bouligandTangentCone_iff_exists_seq.mpr
        ⟨c, u, hu0, hev.mono fun _ h ↦ h.1, hculim⟩
    have hΦlim : Filter.Tendsto (fun n ↦ c n • v n) Filter.atTop (nhds (Φ (Ψ w))) := by
      have hcomp := (Φc.continuous.tendsto (Ψ w)).comp hculim
      refine hcomp.congr' (hev.mono fun n hn ↦ ?_)
      change Φ ((c n : ℝ) • u n) = (c n : ℝ) • v n
      rw [map_smul, hn.2]
    exact ⟨Ψ w, hΨw_mem, tendsto_nhds_unique hΦlim hlim⟩
  · rintro ⟨d, hd, rfl⟩
    rcases Optimization.mem_bouligandTangentCone_iff_exists_seq.mp hd with ⟨c, u, hu0, hmem, hlim⟩
    refine Optimization.mem_bouligandTangentCone_iff_exists_seq.mpr
      ⟨c, fun n ↦ Φ (u n), ?_, ?_, ?_⟩
    · simpa only [Function.comp_def, map_zero, Φc, LinearMap.coe_toContinuousLinearMap'] using
        (Φc.continuous.tendsto 0).comp hu0
    · exact hmem.mono fun n hn ↦ ⟨θ + u n, hn, map_add Φ θ (u n)⟩
    · have hcomp := (Φc.continuous.tendsto d).comp hlim
      exact hcomp.congr fun n ↦ map_smul Φ (c n : ℝ) (u n)

/-- Tangent cone formula for the exposed face `(facialSubspace A) ∩ (ProperCone.psdCone ι)` at
`X = facialLiftMap U Θ` (`Θ ∈ ProperCone.psdCone k`). -/
theorem bouligandTangentCone_facial_inter_psdCone {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U)
    {Θ : Matrix.SymmFrobenius k} :
    Optimization.bouligandTangentCone
        ((facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
          (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)))
        (facialLiftMap U Θ) =
      facialLiftMap U ''
        Optimization.bouligandTangentCone
          (ProperCone.psdCone k : Set (Matrix.SymmFrobenius k)) Θ := by
  rw [← image_facialLiftMap_psdCone hU]
  exact bouligandTangentCone_image_linearMap (facialLiftMap U) (facialLiftMap_injective hU) _ Θ

/-- Explicit characterization of the normal cone to `ProperCone.psdCone k` at `Θ ∈ psdCone k`:
`Z ∈ normalCone (psdCone k) Θ ↔ -Z ∈ psdCone k ∧ Z * Θ = 0`. -/
theorem normalCone_psdCone {k : Type*} [Fintype k] {Θ : Matrix.SymmFrobenius k}
    (hΘ : Θ ∈ ProperCone.psdCone k) :
    Optimization.normalCone (ProperCone.psdCone k : Set (Matrix.SymmFrobenius k)) Θ =
      {Z : Matrix.SymmFrobenius k |
        -Z ∈ ProperCone.psdCone k ∧ Z.toMatrix * Θ.toMatrix = 0} := by
  ext Z
  rw [Optimization.mem_normalCone_iff]
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, hΘ, true_and]
  refine ⟨fun h ↦ ?_, fun ⟨hnegZ, hmul⟩ Y hY ↦ ?_⟩
  · have hnegZ : -Z ∈ ProperCone.psdCone k := by
      rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
      intro W hW
      have hle := h (Θ + W) ((ProperCone.psdCone k).add_mem hΘ hW)
      rw [add_sub_cancel_left] at hle
      rw [inner_neg_left]
      linarith
    have hZ0 : inner ℝ (-Z) Θ = 0 := by
      have hge : 0 ≤ inner ℝ (-Z) Θ := ProperCone.inner_nonneg_of_mem_psdCone hnegZ hΘ
      have hle0 := h 0 (ProperCone.psdCone k).zero_mem
      rw [zero_sub, inner_neg_right, ← inner_neg_left] at hle0
      linarith
    have hmul : (-Z).toMatrix * Θ.toMatrix = 0 :=
      (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hnegZ hΘ).mp hZ0
    rw [map_neg, Matrix.neg_mul, neg_eq_zero] at hmul
    exact ⟨hnegZ, hmul⟩
  · have hZΘ : inner ℝ Z Θ = 0 := by
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul, hmul, Matrix.trace_zero]
    have hZY : inner ℝ Z Y ≤ 0 := by
      have hnn := ProperCone.inner_nonneg_of_mem_psdCone hnegZ hY
      rw [inner_neg_left] at hnn
      linarith
    rw [inner_sub_right, hZΘ, sub_zero]
    exact hZY

/-- Normal cone pullback via the Hilbert-space adjoint: the normal cone to
`(facialSubspace A) ∩ (ProperCone.psdCone ι)` at `facialLiftMap U Θ` equals the preimage of
`normalCone (psdCone k) Θ` under `LinearMap.adjoint (facialLiftMap U)`. -/
theorem normalCone_facial_inter_psdCone_eq_preimage_adjoint {m k ι : Type*}
    [Fintype k] [Fintype ι] {A : Matrix m ι ℝ} {U : Matrix k ι ℝ}
    (hU : IsKernelBasisMatrix A U) {Θ : Matrix.SymmFrobenius k}
    (hΘ : Θ ∈ ProperCone.psdCone k) :
    Optimization.normalCone
        ((facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
          (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)))
        (facialLiftMap U Θ) =
      {S : Matrix.SymmFrobenius ι |
        LinearMap.adjoint (facialLiftMap U) S ∈
          Optimization.normalCone (ProperCone.psdCone k : Set (Matrix.SymmFrobenius k)) Θ} := by
  rw [← image_facialLiftMap_psdCone hU]
  exact Optimization.normalCone_image_linearMap (facialLiftMap U) hΘ

/-- Explicit normal cone characterization on `(facialSubspace A) ∩ (ProperCone.psdCone ι)` in
terms of `-U S Uᵀ ⪰ 0` and `(U S Uᵀ) Θ = 0`. -/
theorem normalCone_facial_inter_psdCone_eq_theta {m k ι : Type*}
    [Fintype k] [Fintype ι] {A : Matrix m ι ℝ} {U : Matrix k ι ℝ}
    (hU : IsKernelBasisMatrix A U) {Θ : Matrix.SymmFrobenius k}
    (hΘ : Θ ∈ ProperCone.psdCone k) :
    Optimization.normalCone
        ((facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
          (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)))
        (facialLiftMap U Θ) =
      {S : Matrix.SymmFrobenius ι |
        -LinearMap.adjoint (facialLiftMap U) S ∈ ProperCone.psdCone k ∧
          (U * S.toMatrix * Uᵀ) * Θ.toMatrix = 0} := by
  rw [normalCone_facial_inter_psdCone_eq_preimage_adjoint hU hΘ, normalCone_psdCone hΘ]
  ext S
  simp only [Set.mem_ofPred_eq, toMatrix_adjoint_facialLiftMap]

/-- Explicit normal cone characterization at `X = facialLiftMap U Θ` directly in terms of
`-U S Uᵀ ⪰ 0` and `U S X = 0`. -/
theorem normalCone_facial_inter_psdCone_eq_mul {m k ι : Type*}
    [Fintype k] [Fintype ι] {A : Matrix m ι ℝ} {U : Matrix k ι ℝ}
    (hU : IsKernelBasisMatrix A U) {Θ : Matrix.SymmFrobenius k} {X : Matrix.SymmFrobenius ι}
    (hΘ : Θ ∈ ProperCone.psdCone k) (hX : X = facialLiftMap U Θ) :
    Optimization.normalCone
        ((facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
          (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι))) X =
      {S : Matrix.SymmFrobenius ι |
        -LinearMap.adjoint (facialLiftMap U) S ∈ ProperCone.psdCone k ∧
          U * S.toMatrix * X.toMatrix = 0} := by
  classical
  rw [hX, normalCone_facial_inter_psdCone_eq_theta hU hΘ]
  ext S
  simp only [Set.mem_ofPred_eq, toMatrix_facialLiftMap]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc U * S.toMatrix * (Uᵀ * Θ.toMatrix * U)
        _ = ((U * S.toMatrix * Uᵀ) * Θ.toMatrix) * U := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h, Matrix.zero_mul]
  · have hmul : (U * S.toMatrix * (Uᵀ * Θ.toMatrix * U)) * (Uᵀ * (U * Uᵀ)⁻¹) = 0 := by
      rw [h, Matrix.zero_mul]
    calc (U * S.toMatrix * Uᵀ) * Θ.toMatrix
        _ = ((U * S.toMatrix * Uᵀ) * Θ.toMatrix) * ((U * Uᵀ) * (U * Uᵀ)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hU.isUnit_det_mul_transpose, Matrix.mul_one]
        _ = (U * S.toMatrix * (Uᵀ * Θ.toMatrix * U)) * (Uᵀ * (U * Uᵀ)⁻¹) := by
          simp only [Matrix.mul_assoc]
        _ = 0 := hmul

/-! ### 4. RLT Constraints, Moment-SOS Facial Matrices, and Example 1 -/

/-- Row-stacked RLT constraint matrix `A : Matrix (Fin m) 𝒜 ℝ` collected from coefficient vectors
`a : Fin m → EuclideanSpace ℝ 𝒜`. -/
def rltConstraintMatrix {n τ m : ℕ} {𝒜 : Finset (HomogExp n τ)}
    (a : Fin m → EuclideanSpace ℝ 𝒜) : Matrix (Fin m) 𝒜 ℝ :=
  Matrix.of fun i α ↦ (a i).ofLp α

/-- Definitional formula for `rltConstraintMatrix`. -/
theorem rltConstraintMatrix_def {n τ m : ℕ} {𝒜 : Finset (HomogExp n τ)}
    (a : Fin m → EuclideanSpace ℝ 𝒜) :
    rltConstraintMatrix a = Matrix.of fun i α ↦ (a i).ofLp α := by
  dsimp [rltConstraintMatrix]

/-- Entry `(i, α)` of `rltConstraintMatrix a` is `(a i).ofLp α`. -/
@[simp] theorem rltConstraintMatrix_apply {n τ m : ℕ} {𝒜 : Finset (HomogExp n τ)}
    (a : Fin m → EuclideanSpace ℝ 𝒜) (i : Fin m) (α : 𝒜) :
    rltConstraintMatrix a i α = (a i).ofLp α := by
  dsimp [rltConstraintMatrix]

/-- Multiplying any matrix `A` on the right by a rank-one symmetric outer product `outerSelf u`
yields `vecMulVec (A *ᵥ u) u`. -/
theorem mul_toMatrix_outerSelf {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    A * (Matrix.SymmFrobenius.outerSelf u).toMatrix = Matrix.vecMulVec (A *ᵥ u.ofLp) u.ofLp := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- For any nonzero vector `u : EuclideanSpace ℝ ι`, `A *ᵥ u = 0`, `vecMulVec (A *ᵥ u) u = 0`,
and `outerSelf u ∈ facialSubspace A` (`A * (outerSelf u) = 0`) are equivalent. -/
theorem mulVec_eq_zero_iff_outerSelf_mem_facialSubspace {m ι : Type*} [Fintype ι]
    (A : Matrix m ι ℝ) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    (A *ᵥ u.ofLp = 0 ↔ Matrix.vecMulVec (A *ᵥ u.ofLp) u.ofLp = 0) ∧
      (Matrix.vecMulVec (A *ᵥ u.ofLp) u.ofLp = 0 ↔
        Matrix.SymmFrobenius.outerSelf u ∈ facialSubspace A) := by
  have hu' : u.ofLp ≠ 0 := fun h0 ↦ hu ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).injective h0)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu'
  refine ⟨⟨fun h ↦ by rw [h, Matrix.zero_vecMulVec], fun h ↦ ?_⟩, ?_⟩
  · ext i
    have hij : Matrix.vecMulVec (A *ᵥ u.ofLp) u.ofLp i j₀ = 0 := by rw [h]; rfl
    rw [Matrix.vecMulVec_apply, mul_eq_zero] at hij
    exact hij.resolve_right hj₀
  · rw [mem_facialSubspace_iff, mul_toMatrix_outerSelf]

/-- Four-way RLT equivalence: when `f̄_i(x) = ⟪a_i, u^𝒜(x)⟫`, `leadExp n τ ∈ 𝒜`, and `x 0 ≠ 0`,
the polynomial system `f̄(x) = 0`, outer-product equation `f̄(x) u^𝒜(x)ᵀ = 0`, linear system
`A u^𝒜(x) = 0`, and lifted facial constraint `A X = 0` for `X = liftedMonomialMatrix 𝒜 x` are
all equivalent. -/
theorem rlt_constraints_tfae {n τ m : ℕ} {𝒜 : Finset (HomogExp n τ)}
    (he : leadExp n τ ∈ 𝒜) (a : Fin m → EuclideanSpace ℝ 𝒜)
    (fBar : Fin m → MvPolynomial (Fin (n + 1)) ℝ) {x : Fin (n + 1) → ℝ} (hx0 : x 0 ≠ 0)
    (hlin : ∀ i, MvPolynomial.eval x (fBar i) = inner ℝ (a i) (monomialBasisVec 𝒜 x)) :
    List.TFAE
      [ (fun i ↦ MvPolynomial.eval x (fBar i)) = 0,
        Matrix.vecMulVec (fun i ↦ MvPolynomial.eval x (fBar i)) (monomialBasisVec 𝒜 x).ofLp = 0,
        rltConstraintMatrix a *ᵥ (monomialBasisVec 𝒜 x).ofLp = 0,
        liftedMonomialMatrix 𝒜 x ∈ facialSubspace (rltConstraintMatrix a) ] := by
  have hAu : (fun i ↦ MvPolynomial.eval x (fBar i)) =
      rltConstraintMatrix a *ᵥ (monomialBasisVec 𝒜 x).ofLp := by
    ext i
    rw [hlin i, PiLp.inner_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  have hu_ne : monomialBasisVec 𝒜 x ≠ 0 := by
    intro h0
    have he0 : (monomialBasisVec 𝒜 x).ofLp ⟨leadExp n τ, he⟩ = 0 := by rw [h0]; rfl
    rw [monomialBasisVec_apply, evalExp_leadExp] at he0
    exact pow_ne_zero τ hx0 he0
  have hiff := mulVec_eq_zero_iff_outerSelf_mem_facialSubspace (rltConstraintMatrix a) hu_ne
  tfae_have 1 ↔ 3 := by rw [hAu]
  tfae_have 2 ↔ 4 := by
    rw [hAu, liftedMonomialMatrix_def]
    exact hiff.2
  tfae_have 3 ↔ 4 := by
    rw [liftedMonomialMatrix_def]
    exact hiff.1.trans hiff.2
  tfae_finish

/-- Coefficient matrix $G \in \mathbb{R}^{d_g \times \bar{n}_\tau}$ of the Moment-SOS multiplier
polynomials $g(w) [w]_{\tau - \deg(g)}$ in the degree-`τ` monomial basis `[w]_τ`. -/
noncomputable def momentSosCoeffMatrix {n : ℕ} (τ : ℕ) (g : MvPolynomial (Fin n) ℝ) :
    Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) (τ - g.totalDegree))
      (Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ) ℝ :=
  Matrix.of fun γ β ↦ (g * MvPolynomial.monomial γ.1 1).coeff β.1

/-- Definitional formula for `momentSosCoeffMatrix`. -/
theorem momentSosCoeffMatrix_def {n : ℕ} (τ : ℕ) (g : MvPolynomial (Fin n) ℝ) :
    momentSosCoeffMatrix τ g =
      Matrix.of fun γ β ↦ (g * MvPolynomial.monomial γ.1 1).coeff β.1 := by
  dsimp [momentSosCoeffMatrix]

/-- Entry `(γ, β)` of `momentSosCoeffMatrix τ g` is `(g * monomial γ.1 1).coeff β.1`. -/
@[simp] theorem momentSosCoeffMatrix_apply {n : ℕ} (τ : ℕ) (g : MvPolynomial (Fin n) ℝ)
    (γ : Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) (τ - g.totalDegree))
    (β : Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ) :
    momentSosCoeffMatrix τ g γ β = (g * MvPolynomial.monomial γ.1 1).coeff β.1 := by
  dsimp [momentSosCoeffMatrix]

/-- Row count $d_g = \binom{n + \tau - \deg(g)}{\tau - \deg(g)}$ of `momentSosCoeffMatrix τ g`. -/
theorem card_row_momentSosCoeffMatrix (n τ : ℕ) (g : MvPolynomial (Fin n) ℝ) :
    Fintype.card (Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) (τ - g.totalDegree)) =
      (n + (τ - g.totalDegree)).choose (τ - g.totalDegree) := by
  rw [Optimization.SumOfSquares.card_boundedDegreeIndex, Fintype.card_fin,
    Nat.add_comm (τ - g.totalDegree) n, Nat.choose_symm_add]

/-- Vertically stacked Moment-SOS facial matrix $A = [G_1; \dots; G_\ell]$ for a family of
equality constraints `g : Fin l → MvPolynomial (Fin n) ℝ`. -/
noncomputable def momentSosStackedMatrix {n l : ℕ} (τ : ℕ) (g : Fin l → MvPolynomial (Fin n) ℝ) :
    Matrix (Σ i : Fin l, Optimization.SumOfSquares.BoundedDegreeIndex (Fin n)
        (τ - (g i).totalDegree))
      (Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ) ℝ :=
  Matrix.of fun p β ↦ momentSosCoeffMatrix τ (g p.1) p.2 β

/-- Definitional formula for `momentSosStackedMatrix`. -/
theorem momentSosStackedMatrix_def {n l : ℕ} (τ : ℕ) (g : Fin l → MvPolynomial (Fin n) ℝ) :
    momentSosStackedMatrix τ g =
      Matrix.of fun p β ↦ momentSosCoeffMatrix τ (g p.1) p.2 β := by
  dsimp [momentSosStackedMatrix]

/-- Entry `(⟨i, γ⟩, β)` of `momentSosStackedMatrix τ g` equals
`momentSosCoeffMatrix τ (g i) γ β`. -/
@[simp] theorem momentSosStackedMatrix_apply {n l : ℕ} (τ : ℕ)
    (g : Fin l → MvPolynomial (Fin n) ℝ) (i : Fin l)
    (γ : Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) (τ - (g i).totalDegree))
    (β : Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ) :
    momentSosStackedMatrix τ g ⟨i, γ⟩ β = momentSosCoeffMatrix τ (g i) γ β := by
  dsimp [momentSosStackedMatrix]

/-- Multiplying `momentSosCoeffMatrix τ g` (`g.totalDegree ≤ τ`) against `[w]_τ` yields
`eval w g • [w]_{τ - deg(g)}`. -/
theorem momentSosCoeffMatrix_mulVec_monomialVec {n τ : ℕ} {g : MvPolynomial (Fin n) ℝ}
    (hg : g.totalDegree ≤ τ) (w : Fin n → ℝ) :
    momentSosCoeffMatrix τ g *ᵥ Optimization.SumOfSquares.monomialVec τ w =
      MvPolynomial.eval w g •
        Optimization.SumOfSquares.monomialVec (τ - g.totalDegree) w := by
  ext γ
  let p : MvPolynomial (Fin n) ℝ := g * MvPolynomial.monomial γ.1 1
  have hp_deg : p.totalDegree ≤ τ := by
    have hmon : (MvPolynomial.monomial γ.1 (1 : ℝ)).totalDegree ≤ τ - g.totalDegree := by
      refine le_trans (MvPolynomial.totalDegree_monomial_le γ.1 (1 : ℝ)) ?_
      simpa only [Finsupp.degree_apply, Finsupp.sum, id_eq] using γ.2
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  have heval : MvPolynomial.eval w p =
      ∑ β : Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ,
        p.coeff β.1 * Optimization.SumOfSquares.monomialVec τ w β := by
    rw [MvPolynomial.eval_eq']
    let f : (Fin n →₀ ℕ) → ℝ := fun α ↦ p.coeff α * ∏ i : Fin n, w i ^ α i
    have hsub : p.support ⊆
        Finset.univ.image (Subtype.val :
          Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ → (Fin n →₀ ℕ)) := by
      intro α hα
      rw [Finset.mem_image]
      refine ⟨⟨α, ?_⟩, Finset.mem_univ _, rfl⟩
      rw [Finsupp.degree_apply]
      exact le_trans (MvPolynomial.le_totalDegree hα) hp_deg
    calc ∑ α ∈ p.support, f α
        _ = ∑ α ∈ Finset.univ.image (Subtype.val :
              Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ → (Fin n →₀ ℕ)), f α := by
          refine Finset.sum_subset hsub fun α _ hα ↦ ?_
          dsimp [f]
          rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
        _ = ∑ β : Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ, f β.1 :=
          Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h
        _ = ∑ β : Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ,
              p.coeff β.1 * Optimization.SumOfSquares.monomialVec τ w β := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          dsimp [f]
  have hp_val : MvPolynomial.eval w p =
      MvPolynomial.eval w g * Optimization.SumOfSquares.monomialVec (τ - g.totalDegree) w γ := by
    dsimp [p]
    rw [map_mul, Optimization.SumOfSquares.eval_monomial_eq_monomialVec (d := τ - g.totalDegree),
      Optimization.SumOfSquares.monomialVec_apply]
  rw [Matrix.mulVec, dotProduct]
  simpa only [p, momentSosCoeffMatrix_apply, Pi.smul_apply, smul_eq_mul] using
    heval.symm.trans hp_val

/-- Moment-SOS facial identity: for `g.totalDegree ≤ τ`, multiplying `momentSosCoeffMatrix τ g`
against the evaluation moment matrix `[w]_τ [w]_τᵀ` equals
`eval w g • ([w]_{τ - deg(g)} [w]_τᵀ)`, and vanishes if and only if `eval w g = 0`. -/
theorem momentSosCoeffMatrix_mul_momentMatrix_eval {n τ : ℕ} {g : MvPolynomial (Fin n) ℝ}
    (hg : g.totalDegree ≤ τ) (w : Fin n → ℝ) :
    momentSosCoeffMatrix τ g *
        Optimization.SumOfSquares.momentMatrix τ (MvPolynomial.aeval w).toLinearMap =
      MvPolynomial.eval w g •
        Matrix.vecMulVec (Optimization.SumOfSquares.monomialVec (τ - g.totalDegree) w)
          (Optimization.SumOfSquares.monomialVec τ w) ∧
    (momentSosCoeffMatrix τ g *
        Optimization.SumOfSquares.momentMatrix τ (MvPolynomial.aeval w).toLinearMap = 0 ↔
      MvPolynomial.eval w g = 0) := by
  have hmul : momentSosCoeffMatrix τ g *
      Optimization.SumOfSquares.momentMatrix τ (MvPolynomial.aeval w).toLinearMap =
      MvPolynomial.eval w g •
        Matrix.vecMulVec (Optimization.SumOfSquares.monomialVec (τ - g.totalDegree) w)
          (Optimization.SumOfSquares.monomialVec τ w) := by
    rw [Optimization.SumOfSquares.momentMatrix_eval_eq_vecMulVec]
    ext γ α
    have hvec := congrFun (momentSosCoeffMatrix_mulVec_monomialVec hg w) γ
    rw [Matrix.mulVec, dotProduct] at hvec
    calc (momentSosCoeffMatrix τ g *
            Matrix.vecMulVec (Optimization.SumOfSquares.monomialVec τ w)
              (Optimization.SumOfSquares.monomialVec τ w)) γ α
        _ = (∑ β, momentSosCoeffMatrix τ g γ β *
              Optimization.SumOfSquares.monomialVec τ w β) *
            Optimization.SumOfSquares.monomialVec τ w α := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Matrix.vecMulVec_apply, mul_assoc]
        _ = MvPolynomial.eval w g *
              Optimization.SumOfSquares.monomialVec (τ - g.totalDegree) w γ *
            Optimization.SumOfSquares.monomialVec τ w α := by
          rw [hvec]; rfl
        _ = (MvPolynomial.eval w g •
              Matrix.vecMulVec (Optimization.SumOfSquares.monomialVec (τ - g.totalDegree) w)
                (Optimization.SumOfSquares.monomialVec τ w)) γ α := by
          simp [Matrix.vecMulVec_apply, mul_assoc]
  refine ⟨hmul, ?_⟩
  rw [hmul]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, zero_smul]⟩
  let z0 : Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) (τ - g.totalDegree) :=
    ⟨0, by simp⟩
  let zτ : Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ := ⟨0, by simp⟩
  have hentry : (MvPolynomial.eval w g •
      Matrix.vecMulVec (Optimization.SumOfSquares.monomialVec (τ - g.totalDegree) w)
        (Optimization.SumOfSquares.monomialVec τ w)) z0 zτ = 0 := by rw [h0]; rfl
  simpa [z0, zτ, Matrix.vecMulVec_apply, Optimization.SumOfSquares.monomialVec_apply] using hentry

/-- The stacked Moment-SOS constraint `momentSosStackedMatrix τ g * X = 0` holds if and only if
`momentSosCoeffMatrix τ (g i) * X = 0` for every `i`. -/
theorem momentSosStackedMatrix_mul_eq_zero_iff {n l τ : ℕ} (g : Fin l → MvPolynomial (Fin n) ℝ)
    (X : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ)
      (Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) τ) ℝ) :
    momentSosStackedMatrix τ g * X = 0 ↔ ∀ i, momentSosCoeffMatrix τ (g i) * X = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · ext γ α
    have hp : (momentSosStackedMatrix τ g * X) ⟨i, γ⟩ α = 0 := by rw [h]; rfl
    simpa only [Matrix.mul_apply, momentSosStackedMatrix_apply, Matrix.zero_apply] using hp
  · ext ⟨i, γ⟩ α
    have hi : (momentSosCoeffMatrix τ (g i) * X) γ α = 0 := by rw [h i]; rfl
    simpa only [Matrix.mul_apply, momentSosStackedMatrix_apply, Matrix.zero_apply] using hi

/-- Canonical bijection between `Fin (n + 1)` and degree-`1` homogeneous exponents
`HomogExp n 1`, sending `j ↦ Finsupp.single j 1`. -/
noncomputable def finSuccEquivHomogExpOne (n : ℕ) : Fin (n + 1) ≃ HomogExp n 1 :=
  Equiv.ofBijective (fun j : Fin (n + 1) ↦ (⟨Finsupp.single j 1, by simp⟩ : HomogExp n 1))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun j k hjk ↦ by
        have hval := DFunLike.congr_fun (congrArg Subtype.val hjk) j
        simp only [Finsupp.single_apply, ↓reduceIte] at hval
        by_contra hne
        simp [Ne.symm hne] at hval,
       by rw [Fintype.card_fin, card_homogExp, Nat.add_comm, Nat.choose_one_right]⟩)

/-- Applying `finSuccEquivHomogExpOne n` at `j` produces `⟨Finsupp.single j 1, _⟩`. -/
@[simp] theorem finSuccEquivHomogExpOne_apply (n : ℕ) (j : Fin (n + 1)) :
    (finSuccEquivHomogExpOne n j).1 = Finsupp.single j 1 := by
  dsimp [finSuccEquivHomogExpOne]

/-- `finSuccEquivHomogExpOne n 0` equals `leadExp n 1`. -/
@[simp] theorem finSuccEquivHomogExpOne_zero (n : ℕ) :
    finSuccEquivHomogExpOne n 0 = leadExp n 1 := by
  ext j
  rw [finSuccEquivHomogExpOne_apply, leadExp_def]

/-- Degree-`1` RLT constraint matrix $A = [-b \mid a^\top]$ on the full degree-`1` monomial basis
`(Finset.univ : Finset (HomogExp n 1))` for nonnegative quadratic programming. -/
noncomputable def nnqpConstraintMatrix {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    Matrix (Fin m) (Finset.univ : Finset (HomogExp n 1)) ℝ :=
  Matrix.of fun i α ↦ Fin.cases (-b i) (a i) ((finSuccEquivHomogExpOne n).symm α.1)

/-- Definitional formula for `nnqpConstraintMatrix`. -/
theorem nnqpConstraintMatrix_def {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    nnqpConstraintMatrix a b =
      Matrix.of fun i α ↦ Fin.cases (-b i) (a i) ((finSuccEquivHomogExpOne n).symm α.1) := by
  dsimp [nnqpConstraintMatrix]

/-- Block objective matrix $Q^0 = \begin{bmatrix} 0 & c^\top \\ c & Q \end{bmatrix}$ on
`(Finset.univ : Finset (HomogExp n 1))` for a symmetric matrix `Q : Matrix (Fin n) (Fin n) ℝ`
and linear vector `c : Fin n → ℝ`. -/
noncomputable def nnqpObjMatrix {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (c : Fin n → ℝ) : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n 1)) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun α β ↦
      Fin.cases
        (Fin.cases 0 c ((finSuccEquivHomogExpOne n).symm β.1))
        (fun i ↦ Fin.cases (c i) (fun j ↦ Q i j) ((finSuccEquivHomogExpOne n).symm β.1))
        ((finSuccEquivHomogExpOne n).symm α.1))
    (by
      ext α β
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      generalize (finSuccEquivHomogExpOne n).symm α.1 = ja
      generalize (finSuccEquivHomogExpOne n).symm β.1 = jb
      refine Fin.cases ?_ (fun i ↦ ?_) ja <;> refine Fin.cases ?_ (fun j ↦ ?_) jb
      · rfl
      · rfl
      · rfl
      · exact congrFun (congrFun hQ.eq i) j)

/-- Definitional formula for `nnqpObjMatrix`. -/
theorem nnqpObjMatrix_def {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (c : Fin n → ℝ) :
    (nnqpObjMatrix hQ c).toMatrix =
      Matrix.of fun α β ↦
        Fin.cases
          (Fin.cases 0 c ((finSuccEquivHomogExpOne n).symm β.1))
          (fun i ↦ Fin.cases (c i) (fun j ↦ Q i j) ((finSuccEquivHomogExpOne n).symm β.1))
          ((finSuccEquivHomogExpOne n).symm α.1) := by
  dsimp [nnqpObjMatrix]
  exact Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

private theorem evalExp_finSuccEquivHomogExpOne {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    evalExp x (finSuccEquivHomogExpOne n j).1 = x j := by
  rw [finSuccEquivHomogExpOne_apply, evalExp_def, Finset.prod_eq_single j]
  · simp
  · intro k _ hkj
    simp [Ne.symm hkj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- For any feasible point `w ∈ nonnegOrthantSet (Fin n)` of the nonnegative QP satisfying
`a_iᵀ w = b_i` for all `i`, the lifted degree-`1` matrix
`X = liftedMonomialMatrix Finset.univ (Fin.cons 1 w)` satisfies `A u^𝒜(1, w) = 0`, `A X = 0`,
`⟪H⁰, X⟫ = 1`, `X ∈ psdCone _ ∩ nonnegSymmCone _`, and `⟪Q⁰, X⟫ = wᵀ Q w + 2 cᵀ w`. -/
theorem nnqp_liftedMonomialMatrix_feasible_and_obj {n m : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (c : Fin n → ℝ)
    (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) {w : Fin n → ℝ}
    (hw_nonneg : w ∈ nonnegOrthantSet (Fin n))
    (hw_eq : ∀ i : Fin m, dotProduct (a i) w = b i) :
    let 𝒜₁ : Finset (HomogExp n 1) := Finset.univ
    let X := liftedMonomialMatrix 𝒜₁ (Fin.cons 1 w)
    nnqpConstraintMatrix a b *ᵥ (monomialBasisVec 𝒜₁ (Fin.cons 1 w)).ofLp = 0 ∧
      X ∈ facialSubspace (nnqpConstraintMatrix a b) ∧
      inner ℝ (normMatrix 𝒜₁ (Finset.mem_univ (leadExp n 1))) X = 1 ∧
      X ∈ ProperCone.psdCone 𝒜₁ ∧
      X ∈ nonnegSymmCone 𝒜₁ ∧
      inner ℝ (nnqpObjMatrix hQ c) X = dotProduct w (Q *ᵥ w) + 2 * dotProduct c w := by
  let 𝒜₁ : Finset (HomogExp n 1) := Finset.univ
  let e : Fin (n + 1) ≃ 𝒜₁ :=
    { toFun := fun j ↦ ⟨finSuccEquivHomogExpOne n j, Finset.mem_univ _⟩
      invFun := fun α ↦ (finSuccEquivHomogExpOne n).symm α.1
      left_inv := fun j ↦ (finSuccEquivHomogExpOne n).symm_apply_apply j
      right_inv := fun α ↦ Subtype.ext ((finSuccEquivHomogExpOne n).apply_symm_apply α.1) }
  have he_symm : ∀ α : 𝒜₁, (finSuccEquivHomogExpOne n).symm α.1 = e.symm α := fun _ ↦ rfl
  let x : Fin (n + 1) → ℝ := Fin.cons 1 w
  have hx0 : x 0 = 1 := rfl
  have hxs : ∀ i : Fin n, x i.succ = w i := fun _ ↦ rfl
  have heval_e : ∀ j : Fin (n + 1), evalExp x (e j).1.1 = x j := fun j ↦
    evalExp_finSuccEquivHomogExpOne x j
  have hAu : nnqpConstraintMatrix a b *ᵥ (monomialBasisVec 𝒜₁ x).ofLp = 0 := by
    ext i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, ← e.sum_comp]
    simp only [nnqpConstraintMatrix_def, Matrix.of_apply, monomialBasisVec_apply, he_symm,
      Equiv.symm_apply_apply, heval_e]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, hx0, mul_one, Fin.cases_succ, hxs]
    have hdot : ∑ k : Fin n, a i k * w k = b i := hw_eq i
    linarith
  have hAX : liftedMonomialMatrix 𝒜₁ x ∈ facialSubspace (nnqpConstraintMatrix a b) := by
    rw [liftedMonomialMatrix_def, mem_facialSubspace_iff, mul_toMatrix_outerSelf, hAu,
      Matrix.zero_vecMulVec]
  have hnorm : inner ℝ (normMatrix 𝒜₁ (Finset.mem_univ (leadExp n 1)))
      (liftedMonomialMatrix 𝒜₁ x) = 1 := by
    rw [inner_normMatrix_liftedMonomialMatrix]
    simp [hx0]
  have hpsd : liftedMonomialMatrix 𝒜₁ x ∈ ProperCone.psdCone 𝒜₁ :=
    liftedMonomialMatrix_mem_psdCone 𝒜₁ x
  have hnn : liftedMonomialMatrix 𝒜₁ x ∈ nonnegSymmCone 𝒜₁ := by
    rw [mem_nonnegSymmCone_iff]
    intro α β
    rw [toMatrix_liftedMonomialMatrix_apply]
    have hcw : ∀ j : Fin (n + 1), 0 ≤ x j :=
      Fin.cases (by rw [hx0]; exact zero_le_one)
        (fun i ↦ by rw [hxs]; exact mem_nonnegOrthantSet_iff.mp hw_nonneg i)
    have h1 : 0 ≤ evalExp x α.1.1 := by
      rw [evalExp_def]
      exact Finset.prod_nonneg fun j _ ↦ pow_nonneg (hcw j) _
    have h2 : 0 ≤ evalExp x β.1.1 := by
      rw [evalExp_def]
      exact Finset.prod_nonneg fun j _ ↦ pow_nonneg (hcw j) _
    exact mul_nonneg h1 h2
  have hobj : inner ℝ (nnqpObjMatrix hQ c) (liftedMonomialMatrix 𝒜₁ x) =
      dotProduct w (Q *ᵥ w) + 2 * dotProduct c w := by
    rw [Matrix.SymmFrobenius.inner_eq_sum, ← e.sum_comp]
    have hrow : ∀ ja : Fin (n + 1),
        ∑ β : 𝒜₁, (nnqpObjMatrix hQ c).toMatrix (e ja) β *
            (liftedMonomialMatrix 𝒜₁ x).toMatrix (e ja) β =
          ∑ jb : Fin (n + 1), (nnqpObjMatrix hQ c).toMatrix (e ja) (e jb) * (x ja * x jb) := by
      intro ja
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun jb _ ↦ ?_
      rw [toMatrix_liftedMonomialMatrix_apply, heval_e, heval_e]
    rw [Finset.sum_congr rfl fun ja _ ↦ hrow ja, Fin.sum_univ_succ]
    have h0 : ∑ jb : Fin (n + 1), (nnqpObjMatrix hQ c).toMatrix (e 0) (e jb) *
        (x 0 * x jb) = dotProduct c w := by
      rw [Fin.sum_univ_succ]
      simp only [nnqpObjMatrix_def, Matrix.of_apply, he_symm, Equiv.symm_apply_apply,
        Fin.cases_zero, Fin.cases_succ, hx0, hxs, zero_mul, zero_add, one_mul, dotProduct]
    have hs : ∀ i : Fin n,
        ∑ jb : Fin (n + 1), (nnqpObjMatrix hQ c).toMatrix (e i.succ) (e jb) *
          (x i.succ * x jb) =
          c i * w i + w i * (Q *ᵥ w) i := by
      intro i
      rw [Fin.sum_univ_succ]
      simp only [nnqpObjMatrix_def, Matrix.of_apply, he_symm, Equiv.symm_apply_apply,
        Fin.cases_succ, Fin.cases_zero, hx0, hxs, mul_one, Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [h0, hs, Finset.sum_add_distrib]
    simp only [dotProduct]
    ring
  exact ⟨hAu, hAX, hnorm, hpsd, hnn, hobj⟩

/-- Optimal value bound for the nonnegative QP degree-`1` polyhedral-SDP relaxation. -/
theorem nnqp_relaxation_le_infObjVal {n m : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (c : Fin n → ℝ)
    (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    let 𝒜₁ : Finset (HomogExp n 1) := Finset.univ
    infObjVal (fun X ↦ inner ℝ (nnqpObjMatrix hQ c) X)
        {X : Matrix.SymmFrobenius 𝒜₁ |
          inner ℝ (normMatrix 𝒜₁ (Finset.mem_univ (leadExp n 1))) X = 1 ∧
          X ∈ facialSubspace (nnqpConstraintMatrix a b) ∧
          X ∈ ProperCone.psdCone 𝒜₁ ∧ X ∈ nonnegSymmCone 𝒜₁} ≤
      infObjVal (fun w : Fin n → ℝ ↦ dotProduct w (Q *ᵥ w) + 2 * dotProduct c w)
        {w ∈ nonnegOrthantSet (Fin n) | ∀ i : Fin m, dotProduct (a i) w = b i} := by
  refine le_infObjVal_iff.mpr fun w ⟨hw_nn, hw_eq⟩ ↦ ?_
  obtain ⟨_, hAX, hnorm, hpsd, hnn, hobj⟩ :=
    nnqp_liftedMonomialMatrix_feasible_and_obj hQ c a b hw_nn hw_eq
  rw [← hobj, infObjVal_def]
  exact sInf_le ⟨liftedMonomialMatrix Finset.univ (Fin.cons 1 w), ⟨hnorm, hAX, hpsd, hnn⟩, rfl⟩

end Papers.arxiv_2512_06359
