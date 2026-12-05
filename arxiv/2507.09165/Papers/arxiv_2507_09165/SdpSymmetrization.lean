module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Kang, Haoyu Han, Antoine Groudiev, and Heng Yang, "Factorization-free Orthogonal
Projection onto the Positive Semidefinite Cone with Composite Polynomial Filtering",
arXiv:2507.09165 (2025), https://arxiv.org/abs/2507.09165. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SemidefiniteCone

import PaperLib.Analysis.Matrix.RayleighBound

/-!
# Matrix Symmetrization and Primal–Dual Semidefinite Programming

Formalization of Frobenius orthogonal symmetrization and the primal–dual SDP formulation from
`sections/evaluation.tex` (`arXiv:2507.09165`):
1. **Matrix symmetrization**: `symmetrize A = (1 / 2) • (A + Aᵀ)` in `Matrix.SymmFrobenius n`,
   orthogonality of `A - A_sym` against symmetric matrices, Pythagorean identity, best symmetric
   Frobenius approximation, and uniqueness.
2. **Primal–dual SDP operators**: forward linear map `sdpForwardCLM`, adjoint formula, symmetric
   Gram matrix `sdpGramMatrix`, positive definiteness and invertibility under linear independence,
   primal/dual feasibility characterizations, weak duality, and `IsSdpKkt` optimality equivalence.

## Main declarations

`Papers.arxiv_2507_09165.symmetrize`,
`Papers.arxiv_2507_09165.frobenius_norm_sub_toMatrix_sq_eq`,
`Papers.arxiv_2507_09165.frobenius_norm_sub_symmetrize_le`,
`Papers.arxiv_2507_09165.frobenius_norm_sub_toMatrix_eq_iff`,
`Papers.arxiv_2507_09165.sdpForwardLinearMap`, `Papers.arxiv_2507_09165.sdpForwardCLM`,
`Papers.arxiv_2507_09165.sdpGramMatrix`,
`Papers.arxiv_2507_09165.posDef_sdpGramMatrix_of_linearIndependent`,
`Papers.arxiv_2507_09165.isUnit_sdpGramMatrix_of_linearIndependent`,
`Papers.arxiv_2507_09165.sdp_weak_duality`, `Papers.arxiv_2507_09165.IsSdpKkt`,
`Papers.arxiv_2507_09165.isSdpKkt_iff_isPrimalOptimal_and_isDualOptimal_and_eq`.

## Source correspondence

Compiled TeX in `arXiv:2507.09165`:
- `sections/evaluation.tex` line 12: matrix symmetrization `A_sym = (1 / 2) (A + Aᵀ)`.
- `sections/evaluation.tex` (`\label{eq:exp:sdp}`, lines 76–90): primal–dual SDP pair, linear map
  `𝒜` and its adjoint `𝒜*`, linear independence of `{A_i}`, weak duality, and KKT conditions.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2507_09165

open Matrix (SymmFrobenius)
open ProperCone (psdCone mem_psdCone_iff innerDual_psdCone mem_primalFeasible_iff
  mem_dualFeasible_iff inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone weak_duality_of_mem
  isPrimalOptimal_and_isDualOptimal_and_eq_iff)

/-! ### 1. Matrix Symmetrization and Frobenius Orthogonal Projection -/

section Symmetrization

variable {n : Type*}

/-- Symmetric part $A_{\mathrm{sym}} = \frac{1}{2}(A + A^\top)$ of `A : Matrix n n ℝ`, bundled in
`Matrix.SymmFrobenius n`. -/
noncomputable def symmetrize (A : Matrix n n ℝ) : SymmFrobenius n :=
  SymmFrobenius.ofIsSymm ((1 / 2 : ℝ) • (A + Aᵀ)) <| by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]

/-- Definitional unfolding of `symmetrize`. -/
lemma symmetrize_def (A : Matrix n n ℝ) : symmetrize A = SymmFrobenius.ofIsSymm
    ((1 / 2 : ℝ) • (A + Aᵀ))
    (by rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add]; simp [add_comm]) := by
  rfl

/-- Underlying matrix of `symmetrize A`. -/
@[simp, grind =] lemma toMatrix_symmetrize (A : Matrix n n ℝ) :
    (symmetrize A).toMatrix = (1 / 2 : ℝ) • (A + Aᵀ) := by rfl

/-- Symmetrizing an already symmetric matrix recovers it. -/
theorem symmetrize_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (symmetrize A).toMatrix = A := by
  rw [toMatrix_symmetrize, hA.eq, ← two_smul ℝ A, smul_smul]; norm_num

/-- Symmetrizing `X.toMatrix` recovers `X : Matrix.SymmFrobenius n`. -/
@[simp] theorem symmetrize_toMatrix (X : SymmFrobenius n) : symmetrize X.toMatrix = X :=
  SymmFrobenius.toMatrix_injective (symmetrize_of_isSymm X.isSymm_toMatrix)

/-- Symmetrizing the zero matrix yields `0`. -/
@[simp] lemma symmetrize_zero : symmetrize (0 : Matrix n n ℝ) = 0 :=
  SymmFrobenius.toMatrix_injective (by simp)

/-- Symmetrization preserves matrix addition. -/
@[simp] theorem symmetrize_add (A B : Matrix n n ℝ) :
    symmetrize (A + B) = symmetrize A + symmetrize B := SymmFrobenius.toMatrix_injective <| by
  simp only [toMatrix_symmetrize, map_add, Matrix.transpose_add]; module

/-- Symmetrization preserves matrix negation. -/
@[simp] theorem symmetrize_neg (A : Matrix n n ℝ) : symmetrize (-A) = -symmetrize A :=
  SymmFrobenius.toMatrix_injective <| by
    simp only [toMatrix_symmetrize, map_neg, Matrix.transpose_neg]; module

/-- Symmetrization preserves matrix subtraction. -/
@[simp] theorem symmetrize_sub (A B : Matrix n n ℝ) :
    symmetrize (A - B) = symmetrize A - symmetrize B := by
  rw [sub_eq_add_neg, symmetrize_add, symmetrize_neg, ← sub_eq_add_neg]

/-- Symmetrization preserves real scalar multiplication. -/
@[simp] theorem symmetrize_smul (r : ℝ) (A : Matrix n n ℝ) :
    symmetrize (r • A) = r • symmetrize A := SymmFrobenius.toMatrix_injective <| by
  simp only [toMatrix_symmetrize, map_smul, Matrix.transpose_smul]; module

/-- Symmetrization is invariant under matrix transpose. -/
@[simp] theorem symmetrize_transpose (A : Matrix n n ℝ) : symmetrize Aᵀ = symmetrize A :=
  SymmFrobenius.toMatrix_injective (by simp [add_comm])

/-- Symmetrization is idempotent on `Matrix n n ℝ`. -/
theorem symmetrize_idem (A : Matrix n n ℝ) :
    symmetrize (symmetrize A).toMatrix = symmetrize A := symmetrize_toMatrix _

section Projection

variable [Fintype n]

open scoped Matrix.Norms.Frobenius in
/-- Orthogonality of $A - A_{\mathrm{sym}}$ against every `B : Matrix.SymmFrobenius n`. -/
theorem frobenius_inner_sub_symmetrize_eq_zero (A : Matrix n n ℝ) (B : SymmFrobenius n) :
    inner ℝ (A - (symmetrize A).toMatrix) B.toMatrix = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  have hskewM : (A - (symmetrize A).toMatrix)ᵀ = -(A - (symmetrize A).toMatrix) := by
    rw [Matrix.transpose_sub, SymmFrobenius.transpose_toMatrix, toMatrix_symmetrize]; module
  have hskew : ∀ i j,
      (A - (symmetrize A).toMatrix) j i = -(A - (symmetrize A).toMatrix) i j := fun i j ↦
    congrArg (fun M : Matrix n n ℝ ↦ M i j) hskewM
  have hsum : ∑ i : n, ∑ j : n, (A - (symmetrize A).toMatrix) i j * B.toMatrix i j =
      -(∑ i : n, ∑ j : n, (A - (symmetrize A).toMatrix) i j * B.toMatrix i j) := by
    calc ∑ i : n, ∑ j : n, (A - (symmetrize A).toMatrix) i j * B.toMatrix i j
      _ = ∑ j : n, ∑ i : n, (A - (symmetrize A).toMatrix) i j * B.toMatrix i j := Finset.sum_comm
      _ = ∑ i : n, ∑ j : n, (-(A - (symmetrize A).toMatrix) i j) * B.toMatrix i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hskew, B.toMatrix_apply_comm j i]
      _ = -(∑ i : n, ∑ j : n, (A - (symmetrize A).toMatrix) i j * B.toMatrix i j) := by
          simp only [neg_mul, Finset.sum_neg_distrib]
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean identity for Frobenius symmetrization**:
`‖A - B.toMatrix‖ ^ 2 = ‖A - (symmetrize A).toMatrix‖ ^ 2 + ‖(symmetrize A - B).toMatrix‖ ^ 2`. -/
theorem frobenius_norm_sub_toMatrix_sq_eq (A : Matrix n n ℝ) (B : SymmFrobenius n) :
    ‖A - B.toMatrix‖ ^ 2 =
      ‖A - (symmetrize A).toMatrix‖ ^ 2 + ‖(symmetrize A - B).toMatrix‖ ^ 2 := by
  have hsplit : A - B.toMatrix =
      (A - (symmetrize A).toMatrix) + (symmetrize A - B).toMatrix := by rw [map_sub]; abel
  rw [hsplit, norm_add_sq_real, frobenius_inner_sub_symmetrize_eq_zero, mul_zero, add_zero]

open scoped Matrix.Norms.Frobenius in
/-- **Best symmetric Frobenius approximation**: `symmetrize A` minimizes `‖A - B.toMatrix‖`
over `B : Matrix.SymmFrobenius n`. -/
theorem frobenius_norm_sub_symmetrize_le (A : Matrix n n ℝ) (B : SymmFrobenius n) :
    ‖A - (symmetrize A).toMatrix‖ ≤ ‖A - B.toMatrix‖ :=
  le_of_sq_le_sq (by
    linarith [frobenius_norm_sub_toMatrix_sq_eq A B, sq_nonneg ‖(symmetrize A - B).toMatrix‖])
    (norm_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- **Uniqueness of best symmetric Frobenius approximation**:
`‖A - B.toMatrix‖ = ‖A - (symmetrize A).toMatrix‖ ↔ B = symmetrize A`. -/
theorem frobenius_norm_sub_toMatrix_eq_iff (A : Matrix n n ℝ) (B : SymmFrobenius n) :
    ‖A - B.toMatrix‖ = ‖A - (symmetrize A).toMatrix‖ ↔ B = symmetrize A := by
  refine ⟨fun heq ↦ ?_, fun hB ↦ by rw [hB]⟩
  have hpyth := frobenius_norm_sub_toMatrix_sq_eq A B; rw [heq] at hpyth
  have hsq : ‖(symmetrize A - B).toMatrix‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (sub_eq_zero.mp (SymmFrobenius.toMatrix_eq_zero_iff.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))).symm

end Projection

end Symmetrization

/-! ### 2. Primal–Dual Semidefinite Programming Formulation -/

section SdpLinearMap

variable {n ι : Type*} [Fintype n]

/-- Underlying `ℝ`-linear map `SymmFrobenius n →ₗ[ℝ] EuclideanSpace ℝ ι` sending `X` to
`(⟨A i, X⟩_F)_i`. -/
noncomputable def sdpForwardLinearMap (A : ι → SymmFrobenius n) :
    SymmFrobenius n →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun X := WithLp.toLp 2 (fun i ↦ inner ℝ (A i) X)
  map_add' _ _ := by ext i; simp [inner_add_right]
  map_smul' _ _ := by ext i; simp [inner_smul_right]

variable [Fintype ι]

/-- Forward linear operator $\mathcal{A} : \mathbb{S}^n \to \mathbb{R}^\iota$ sending `X` to
`(⟨A i, X⟩_F)_i` in `EuclideanSpace ℝ ι`. -/
noncomputable def sdpForwardCLM (A : ι → SymmFrobenius n) :
    SymmFrobenius n →L[ℝ] EuclideanSpace ℝ ι where
  toLinearMap := sdpForwardLinearMap A
  cont := LinearMap.continuous_of_finiteDimensional (sdpForwardLinearMap A)

/-- Definitional unfolding of `sdpForwardCLM`. -/
lemma sdpForwardCLM_def (A : ι → SymmFrobenius n) :
    ⇑(sdpForwardCLM A) = fun X ↦ WithLp.toLp 2 (fun i ↦ inner ℝ (A i) X) := by rfl

/-- Pointwise evaluation of `sdpForwardCLM`. -/
@[simp, grind =] lemma sdpForwardCLM_apply (A : ι → SymmFrobenius n) (X : SymmFrobenius n) :
    sdpForwardCLM A X = WithLp.toLp 2 (fun i ↦ inner ℝ (A i) X) := by rfl

/-- Explicit adjoint formula `(sdpForwardCLM A).adjoint y = ∑ i, y.ofLp i • A i`. -/
@[simp] theorem adjoint_sdpForwardCLM_apply (A : ι → SymmFrobenius n) (y : EuclideanSpace ℝ ι) :
    (sdpForwardCLM A).adjoint y = ∑ i : ι, y.ofLp i • A i := by
  apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, sdpForwardCLM_apply, PiLp.inner_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_toLp, inner_smul_right, RCLike.inner_apply, conj_trivial, real_inner_comm]

end SdpLinearMap

section SdpGramMatrix

variable {n ι : Type*} [Fintype n]

/-- Gram matrix $G_{ij} = \langle A_i, A_j \rangle_F$ representing $\mathcal{A} \mathcal{A}^*$. -/
noncomputable def sdpGramMatrix (A : ι → SymmFrobenius n) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ inner ℝ (A i) (A j)

/-- Definitional unfolding of `sdpGramMatrix`. -/
lemma sdpGramMatrix_def (A : ι → SymmFrobenius n) :
    sdpGramMatrix A = Matrix.of fun i j ↦ inner ℝ (A i) (A j) := by rfl

/-- Entrywise evaluation of `sdpGramMatrix`. -/
@[simp, grind =] lemma sdpGramMatrix_apply (A : ι → SymmFrobenius n) (i j : ι) :
    sdpGramMatrix A i j = inner ℝ (A i) (A j) := by rfl

/-- `sdpGramMatrix A` is symmetric. -/
theorem isSymm_sdpGramMatrix (A : ι → SymmFrobenius n) : (sdpGramMatrix A).IsSymm := by
  ext i j; simp [real_inner_comm]

/-- `sdpGramMatrix A` is Hermitian. -/
theorem isHermitian_sdpGramMatrix (A : ι → SymmFrobenius n) : (sdpGramMatrix A).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_sdpGramMatrix A)

/-- Quadratic form of `sdpGramMatrix A` equals `‖∑ i, x i • A i‖ ^ 2`. -/
theorem dotProduct_sdpGramMatrix_mulVec [Fintype ι] (A : ι → SymmFrobenius n) (x : ι → ℝ) :
    star x ⬝ᵥ (sdpGramMatrix A *ᵥ x) = ‖∑ i : ι, x i • A i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [star_trivial, dotProduct, Matrix.mulVec, sdpGramMatrix_apply, inner_smul_left,
    RCLike.conj_to_real, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `sdpGramMatrix A` is positive semidefinite for any family `A`. -/
theorem posSemidef_sdpGramMatrix [Finite ι] (A : ι → SymmFrobenius n) :
    (sdpGramMatrix A).PosSemidef := by
  let _ := Fintype.ofFinite ι
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_sdpGramMatrix A) fun x ↦
    (dotProduct_sdpGramMatrix_mulVec A x).symm ▸ sq_nonneg _

/-- Composition identity $\mathcal{A}(\mathcal{A}^* y) = G y$ with $G = \mathrm{sdpGramMatrix}\ A$.
-/
theorem sdpForwardCLM_adjoint_apply [Fintype ι] (A : ι → SymmFrobenius n)
    (y : EuclideanSpace ℝ ι) :
    sdpForwardCLM A ((sdpForwardCLM A).adjoint y) =
      WithLp.toLp 2 (sdpGramMatrix A *ᵥ y.ofLp) := by
  ext i
  rw [sdpForwardCLM_apply, adjoint_sdpForwardCLM_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    inner_sum]
  simp only [Matrix.mulVec, dotProduct, sdpGramMatrix_apply, inner_smul_right, mul_comm]

/-- Linear independence of `{A i}` implies `sdpGramMatrix A` is positive definite. -/
theorem posDef_sdpGramMatrix_of_linearIndependent [Finite ι] {A : ι → SymmFrobenius n}
    (hA : LinearIndependent ℝ A) : (sdpGramMatrix A).PosDef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_sdpGramMatrix A) fun x hx ↦ ?_
  rw [dotProduct_sdpGramMatrix_mulVec]
  exact sq_pos_of_ne_zero fun hzero ↦ hx (funext fun i ↦
    Fintype.linearIndependent_iff.mp hA x (norm_eq_zero.mp hzero) i)

/-- Linear independence of `{A i}` implies `sdpGramMatrix A` is invertible. -/
theorem isUnit_sdpGramMatrix_of_linearIndependent [Fintype ι] [DecidableEq ι]
    {A : ι → SymmFrobenius n} (hA : LinearIndependent ℝ A) : IsUnit (sdpGramMatrix A) :=
  (posDef_sdpGramMatrix_of_linearIndependent hA).isUnit

end SdpGramMatrix

section SdpDualityAndKkt

variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- Characterization of primal SDP feasibility in `ProperCone.psdCone n`. -/
theorem mem_primalFeasible_sdp_iff {A : ι → SymmFrobenius n} {b : EuclideanSpace ℝ ι}
    {X : SymmFrobenius n} :
    X ∈ (psdCone n).primalFeasible (sdpForwardCLM A) b ↔
      X.toMatrix.PosSemidef ∧ ∀ i : ι, inner ℝ (A i) X = b.ofLp i := by
  rw [mem_primalFeasible_iff, mem_psdCone_iff, PiLp.ext_iff]; simp [sdpForwardCLM_apply]

/-- Characterization of dual SDP feasibility via self-duality of `ProperCone.psdCone n`. -/
theorem mem_dualFeasible_sdp_iff {A : ι → SymmFrobenius n} {C : SymmFrobenius n}
    {y : EuclideanSpace ℝ ι} :
    y ∈ (psdCone n).dualFeasible (sdpForwardCLM A) C ↔
      C - (sdpForwardCLM A).adjoint y ∈ psdCone n := by
  rw [mem_dualFeasible_iff, innerDual_psdCone]

/-- Dual SDP feasibility with explicit slack $S \in \mathbb{S}_+^n$ satisfying
$\mathcal{A}^* y + S = C$. -/
theorem mem_dualFeasible_sdp_iff_exists {A : ι → SymmFrobenius n} {C : SymmFrobenius n}
    {y : EuclideanSpace ℝ ι} :
    y ∈ (psdCone n).dualFeasible (sdpForwardCLM A) C ↔
      ∃ S ∈ psdCone n, (sdpForwardCLM A).adjoint y + S = C := by
  rw [mem_dualFeasible_sdp_iff]
  exact ⟨fun hS ↦ ⟨C - (sdpForwardCLM A).adjoint y, hS, add_sub_cancel _ _⟩,
    fun ⟨S, hS, hEq⟩ ↦ by rwa [eq_sub_of_add_eq' hEq] at hS⟩

/-- Exact duality gap identity $\langle C, X \rangle - b^\top y = \langle X, S \rangle$
when $\mathcal{A} X = b$ and $\mathcal{A}^* y + S = C$. -/
theorem sdp_duality_gap_eq {A : ι → SymmFrobenius n} {b : EuclideanSpace ℝ ι}
    {C X S : SymmFrobenius n} {y : EuclideanSpace ℝ ι}
    (hP : sdpForwardCLM A X = b) (hD : (sdpForwardCLM A).adjoint y + S = C) :
    inner ℝ C X - inner ℝ b y = inner ℝ X S := by
  rw [← hP, ← hD, inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm X S,
    real_inner_comm (sdpForwardCLM A X) y]; ring

/-- **Weak SDP duality**: $\langle b, y \rangle \le \langle C, X \rangle$ for primal feasible
$X$ and dual feasible $(y, S)$. -/
theorem sdp_weak_duality {A : ι → SymmFrobenius n} {b : EuclideanSpace ℝ ι}
    {C X S : SymmFrobenius n} {y : EuclideanSpace ℝ ι}
    (hX : X ∈ psdCone n) (hP : sdpForwardCLM A X = b)
    (hS : S ∈ psdCone n) (hD : (sdpForwardCLM A).adjoint y + S = C) :
    inner ℝ b y ≤ inner ℝ C X :=
  weak_duality_of_mem (mem_primalFeasible_iff.mpr ⟨hX, hP⟩)
    (mem_dualFeasible_sdp_iff_exists.mpr ⟨S, hS, hD⟩)

/-- KKT optimality conditions for the primal–dual SDP pair:
$X, S \in \mathbb{S}_+^n$, $\mathcal{A} X = b$, $\mathcal{A}^* y + S = C$, and
$\langle X, S \rangle_F = 0$. -/
def IsSdpKkt (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) : Prop :=
  X ∈ psdCone n ∧ S ∈ psdCone n ∧ sdpForwardCLM A X = b ∧
    (sdpForwardCLM A).adjoint y + S = C ∧ inner ℝ X S = 0

/-- Definitional unfolding of `IsSdpKkt`. -/
lemma isSdpKkt_def (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) :
    IsSdpKkt A b C X y S = (X ∈ psdCone n ∧ S ∈ psdCone n ∧ sdpForwardCLM A X = b ∧
      (sdpForwardCLM A).adjoint y + S = C ∧ inner ℝ X S = 0) := by rfl

/-- Characterization of `IsSdpKkt`. -/
@[simp, grind =] lemma isSdpKkt_iff {A : ι → SymmFrobenius n} {b : EuclideanSpace ℝ ι}
    {C X S : SymmFrobenius n} {y : EuclideanSpace ℝ ι} :
    IsSdpKkt A b C X y S ↔ X ∈ psdCone n ∧ S ∈ psdCone n ∧ sdpForwardCLM A X = b ∧
      (sdpForwardCLM A).adjoint y + S = C ∧ inner ℝ X S = 0 := by exact .rfl

/-- Matrix-product form of `IsSdpKkt` replacing `inner ℝ X S = 0` with
`X.toMatrix * S.toMatrix = 0`. -/
theorem isSdpKkt_iff_mul_eq_zero {A : ι → SymmFrobenius n} {b : EuclideanSpace ℝ ι}
    {C X S : SymmFrobenius n} {y : EuclideanSpace ℝ ι} :
    IsSdpKkt A b C X y S ↔ X ∈ psdCone n ∧ S ∈ psdCone n ∧ sdpForwardCLM A X = b ∧
      (sdpForwardCLM A).adjoint y + S = C ∧ X.toMatrix * S.toMatrix = 0 :=
  ⟨fun ⟨hX, hS, hP, hD, hcs⟩ ↦
      ⟨hX, hS, hP, hD, (inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX hS).mp hcs⟩,
    fun ⟨hX, hS, hP, hD, hmul⟩ ↦
      ⟨hX, hS, hP, hD, (inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX hS).mpr hmul⟩⟩

/-- Equivalence of `IsSdpKkt` with conic primal optimality, dual optimality, and zero duality gap
`primalOptVal = dualOptVal`. -/
theorem isSdpKkt_iff_isPrimalOptimal_and_isDualOptimal_and_eq
    {A : ι → SymmFrobenius n} {b : EuclideanSpace ℝ ι}
    {C X S : SymmFrobenius n} {y : EuclideanSpace ℝ ι} :
    IsSdpKkt A b C X y S ↔
      ((psdCone n).IsPrimalOptimal (sdpForwardCLM A) b C X ∧
        (psdCone n).IsDualOptimal (sdpForwardCLM A) b C y ∧
        (psdCone n).primalOptVal (sdpForwardCLM A) b C =
          (psdCone n).dualOptVal (sdpForwardCLM A) b C) ∧
        S = C - (sdpForwardCLM A).adjoint y := by
  rw [isPrimalOptimal_and_isDualOptimal_and_eq_iff, isSdpKkt_iff, mem_primalFeasible_iff,
    mem_dualFeasible_sdp_iff]
  refine ⟨fun ⟨hX, hS, hP, hD, hcs⟩ ↦ ?_, fun ⟨⟨⟨hX, hP⟩, hS, hcs⟩, hEq⟩ ↦ ?_⟩
  · have hEq := eq_sub_of_add_eq' hD; subst hEq; exact ⟨⟨⟨hX, hP⟩, hS, hcs⟩, rfl⟩
  · subst hEq; exact ⟨hX, hS, hP, add_sub_cancel _ _, hcs⟩

/-- Existential-slack version of conic optimality equivalence for `IsSdpKkt`. -/
theorem exists_slack_isSdpKkt_iff {A : ι → SymmFrobenius n} {b : EuclideanSpace ℝ ι}
    {C X : SymmFrobenius n} {y : EuclideanSpace ℝ ι} :
    (∃ S : SymmFrobenius n, IsSdpKkt A b C X y S) ↔
      (psdCone n).IsPrimalOptimal (sdpForwardCLM A) b C X ∧
        (psdCone n).IsDualOptimal (sdpForwardCLM A) b C y ∧
        (psdCone n).primalOptVal (sdpForwardCLM A) b C =
          (psdCone n).dualOptVal (sdpForwardCLM A) b C := by
  simp only [isSdpKkt_iff_isPrimalOptimal_and_isDualOptimal_and_eq, exists_eq_right]

end SdpDualityAndKkt

end Papers.arxiv_2507_09165
