module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "New Quantum Algorithm For
   Solving Linear System of Equations", arXiv:2502.13630, https://arxiv.org/abs/2502.13630.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Block Encoding Unitary Preliminaries (Section 2)

Formalization of the Section 2 linear-system Hermitian embedding and unitary block-encoding
framework from Nhat A. Nghiem, *New Quantum Algorithm For Solving Linear System of Equations*
(`arXiv:2502.13630`, Section 2, lines 92–198).

## Main definitions

- `Papers.arxiv_2502_13630.hermitianEmbedding`: Hermitian dilation `[[0, A], [Aᴴ, 0]]`
  (Section 2, lines 97–113).
- `Papers.arxiv_2502_13630.topLeftBlock`, `IsBlockEncoding`, `IsApproxBlockEncoding`:
  exact and `ε`-approximate unitary block encodings (Definition 1, `def: blockencode`).

## Main results

- `hermitianEmbedding_isHermitian`, `hermitianEmbedding_mulVec_iff`, `hermitianEmbedding_mul_inv`:
  soundness of the Hermitian embedding trick.
- `isBlockEncoding_self`, `isBlockEncoding_pad`, `isBlockEncoding_one`, `blockEncoding_action`:
  corollaries below Definition 1 and Equation (`eqn: action`).
- `densityMatrix_blockEncoding`: exact unitary block encoding of `ρ = Tr_A |Φ⟩⟨Φ|`
  (Lemma 1, `lemma: improveddme`, Gilyén et al. 2019 Lemma 45).
- `isBlockEncoding_product`, `isApproxBlockEncoding_product`: product of block encodings
  (Lemma 2, `lemma: product`).
- `isBlockEncoding_kronecker`, `isBlockEncoding_finTensor`: tensor product of block encodings
  (Lemma 3, `lemma: tensorproduct`, Camps & Van Beeumen 2020).
- `sparseMatrix_blockEncoding`: exact unitary block encoding of `A / s` for `s`-sparse `A`
  (Lemma 4, `lemma: As`).
- `lcu_blockEncoding`, `lcu_signed_blockEncoding`: linear combination of block encodings
  (Lemma 5, `lemma: sumencoding`).
- `scale_blockEncoding`: scaling a block encoding by `1 / p` for `1 ≤ p`
  (Lemma 6, `lemma: scale`).
-/

public section

open scoped Matrix ComplexOrder Kronecker BigOperators

namespace Papers.arxiv_2502_13630

/-! ### Auxiliary Unitary Helpers -/

private theorem reindex_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Matrix.reindex e e U ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext i j
  have h := congrFun (congrFun hU (e.symm i)) (e.symm j)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.one_apply] at h ⊢
  have hsum : (∑ j_1 : κ, U (e.symm i) (e.symm j_1) * star (U (e.symm j) (e.symm j_1))) =
      ∑ j_1 : ι, U (e.symm i) j_1 * star (U (e.symm j) j_1) :=
    Fintype.sum_equiv e.symm _ _ fun _ => rfl
  rw [hsum, h]
  simp [e.symm.injective.eq_iff]

/-! ### Hermitian Embedding (Section 2, lines 97–113) -/

section HermitianEmbedding

variable {m n R : Type*}

/-- The Hermitian embedding `A' = [[0, A], [Aᴴ, 0]]` reducing a general linear system `A x = b`
to a Hermitian linear system (Section 2, lines 97–113). -/
@[expose] def hermitianEmbedding [Zero R] [Star R] (A : Matrix m n R) :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks 0 A Aᴴ 0

/-- The Hermitian embedding `A'` is always Hermitian. -/
theorem hermitianEmbedding_isHermitian [AddMonoid R] [StarAddMonoid R] (A : Matrix m n R) :
    (hermitianEmbedding A).IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [hermitianEmbedding, Matrix.conjTranspose_apply]

/-- Applying `hermitianEmbedding A` to `(0, x)` yields `(A *ᵥ x, 0)`. -/
theorem hermitianEmbedding_mulVec_zero_left [Fintype m] [Fintype n] [NonUnitalNonAssocSemiring R]
    [Star R] (A : Matrix m n R) (x : n → R) :
    hermitianEmbedding A *ᵥ Sum.elim (0 : m → R) x = Sum.elim (A *ᵥ x) (0 : n → R) := by
  ext i
  cases i with
  | inl i =>
    simp [hermitianEmbedding, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  | inr j =>
    simp [hermitianEmbedding, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Solving `hermitianEmbedding A *ᵥ (0, x) = (b, 0)` is equivalent to solving `A *ᵥ x = b`. -/
theorem hermitianEmbedding_mulVec_iff [Fintype m] [Fintype n] [NonUnitalNonAssocSemiring R]
    [Star R] (A : Matrix m n R) (x : n → R) (b : m → R) :
    hermitianEmbedding A *ᵥ Sum.elim (0 : m → R) x = Sum.elim b (0 : n → R) ↔ A *ᵥ x = b := by
  rw [hermitianEmbedding_mulVec_zero_left]
  constructor
  · intro h
    ext i
    simpa using congrFun h (Sum.inl i)
  · intro h
    rw [h]

/-- If a square matrix `A` is invertible, then its Hermitian embedding is also invertible, with
explicit inverse `[[0, (A⁻¹)ᴴ], [A⁻¹, 0]]`. -/
theorem hermitianEmbedding_mul_inv [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]
    {A : Matrix n n R} (hA : IsUnit A.det) :
    hermitianEmbedding A * Matrix.fromBlocks 0 A⁻¹ᴴ A⁻¹ 0 = 1 := by
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hmul' : Aᴴ * A⁻¹ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul A hA, Matrix.conjTranspose_one]
  unfold hermitianEmbedding
  rw [Matrix.fromBlocks_multiply]
  simp [hmul, hmul', Matrix.fromBlocks_one]

end HermitianEmbedding

/-! ### Definition 1: Exact and Approximate Block Encoding Unitary -/

section BlockEncodingDefs

variable {α β n : Type*}

/-- Extracts the `(a₀, ·) × (a₀, ·)` top-left block `(⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I)` of an operator
`U` acting on ancilla register `α` and system register `n`. -/
@[expose] def topLeftBlock (a₀ : α) (U : Matrix (α × n) (α × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => U (a₀, i) (a₀, j)

@[simp]
theorem topLeftBlock_apply (a₀ : α) (U : Matrix (α × n) (α × n) ℂ) (i j : n) :
    topLeftBlock a₀ U i j = U (a₀, i) (a₀, j) :=
  rfl

/-- Exact unitary block encoding of `A` with ancilla register `α` and distinguished ancilla
state `a₀` (Definition 1, `def: blockencode`). -/
@[expose] def IsBlockEncoding [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n]
    (a₀ : α) (U : Matrix (α × n) (α × n) ℂ) (A : Matrix n n ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (α × n) ℂ ∧ topLeftBlock a₀ U = A

/-- `ε`-approximate unitary block encoding of `A` in spectral/operator norm
(Definition 1, `def: blockencode`). -/
@[expose] def IsApproxBlockEncoding [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n]
    (a₀ : α) (ε : ℝ) (U : Matrix (α × n) (α × n) ℂ) (A : Matrix n n ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (α × n) ℂ ∧
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (topLeftBlock a₀ U - A)‖ ≤ ε

/-- Every exact block encoding is an `ε`-approximate block encoding for any `0 ≤ ε`. -/
theorem IsBlockEncoding.isApproxBlockEncoding [Fintype α] [DecidableEq α] [Fintype n]
    [DecidableEq n] {a₀ : α} {U : Matrix (α × n) (α × n) ℂ} {A : Matrix n n ℂ}
    (hU : IsBlockEncoding a₀ U A) {ε : ℝ} (hε : 0 ≤ ε) :
    IsApproxBlockEncoding a₀ ε U A := by
  refine ⟨hU.1, ?_⟩
  rw [hU.2, sub_self, map_zero, norm_zero]
  exact hε

/-- Auxiliary ket embedding `|a₀⟩ ⊗ φ` into `EuclideanSpace ℂ (α × n)`. -/
@[expose] noncomputable def ketTensor [DecidableEq α] (a₀ : α) (φ : EuclideanSpace ℂ n) :
    EuclideanSpace ℂ (α × n) :=
  WithLp.toLp 2 fun p => if p.1 = a₀ then φ.ofLp p.2 else 0

@[simp]
theorem ketTensor_apply [DecidableEq α] (a₀ : α) (φ : EuclideanSpace ℂ n) (a : α) (i : n) :
    (ketTensor a₀ φ).ofLp (a, i) = if a = a₀ then φ.ofLp i else 0 :=
  rfl

/-- `ketTensor a₀` preserves the Euclidean norm. -/
theorem norm_ketTensor [Fintype α] [DecidableEq α] [Fintype n] (a₀ : α)
    (φ : EuclideanSpace ℂ n) : ‖ketTensor a₀ φ‖ = ‖φ‖ := by
  have hsq : ‖ketTensor a₀ φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, ketTensor_apply]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro a _ ha
      simp [ha]
    · intro h
      exact (h (Finset.mem_univ a₀)).elim
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- A unitary matrix preserves the Euclidean norm of vectors under `Matrix.toEuclideanCLM`. -/
private theorem norm_toEuclideanCLM_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U x‖ = ‖x‖ := by
  have hinner :
      inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U x)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U x) = inner ℂ x x := by
    have h1 : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').1 hU
    calc
      inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U x)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U x)
          = inner ℂ x
              (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Uᴴ
                (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U x)) := by
              have hadj : ContinuousLinearMap.adjoint
                  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U) =
                  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Uᴴ := by
                rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
                rfl
              rw [← hadj, ContinuousLinearMap.adjoint_inner_right]
      _ = inner ℂ x (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Uᴴ * U) x) := by
            rw [map_mul]
            rfl
      _ = inner ℂ x x := by rw [h1, map_one]; rfl
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    exact_mod_cast hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- The top-left block of any unitary has operator norm at most `1`. -/
theorem norm_topLeftBlock_le_one [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n]
    {U : Matrix (α × n) (α × n) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × n) ℂ) (a₀ : α) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (topLeftBlock a₀ U)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hle : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (topLeftBlock a₀ U) x‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := α × n) (𝕜 := ℂ) U (ketTensor a₀ x)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hterm :
        ∑ i : n, ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (topLeftBlock a₀ U) x).ofLp i‖ ^ 2 =
        ∑ i : n, ‖(Matrix.toEuclideanCLM (n := α × n) (𝕜 := ℂ) U
          (ketTensor a₀ x)).ofLp (a₀, i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        topLeftBlock_apply, ketTensor_apply]
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha
        simp [ha]
      · intro h
        exact (h (Finset.mem_univ a₀)).elim
    rw [hterm]
    exact Finset.single_le_sum (f := fun a => ∑ i : n,
      ‖(Matrix.toEuclideanCLM (n := α × n) (𝕜 := ℂ) U (ketTensor a₀ x)).ofLp (a, i)‖ ^ 2)
      (fun a _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ a₀)
  rw [norm_toEuclideanCLM_unitary hU, norm_ketTensor] at hle
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hle

/-- Every exactly block-encoded matrix has operator norm at most `1`. -/
theorem IsBlockEncoding.norm_le_one [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n]
    {a₀ : α} {U : Matrix (α × n) (α × n) ℂ} {A : Matrix n n ℂ}
    (hU : IsBlockEncoding a₀ U A) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖ ≤ 1 := by
  rw [← hU.2]
  exact norm_topLeftBlock_le_one hU.1 a₀

/-- Taking conjugate transpose of a block encoding yields a block encoding of `Aᴴ`. -/
theorem IsBlockEncoding.conjTranspose [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n]
    {a₀ : α} {U : Matrix (α × n) (α × n) ℂ} {A : Matrix n n ℂ}
    (hU : IsBlockEncoding a₀ U A) :
    IsBlockEncoding a₀ Uᴴ Aᴴ := by
  refine ⟨Unitary.star_mem hU.1, ?_⟩
  ext i j
  have h := congrFun (congrFun hU.2 j) i
  simpa [topLeftBlock_apply, Matrix.conjTranspose_apply] using congrArg star h

/-- Taking conjugate transpose preserves `ε`-approximate block encoding. -/
theorem IsApproxBlockEncoding.conjTranspose [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n]
    {a₀ : α} {ε : ℝ} {U : Matrix (α × n) (α × n) ℂ} {A : Matrix n n ℂ}
    (hU : IsApproxBlockEncoding a₀ ε U A) :
    IsApproxBlockEncoding a₀ ε Uᴴ Aᴴ := by
  refine ⟨Unitary.star_mem hU.1, ?_⟩
  have hblock : topLeftBlock a₀ Uᴴ - Aᴴ = (topLeftBlock a₀ U - A)ᴴ := by
    ext i j
    simp [topLeftBlock_apply, Matrix.conjTranspose_apply]
  rw [hblock]
  have hstar : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (topLeftBlock a₀ U - A)ᴴ‖ =
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (topLeftBlock a₀ U - A)‖ := by
    have : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (topLeftBlock a₀ U - A)ᴴ =
        star (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (topLeftBlock a₀ U - A)) := by
      rw [← map_star]
      rfl
    rw [this, norm_star]
  rw [hstar]
  exact hU.2

/-! ### Corollaries below Definition 1 and Equation (`eqn: action`) -/

/-- Corollary 1 below Definition 1: any unitary matrix `U` block-encodes itself on a trivial
1-dimensional ancilla register `Unit`. -/
theorem isBlockEncoding_self [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    IsBlockEncoding () (Matrix.reindex (Equiv.punitProd n).symm (Equiv.punitProd n).symm U) U := by
  refine ⟨reindex_mem_unitaryGroup (Equiv.punitProd n).symm hU, ?_⟩
  ext i j
  simp [topLeftBlock_apply]

/-- Corollary 2 below Definition 1: adding an ancilla register `β` via `I_β ⊗ U` preserves
exact block encoding. -/
theorem isBlockEncoding_pad [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype n] [DecidableEq n] {a₀ : α} (b₀ : β) {U : Matrix (α × n) (α × n) ℂ}
    {A : Matrix n n ℂ} (hU : IsBlockEncoding a₀ U A) :
    IsBlockEncoding (b₀, a₀)
      (Matrix.reindex (Equiv.prodAssoc β α n).symm (Equiv.prodAssoc β α n).symm
        ((1 : Matrix β β ℂ) ⊗ₖ U)) A := by
  refine ⟨reindex_mem_unitaryGroup (Equiv.prodAssoc β α n).symm
    (Matrix.kronecker_mem_unitary (one_mem _) hU.1), ?_⟩
  ext i j
  have h := congrFun (congrFun hU.2 i) j
  simpa [topLeftBlock_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] using h

/-- Pauli `Z` matrix `diag(1, -1)` on `Fin 2`. -/
@[expose] def pauliZMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -1]

/-- Corollary 3 below Definition 1: `σ_z ⊗ I_n` is an exact unitary block encoding of `I_n`. -/
theorem isBlockEncoding_one [Fintype n] [DecidableEq n] :
    IsBlockEncoding (0 : Fin 2) (pauliZMatrix ⊗ₖ (1 : Matrix n n ℂ)) (1 : Matrix n n ℂ) := by
  have hZ : pauliZMatrix ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliZMatrix, Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply]
  refine ⟨Matrix.kronecker_mem_unitary hZ (one_mem _), ?_⟩
  ext i j
  simp [topLeftBlock_apply, pauliZMatrix, Matrix.kroneckerMap_apply]

/-- Equation (`eqn: action`, lines 159–164): applying a block encoding `U` of `A` to `|a₀⟩ ⊗ |φ⟩`
produces `|a₀⟩ ⊗ (A |φ⟩) + |Garbage⟩`, where `|Garbage⟩` vanishes on the `a₀` ancilla slice and
is orthogonal to `|a₀⟩ ⊗ (A |φ⟩)`. -/
theorem blockEncoding_action [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n]
    {a₀ : α} {U : Matrix (α × n) (α × n) ℂ} {A : Matrix n n ℂ}
    (hU : IsBlockEncoding a₀ U A) (φ : EuclideanSpace ℂ n) :
    ∃ garbage : EuclideanSpace ℂ (α × n),
      Matrix.toEuclideanCLM (n := α × n) (𝕜 := ℂ) U (ketTensor a₀ φ) =
        ketTensor a₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A φ) + garbage ∧
      (∀ i : n, garbage.ofLp (a₀, i) = 0) ∧
      inner ℂ garbage (ketTensor a₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A φ)) = 0 := by
  let out := Matrix.toEuclideanCLM (n := α × n) (𝕜 := ℂ) U (ketTensor a₀ φ)
  let sig := ketTensor a₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A φ)
  have hEntry : ∀ i : n, out.ofLp (a₀, i) = sig.ofLp (a₀, i) := by
    intro i
    simp only [out, sig, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, ketTensor_apply, ↓reduceIte]
    rw [Finset.sum_eq_single a₀]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h := congrFun (congrFun hU.2 i) j
      simp only [topLeftBlock_apply] at h
      simp [h]
    · intro a _ ha
      simp [ha]
    · intro h
      exact (h (Finset.mem_univ a₀)).elim
  refine ⟨out - sig, by abel, ?_, ?_⟩
  · intro i
    simp [hEntry i]
  · rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => ?_
    by_cases ha : a = a₀
    · subst ha
      simp [hEntry i]
    · simp [sig, ketTensor_apply, ha]

end BlockEncodingDefs

/-! ### Lemma 1: Block Encoding of Reduced Density Operator (Gilyén et al. Lemma 45) -/

section Lemma1

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The swap unitary on `(α × β) × β` exchanging the two `β` registers. -/
@[expose] def swapRightMatrix : Matrix ((α × β) × β) ((α × β) × β) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 ∧ p.1.2 = q.2 ∧ p.2 = q.1.2 then 1 else 0

private theorem swapRightMatrix_mem_unitaryGroup :
    (swapRightMatrix (α := α) (β := β)) ∈ Matrix.unitaryGroup ((α × β) × β) ℂ := by
  let e : ((α × β) × β) ≃ ((α × β) × β) :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hEq : swapRightMatrix (α := α) (β := β) =
      Matrix.reindex e (Equiv.refl _) (1 : Matrix ((α × β) × β) ((α × β) × β) ℂ) := by
    ext ⟨⟨a, b₁⟩, b₂⟩ ⟨⟨a', b'₁⟩, b'₂⟩
    simp only [swapRightMatrix, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.one_apply, e, Equiv.coe_fn_symm_mk]
    have hiff : (a = a' ∧ b₁ = b'₂ ∧ b₂ = b'₁) ↔ ((a, b₂), b₁) = ((a', b'₁), b'₂) := by
      constructor
      · rintro ⟨rfl, rfl, rfl⟩; rfl
      · intro h
        exact ⟨congrArg (fun x => x.1.1) h, congrArg Prod.snd h, congrArg (fun x => x.1.2) h⟩
    simp [hiff]
  rw [hEq, Matrix.mem_unitaryGroup_iff]
  ext p q
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.refl_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm p)]
  · simp [e.symm.injective.eq_iff, eq_comm]
  · intro r _ hr
    simp [Ne.symm hr]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- **Lemma 1** (`lemma: improveddme`, lines 166–169, Gilyén et al. 2019 Lemma 45):
Given a unitary `U` preparing `|Φ⟩ = U (|a₀⟩_A ⊗ |b₀⟩_B)` and the reduced density operator
`ρ = Tr_A |Φ⟩⟨Φ|` (via `Cslib.Quantum.partialTraceLeft` and `Cslib.Quantum.pureState`),
`(Uᴴ ⊗ I_B) (I_A ⊗ SWAP_{B,B'}) (U ⊗ I_B)` is an exact unitary block encoding of `ρ`. -/
theorem densityMatrix_blockEncoding (a₀ : α) (b₀ : β)
    {U : Matrix (α × β) (α × β) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × β) ℂ) :
    let Φ : EuclideanSpace ℂ (α × β) :=
      Matrix.toEuclideanCLM (n := α × β) (𝕜 := ℂ) U
        (WithLp.toLp 2 (Pi.single (a₀, b₀) (1 : ℂ)))
    let ρ : Matrix β β ℂ := Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ)
    IsBlockEncoding (a₀, b₀)
      ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * swapRightMatrix * (U ⊗ₖ (1 : Matrix β β ℂ))) ρ := by
  intro Φ ρ
  have hU1 : U ⊗ₖ (1 : Matrix β β ℂ) ∈ Matrix.unitaryGroup ((α × β) × β) ℂ :=
    Matrix.kronecker_mem_unitary hU (one_mem _)
  have hUh1 : Uᴴ ⊗ₖ (1 : Matrix β β ℂ) ∈ Matrix.unitaryGroup ((α × β) × β) ℂ :=
    Matrix.kronecker_mem_unitary (Unitary.star_mem hU) (one_mem _)
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ hUh1 swapRightMatrix_mem_unitaryGroup) hU1, ?_⟩
  ext i j
  have hΦ : ∀ a b, Φ.ofLp (a, b) = U (a, b) (a₀, b₀) := by
    intro a b
    simp [Φ]
  have hmid : ∀ (a : α) (b₁ b₂ : β),
      ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * swapRightMatrix (α := α) (β := β))
          ((a₀, b₀), i) ((a, b₁), b₂) =
        star (U (a, b₂) (a₀, b₀)) * (if i = b₁ then 1 else 0) := by
    intro a b₁ b₂
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, swapRightMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_eq_single i]
        · by_cases hi : i = b₁
          · subst hi; simp
          · simp [hi]
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k _ hk
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk
      refine Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun r₂ _ => ?_
      simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [topLeftBlock_apply, ρ, Cslib.Quantum.partialTraceLeft_apply,
    Cslib.Quantum.pureState_apply, hΦ]
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, hmid, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro b₂ _ hb₂; simp [hb₂]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro b₁ _ hb₁
    refine Finset.sum_eq_zero fun b₂ _ => ?_
    simp [Ne.symm hb₁]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Special case of Lemma 1 for a pure state `|b⟩ = U_b |b₀⟩`: exact unitary block encoding of
`|b⟩⟨b| = Cslib.Quantum.pureState |b⟩` (used in Section 3 (1)). -/
theorem pureState_blockEncoding (b₀ : β) {U : Matrix β β ℂ}
    (hU : U ∈ Matrix.unitaryGroup β ℂ) :
    let b : EuclideanSpace ℂ β :=
      Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ) U (WithLp.toLp 2 (Pi.single b₀ (1 : ℂ)))
    ∃ W : Matrix ((Unit × β) × β) ((Unit × β) × β) ℂ,
      IsBlockEncoding ((), b₀) W (Cslib.Quantum.pureState b) := by
  intro b
  let U' : Matrix (Unit × β) (Unit × β) ℂ :=
    Matrix.reindex (Equiv.punitProd β).symm (Equiv.punitProd β).symm U
  have hU' : U' ∈ Matrix.unitaryGroup (Unit × β) ℂ := (isBlockEncoding_self hU).1
  have hDM := densityMatrix_blockEncoding () b₀ hU'
  refine ⟨_, hDM.1, ?_⟩
  rw [hDM.2]
  ext i j
  simp only [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.pureState_apply,
    Fintype.sum_unique, PUnit.default_eq_unit]
  have hEq : ∀ k : β,
      (Matrix.toEuclideanCLM (n := Unit × β) (𝕜 := ℂ) U'
        (WithLp.toLp 2 (Pi.single ((), b₀) (1 : ℂ)))).ofLp ((), k) = b.ofLp k := by
    intro k
    simp [b, U']
  rw [hEq i, hEq j]

end Lemma1

/-! ### Lemma 2: Block Encoding of Product of Two Matrices -/

section Lemma2

variable {α₁ α₂ n : Type*} [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
  [Fintype n]

/-- Embeds `U₁` on `(α₁ × n)` into `((α₁ × α₂) × n)` acting as identity on `α₂`. -/
@[expose] def embedLeftAncilla (U₁ : Matrix (α₁ × n) (α₁ × n) ℂ) :
    Matrix ((α₁ × α₂) × n) ((α₁ × α₂) × n) ℂ :=
  Matrix.of fun p q => if p.1.2 = q.1.2 then U₁ (p.1.1, p.2) (q.1.1, q.2) else 0

/-- Embeds `U₂` on `(α₂ × n)` into `((α₁ × α₂) × n)` acting as identity on `α₁`. -/
@[expose] def embedRightAncilla (U₂ : Matrix (α₂ × n) (α₂ × n) ℂ) :
    Matrix ((α₁ × α₂) × n) ((α₁ × α₂) × n) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then U₂ (p.1.2, p.2) (q.1.2, q.2) else 0

/-- Combined product block encoding unitary on ancilla space `α₁ × α₂` (Lemma 2). -/
@[expose] def productBlockEncoding (U₁ : Matrix (α₁ × n) (α₁ × n) ℂ)
    (U₂ : Matrix (α₂ × n) (α₂ × n) ℂ) : Matrix ((α₁ × α₂) × n) ((α₁ × α₂) × n) ℂ :=
  embedLeftAncilla U₁ * embedRightAncilla U₂

private theorem embedLeftAncilla_mem_unitaryGroup [DecidableEq n]
    {U₁ : Matrix (α₁ × n) (α₁ × n) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (α₁ × n) ℂ) :
    embedLeftAncilla (α₂ := α₂) U₁ ∈ Matrix.unitaryGroup ((α₁ × α₂) × n) ℂ := by
  let e : (α₂ × (α₁ × n)) ≃ ((α₁ × α₂) × n) :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun q => (q.1.2, (q.1.1, q.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hEq : embedLeftAncilla (α₂ := α₂) U₁ =
      Matrix.reindex e e ((1 : Matrix α₂ α₂ ℂ) ⊗ₖ U₁) := by
    ext ⟨⟨a₁, a₂⟩, i⟩ ⟨⟨a'₁, a'₂⟩, j⟩
    simp [embedLeftAncilla, e, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [hEq]
  exact reindex_mem_unitaryGroup e (Matrix.kronecker_mem_unitary (one_mem _) hU₁)

private theorem embedRightAncilla_mem_unitaryGroup [DecidableEq n]
    {U₂ : Matrix (α₂ × n) (α₂ × n) ℂ}
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (α₂ × n) ℂ) :
    embedRightAncilla (α₁ := α₁) U₂ ∈ Matrix.unitaryGroup ((α₁ × α₂) × n) ℂ := by
  have hEq : embedRightAncilla (α₁ := α₁) U₂ =
      Matrix.reindex (Equiv.prodAssoc α₁ α₂ n).symm (Equiv.prodAssoc α₁ α₂ n).symm
        ((1 : Matrix α₁ α₁ ℂ) ⊗ₖ U₂) := by
    ext ⟨⟨a₁, a₂⟩, i⟩ ⟨⟨a'₁, a'₂⟩, j⟩
    simp [embedRightAncilla, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [hEq]
  exact reindex_mem_unitaryGroup (Equiv.prodAssoc α₁ α₂ n).symm
    (Matrix.kronecker_mem_unitary (one_mem _) hU₂)

/-- Top-left block of `productBlockEncoding U₁ U₂` equals the product of the top-left blocks. -/
theorem topLeftBlock_productBlockEncoding (a₁ : α₁) (a₂ : α₂)
    (U₁ : Matrix (α₁ × n) (α₁ × n) ℂ) (U₂ : Matrix (α₂ × n) (α₂ × n) ℂ) :
    topLeftBlock (a₁, a₂) (productBlockEncoding U₁ U₂) =
      topLeftBlock a₁ U₁ * topLeftBlock a₂ U₂ := by
  ext i j
  simp only [topLeftBlock_apply, productBlockEncoding, Matrix.mul_apply, embedLeftAncilla,
    embedRightAncilla, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single a₂]
    · simp
    · intro k₂ _ hk₂
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [Ne.symm hk₂]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k₁ _ hk₁
    refine Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun l _ => ?_
    simp [hk₁]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Lemma 2** (`lemma: product`, lines 173–176): exact unitary block encoding of the product
`A₁ * A₂` on the combined ancilla space `α₁ × α₂`. -/
theorem isBlockEncoding_product [DecidableEq n] {a₁ : α₁} {a₂ : α₂}
    {U₁ : Matrix (α₁ × n) (α₁ × n) ℂ} {U₂ : Matrix (α₂ × n) (α₂ × n) ℂ}
    {A₁ A₂ : Matrix n n ℂ}
    (hU₁ : IsBlockEncoding a₁ U₁ A₁) (hU₂ : IsBlockEncoding a₂ U₂ A₂) :
    IsBlockEncoding (a₁, a₂) (productBlockEncoding U₁ U₂) (A₁ * A₂) := by
  refine ⟨Submonoid.mul_mem _ (embedLeftAncilla_mem_unitaryGroup hU₁.1)
    (embedRightAncilla_mem_unitaryGroup hU₂.1), ?_⟩
  rw [topLeftBlock_productBlockEncoding, hU₁.2, hU₂.2]

/-- Approximate version of Lemma 2: if `U₁` is an `ε₁`-approximate block encoding of `A₁`, `U₂`
is an `ε₂`-approximate block encoding of `A₂`, and `‖A₂‖ ≤ 1`, then `productBlockEncoding U₁ U₂`
is an `(ε₁ + ε₂)`-approximate block encoding of `A₁ * A₂`. -/
theorem isApproxBlockEncoding_product [DecidableEq n] {a₁ : α₁} {a₂ : α₂} {ε₁ ε₂ : ℝ}
    {U₁ : Matrix (α₁ × n) (α₁ × n) ℂ} {U₂ : Matrix (α₂ × n) (α₂ × n) ℂ}
    {A₁ A₂ : Matrix n n ℂ}
    (hU₁ : IsApproxBlockEncoding a₁ ε₁ U₁ A₁) (hU₂ : IsApproxBlockEncoding a₂ ε₂ U₂ A₂)
    (hA₂ : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A₂‖ ≤ 1) :
    IsApproxBlockEncoding (a₁, a₂) (ε₁ + ε₂) (productBlockEncoding U₁ U₂) (A₁ * A₂) := by
  refine ⟨Submonoid.mul_mem _ (embedLeftAncilla_mem_unitaryGroup hU₁.1)
    (embedRightAncilla_mem_unitaryGroup hU₂.1), ?_⟩
  rw [topLeftBlock_productBlockEncoding]
  set B₁ := topLeftBlock a₁ U₁
  set B₂ := topLeftBlock a₂ U₂
  have hdecomp : B₁ * B₂ - A₁ * A₂ = B₁ * (B₂ - A₂) + (B₁ - A₁) * A₂ := by
    noncomm_ring
  rw [hdecomp, map_add, map_mul, map_mul]
  have hB₁ : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B₁‖ ≤ 1 :=
    norm_topLeftBlock_le_one hU₁.1 a₁
  have hε₁ : 0 ≤ ε₁ := (norm_nonneg _).trans hU₁.2
  calc
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B₁ *
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (B₂ - A₂) +
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (B₁ - A₁) *
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A₂‖
        ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B₁ *
            Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (B₂ - A₂)‖ +
          ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (B₁ - A₁) *
            Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A₂‖ := norm_add_le _ _
    _ ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B₁‖ *
          ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (B₂ - A₂)‖ +
        ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (B₁ - A₁)‖ *
          ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A₂‖ := by
            gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ε₂ + ε₁ * 1 := by
          gcongr
          · exact hU₂.2
          · exact hU₁.2
    _ = ε₁ + ε₂ := by ring

end Lemma2

/-! ### Lemma 3: Tensor Product of Block Encodings (Camps & Van Beeumen 2020) -/

section Lemma3

/-- Reindexing equivalence grouping ancilla and system registers for a binary tensor product. -/
@[expose] def tensorGroupEquiv (α₁ α₂ n₁ n₂ : Type*) :
    ((α₁ × n₁) × (α₂ × n₂)) ≃ ((α₁ × α₂) × (n₁ × n₂)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary tensor product of two block encodings (Lemma 3, `m = 2` case). -/
theorem isBlockEncoding_kronecker {α₁ α₂ n₁ n₂ : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {a₁ : α₁} {a₂ : α₂}
    {U₁ : Matrix (α₁ × n₁) (α₁ × n₁) ℂ} {U₂ : Matrix (α₂ × n₂) (α₂ × n₂) ℂ}
    {M₁ : Matrix n₁ n₁ ℂ} {M₂ : Matrix n₂ n₂ ℂ}
    (hU₁ : IsBlockEncoding a₁ U₁ M₁) (hU₂ : IsBlockEncoding a₂ U₂ M₂) :
    IsBlockEncoding (a₁, a₂)
      (Matrix.reindex (tensorGroupEquiv α₁ α₂ n₁ n₂) (tensorGroupEquiv α₁ α₂ n₁ n₂) (U₁ ⊗ₖ U₂))
      (M₁ ⊗ₖ M₂) := by
  refine ⟨reindex_mem_unitaryGroup (tensorGroupEquiv α₁ α₂ n₁ n₂)
    (Matrix.kronecker_mem_unitary hU₁.1 hU₂.1), ?_⟩
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have h1 := congrFun (congrFun hU₁.2 i₁) j₁
  have h2 := congrFun (congrFun hU₂.2 i₂) j₂
  simpa [topLeftBlock_apply, tensorGroupEquiv, Matrix.kroneckerMap_apply] using
    congrArg₂ (· * ·) h1 h2

/-- `m`-fold Kronecker tensor product of matrices indexed by `Fin m`. -/
@[expose] def finTensorMatrix {m : ℕ} {ι : Fin m → Type*}
    (M : ∀ k : Fin m, Matrix (ι k) (ι k) ℂ) :
    Matrix (∀ k, ι k) (∀ k, ι k) ℂ :=
  Matrix.of fun i j => ∏ k : Fin m, M k (i k) (j k)

/-- `m`-fold tensor product of unitary matrices is unitary. -/
theorem finTensorMatrix_mem_unitaryGroup {m : ℕ} {ι : Fin m → Type*}
    [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {U : ∀ k : Fin m, Matrix (ι k) (ι k) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (ι k) ℂ) :
    finTensorMatrix U ∈ Matrix.unitaryGroup (∀ k, ι k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, finTensorMatrix, Matrix.of_apply,
    Matrix.one_apply]
  have hprod : (∑ l : ∀ k, ι k, (∏ k : Fin m, U k (i k) (l k)) *
      star (∏ k : Fin m, U k (j k) (l k))) =
      ∏ k : Fin m, ∑ l_k : ι k, U k (i k) l_k * star (U k (j k) l_k) := by
    have h1 : ∀ l : ∀ k, ι k,
        (∏ k : Fin m, U k (i k) (l k)) * star (∏ k : Fin m, U k (j k) (l k)) =
          ∏ k : Fin m, (U k (i k) (l k) * star (U k (j k) (l k))) := by
      intro l
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    exact (Fintype.prod_sum (fun k l_k => U k (i k) l_k * star (U k (j k) l_k))).symm
  rw [hprod]
  have hunit : ∀ k : Fin m,
      ∑ l_k : ι k, U k (i k) l_k * star (U k (j k) l_k) = if i k = j k then 1 else 0 := by
    intro k
    have hk := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).1 (hU k)) (i k)) (j k)
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hk
  simp_rw [hunit]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.2 (fun h => (hij h).elim)]
    have hex : ∃ k : Fin m, i k ≠ j k := by
      by_contra hall
      push Not at hall
      exact hij (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right_iff.2 fun h => (hk h).elim)

/-- Grouping equivalence for `m`-fold tensor products of block encodings. -/
@[expose] def finTensorGroupEquiv {m : ℕ} (α n : Fin m → Type*) :
    (∀ k, α k × n k) ≃ ((∀ k, α k) × (∀ k, n k)) where
  toFun f := (fun k => (f k).1, fun k => (f k).2)
  invFun p k := (p.1 k, p.2 k)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Lemma 3** (`lemma: tensorproduct`, lines 180–183, Camps & Van Beeumen 2020):
Given exact unitary block encodings `{U_k}` of `{M_k}` (`k : Fin m`), reindexing their tensor
product produces an exact unitary block encoding of `⨂_k M_k`. -/
theorem isBlockEncoding_finTensor {m : ℕ} {α n : Fin m → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {a₀ : ∀ k, α k}
    {U : ∀ k, Matrix (α k × n k) (α k × n k) ℂ}
    {M : ∀ k, Matrix (n k) (n k) ℂ}
    (hU : ∀ k, IsBlockEncoding (a₀ k) (U k) (M k)) :
    IsBlockEncoding a₀
      (Matrix.reindex (finTensorGroupEquiv α n) (finTensorGroupEquiv α n) (finTensorMatrix U))
      (finTensorMatrix M) := by
  refine ⟨reindex_mem_unitaryGroup (finTensorGroupEquiv α n)
    (finTensorMatrix_mem_unitaryGroup (fun k => (hU k).1)), ?_⟩
  ext i j
  simp only [topLeftBlock_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    finTensorGroupEquiv, Equiv.coe_fn_symm_mk, finTensorMatrix, Matrix.of_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact congrFun (congrFun (hU k).2 (i k)) (j k)

end Lemma3

/-! ### Helper: Extending an Orthonormal Family to a Unitary Matrix -/

section UnitaryExtension

/-- Given an orthonormal family of `n` vectors in `EuclideanSpace ℂ (α × n)` and a distinguished
ancilla `a₀ : α`, constructs a unitary matrix `U ∈ unitaryGroup (α × n) ℂ` whose `(a₀, j)` column
equals `v j` for all `j : n`. -/
private theorem exists_unitary_cols_eq {α n : Type*} [Fintype α] [DecidableEq α]
    [Fintype n] [DecidableEq n] (a₀ : α) {v : n → EuclideanSpace ℂ (α × n)}
    (hv : Orthonormal ℂ v) :
    ∃ U : Matrix (α × n) (α × n) ℂ,
      U ∈ Matrix.unitaryGroup (α × n) ℂ ∧
      ∀ (p : α × n) (j : n), U p (a₀, j) = (v j).ofLp p := by
  let s : Set (α × n) := {q | q.1 = a₀}
  let vFull : (α × n) → EuclideanSpace ℂ (α × n) := fun q => v q.2
  have hvRestr : Orthonormal ℂ (s.domRestrict vFull) := by
    rw [orthonormal_iff_ite]
    intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
    simp only [Set.domRestrict_apply, vFull]
    have hq₁' : q₁.1 = a₀ := hq₁
    have hq₂' : q₂.1 = a₀ := hq₂
    have hv_ij := (orthonormal_iff_ite.1 hv) q₁.2 q₂.2
    rw [hv_ij]
    by_cases h : q₁.2 = q₂.2
    · have heq : (⟨q₁, hq₁⟩ : s) = ⟨q₂, hq₂⟩ := Subtype.ext (Prod.ext (hq₁'.trans hq₂'.symm) h)
      simp [h, heq]
    · have hne : (⟨q₁, hq₁⟩ : s) ≠ ⟨q₂, hq₂⟩ := fun heq =>
        h (congrArg (fun x : s => x.1.2) heq)
      simp [h, hne]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (α × n)) = Fintype.card (α × n) :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hvRestr.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : Matrix (α × n) (α × n) ℂ := Matrix.of fun p q => (b q).ofLp p
  have hU : U ∈ Matrix.unitaryGroup (α × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_orthonormal_cols]
    have hcol : (fun q : α × n => WithLp.toLp 2 fun p => U p q) = fun q => b q := by
      ext q p
      rfl
    rw [hcol]
    exact b.orthonormal
  refine ⟨U, hU, fun p j => ?_⟩
  have hmem : (a₀, j) ∈ s := rfl
  have hbj := hb (a₀, j) hmem
  simpa [U, vFull] using congrArg (fun x : EuclideanSpace ℂ (α × n) => x.ofLp p) hbj

end UnitaryExtension

/-! ### Lemma 4: Block Encoding of `A / s` for an `s`-Sparse Matrix `A` -/

section Lemma4

/-- **Lemma 4** (`lemma: As`, lines 185–188, Gilyén et al. 2019 Lemma 48):
Given an `s`-sparse `n × n` matrix `A` (`0 < n`, `0 < s`) with entries bounded by `‖A i j‖ ≤ 1`
and injective row/column sparsity index maps `rowIdx`, `colIdx` covering all nonzero entries,
there exists an exact unitary block encoding `U` of `A / s` (hence an `ε`-approximate block
encoding for every `ε ≥ 0`). -/
theorem sparseMatrix_blockEncoding {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (rowIdx colIdx : Fin n → Fin s → Fin n)
    (hrow_inj : ∀ i, Function.Injective (rowIdx i))
    (hcol_inj : ∀ j, Function.Injective (colIdx j))
    (hcov : ∀ i j, A i j ≠ 0 → (∃ k, rowIdx i k = j) ∧ (∃ l, colIdx j l = i)) :
    ∃ U : Matrix ((Fin 2 × Fin n) × Fin n) ((Fin 2 × Fin n) × Fin n) ℂ,
      IsBlockEncoding ((0 : Fin 2), (⟨0, hn⟩ : Fin n)) U (((s : ℂ)⁻¹) • A) := by
  classical
  have hsR : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hs.ne'
  let invSqrtS : ℂ := ((Real.sqrt s)⁻¹ : ℝ)
  have hsqInv : star invSqrtS * invSqrtS = ((s : ℝ)⁻¹ : ℂ) := by
    simp only [invSqrtS, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hsR.le, Complex.ofReal_inv]
  let vL : Fin n → EuclideanSpace ℂ ((Fin 2 × Fin n) × Fin n) := fun i =>
    WithLp.toLp 2 fun p =>
      if p.1.1 = 0 ∧ p.1.2 = i ∧ ∃ k : Fin s, rowIdx i k = p.2 then invSqrtS else 0
  let vR : Fin n → EuclideanSpace ℂ ((Fin 2 × Fin n) × Fin n) := fun j =>
    WithLp.toLp 2 fun p =>
      if p.2 = j ∧ ∃ l : Fin s, colIdx j l = p.1.2 then
        if p.1.1 = 0 then invSqrtS * A p.1.2 j
        else invSqrtS * ((Real.sqrt (1 - ‖A p.1.2 j‖ ^ 2) : ℝ) : ℂ)
      else 0
  have hvL_ortho : Orthonormal ℂ vL := by
    rw [orthonormal_iff_ite]
    intro i i'
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    by_cases hii' : i = i'
    · subst hii'
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · rw [Finset.sum_eq_single i]
        · have hterm : ∀ q : Fin n,
              inner ℂ ((vL i).ofLp ((0, i), q)) ((vL i).ofLp ((0, i), q)) =
                if ∃ k : Fin s, rowIdx i k = q then ((s : ℝ)⁻¹ : ℂ) else 0 := by
            intro q
            simp only [vL, true_and]
            split_ifs
            · rw [RCLike.inner_apply, mul_comm, ← Complex.star_def]
              exact hsqInv
            · simp
          simp_rw [hterm]
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun q : Fin n => ∃ k : Fin s, rowIdx i k = q) =
              Finset.univ.image (rowIdx i) := by
            ext q; simp
          rw [hfilt, Finset.sum_const, Finset.card_image_of_injective _ (hrow_inj i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          exact mul_inv_cancel₀ hsC
        · intro r _ hr
          refine Finset.sum_eq_zero fun q _ => ?_
          simp [vL, hr]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro f _ hf
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q _ => ?_
        simp [vL, hf]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hii', ↓reduceIte]
      refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun q _ => ?_
      by_cases h1 : r = i
      · subst h1; simp [vL, hii']
      · simp [vL, h1]
  have hvR_ortho : Orthonormal ℂ vR := by
    rw [orthonormal_iff_ite]
    intro j j'
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    by_cases hjj' : j = j'
    · subst hjj'
      simp only [↓reduceIte]
      have hswap : (∑ f : Fin 2, ∑ p : Fin n, ∑ q : Fin n,
          inner ℂ ((vR j).ofLp ((f, p), q)) ((vR j).ofLp ((f, p), q))) =
          ∑ p : Fin n, ∑ f : Fin 2,
            inner ℂ ((vR j).ofLp ((f, p), j)) ((vR j).ofLp ((f, p), j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_eq_single j]
        · intro q _ hq; simp [vR, hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hswap]
      have hterm : ∀ p : Fin n,
          (∑ f : Fin 2, inner ℂ ((vR j).ofLp ((f, p), j)) ((vR j).ofLp ((f, p), j))) =
            if ∃ l : Fin s, colIdx j l = p then ((s : ℝ)⁻¹ : ℂ) else 0 := by
        intro p
        rw [Fin.sum_univ_two]
        by_cases hp : ∃ l : Fin s, colIdx j l = p
        · simp only [vR, true_and, hp, ↓reduceIte, Fin.one_eq_zero_iff,
            Nat.reduceEqDiff]
          have hnorm : ‖A p j‖ ^ 2 ≤ 1 := by
            have := hA p j
            nlinarith [norm_nonneg (A p j)]
          have h1 : inner ℂ (invSqrtS * A p j) (invSqrtS * A p j) =
              ((s : ℝ)⁻¹ : ℂ) * ((‖A p j‖ ^ 2 : ℝ) : ℂ) := by
            rw [RCLike.inner_apply, map_mul, ← Complex.star_def]
            have hmul : A p j * starRingEnd ℂ (A p j) = ((‖A p j‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc
              invSqrtS * A p j * (star invSqrtS * starRingEnd ℂ (A p j))
                  = (star invSqrtS * invSqrtS) * (A p j * starRingEnd ℂ (A p j)) := by ring
              _ = ((s : ℝ)⁻¹ : ℂ) * ((‖A p j‖ ^ 2 : ℝ) : ℂ) := by rw [hsqInv, hmul]
          have h2 : inner ℂ (invSqrtS * ((Real.sqrt (1 - ‖A p j‖ ^ 2) : ℝ) : ℂ))
              (invSqrtS * ((Real.sqrt (1 - ‖A p j‖ ^ 2) : ℝ) : ℂ)) =
              ((s : ℝ)⁻¹ : ℂ) * ((1 - ‖A p j‖ ^ 2 : ℝ) : ℂ) := by
            rw [RCLike.inner_apply, map_mul, ← Complex.star_def]
            have hconj : star ((Real.sqrt (1 - ‖A p j‖ ^ 2) : ℝ) : ℂ) =
                ((Real.sqrt (1 - ‖A p j‖ ^ 2) : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal]
            rw [hconj]
            have hsqrt : ((Real.sqrt (1 - ‖A p j‖ ^ 2) : ℝ) : ℂ) *
                ((Real.sqrt (1 - ‖A p j‖ ^ 2) : ℝ) : ℂ) = ((1 - ‖A p j‖ ^ 2 : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.2 hnorm)]
            calc
              invSqrtS * ((Real.sqrt (1 - ‖A p j‖ ^ 2) : ℝ) : ℂ) *
                  (star invSqrtS * ((Real.sqrt (1 - ‖A p j‖ ^ 2) : ℝ) : ℂ))
                  = (star invSqrtS * invSqrtS) *
                      (((Real.sqrt (1 - ‖A p j‖ ^ 2) : ℝ) : ℂ) *
                        ((Real.sqrt (1 - ‖A p j‖ ^ 2) : ℝ) : ℂ)) := by ring
              _ = ((s : ℝ)⁻¹ : ℂ) * ((1 - ‖A p j‖ ^ 2 : ℝ) : ℂ) := by rw [hsqInv, hsqrt]
          rw [h1, h2]
          push_cast
          ring
        · simp [vR, hp]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun p : Fin n => ∃ l : Fin s, colIdx j l = p) =
          Finset.univ.image (colIdx j) := by
        ext p; simp
      rw [hfilt, Finset.sum_const, Finset.card_image_of_injective _ (hcol_inj j),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ hsC
    · simp only [hjj', ↓reduceIte]
      refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun p _ =>
        Finset.sum_eq_zero fun q _ => ?_
      by_cases h1 : q = j
      · subst h1; simp [vR, hjj']
      · simp [vR, h1]
  let a₀ : Fin 2 × Fin n := (0, ⟨0, hn⟩)
  obtain ⟨U_L, hUL_unit, hUL_col⟩ := exists_unitary_cols_eq a₀ hvL_ortho
  obtain ⟨U_R, hUR_unit, hUR_col⟩ := exists_unitary_cols_eq a₀ hvR_ortho
  refine ⟨U_Lᴴ * U_R, Submonoid.mul_mem _ (Unitary.star_mem hUL_unit) hUR_unit, ?_⟩
  ext i j
  simp only [topLeftBlock_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hinner : (∑ p : (Fin 2 × Fin n) × Fin n,
      star (U_L p (a₀, i)) * U_R p (a₀, j)) = inner ℂ (vL i) (vR j) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hUL_col p i, hUR_col p j, RCLike.inner_apply, mul_comm, Complex.star_def]
  rw [hinner, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin 2)]
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [vL, vR, true_and, ↓reduceIte]
        by_cases hrc : (∃ k, rowIdx i k = j) ∧ (∃ l, colIdx j l = i)
        · simp only [hrc.1, hrc.2, ↓reduceIte, RCLike.inner_apply]
          rw [← Complex.star_def]
          calc
            invSqrtS * A i j * star invSqrtS
                = (star invSqrtS * invSqrtS) * A i j := by ring
            _ = (s : ℂ)⁻¹ * A i j := by rw [hsqInv]; push_cast; rfl
        · have hzero : A i j = 0 := by
            by_contra hne
            exact hrc (hcov i j hne)
          rw [hzero, mul_zero]
          by_cases hr : ∃ k, rowIdx i k = j
          · have hc : ¬∃ l, colIdx j l = i := fun hc => hrc ⟨hr, hc⟩
            simp [hr, hc]
          · simp [hr]
      · intro q _ hq; simp [vR, hq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [vL, hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro f _ hf
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    simp [vL, hf]
  · intro h; exact (h (Finset.mem_univ _)).elim

end Lemma4

/-! ### Lemma 5: Linear Combination of Block Encodings (LCU) -/

section Lemma5

variable {α n : Type*} [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n]

/-- **Lemma 5** (`lemma: sumencoding`, lines 190–193): Given exact unitary block encodings
`{U_k}` of `{M_k}` (`k : Fin m`, `0 < m`) and nonnegative weights `γ_k ≥ 0` with `Γ = ∑ γ_k > 0`,
there exists a unitary block encoding of `∑_k (γ_k / Γ) • M_k` using `Fin m × α` ancillas. -/
theorem lcu_blockEncoding {m : ℕ} (hm : 0 < m) (a₀ : α)
    (U : Fin m → Matrix (α × n) (α × n) ℂ) (M : Fin m → Matrix n n ℂ)
    (hU : ∀ k, IsBlockEncoding a₀ (U k) (M k))
    (γ : Fin m → ℝ) (hγ_nonneg : ∀ k, 0 ≤ γ k) (hγ_pos : 0 < ∑ k, γ k) :
    let Γ : ℝ := ∑ k, γ k
    ∃ W : Matrix ((Fin m × α) × n) ((Fin m × α) × n) ℂ,
      IsBlockEncoding (⟨0, hm⟩, a₀) W (∑ k, ((γ k / Γ : ℝ) : ℂ) • M k) := by
  intro Γ
  let ψ : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun k => ((Real.sqrt (γ k / Γ) : ℝ) : ℂ)
  have hψ_norm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      simp only [EuclideanSpace.norm_sq_eq, ψ, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      have hnn : ∀ k, 0 ≤ γ k / Γ := fun k => div_nonneg (hγ_nonneg k) hγ_pos.le
      simp_rw [Real.sq_sqrt (hnn _), ← Finset.sum_div]
      exact div_self hγ_pos.ne'
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hsq)
  let s : Set (Fin m) := {⟨0, hm⟩}
  have hvRestr : Orthonormal ℂ (s.domRestrict fun _ : Fin m => ψ) := by
    rw [orthonormal_iff_ite]
    intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    have h1 : k₁ = ⟨0, hm⟩ := hk₁
    have h2 : k₂ = ⟨0, hm⟩ := hk₂
    have heq : (⟨k₁, hk₁⟩ : s) = ⟨k₂, hk₂⟩ := Subtype.ext (h1.trans h2.symm)
    simp [heq, Set.domRestrict_apply, inner_self_eq_norm_sq_to_K, hψ_norm]
  obtain ⟨bP, hbP⟩ := hvRestr.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin m))
  let P : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun k l => (bP l).ofLp k
  have hP_unit : P ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_orthonormal_cols]
    have hcol : (fun l : Fin m => WithLp.toLp 2 fun k => P k l) = fun l => bP l := by
      ext l k; rfl
    rw [hcol]
    exact bP.orthonormal
  have hP0 : ∀ k, P k ⟨0, hm⟩ = ((Real.sqrt (γ k / Γ) : ℝ) : ℂ) := by
    intro k
    have h := hbP ⟨0, hm⟩ rfl
    simpa [P, ψ] using congrArg (fun x : EuclideanSpace ℂ (Fin m) => x.ofLp k) h
  let prepExt : Matrix ((Fin m × α) × n) ((Fin m × α) × n) ℂ :=
    Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2 = q.2 then P p.1.1 q.1.1 else 0
  let selectU : Matrix ((Fin m × α) × n) ((Fin m × α) × n) ℂ :=
    Matrix.of fun p q => if p.1.1 = q.1.1 then U p.1.1 (p.1.2, p.2) (q.1.2, q.2) else 0
  have hprep_unit : prepExt ∈ Matrix.unitaryGroup ((Fin m × α) × n) ℂ := by
    have hEq : prepExt =
        Matrix.reindex (Equiv.prodAssoc (Fin m) α n).symm (Equiv.prodAssoc (Fin m) α n).symm
          (P ⊗ₖ (1 : Matrix (α × n) (α × n) ℂ)) := by
      ext ⟨⟨k, a⟩, i⟩ ⟨⟨k', a'⟩, j⟩
      simp only [prepExt, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hai : a = a' ∧ i = j
      · rcases hai with ⟨rfl, rfl⟩; simp
      · have hne : (a, i) ≠ (a', j) := fun h =>
          hai ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        simp [hai, hne]
    rw [hEq]
    exact reindex_mem_unitaryGroup (Equiv.prodAssoc (Fin m) α n).symm
      (Matrix.kronecker_mem_unitary hP_unit (one_mem _))
  have hsel_unit : selectU ∈ Matrix.unitaryGroup ((Fin m × α) × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨⟨k, a⟩, i⟩ ⟨⟨k', a'⟩, j⟩
    simp only [Matrix.mul_apply, Matrix.star_apply, selectU, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hkk' : k = k'
    · subst hkk'
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        have hUk := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).1 (hU k).1) (a, i)) (a', j)
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply,
          Fintype.sum_prod_type] at hUk
        rw [hUk]
        by_cases hai : (a, i) = (a', j)
        · rcases Prod.mk.inj hai with ⟨rfl, rfl⟩; simp
        · have hne : ((k, a), i) ≠ ((k, a'), j) := fun h =>
            hai (Prod.ext (congrArg (fun x => x.1.2) h) (congrArg (fun x => x.2) h))
          simp [hai, hne]
      · intro l _ hl
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => ?_
        simp [Ne.symm hl]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hne : ((k, a), i) ≠ ((k', a'), j) := fun h => hkk' (congrArg (fun x => x.1.1) h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun r _ => ?_
      by_cases h1 : k = l
      · subst h1; simp [Ne.symm hkk']
      · simp [h1]
  refine ⟨prepExtᴴ * selectU * prepExt,
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hprep_unit) hsel_unit) hprep_unit,
    ?_⟩
  ext i j
  simp only [topLeftBlock_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type]
  have hmid : ∀ (k : Fin m) (a : α) (r : n),
      (prepExtᴴ * selectU) ((⟨0, hm⟩, a₀), i) ((k, a), r) =
        star (P k ⟨0, hm⟩) * U k (a₀, i) (a, r) := by
    intro k a r
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply, prepExt, selectU, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro r' _ hr'; simp [hr']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun r' _ => ?_
        simp [ha']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun r' _ => ?_
      simp [hk']
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hmid]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single j]
    · simp only [prepExt, Matrix.of_apply, and_self, ↓reduceIte, hP0]
      have hM := congrFun (congrFun (hU k).2 i) j
      simp only [topLeftBlock_apply] at hM
      rw [hM]
      have hsq : star ((Real.sqrt (γ k / Γ) : ℝ) : ℂ) * ((Real.sqrt (γ k / Γ) : ℝ) : ℂ) =
          ((γ k / Γ : ℝ) : ℂ) := by
        simp only [Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hγ_nonneg k) hγ_pos.le)]
      calc
        star ((Real.sqrt (γ k / Γ) : ℝ) : ℂ) * M k i j * ((Real.sqrt (γ k / Γ) : ℝ) : ℂ)
            = (star ((Real.sqrt (γ k / Γ) : ℝ) : ℂ) *
                ((Real.sqrt (γ k / Γ) : ℝ) : ℂ)) * M k i j := by ring
        _ = ((γ k / Γ : ℝ) : ℂ) * M k i j := by rw [hsq]
    · intro r _ hr; simp [prepExt, hr]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [prepExt, ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Complex/signed LCU corollary of Lemma 5: absorbs phases `c_k / ‖c_k‖` into the unitaries `U_k`
to block-encode `∑_k (c_k / ∑_j ‖c_j‖) • M_k`. -/
theorem lcu_signed_blockEncoding {m : ℕ} (hm : 0 < m) (a₀ : α)
    (U : Fin m → Matrix (α × n) (α × n) ℂ) (M : Fin m → Matrix n n ℂ)
    (hU : ∀ k, IsBlockEncoding a₀ (U k) (M k))
    (c : Fin m → ℂ) (hc_pos : 0 < ∑ k, ‖c k‖) :
    let Γ : ℝ := ∑ k, ‖c k‖
    ∃ W : Matrix ((Fin m × α) × n) ((Fin m × α) × n) ℂ,
      IsBlockEncoding (⟨0, hm⟩, a₀) W (∑ k, (c k / (Γ : ℂ)) • M k) := by
  classical
  intro Γ
  let phase : Fin m → ℂ := fun k => if c k = 0 then 1 else c k / (‖c k‖ : ℂ)
  have hphase_norm : ∀ k, star (phase k) * phase k = 1 := by
    intro k
    by_cases hck : c k = 0
    · simp [phase, hck]
    · simp only [phase, hck, ↓reduceIte]
      have hn : (‖c k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hck)
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      have hmul : starRingEnd ℂ (c k) * c k = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        starRingEnd ℂ (c k) / (‖c k‖ : ℂ) * (c k / (‖c k‖ : ℂ))
            = (starRingEnd ℂ (c k) * c k) / ((‖c k‖ : ℂ) ^ 2) := by ring
        _ = ((‖c k‖ ^ 2 : ℝ) : ℂ) / ((‖c k‖ : ℂ) ^ 2) := by rw [hmul]
        _ = 1 := by push_cast; exact div_self (pow_ne_zero 2 hn)
  have hU' : ∀ k, IsBlockEncoding a₀ (phase k • U k) (phase k • M k) := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (phase k),
        hphase_norm k, one_smul]
      exact (Matrix.mem_unitaryGroup_iff).1 (hU k).1
    · ext i j
      have h := congrFun (congrFun (hU k).2 i) j
      simpa [topLeftBlock_apply] using congrArg (phase k * ·) h
  obtain ⟨W, hW⟩ := lcu_blockEncoding hm a₀ (fun k => phase k • U k) (fun k => phase k • M k)
    hU' (fun k => ‖c k‖) (fun k => norm_nonneg _) hc_pos
  refine ⟨W, hW.1, ?_⟩
  rw [hW.2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  congr 1
  by_cases hck : c k = 0
  · simp [hck]
  · simp only [phase, hck, ↓reduceIte, Complex.ofReal_div]
    have hn : (‖c k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hck)
    change ((‖c k‖ : ℂ) / (Γ : ℂ)) * (c k / (‖c k‖ : ℂ)) = c k / (Γ : ℂ)
    have hΓ : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc_pos.ne'
    field_simp [hn, hΓ]

end Lemma5

/-! ### Lemma 6: Scaling Block Encoding -/

section Lemma6

variable {α n : Type*} [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n]

/-- 2×2 real rotation unitary with `(0, 0)` entry `1 / p` for `1 ≤ p`. -/
@[expose] noncomputable def scaleRotation (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => ((p⁻¹ : ℝ) : ℂ)
    | 0, 1 => -((Real.sqrt (1 - p⁻¹ ^ 2) : ℝ) : ℂ)
    | 1, 0 => ((Real.sqrt (1 - p⁻¹ ^ 2) : ℝ) : ℂ)
    | 1, 1 => ((p⁻¹ : ℝ) : ℂ)

/-- **Lemma 6** (`lemma: scale`, lines 195–198): Given an exact unitary block encoding `U` of `A`
and a scaling factor `p ≥ 1` (in particular `p > 1`), tensoring with a single-qubit rotation yields
an exact unitary block encoding of `A / p` using one additional ancilla qubit. -/
theorem scale_blockEncoding {a₀ : α} {U : Matrix (α × n) (α × n) ℂ} {A : Matrix n n ℂ}
    (hU : IsBlockEncoding a₀ U A) {p : ℝ} (hp : 1 ≤ p) :
    IsBlockEncoding ((0 : Fin 2), a₀)
      (Matrix.reindex (Equiv.prodAssoc (Fin 2) α n).symm (Equiv.prodAssoc (Fin 2) α n).symm
        (scaleRotation p ⊗ₖ U)) (((p : ℂ)⁻¹) • A) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hinv_le : p⁻¹ ^ 2 ≤ 1 := by
    have h1 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
    have h0 : 0 ≤ p⁻¹ := inv_nonneg.2 hp_pos.le
    nlinarith
  have hR_unit : scaleRotation p ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, scaleRotation,
        Matrix.of_apply, Matrix.one_apply, ↓reduceIte, Complex.star_def, map_neg,
        Complex.conj_ofReal]
      rw [neg_mul, mul_neg, neg_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, Real.mul_self_sqrt (sub_nonneg.2 hinv_le)]
      norm_num [sq]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, scaleRotation,
        Matrix.of_apply, Matrix.one_apply, Complex.star_def, Complex.conj_ofReal]
      have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
      simp only [hne, ↓reduceIte]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, scaleRotation,
        Matrix.of_apply, Matrix.one_apply, Complex.star_def, map_neg, Complex.conj_ofReal]
      have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
      simp only [hne, ↓reduceIte]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, scaleRotation,
        Matrix.of_apply, Matrix.one_apply, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Real.mul_self_sqrt (sub_nonneg.2 hinv_le)]
      norm_num [sq]
  refine ⟨reindex_mem_unitaryGroup (Equiv.prodAssoc (Fin 2) α n).symm
    (Matrix.kronecker_mem_unitary hR_unit hU.1), ?_⟩
  ext i j
  have h := congrFun (congrFun hU.2 i) j
  simpa [topLeftBlock_apply, scaleRotation, Matrix.kroneckerMap_apply] using
    congrArg (((p : ℂ)⁻¹) * ·) h

end Lemma6

end Papers.arxiv_2502_13630
