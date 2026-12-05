module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Linh Nguyen, Tuan K. Do,
   Tzu-Chieh Wei, Trung V. Phan, "Quantum Algorithm for Estimating Ollivier-Ricci Curvature",
   arXiv:2512.09822, https://arxiv.org/abs/2512.09822. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary Block-Encoding Calculus (Appendix B)

This module formalizes Appendix B (`sec: summaryofnecessarytechniques`, `main.tex:659-718`) of
`arXiv:2512.09822` ("Quantum Algorithm for Estimating Ollivier-Ricci Curvature" by Nghiem, Nguyen,
Do, Wei, and Phan): exact and `ε`-approximate unitary block encodings under the spectral (`L²`
operator) norm, their action on `|0⟩ ⊗ |φ⟩`, Remark B.1, and Lemmas B.1–B.4.

## Main definitions

* `matCLM`: continuous linear map on `EuclideanSpace ℂ σ` induced by a complex matrix.
* `topLeftBlock`: extracts `(⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I)` from a matrix on `α × σ`.
* `IsExactBlockEncoding` and `IsApproxBlockEncoding`: Definition B.1 (`def: blockencode`,
  `main.tex:663-686`).
* `selfBlockEncoding`, `padBlockEncoding`, `pauliZMatrix`: Remark B.1 constructions.
* `prodBlockEncoding`, `conjBlockEncoding`, `tensorBlockEncoding`, `piTensorMatrix`,
  `piTensorBlockEncoding`, `statePrepUnitary`, `weightedLcuBlockEncoding`, `lcuBlockEncoding`,
  `hermitianizeBlockEncoding`, `ryUnitary`, `scaleBlockEncoding`: explicit unitary constructions
  for Lemmas B.1–B.4 (`main.tex:700-717`).

## Main results

* `exactBlockEncoding_action` and `approxBlockEncoding_overlap_error`: Eq. (B4) (`eqn: action`,
  `main.tex:683`) and approximate overlap error bound.
* `isExactBlockEncoding_self`, `IsExactBlockEncoding.pad`,
  `isExactBlockEncoding_pauliZ_kronecker_one`: Remark B.1 (i)–(iii) (`main.tex:689-696`).
* `IsExactBlockEncoding.prod` / `IsApproxBlockEncoding.prod` (Lemma B.1),
  `IsExactBlockEncoding.tensor` / `IsExactBlockEncoding.piTensor` (Lemma B.2),
  `IsExactBlockEncoding.lcu` / `IsApproxBlockEncoding.lcu` (Lemma B.3),
  `IsExactBlockEncoding.scale` / `IsApproxBlockEncoding.scale` (Lemma B.4).
-/

public section

namespace Papers.arxiv_2512_09822

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Cslib.Quantum

/-- Continuous linear map on `EuclideanSpace ℂ σ` associated to a complex matrix `A`. -/
noncomputable abbrev matCLM {σ : Type*} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ ℂ) :
    EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) A

/-! ### Definition B.1: Exact and approximate unitary block-encodings (`main.tex:663-686`) -/

/-- The `(a₀, a₀)` top-left block `(⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I)` of a matrix on `α × σ`. -/
def topLeftBlock {α σ : Type*} (a₀ : α) (U : Matrix (α × σ) (α × σ) ℂ) : Matrix σ σ ℂ :=
  Matrix.of fun i j ↦ U (a₀, i) (a₀, j)

@[simp]
theorem topLeftBlock_apply {α σ : Type*} (a₀ : α) (U : Matrix (α × σ) (α × σ) ℂ) (i j : σ) :
    topLeftBlock a₀ U i j = U (a₀, i) (a₀, j) := by
  rfl

@[simp]
theorem topLeftBlock_conjTranspose {α σ : Type*} (a₀ : α) (U : Matrix (α × σ) (α × σ) ℂ) :
    topLeftBlock a₀ Uᴴ = (topLeftBlock a₀ U)ᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

@[simp]
theorem topLeftBlock_one {α σ : Type*} [DecidableEq α] [DecidableEq σ] (a₀ : α) :
    topLeftBlock a₀ (1 : Matrix (α × σ) (α × σ) ℂ) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- **Definition B.1 (exact, `main.tex:663-675`)**: A unitary matrix `U` on `α × σ` is an exact
block encoding of `A : Matrix σ σ ℂ` with distinguished ancilla basis state `a₀ : α`. -/
structure IsExactBlockEncoding {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ]
    (a₀ : α) (U : Matrix (α × σ) (α × σ) ℂ) (A : Matrix σ σ ℂ) : Prop where
  /-- `U` is a unitary matrix on the joint ancilla–system space. -/
  unitary : U ∈ Matrix.unitaryGroup (α × σ) ℂ
  /-- The `(a₀, a₀)` block of `U` equals `A`. -/
  block_eq : topLeftBlock a₀ U = A

/-- **Definition B.1 (`ε`-approximate, `main.tex:676-680`)**: A unitary matrix `U` on `α × σ` is an
`ε`-approximate block encoding of `A` if `‖topLeftBlock a₀ U - A‖ ≤ ε` in the spectral (`L²`
operator) norm. -/
structure IsApproxBlockEncoding {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ]
    (a₀ : α) (ε : ℝ) (U : Matrix (α × σ) (α × σ) ℂ) (A : Matrix σ σ ℂ) : Prop where
  /-- `U` is a unitary matrix on the joint ancilla–system space. -/
  unitary : U ∈ Matrix.unitaryGroup (α × σ) ℂ
  /-- The error tolerance `ε` is nonnegative. -/
  error_nonneg : 0 ≤ ε
  /-- Spectral-norm distance between the encoded block and `A` is at most `ε`. -/
  norm_sub_le : ‖topLeftBlock a₀ U - A‖ ≤ ε

theorem IsExactBlockEncoding.toApprox {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (h : IsExactBlockEncoding a₀ U A) :
    IsApproxBlockEncoding a₀ 0 U A where
  unitary := h.unitary
  error_nonneg := le_rfl
  norm_sub_le := by simp [h.block_eq]

theorem IsApproxBlockEncoding.mono {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {ε₁ ε₂ : ℝ} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (h : IsApproxBlockEncoding a₀ ε₁ U A) (hle : ε₁ ≤ ε₂) :
    IsApproxBlockEncoding a₀ ε₂ U A where
  unitary := h.unitary
  error_nonneg := h.error_nonneg.trans hle
  norm_sub_le := h.norm_sub_le.trans hle

theorem IsApproxBlockEncoding.of_norm_sub_le {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {ε δ : ℝ} {U : Matrix (α × σ) (α × σ) ℂ}
    {A B : Matrix σ σ ℂ} (h : IsApproxBlockEncoding a₀ ε U A) (hδ : 0 ≤ δ)
    (hAB : ‖A - B‖ ≤ δ) : IsApproxBlockEncoding a₀ (ε + δ) U B where
  unitary := h.unitary
  error_nonneg := add_nonneg h.error_nonneg hδ
  norm_sub_le := by
    calc ‖topLeftBlock a₀ U - B‖
        = ‖(topLeftBlock a₀ U - A) + (A - B)‖ := by congr 1; abel
      _ ≤ ‖topLeftBlock a₀ U - A‖ + ‖A - B‖ := norm_add_le _ _
      _ ≤ ε + δ := add_le_add h.norm_sub_le hAB

theorem IsExactBlockEncoding.conjTranspose {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (h : IsExactBlockEncoding a₀ U A) :
    IsExactBlockEncoding a₀ Uᴴ Aᴴ where
  unitary := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem h.unitary
  block_eq := by rw [topLeftBlock_conjTranspose, h.block_eq]

theorem IsApproxBlockEncoding.conjTranspose {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {ε : ℝ} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (h : IsApproxBlockEncoding a₀ ε U A) :
    IsApproxBlockEncoding a₀ ε Uᴴ Aᴴ where
  unitary := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem h.unitary
  error_nonneg := h.error_nonneg
  norm_sub_le := by
    rw [topLeftBlock_conjTranspose, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
    exact h.norm_sub_le

/-! ### Tensor product states, operator-norm contraction, and Eq. (B4) action -/

/-- The tensor product state `φ ⊗ ψ` in `EuclideanSpace ℂ (α × σ)`. -/
noncomputable def tensorState {α σ : Type*} (φ : EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ σ) :
    EuclideanSpace ℂ (α × σ) :=
  WithLp.toLp 2 fun p : α × σ ↦ φ.ofLp p.1 * ψ.ofLp p.2

@[simp]
theorem tensorState_ofLp {α σ : Type*} (φ : EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ σ)
    (a : α) (i : σ) : (tensorState φ ψ).ofLp (a, i) = φ.ofLp a * ψ.ofLp i := by
  rfl

theorem norm_tensorState {α σ : Type*} [Fintype α] [Fintype σ]
    (φ : EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ σ) :
    ‖tensorState φ ψ‖ = ‖φ‖ * ‖ψ‖ := by
  have hsq : ‖tensorState φ ψ‖ ^ 2 = (‖φ‖ * ‖ψ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_pow]
  have h1 : 0 ≤ ‖tensorState φ ψ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖φ‖ * ‖ψ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

theorem inner_tensorState {α σ : Type*} [Fintype α] [Fintype σ]
    (φ₁ φ₂ : EuclideanSpace ℂ α) (ψ₁ ψ₂ : EuclideanSpace ℂ σ) :
    inner ℂ (tensorState φ₁ ψ₁) (tensorState φ₂ ψ₂) =
      inner ℂ φ₁ φ₂ * inner ℂ ψ₁ ψ₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, tensorState_ofLp, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul]
  ring

/-- Unitary matrices preserve Euclidean vector norms. -/
theorem norm_matCLM_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖matCLM U x‖ = ‖x‖ := by
  have hsq : ‖matCLM U x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : inner ℂ (matCLM U x) (matCLM U x) = inner ℂ x x := by
      have hUU : Uᴴ * U = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
      have hadj : ContinuousLinearMap.adjoint (matCLM U) = matCLM Uᴴ := by
        change ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) U) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (star U)
        exact (map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) U).symm
      calc inner ℂ (matCLM U x) (matCLM U x)
          = inner ℂ x (matCLM Uᴴ (matCLM U x)) := by
            rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
        _ = inner ℂ x (matCLM (Uᴴ * U) x) := by
            change inner ℂ x ((Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ *
              Matrix.toEuclideanCLM (𝕜 := ℂ) U) x) =
              inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) (Uᴴ * U) x)
            rw [map_mul]
        _ = inner ℂ x x := by
            rw [hUU]
            change inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) 1 x) = inner ℂ x x
            rw [map_one]; rfl
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
    simpa [← Complex.ofReal_pow] using hre
  have h1 : 0 ≤ ‖matCLM U x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

/-- Unitary matrices have spectral (`L²` operator) norm at most `1`. -/
theorem l2_opNorm_le_one_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact (norm_matCLM_of_unitary hU x).le

/-- Extracting a top-left block is contractive in the spectral (`L²` operator) norm. -/
theorem l2_opNorm_topLeftBlock_le {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) (M : Matrix (α × σ) (α × σ) ℂ) :
    ‖topLeftBlock a₀ M‖ ≤ ‖M‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  have h1 : ‖matCLM (topLeftBlock a₀ M) x‖ ^ 2 ≤
      ‖matCLM M (tensorState (ket a₀) x)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hrow : ∑ i : σ, ‖(matCLM (topLeftBlock a₀ M) x).ofLp i‖ ^ 2 =
        ∑ i : σ, ‖(matCLM M (tensorState (ket a₀) x)).ofLp (a₀, i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, topLeftBlock_apply,
        Fintype.sum_prod_type, tensorState_ofLp, ket_apply]
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun j _ ↦ by simp [ha]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    rw [hrow]
    exact Finset.single_le_sum (f := fun a : α ↦
        ∑ i : σ, ‖(matCLM M (tensorState (ket a₀) x)).ofLp (a, i)‖ ^ 2)
      (fun a _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Finset.mem_univ a₀)
  have h2 : ‖matCLM (topLeftBlock a₀ M) x‖ ≤ ‖matCLM M (tensorState (ket a₀) x)‖ := by
    nlinarith [norm_nonneg (matCLM (topLeftBlock a₀ M) x),
      norm_nonneg (matCLM M (tensorState (ket a₀) x))]
  have h3 : ‖matCLM M (tensorState (ket a₀) x)‖ ≤ ‖M‖ * ‖x‖ := by
    calc ‖matCLM M (tensorState (ket a₀) x)‖
        ≤ ‖matCLM M‖ * ‖tensorState (ket a₀) x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖M‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, norm_tensorState, norm_ket, one_mul]
  exact h2.trans h3

/-- Any matrix admitting an exact unitary block encoding has spectral norm at most `1`. -/
theorem IsExactBlockEncoding.norm_le_one {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (h : IsExactBlockEncoding a₀ U A) : ‖A‖ ≤ 1 := by
  rw [← h.block_eq]
  exact (l2_opNorm_topLeftBlock_le a₀ U).trans (l2_opNorm_le_one_of_unitary h.unitary)

/-- **Definition B.1, Eq. (B4) (`eqn: action`, `main.tex:683`)**: Applying an exact block encoding
`U` of `A` to `|a₀⟩ ⊗ |φ⟩` yields `|a₀⟩ ⊗ (A |φ⟩) + |garbage⟩` where `|garbage⟩` is orthogonal to
the entire `|a₀⟩`-subspace (in particular, orthogonal to `|a₀⟩ ⊗ (A |φ⟩)`). -/
theorem exactBlockEncoding_action {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (h : IsExactBlockEncoding a₀ U A) (φ : EuclideanSpace ℂ σ) :
    ∃ garbage : EuclideanSpace ℂ (α × σ),
      matCLM U (tensorState (ket a₀) φ) =
        tensorState (ket a₀) (matCLM A φ) + garbage ∧
      ∀ ψ : EuclideanSpace ℂ σ, inner ℂ (tensorState (ket a₀) ψ) garbage = 0 := by
  let g : EuclideanSpace ℂ (α × σ) :=
    matCLM U (tensorState (ket a₀) φ) - tensorState (ket a₀) (matCLM A φ)
  refine ⟨g, by simp [g], fun ψ ↦ ?_⟩
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type]
  have hzero : ∀ a : α, a ≠ a₀ →
      ∑ i : σ, g.ofLp (a, i) * (starRingEnd ℂ) ((tensorState (ket a₀) ψ).ofLp (a, i)) = 0 := by
    intro a ha
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [ha]
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ hzero a ha) (fun h' ↦ absurd (Finset.mem_univ a₀) h')]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hg : g.ofLp (a₀, i) = 0 := by
    simp only [g, WithLp.ofLp_sub, Pi.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, tensorState_ofLp, ket_apply]
    rw [Finset.sum_eq_single a₀]
    · rw [← h.block_eq]; simp
    · intro a _ ha; exact Finset.sum_eq_zero fun j _ ↦ by simp [ha]
    · intro h'; exact absurd (Finset.mem_univ a₀) h'
  simp [hg]

/-- Exact overlap identity: `⟨a₀, ψ| U |a₀, φ⟩ = ⟨ψ| A |φ⟩` for any matrix `U` with top-left
block `A`. -/
theorem topLeftBlock_overlap {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) (U : Matrix (α × σ) (α × σ) ℂ)
    (ψ φ : EuclideanSpace ℂ σ) :
    inner ℂ (tensorState (ket a₀) ψ) (matCLM U (tensorState (ket a₀) φ)) =
      inner ℂ ψ (matCLM (topLeftBlock a₀ U) φ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, tensorState_ofLp,
    ket_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single a₀]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [↓reduceIte, one_mul]
    congr 1
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro a _ ha; exact Finset.sum_eq_zero fun j _ ↦ by simp [ha]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun i _ ↦ by simp [ha]
  · intro h; exact absurd (Finset.mem_univ a₀) h

/-- Exact overlap identity for an exact block encoding. -/
theorem exactBlockEncoding_overlap {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (h : IsExactBlockEncoding a₀ U A)
    (ψ φ : EuclideanSpace ℂ σ) :
    inner ℂ (tensorState (ket a₀) ψ) (matCLM U (tensorState (ket a₀) φ)) =
      inner ℂ ψ (matCLM A φ) := by
  rw [topLeftBlock_overlap, h.block_eq]

/-- Overlap perturbation bound for an `ε`-approximate block encoding `U` of `A`. -/
theorem approxBlockEncoding_overlap_error {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {ε : ℝ} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (h : IsApproxBlockEncoding a₀ ε U A)
    (ψ φ : EuclideanSpace ℂ σ) :
    ‖inner ℂ (tensorState (ket a₀) ψ) (matCLM U (tensorState (ket a₀) φ)) -
      inner ℂ ψ (matCLM A φ)‖ ≤ ε * ‖ψ‖ * ‖φ‖ := by
  rw [topLeftBlock_overlap, ← inner_sub_right, ← sub_apply, ← map_sub]
  calc ‖inner ℂ ψ (matCLM (topLeftBlock a₀ U - A) φ)‖
      ≤ ‖ψ‖ * ‖matCLM (topLeftBlock a₀ U - A) φ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (‖matCLM (topLeftBlock a₀ U - A)‖ * ‖φ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖topLeftBlock a₀ U - A‖ * ‖ψ‖ * ‖φ‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
    _ ≤ ε * ‖ψ‖ * ‖φ‖ := by
        gcongr
        exact h.norm_sub_le

/-! ### Helper lemmas on unitarity of Kronecker products, reindexing, and permutations -/

theorem kronecker_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU hV ⊢
  have hstar : (U ⊗ₖ V)ᴴ = Uᴴ ⊗ₖ Vᴴ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.conjTranspose_apply]
  rw [Matrix.star_eq_conjTranspose, hstar, ← Matrix.mul_kronecker_mul]
  rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, hU, hV,
    Matrix.one_kronecker_one]

theorem reindex_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U.reindex e e ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp e]
  have h1 := congrFun (congrFun hU (e.symm i)) (e.symm j)
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply] using h1

theorem permMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) : Equiv.Perm.permMatrix ℂ π ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, Matrix.one_apply]
  have hterm : ∀ k : ι,
      (if π i = k then (1 : ℂ) else 0) * star (if π j = k then (1 : ℂ) else 0) =
      if k = π i then (if π j = π i then 1 else 0) else 0 := by
    intro k
    by_cases h1 : k = π i
    · subst h1; by_cases h2 : π j = π i <;> simp [h2]
    · simp [Ne.symm h1, h1]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : π j ≠ π i := fun h ↦ hij (π.injective h).symm
    simp [hij, hne]

/-- Spectral norm is invariant under left and right unitary multiplication. -/
theorem l2_opNorm_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ‖U * A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · calc ‖U * A‖ ≤ ‖U‖ * ‖A‖ := Matrix.l2_opNorm_mul U A
      _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right (l2_opNorm_le_one_of_unitary hU) (norm_nonneg A)
      _ = ‖A‖ := one_mul _
  · have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hU' : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
    calc ‖A‖ = ‖Uᴴ * (U * A)‖ := by rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
      _ ≤ ‖Uᴴ‖ * ‖U * A‖ := Matrix.l2_opNorm_mul Uᴴ (U * A)
      _ ≤ 1 * ‖U * A‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_le_one_of_unitary hU') (norm_nonneg _)
      _ = ‖U * A‖ := one_mul _

theorem l2_opNorm_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖A * U‖ = ‖A‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul]
  have hU' : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
  rw [l2_opNorm_unitary_mul hU', Matrix.l2_opNorm_conjTranspose]

/-! ### Remark B.1: Immediate properties of block-encoding unitaries (`main.tex:689-696`) -/

/-- Trivially view a unitary `U` on `σ` as a unitary on `Unit × σ`. -/
def selfBlockEncoding {σ : Type*} (U : Matrix σ σ ℂ) : Matrix (Unit × σ) (Unit × σ) ℂ :=
  (1 : Matrix Unit Unit ℂ) ⊗ₖ U

/-- **Remark B.1(i) (`main.tex:692`)**: Any unitary `U` is an exact block encoding of itself. -/
theorem isExactBlockEncoding_self {σ : Type*} [Fintype σ] [DecidableEq σ]
    {U : Matrix σ σ ℂ} (hU : U ∈ Matrix.unitaryGroup σ ℂ) :
    IsExactBlockEncoding () (selfBlockEncoding U) U where
  unitary := kronecker_mem_unitaryGroup (one_mem _) hU
  block_eq := by ext i j; simp [selfBlockEncoding]

/-- Padding a block encoding `U` on the left by `I_m` (`I_m ⊗ U`). -/
def padBlockEncoding {α σ : Type*} (m : ℕ) (U : Matrix (α × σ) (α × σ) ℂ) :
    Matrix ((Fin m × α) × σ) ((Fin m × α) × σ) ℂ :=
  ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ U).reindex
    (Equiv.prodAssoc (Fin m) α σ).symm (Equiv.prodAssoc (Fin m) α σ).symm

/-- **Remark B.1(ii) (`main.tex:693`)**: If `U` is an exact block encoding of `A`, then `I_m ⊗ U`
is also an exact block encoding of `A` for any `m ≥ 1`. -/
theorem IsExactBlockEncoding.pad {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (h : IsExactBlockEncoding a₀ U A) (m : ℕ) [NeZero m] :
    IsExactBlockEncoding ((0 : Fin m), a₀) (padBlockEncoding m U) A where
  unitary := reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup (one_mem _) h.unitary)
  block_eq := by
    ext i j
    simp [padBlockEncoding, ← h.block_eq]

/-- Approximate version of Remark B.1(ii). -/
theorem IsApproxBlockEncoding.pad {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {ε : ℝ} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (h : IsApproxBlockEncoding a₀ ε U A) (m : ℕ) [NeZero m] :
    IsApproxBlockEncoding ((0 : Fin m), a₀) ε (padBlockEncoding m U) A where
  unitary := reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup (one_mem _) h.unitary)
  error_nonneg := h.error_nonneg
  norm_sub_le := by
    have hblk : topLeftBlock ((0 : Fin m), a₀) (padBlockEncoding m U) = topLeftBlock a₀ U := by
      ext i j; simp [padBlockEncoding]
    rw [hblk]
    exact h.norm_sub_le

/-- The Pauli-`Z` matrix `σ_z = diag(1, -1)`. -/
def pauliZMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -1]

theorem pauliZMatrix_mem_unitaryGroup : pauliZMatrix ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Remark B.1(iii) (`main.tex:694`)**: The identity matrix `I_m` is exact block-encoded by
`σ_z ⊗ I_m`. -/
theorem isExactBlockEncoding_pauliZ_kronecker_one (m : ℕ) :
    IsExactBlockEncoding (0 : Fin 2)
      (pauliZMatrix ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
      (1 : Matrix (Fin m) (Fin m) ℂ) where
  unitary := kronecker_mem_unitaryGroup pauliZMatrix_mem_unitaryGroup (one_mem _)
  block_eq := by
    ext i j
    simp [pauliZMatrix, Matrix.one_apply]

/-! ### Lemma B.1: Product of block-encoded operators (`main.tex:700-703`) -/

private def leftAssocEquiv (α₁ α₂ σ : Type*) : ((α₁ × α₂) × σ) ≃ α₂ × (α₁ × σ) where
  toFun p := (p.1.2, (p.1.1, p.2))
  invFun p := ((p.2.1, p.1), p.2.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

/-- Embed `U₁` acting on `(α₁, σ)` into `((α₁ × α₂) × σ)` by acting as identity on `α₂`. -/
def liftLeftBlock {α₁ α₂ σ : Type*} [DecidableEq α₂]
    (U₁ : Matrix (α₁ × σ) (α₁ × σ) ℂ) :
    Matrix ((α₁ × α₂) × σ) ((α₁ × α₂) × σ) ℂ :=
  ((1 : Matrix α₂ α₂ ℂ) ⊗ₖ U₁).reindex
    (leftAssocEquiv α₁ α₂ σ).symm (leftAssocEquiv α₁ α₂ σ).symm

/-- Embed `U₂` acting on `(α₂, σ)` into `((α₁ × α₂) × σ)` by acting as identity on `α₁`. -/
def liftRightBlock {α₁ α₂ σ : Type*} [DecidableEq α₁]
    (U₂ : Matrix (α₂ × σ) (α₂ × σ) ℂ) :
    Matrix ((α₁ × α₂) × σ) ((α₁ × α₂) × σ) ℂ :=
  ((1 : Matrix α₁ α₁ ℂ) ⊗ₖ U₂).reindex
    (Equiv.prodAssoc α₁ α₂ σ).symm (Equiv.prodAssoc α₁ α₂ σ).symm

/-- Unitary product construction for Lemma B.1 (`lemma: product`, `main.tex:700-703`), applying
`U₂` once and `U₁` once (circuit complexity `T₁ + T₂`). -/
def prodBlockEncoding {α₁ α₂ σ : Type*} [Fintype α₁] [Fintype α₂] [Fintype σ]
    [DecidableEq α₁] [DecidableEq α₂]
    (U₁ : Matrix (α₁ × σ) (α₁ × σ) ℂ) (U₂ : Matrix (α₂ × σ) (α₂ × σ) ℂ) :
    Matrix ((α₁ × α₂) × σ) ((α₁ × α₂) × σ) ℂ :=
  liftLeftBlock U₁ * liftRightBlock U₂

theorem topLeftBlock_prodBlockEncoding {α₁ α₂ σ : Type*} [Fintype α₁] [Fintype α₂] [Fintype σ]
    [DecidableEq α₁] [DecidableEq α₂] (a₁ : α₁) (a₂ : α₂)
    (U₁ : Matrix (α₁ × σ) (α₁ × σ) ℂ) (U₂ : Matrix (α₂ × σ) (α₂ × σ) ℂ) :
    topLeftBlock (a₁, a₂) (prodBlockEncoding U₁ U₂) =
      topLeftBlock a₁ U₁ * topLeftBlock a₂ U₂ := by
  ext i j
  simp only [topLeftBlock_apply, prodBlockEncoding, Matrix.mul_apply, Fintype.sum_prod_type,
    liftLeftBlock, liftRightBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Equiv.symm_symm, leftAssocEquiv, Equiv.prodAssoc,
    Equiv.coe_fn_mk, Matrix.one_apply]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single a₂]
    · simp
    · intro b₂ _ hb₂; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hb₂]
    · intro h; exact absurd (Finset.mem_univ a₂) h
  · intro b₁ _ hb₁
    exact Finset.sum_eq_zero fun b₂ _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hb₁]
  · intro h; exact absurd (Finset.mem_univ a₁) h

theorem prodBlockEncoding_mem_unitaryGroup {α₁ α₂ σ : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype σ] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq σ]
    {U₁ : Matrix (α₁ × σ) (α₁ × σ) ℂ} {U₂ : Matrix (α₂ × σ) (α₂ × σ) ℂ}
    (h₁ : U₁ ∈ Matrix.unitaryGroup (α₁ × σ) ℂ) (h₂ : U₂ ∈ Matrix.unitaryGroup (α₂ × σ) ℂ) :
    prodBlockEncoding U₁ U₂ ∈ Matrix.unitaryGroup ((α₁ × α₂) × σ) ℂ :=
  Submonoid.mul_mem _
    (reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup (one_mem _) h₁))
    (reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup (one_mem _) h₂))

/-- **Lemma B.1 (exact, `lemma: product`, `main.tex:700-703`)**: `prodBlockEncoding U₁ U₂` is an
exact unitary block encoding of `A₁ * A₂` using one application each of `U₁` and `U₂`. -/
theorem IsExactBlockEncoding.prod {α₁ α₂ σ : Type*} [Fintype α₁] [Fintype α₂] [Fintype σ]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq σ]
    {a₁ : α₁} {a₂ : α₂} {U₁ : Matrix (α₁ × σ) (α₁ × σ) ℂ} {U₂ : Matrix (α₂ × σ) (α₂ × σ) ℂ}
    {A₁ A₂ : Matrix σ σ ℂ}
    (h₁ : IsExactBlockEncoding a₁ U₁ A₁) (h₂ : IsExactBlockEncoding a₂ U₂ A₂) :
    IsExactBlockEncoding (a₁, a₂) (prodBlockEncoding U₁ U₂) (A₁ * A₂) where
  unitary := prodBlockEncoding_mem_unitaryGroup h₁.unitary h₂.unitary
  block_eq := by rw [topLeftBlock_prodBlockEncoding, h₁.block_eq, h₂.block_eq]

/-- **Lemma B.1 (approximate, `lemma: product`, `main.tex:700-703`)**: Error propagates as
`ε₁ * ‖A₂‖ + ε₂` (hence `≤ ε₁ + ε₂` when `‖A₂‖ ≤ 1`). -/
theorem IsApproxBlockEncoding.prod {α₁ α₂ σ : Type*} [Fintype α₁] [Fintype α₂] [Fintype σ]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq σ]
    {a₁ : α₁} {a₂ : α₂} {ε₁ ε₂ : ℝ}
    {U₁ : Matrix (α₁ × σ) (α₁ × σ) ℂ} {U₂ : Matrix (α₂ × σ) (α₂ × σ) ℂ}
    {A₁ A₂ : Matrix σ σ ℂ}
    (h₁ : IsApproxBlockEncoding a₁ ε₁ U₁ A₁) (h₂ : IsApproxBlockEncoding a₂ ε₂ U₂ A₂) :
    IsApproxBlockEncoding (a₁, a₂) (ε₁ * ‖A₂‖ + ε₂) (prodBlockEncoding U₁ U₂) (A₁ * A₂) where
  unitary :=
    Submonoid.mul_mem _
      (reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup (one_mem _) h₁.unitary))
      (reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup (one_mem _) h₂.unitary))
  error_nonneg := add_nonneg (mul_nonneg h₁.error_nonneg (norm_nonneg A₂)) h₂.error_nonneg
  norm_sub_le := by
    rw [topLeftBlock_prodBlockEncoding]
    have hU₁_blk : ‖topLeftBlock a₁ U₁‖ ≤ 1 :=
      (l2_opNorm_topLeftBlock_le a₁ U₁).trans (l2_opNorm_le_one_of_unitary h₁.unitary)
    calc ‖topLeftBlock a₁ U₁ * topLeftBlock a₂ U₂ - A₁ * A₂‖
        = ‖topLeftBlock a₁ U₁ * (topLeftBlock a₂ U₂ - A₂) +
            (topLeftBlock a₁ U₁ - A₁) * A₂‖ := by congr 1; noncomm_ring
      _ ≤ ‖topLeftBlock a₁ U₁ * (topLeftBlock a₂ U₂ - A₂)‖ +
            ‖(topLeftBlock a₁ U₁ - A₁) * A₂‖ := norm_add_le _ _
      _ ≤ ‖topLeftBlock a₁ U₁‖ * ‖topLeftBlock a₂ U₂ - A₂‖ +
            ‖topLeftBlock a₁ U₁ - A₁‖ * ‖A₂‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ 1 * ε₂ + ε₁ * ‖A₂‖ :=
          add_le_add (mul_le_mul hU₁_blk h₂.norm_sub_le (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_right h₁.norm_sub_le (norm_nonneg A₂))
      _ = ε₁ * ‖A₂‖ + ε₂ := by ring

/-- Conjugating a block encoding `U` by a system unitary `V` produces a block encoding of
`V * A * Vᴴ` with zero additional ancillas and unchanged approximation error. -/
def conjBlockEncoding {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq α]
    (V : Matrix σ σ ℂ) (U : Matrix (α × σ) (α × σ) ℂ) : Matrix (α × σ) (α × σ) ℂ :=
  ((1 : Matrix α α ℂ) ⊗ₖ V) * U * ((1 : Matrix α α ℂ) ⊗ₖ Vᴴ)

theorem topLeftBlock_conjBlockEncoding {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq α]
    (a₀ : α) (V : Matrix σ σ ℂ) (U : Matrix (α × σ) (α × σ) ℂ) :
    topLeftBlock a₀ (conjBlockEncoding V U) = V * topLeftBlock a₀ U * Vᴴ := by
  ext i j
  simp only [topLeftBlock_apply, conjBlockEncoding, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a₀]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [↓reduceIte, one_mul]
    congr 1
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b _ hb; exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  · intro b _ hb; exact Finset.sum_eq_zero fun k _ ↦ by simp [hb]
  · intro h; exact absurd (Finset.mem_univ a₀) h

theorem conjBlockEncoding_mem_unitaryGroup {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {U : Matrix (α × σ) (α × σ) ℂ} {V : Matrix σ σ ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) (hV : V ∈ Matrix.unitaryGroup σ ℂ) :
    conjBlockEncoding V U ∈ Matrix.unitaryGroup (α × σ) ℂ := by
  have hV' : Vᴴ ∈ Matrix.unitaryGroup σ ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hV
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (kronecker_mem_unitaryGroup (one_mem _) hV) hU)
    (kronecker_mem_unitaryGroup (one_mem _) hV')

theorem IsExactBlockEncoding.conj {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {U : Matrix (α × σ) (α × σ) ℂ}
    {A V : Matrix σ σ ℂ}
    (hU : IsExactBlockEncoding a₀ U A) (hV : V ∈ Matrix.unitaryGroup σ ℂ) :
    IsExactBlockEncoding a₀ (conjBlockEncoding V U) (V * A * Vᴴ) where
  unitary := conjBlockEncoding_mem_unitaryGroup hU.unitary hV
  block_eq := by rw [topLeftBlock_conjBlockEncoding, hU.block_eq]

theorem IsApproxBlockEncoding.conj {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {ε : ℝ} {U : Matrix (α × σ) (α × σ) ℂ}
    {A V : Matrix σ σ ℂ}
    (hU : IsApproxBlockEncoding a₀ ε U A) (hV : V ∈ Matrix.unitaryGroup σ ℂ) :
    IsApproxBlockEncoding a₀ ε (conjBlockEncoding V U) (V * A * Vᴴ) where
  unitary := by
    have hV' : Vᴴ ∈ Matrix.unitaryGroup σ ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hV
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (kronecker_mem_unitaryGroup (one_mem _) hV) hU.unitary)
      (kronecker_mem_unitaryGroup (one_mem _) hV')
  error_nonneg := hU.error_nonneg
  norm_sub_le := by
    have hV' : Vᴴ ∈ Matrix.unitaryGroup σ ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hV
    rw [topLeftBlock_conjBlockEncoding]
    have hfact : V * topLeftBlock a₀ U * Vᴴ - V * A * Vᴴ =
        V * ((topLeftBlock a₀ U - A) * Vᴴ) := by noncomm_ring
    rw [hfact, l2_opNorm_unitary_mul hV, l2_opNorm_mul_unitary _ hV']
    exact hU.norm_sub_le

/-! ### Lemma B.2: Tensor product of block-encoded operators (`main.tex:705-707`) -/

private def swapMidEquiv (α₁ α₂ σ₁ σ₂ : Type*) :
    ((α₁ × α₂) × (σ₁ × σ₂)) ≃ (α₁ × σ₁) × (α₂ × σ₂) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

/-- Binary tensor product of block-encoding unitaries. -/
def tensorBlockEncoding {α₁ α₂ σ₁ σ₂ : Type*}
    (U₁ : Matrix (α₁ × σ₁) (α₁ × σ₁) ℂ) (U₂ : Matrix (α₂ × σ₂) (α₂ × σ₂) ℂ) :
    Matrix ((α₁ × α₂) × (σ₁ × σ₂)) ((α₁ × α₂) × (σ₁ × σ₂)) ℂ :=
  (U₁ ⊗ₖ U₂).reindex (swapMidEquiv α₁ α₂ σ₁ σ₂).symm (swapMidEquiv α₁ α₂ σ₁ σ₂).symm

theorem IsExactBlockEncoding.tensor {α₁ α₂ σ₁ σ₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype σ₁] [Fintype σ₂]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq σ₁] [DecidableEq σ₂]
    {a₁ : α₁} {a₂ : α₂}
    {U₁ : Matrix (α₁ × σ₁) (α₁ × σ₁) ℂ} {U₂ : Matrix (α₂ × σ₂) (α₂ × σ₂) ℂ}
    {M₁ : Matrix σ₁ σ₁ ℂ} {M₂ : Matrix σ₂ σ₂ ℂ}
    (h₁ : IsExactBlockEncoding a₁ U₁ M₁) (h₂ : IsExactBlockEncoding a₂ U₂ M₂) :
    IsExactBlockEncoding (a₁, a₂) (tensorBlockEncoding U₁ U₂) (M₁ ⊗ₖ M₂) where
  unitary := reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup h₁.unitary h₂.unitary)
  block_eq := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [tensorBlockEncoding, swapMidEquiv, ← h₁.block_eq, ← h₂.block_eq]

/-- `m`-fold tensor product of square matrices `M r` (`r : Fin m`) on `∀ r, σ r`. -/
def piTensorMatrix {m : ℕ} {σ : Fin m → Type*} (M : ∀ r, Matrix (σ r) (σ r) ℂ) :
    Matrix (∀ r, σ r) (∀ r, σ r) ℂ :=
  Matrix.of fun f g ↦ ∏ r : Fin m, M r (f r) (g r)

@[simp]
theorem piTensorMatrix_apply {m : ℕ} {σ : Fin m → Type*} (M : ∀ r, Matrix (σ r) (σ r) ℂ)
    (f g : ∀ r, σ r) : piTensorMatrix M f g = ∏ r : Fin m, M r (f r) (g r) := by
  rfl

/-- `m`-fold tensor product of block-encoding unitaries `U r` (`r : Fin m`), corresponding to
Lemma B.2 (`lemma: tensorproduct`, `main.tex:705-707`), using a single application of each `U r`. -/
def piTensorBlockEncoding {m : ℕ} {α σ : Fin m → Type*}
    (U : ∀ r, Matrix (α r × σ r) (α r × σ r) ℂ) :
    Matrix ((∀ r, α r) × (∀ r, σ r)) ((∀ r, α r) × (∀ r, σ r)) ℂ :=
  Matrix.of fun p q ↦ ∏ r : Fin m, U r (p.1 r, p.2 r) (q.1 r, q.2 r)

theorem piTensorBlockEncoding_mem_unitaryGroup {m : ℕ} {α σ : Fin m → Type*}
    [∀ r, Fintype (α r)] [∀ r, Fintype (σ r)]
    [∀ r, DecidableEq (α r)] [∀ r, DecidableEq (σ r)]
    {U : ∀ r, Matrix (α r × σ r) (α r × σ r) ℂ}
    (hU : ∀ r, U r ∈ Matrix.unitaryGroup (α r × σ r) ℂ) :
    piTensorBlockEncoding U ∈ Matrix.unitaryGroup ((∀ r, α r) × (∀ r, σ r)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a, f⟩ ⟨a', f'⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    piTensorBlockEncoding, Matrix.of_apply, Matrix.one_apply]
  let e : ((∀ r, α r) × (∀ r, σ r)) ≃ (∀ r, α r × σ r) :=
    { toFun := fun p r ↦ (p.1 r, p.2 r)
      invFun := fun h ↦ (fun r ↦ (h r).1, fun r ↦ (h r).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e.symm]
  have hprod : ∑ h : (∀ r : Fin m, α r × σ r),
      (∏ r : Fin m, U r (a r, f r) (h r)) * star (∏ r : Fin m, U r (a' r, f' r) (h r)) =
      ∏ r : Fin m, ∑ y : α r × σ r,
        U r (a r, f r) y * star (U r (a' r, f' r) y) := by
    have hterm : ∀ h : (∀ r : Fin m, α r × σ r),
        (∏ r : Fin m, U r (a r, f r) (h r)) * star (∏ r : Fin m, U r (a' r, f' r) (h r)) =
        ∏ r : Fin m, U r (a r, f r) (h r) * star (U r (a' r, f' r) (h r)) := fun h ↦ by
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    exact (Fintype.prod_sum fun r y ↦ U r (a r, f r) y * star (U r (a' r, f' r) y)).symm
  change ∑ h : (∀ r : Fin m, α r × σ r),
      (∏ r : Fin m, U r (a r, f r) (h r)) * star (∏ r : Fin m, U r (a' r, f' r) (h r)) = _
  rw [hprod]
  have hfactor : ∀ r : Fin m,
      ∑ y : α r × σ r, U r (a r, f r) y * star (U r (a' r, f' r) y) =
        if (a r, f r) = (a' r, f' r) then (1 : ℂ) else 0 := by
    intro r
    have hu := Matrix.mem_unitaryGroup_iff.mp (hU r)
    have hij := congrFun (congrFun hu (a r, f r)) (a' r, f' r)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hij
  simp_rw [hfactor]
  by_cases hEq : (a, f) = (a', f')
  · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; simp
  · simp only [hEq, ↓reduceIte]
    have hex : ∃ r : Fin m, (a r, f r) ≠ (a' r, f' r) := by
      by_contra hall
      push Not at hall
      apply hEq
      exact Prod.ext (funext fun r ↦ congrArg Prod.fst (hall r))
        (funext fun r ↦ congrArg Prod.snd (hall r))
    obtain ⟨r, hr⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

theorem topLeftBlock_piTensorBlockEncoding {m : ℕ} {α σ : Fin m → Type*}
    (a₀ : ∀ r, α r) (U : ∀ r, Matrix (α r × σ r) (α r × σ r) ℂ) :
    topLeftBlock a₀ (piTensorBlockEncoding U) =
      piTensorMatrix fun r ↦ topLeftBlock (a₀ r) (U r) := by
  ext f g
  simp [topLeftBlock_apply, piTensorBlockEncoding, piTensorMatrix_apply]

/-- **Lemma B.2 (`lemma: tensorproduct`, `main.tex:705-707`)**: Given exact unitary block
encodings `U r` of `M r` for `r = 1, ..., m`, `piTensorBlockEncoding U` is an exact unitary
block encoding of `⨂_{r=1}^m M r` using a single application of each `U r`. -/
theorem IsExactBlockEncoding.piTensor {m : ℕ} {α σ : Fin m → Type*}
    [∀ r, Fintype (α r)] [∀ r, Fintype (σ r)]
    [∀ r, DecidableEq (α r)] [∀ r, DecidableEq (σ r)]
    {a₀ : ∀ r, α r}
    {U : ∀ r, Matrix (α r × σ r) (α r × σ r) ℂ}
    {M : ∀ r, Matrix (σ r) (σ r) ℂ}
    (hU : ∀ r, IsExactBlockEncoding (a₀ r) (U r) (M r)) :
    IsExactBlockEncoding a₀ (piTensorBlockEncoding U) (piTensorMatrix M) where
  unitary := piTensorBlockEncoding_mem_unitaryGroup fun r ↦ (hU r).unitary
  block_eq := by
    rw [topLeftBlock_piTensorBlockEncoding]
    congr 1; funext r; exact (hU r).block_eq

/-- Spectral norm bound for a single-slot tensor perturbation `I^{⊗ r} ⊗ (A - B) ⊗ I^{⊗(m-1-r)}`.
-/
theorem piTensorMatrix_norm_single_sub {m : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
    (r : Fin m) (A B : Matrix σ σ ℂ) :
    ‖piTensorMatrix (fun s : Fin m ↦ if s = r then A else (1 : Matrix σ σ ℂ)) -
      piTensorMatrix (fun s : Fin m ↦ if s = r then B else (1 : Matrix σ σ ℂ))‖ ≤ ‖A - B‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A - B)) fun x ↦ ?_
  have hsq : ‖matCLM
      (piTensorMatrix (fun s : Fin m ↦ if s = r then A else (1 : Matrix σ σ ℂ)) -
       piTensorMatrix (fun s : Fin m ↦ if s = r then B else (1 : Matrix σ σ ℂ))) x‖ ^ 2 ≤
      (‖A - B‖ * ‖x‖) ^ 2 := by
    let e : (Fin m → σ) ≃ ({ s : Fin m // s ≠ r } → σ) × σ :=
      { toFun := fun f ↦ (fun s ↦ f s.1, f r)
        invFun := fun p s ↦ if h : s = r then p.2 else p.1 ⟨s, h⟩
        left_inv := fun f ↦ funext fun s ↦ by by_cases h : s = r <;> simp [h]
        right_inv := fun ⟨g, v⟩ ↦ Prod.ext (funext fun ⟨s, hs⟩ ↦ by simp [hs]) (by simp) }
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    let slice : EuclideanSpace ℂ σ := WithLp.toLp 2 fun v ↦ x.ofLp (e.symm (g, v))
    have hslice : ∑ v : σ, ‖(matCLM
        (piTensorMatrix (fun s : Fin m ↦ if s = r then A else (1 : Matrix σ σ ℂ)) -
         piTensorMatrix (fun s : Fin m ↦ if s = r then B else (1 : Matrix σ σ ℂ))) x).ofLp
          (e.symm (g, v))‖ ^ 2 =
        ‖matCLM (A - B) slice‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.sub_apply,
        piTensorMatrix_apply]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single g]
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hprodA : ∏ s : Fin m, (if s = r then A else (1 : Matrix σ σ ℂ))
            (e.symm (g, v) s) (e.symm (g, w) s) = A v w := by
          rw [Finset.prod_eq_single r]
          · simp [e]
          · intro s _ hs; simp [e, hs, Matrix.one_apply]
          · intro h; exact absurd (Finset.mem_univ r) h
        have hprodB : ∏ s : Fin m, (if s = r then B else (1 : Matrix σ σ ℂ))
            (e.symm (g, v) s) (e.symm (g, w) s) = B v w := by
          rw [Finset.prod_eq_single r]
          · simp [e]
          · intro s _ hs; simp [e, hs, Matrix.one_apply]
          · intro h; exact absurd (Finset.mem_univ r) h
        rw [hprodA, hprodB]
      · intro g' _ hg'
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hex : ∃ s : { s : Fin m // s ≠ r }, g s ≠ g' s := by
          by_contra hall; push Not at hall; exact hg' (funext hall).symm
        obtain ⟨⟨s, hs⟩, hgs⟩ := hex
        have hzero : ∀ M : Matrix σ σ ℂ,
            ∏ t : Fin m, (if t = r then M else (1 : Matrix σ σ ℂ))
              (e.symm (g, v) t) (e.symm (g', w) t) = 0 := fun M ↦
          Finset.prod_eq_zero (Finset.mem_univ s) (by simp [e, hs, hgs])
        rw [hzero A, hzero B, sub_self, zero_mul]
      · intro h; exact absurd (Finset.mem_univ g) h
    rw [hslice]
    have hle : ‖matCLM (A - B) slice‖ ≤ ‖A - B‖ * ‖slice‖ := by
      have h0 := ContinuousLinearMap.le_opNorm (matCLM (A - B)) slice
      rw [Matrix.l2_opNorm_toEuclideanCLM] at h0
      exact h0
    have hsq' : ‖matCLM (A - B) slice‖ ^ 2 ≤ (‖A - B‖ * ‖slice‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    simpa [mul_pow, EuclideanSpace.norm_sq_eq, slice] using hsq'
  have h1 : 0 ≤ ‖matCLM
      (piTensorMatrix (fun s : Fin m ↦ if s = r then A else (1 : Matrix σ σ ℂ)) -
       piTensorMatrix (fun s : Fin m ↦ if s = r then B else (1 : Matrix σ σ ℂ))) x‖ :=
    norm_nonneg _
  have h2 : 0 ≤ ‖A - B‖ * ‖x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-! ### Lemma B.3: Linear combination of block-encoded operators (`main.tex:709-712`) -/

/-- Explicit Householder state-preparation unitary mapping `|i₀⟩` to any unit vector `v : ι → ℂ`.
-/
noncomputable def statePrepUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (v : ι → ℂ) : Matrix ι ι ℂ :=
  let θ : ℂ := if v i₀ = 0 then 1 else v i₀ / (‖v i₀‖ : ℂ)
  let u : ι → ℂ := fun i ↦ star θ * v i
  let w : ι → ℂ := fun i ↦ (if i = i₀ then (1 : ℂ) else 0) - u i
  let nw : ℝ := ∑ i, ‖w i‖ ^ 2
  if nw = 0 then θ • (1 : Matrix ι ι ℂ)
  else θ • ((1 : Matrix ι ι ℂ) - ((2 : ℂ) / (nw : ℂ)) • Matrix.vecMulVec w (star w))

private lemma statePrepUnitary_phase_norm {z : ℂ} :
    ‖(if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ))‖ = 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte, norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.mpr hz)

private lemma statePrepUnitary_phase_mul_self {z : ℂ} :
    star (if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte, map_div₀, RCLike.star_def, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div, Complex.conj_mul']
    have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp [hne]

/-- `statePrepUnitary i₀ v` is a unitary matrix for any vector `v`. -/
theorem statePrepUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (v : ι → ℂ) :
    statePrepUnitary i₀ v ∈ Matrix.unitaryGroup ι ℂ := by
  unfold statePrepUnitary
  set θ : ℂ := if v i₀ = 0 then 1 else v i₀ / (‖v i₀‖ : ℂ)
  set u : ι → ℂ := fun i ↦ star θ * v i
  set w : ι → ℂ := fun i ↦ (if i = i₀ then (1 : ℂ) else 0) - u i
  set nw : ℝ := ∑ i, ‖w i‖ ^ 2
  have hθ : θ * star θ = 1 := by
    rw [Complex.star_def, Complex.mul_conj', statePrepUnitary_phase_norm]
    norm_num
  change (if nw = 0 then θ • (1 : Matrix ι ι ℂ)
    else θ • ((1 : Matrix ι ι ℂ) - ((2 : ℂ) / (nw : ℂ)) • Matrix.vecMulVec w (star w))) ∈
    Matrix.unitaryGroup ι ℂ
  by_cases hnw : nw = 0
  · simp only [hnw, ↓reduceIte, Matrix.mem_unitaryGroup_iff]
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_one, Matrix.mul_one,
      hθ, one_smul]
  · simp only [hnw, ↓reduceIte, Matrix.mem_unitaryGroup_iff]
    set c : ℂ := (2 : ℂ) / (nw : ℂ)
    set H : Matrix ι ι ℂ := (1 : Matrix ι ι ℂ) - c • Matrix.vecMulVec w (star w)
    have hc_star : star c = c := by simp [c]
    have hH_star : star H = H := by
      ext i j
      simp [H, Matrix.one_apply, Matrix.vecMulVec_apply, hc_star, eq_comm, mul_comm]
    have hww : ∑ k, star (w k) * w k = (nw : ℂ) := by
      simp only [nw, Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul']
    have hH2 : H * H = 1 := by
      have hexp : H * H = 1 - ((2 : ℂ) * c) • Matrix.vecMulVec w (star w) +
          (c * c) • (Matrix.vecMulVec w (star w) * Matrix.vecMulVec w (star w)) := by
        simp only [H, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul]
        ext i j; simp; ring
      have hquad : Matrix.vecMulVec w (star w) * Matrix.vecMulVec w (star w) =
          (nw : ℂ) • Matrix.vecMulVec w (star w) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
          Pi.star_apply]
        calc ∑ k, w i * star (w k) * (w k * star (w j))
            = (∑ k, star (w k) * w k) * (w i * star (w j)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (nw : ℂ) * (w i * star (w j)) := by rw [hww]
      rw [hexp, hquad, smul_smul]
      have hnwC : (nw : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnw
      have hcancel : c * c * (nw : ℂ) = 2 * c := by
        simp only [c]; field_simp [hnwC]
      rw [hcancel, sub_add_cancel]
    calc (θ • H) * star (θ • H)
        = (θ * star θ) • (H * star H) := by
          rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [hθ, hH_star, hH2, one_smul]

/-- The `i₀`-th column of `statePrepUnitary i₀ v` equals `v` whenever `∑ i, ‖v i‖ ^ 2 = 1`. -/
theorem statePrepUnitary_apply_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (v : ι → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (i : ι) :
    statePrepUnitary i₀ v i i₀ = v i := by
  unfold statePrepUnitary
  set θ : ℂ := if v i₀ = 0 then 1 else v i₀ / (‖v i₀‖ : ℂ)
  set u : ι → ℂ := fun k ↦ star θ * v k
  set w : ι → ℂ := fun k ↦ (if k = i₀ then (1 : ℂ) else 0) - u k
  set nw : ℝ := ∑ k, ‖w k‖ ^ 2
  have hθ_norm : ‖θ‖ = 1 := statePrepUnitary_phase_norm
  have hθ_mul : θ * star θ = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hθ_norm]; norm_num
  have hu0 : u i₀ = (‖v i₀‖ : ℂ) := statePrepUnitary_phase_mul_self
  have hu_norm : ∑ k, ‖u k‖ ^ 2 = 1 := by
    simpa [u, norm_mul, hθ_norm] using hv
  have hnw_eq : nw = 2 * (1 - ‖v i₀‖) := by
    have hsplit : nw = ‖(1 : ℂ) - u i₀‖ ^ 2 + ∑ k ∈ Finset.univ.erase i₀, ‖u k‖ ^ 2 := by
      simp only [nw, w]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ i₀ := Finset.ne_of_mem_erase hk
        simp [hne]
    have hrest : ∑ k ∈ Finset.univ.erase i₀, ‖u k‖ ^ 2 = 1 - ‖v i₀‖ ^ 2 := by
      have hsum := Finset.add_sum_erase Finset.univ (fun k ↦ ‖u k‖ ^ 2) (Finset.mem_univ i₀)
      rw [hu_norm, hu0, Complex.norm_real, norm_norm] at hsum
      linarith
    have hfirst : ‖(1 : ℂ) - u i₀‖ ^ 2 = (1 - ‖v i₀‖) ^ 2 := by
      rw [hu0, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    rw [hsplit, hfirst, hrest]
    ring
  by_cases hnw : nw = 0
  · simp only [hnw, ↓reduceIte]
    have hw_zero : ∀ k, w k = 0 := fun k ↦ by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖w j‖)).mp hnw k
        (Finset.mem_univ k)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
    have hwi : u i = if i = i₀ then 1 else 0 := (sub_eq_zero.mp (hw_zero i)).symm
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [← hwi]
    simp only [u, ← mul_assoc, hθ_mul, one_mul]
  · simp only [hnw, ↓reduceIte]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Pi.star_apply]
    have hw0 : star (w i₀) = ((1 - ‖v i₀‖ : ℝ) : ℂ) := by simp [w, hu0]
    have h1m : (1 - ‖v i₀‖ : ℝ) ≠ 0 := by
      intro h0
      exact hnw (by rw [hnw_eq, h0, mul_zero])
    have h1mC : ((1 - ‖v i₀‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1m
    have hratio : (2 : ℂ) / (nw : ℂ) * star (w i₀) = 1 := by
      rw [hw0, hnw_eq, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [h1mC]
    have hstep : (if i = i₀ then (1 : ℂ) else 0) - (2 : ℂ) / (nw : ℂ) * (w i * star (w i₀)) =
        u i := by
      calc (if i = i₀ then (1 : ℂ) else 0) - (2 : ℂ) / (nw : ℂ) * (w i * star (w i₀))
          = (if i = i₀ then (1 : ℂ) else 0) - w i * ((2 : ℂ) / (nw : ℂ) * star (w i₀)) := by ring
        _ = (if i = i₀ then (1 : ℂ) else 0) - w i := by rw [hratio, mul_one]
        _ = u i := by simp [w]
    rw [hstep]
    simp only [u, ← mul_assoc, hθ_mul, one_mul]

/-- Block-diagonal SELECT unitary `⨁ᵢ sᵢ Uᵢ` on `(ι × α) × σ`. -/
def selectUnitary {ι α σ : Type*} [DecidableEq ι]
    (s : ι → ℂ) (U : ι → Matrix (α × σ) (α × σ) ℂ) :
    Matrix ((ι × α) × σ) ((ι × α) × σ) ℂ :=
  Matrix.of fun p q ↦ if p.1.1 = q.1.1 then s p.1.1 * U p.1.1 (p.1.2, p.2) (q.1.2, q.2) else 0

theorem selectUnitary_mem_unitaryGroup {ι α σ : Type*} [Fintype ι] [Fintype α] [Fintype σ]
    [DecidableEq ι] [DecidableEq α] [DecidableEq σ]
    (s : ι → ℂ) (hs : ∀ k, ‖s k‖ = 1)
    (U : ι → Matrix (α × σ) (α × σ) ℂ) (hU : ∀ k, U k ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    selectUnitary s U ∈ Matrix.unitaryGroup ((ι × α) × σ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨⟨k₁, a₁⟩, i₁⟩ ⟨⟨k₂, a₂⟩, i₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    selectUnitary, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hk : k₁ = k₂
  · subst hk
    have hsum : ∑ k : ι, ∑ a : α, ∑ i : σ,
        (if k₁ = k then s k₁ * U k₁ (a₁, i₁) (a, i) else 0) *
          star (if k₁ = k then s k₁ * U k₁ (a₂, i₂) (a, i) else 0) =
        (s k₁ * star (s k₁)) *
          ∑ p : α × σ, U k₁ (a₁, i₁) p * star (U k₁ (a₂, i₂) p) := by
      rw [Finset.sum_eq_single k₁]
      · simp only [↓reduceIte, star_mul', Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      · intro k _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    rw [hsum]
    have hs1 : s k₁ * star (s k₁) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hs k₁]; norm_num
    have hu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (hU k₁)) (a₁, i₁)) (a₂, i₂)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hu
    rw [hs1, one_mul, hu]
    by_cases ha : a₁ = a₂ <;> by_cases hi : i₁ = i₂ <;> simp [ha, hi]
  · have hzero : ∑ k : ι, ∑ a : α, ∑ i : σ,
        (if k₁ = k then s k₁ * U k₁ (a₁, i₁) (a, i) else 0) *
          star (if k₂ = k then s k₂ * U k₂ (a₂, i₂) (a, i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun a _ ↦
        Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : k₁ = k
      · subst h1; simp [Ne.symm hk]
      · simp [h1]
    rw [hzero]
    have hne : ((k₁, a₁), i₁) ≠ ((k₂, a₂), i₂) := fun h ↦ hk (congrArg (fun p ↦ p.1.1) h)
    simp [hne]

/-- General weighted LCU unitary `(Pᴴ ⊗ I) · SELECT · (P ⊗ I)` for coefficients `c : Fin m → ℂ`
with `L = ∑ k, ‖c k‖ > 0`. -/
noncomputable def weightedLcuBlockEncoding {m : ℕ} [NeZero m] {α σ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (c : Fin m → ℂ) (U : Fin m → Matrix (α × σ) (α × σ) ℂ) :
    Matrix ((Fin m × α) × σ) ((Fin m × α) × σ) ℂ :=
  let L : ℝ := ∑ k, ‖c k‖
  let v : Fin m → ℂ := fun k ↦ (((‖c k‖ / L).sqrt : ℝ) : ℂ)
  let ph : Fin m → ℂ := fun k ↦ if c k = 0 then 1 else c k / (‖c k‖ : ℂ)
  let P : Matrix (Fin m) (Fin m) ℂ := statePrepUnitary 0 v
  let Pext : Matrix ((Fin m × α) × σ) ((Fin m × α) × σ) ℂ :=
    (P ⊗ₖ (1 : Matrix (α × σ) (α × σ) ℂ)).reindex
      (Equiv.prodAssoc (Fin m) α σ).symm (Equiv.prodAssoc (Fin m) α σ).symm
  Pextᴴ * selectUnitary ph U * Pext

theorem weightedLcuBlockEncoding_mem_unitaryGroup {m : ℕ} [NeZero m] {α σ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (c : Fin m → ℂ) (U : Fin m → Matrix (α × σ) (α × σ) ℂ)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    weightedLcuBlockEncoding c U ∈ Matrix.unitaryGroup ((Fin m × α) × σ) ℂ := by
  unfold weightedLcuBlockEncoding
  set Pext : Matrix ((Fin m × α) × σ) ((Fin m × α) × σ) ℂ :=
    (statePrepUnitary (0 : Fin m) (fun k ↦ (((‖c k‖ / ∑ j, ‖c j‖).sqrt : ℝ) : ℂ)) ⊗ₖ
      (1 : Matrix (α × σ) (α × σ) ℂ)).reindex
      (Equiv.prodAssoc (Fin m) α σ).symm (Equiv.prodAssoc (Fin m) α σ).symm
  have hP : statePrepUnitary (0 : Fin m)
      (fun k ↦ (((‖c k‖ / ∑ j, ‖c j‖).sqrt : ℝ) : ℂ)) ∈ Matrix.unitaryGroup (Fin m) ℂ :=
    statePrepUnitary_mem_unitaryGroup _ _
  have hPext : Pext ∈ Matrix.unitaryGroup ((Fin m × α) × σ) ℂ :=
    reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup hP (one_mem _))
  have hPext' : Pextᴴ ∈ Matrix.unitaryGroup ((Fin m × α) × σ) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hPext
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ hPext'
      (selectUnitary_mem_unitaryGroup _ (fun _ ↦ statePrepUnitary_phase_norm) U hU))
    hPext

theorem topLeftBlock_weightedLcuBlockEncoding {m : ℕ} [NeZero m] {α σ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (a₀ : α) (c : Fin m → ℂ) (hL : 0 < ∑ k, ‖c k‖)
    (U : Fin m → Matrix (α × σ) (α × σ) ℂ) :
    topLeftBlock ((0 : Fin m), a₀) (weightedLcuBlockEncoding c U) =
      ((∑ k, ‖c k‖ : ℝ) : ℂ)⁻¹ • ∑ k : Fin m, c k • topLeftBlock a₀ (U k) := by
  unfold weightedLcuBlockEncoding
  set L : ℝ := ∑ k, ‖c k‖
  set v : Fin m → ℂ := fun k ↦ (((‖c k‖ / L).sqrt : ℝ) : ℂ)
  set ph : Fin m → ℂ := fun k ↦ if c k = 0 then 1 else c k / (‖c k‖ : ℂ)
  set P : Matrix (Fin m) (Fin m) ℂ := statePrepUnitary 0 v
  have hv_norm : ∑ k : Fin m, ‖v k‖ ^ 2 = 1 := by
    have h1 : ∀ k : Fin m, ‖v k‖ ^ 2 = ‖c k‖ / L := fun k ↦ by
      simp only [v, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (div_nonneg (norm_nonneg _) hL.le)
    simp_rw [h1, ← Finset.sum_div]
    exact div_self hL.ne'
  have hP0 : ∀ k, P k 0 = v k := statePrepUnitary_apply_col 0 v hv_norm
  ext i j
  simp only [topLeftBlock_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, selectUnitary, Matrix.of_apply, Equiv.symm_symm, Equiv.prodAssoc,
    Equiv.coe_fn_mk, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hcollapse :
      ∑ k : Fin m, ∑ a : α, ∑ l : σ,
        (∑ k' : Fin m, ∑ a' : α, ∑ l' : σ,
          star (P k' 0 * if (a', l') = (a₀, i) then (1 : ℂ) else 0) *
            if k' = k then ph k' * U k' (a', l') (a, l) else 0) *
        (P k 0 * if (a, l) = (a₀, j) then (1 : ℂ) else 0) =
      ∑ k : Fin m, star (P k 0) * ph k * P k 0 * U k (a₀, i) (a₀, j) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single a₀]
          · rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, mul_one]; ring
            · intro l' _ hl'; simp [hl']
            · intro h; exact absurd (Finset.mem_univ i) h
          · intro a' _ ha'; refine Finset.sum_eq_zero fun l' _ ↦ by simp [ha']
          · intro h; exact absurd (Finset.mem_univ a₀) h
        · intro k' _ hk'; refine Finset.sum_eq_zero fun a' _ ↦
            Finset.sum_eq_zero fun l' _ ↦ by simp [hk']
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro a _ ha; refine Finset.sum_eq_zero fun l _ ↦ by simp [ha]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  rw [hcollapse, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hP0 k]
  have hcoeff : star (v k) * ph k * v k = (L : ℂ)⁻¹ * c k := by
    have hvsq : star (v k) * v k = ((‖c k‖ / L : ℝ) : ℂ) := by
      simp only [v, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [Real.mul_self_sqrt (div_nonneg (norm_nonneg _) hL.le)]
    calc star (v k) * ph k * v k = (star (v k) * v k) * ph k := by ring
      _ = ((‖c k‖ / L : ℝ) : ℂ) * ph k := by rw [hvsq]
      _ = (L : ℂ)⁻¹ * c k := by
        by_cases hck : c k = 0
        · simp [hck]
        · simp only [ph, hck, ↓reduceIte, Complex.ofReal_div]
          have hnc : (‖c k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hck)
          field_simp [hnc]
  rw [hcoeff]; ring

/-- Weighted LCU exact block encoding theorem. -/
theorem IsExactBlockEncoding.weightedLcu {m : ℕ} [NeZero m] {α σ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {a₀ : α} {c : Fin m → ℂ} (hL : 0 < ∑ k, ‖c k‖)
    {U : Fin m → Matrix (α × σ) (α × σ) ℂ} {A : Fin m → Matrix σ σ ℂ}
    (hU : ∀ k, IsExactBlockEncoding a₀ (U k) (A k)) :
    IsExactBlockEncoding ((0 : Fin m), a₀) (weightedLcuBlockEncoding c U)
      (((∑ k, ‖c k‖ : ℝ) : ℂ)⁻¹ • ∑ k, c k • A k) where
  unitary := weightedLcuBlockEncoding_mem_unitaryGroup c U (fun k ↦ (hU k).unitary)
  block_eq := by
    rw [topLeftBlock_weightedLcuBlockEncoding a₀ c hL U]
    simp_rw [fun k ↦ (hU k).block_eq]

/-- Weighted LCU approximate block encoding theorem. -/
theorem IsApproxBlockEncoding.weightedLcu {m : ℕ} [NeZero m] {α σ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {a₀ : α} {c : Fin m → ℂ} (hL : 0 < ∑ k, ‖c k‖) {ε : Fin m → ℝ}
    {U : Fin m → Matrix (α × σ) (α × σ) ℂ} {A : Fin m → Matrix σ σ ℂ}
    (hU : ∀ k, IsApproxBlockEncoding a₀ (ε k) (U k) (A k)) :
    IsApproxBlockEncoding ((0 : Fin m), a₀)
      ((∑ k, ‖c k‖)⁻¹ * ∑ k, ‖c k‖ * ε k) (weightedLcuBlockEncoding c U)
      (((∑ k, ‖c k‖ : ℝ) : ℂ)⁻¹ • ∑ k, c k • A k) where
  unitary := weightedLcuBlockEncoding_mem_unitaryGroup c U (fun k ↦ (hU k).unitary)
  error_nonneg := mul_nonneg (inv_nonneg.mpr hL.le)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (hU k).error_nonneg)
  norm_sub_le := by
    rw [topLeftBlock_weightedLcuBlockEncoding a₀ c hL U, ← smul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hL.le)
    calc ‖∑ k : Fin m, c k • (topLeftBlock a₀ (U k) - A k)‖
        ≤ ∑ k : Fin m, ‖c k • (topLeftBlock a₀ (U k) - A k)‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, ‖c k‖ * ‖topLeftBlock a₀ (U k) - A k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ norm_smul _ _
      _ ≤ ∑ k : Fin m, ‖c k‖ * ε k :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hU k).norm_sub_le (norm_nonneg _)

/-- Uniform signed LCU construction for **Lemma B.3** (`lemma: sumencoding`, `main.tex:709-712`).
-/
noncomputable def lcuBlockEncoding {m : ℕ} [NeZero m] {α σ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (s : Fin m → ℂ) (U : Fin m → Matrix (α × σ) (α × σ) ℂ) :
    Matrix ((Fin m × α) × σ) ((Fin m × α) × σ) ℂ :=
  weightedLcuBlockEncoding s U

/-- **Lemma B.3 (`lemma: sumencoding`, `main.tex:709-712`)**: Given unitary block encodings `U_k`
of `A_k` and signs `s_k` (`‖s_k‖ = 1`, e.g. `s_k = ±1`), `lcuBlockEncoding s U` is an exact
unitary block encoding of `∑_{k=1}^m s_k (A_k / m)` using each `U_k` once. -/
theorem IsExactBlockEncoding.lcu {m : ℕ} [NeZero m] {α σ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {a₀ : α} {s : Fin m → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    {U : Fin m → Matrix (α × σ) (α × σ) ℂ} {A : Fin m → Matrix σ σ ℂ}
    (hU : ∀ k, IsExactBlockEncoding a₀ (U k) (A k)) :
    IsExactBlockEncoding ((0 : Fin m), a₀) (lcuBlockEncoding s U)
      ((m : ℂ)⁻¹ • ∑ k, s k • A k) := by
  have hsum : ∑ k : Fin m, ‖s k‖ = (m : ℝ) := by simp [hs]
  have hpos : 0 < ∑ k : Fin m, ‖s k‖ := by
    rw [hsum]; exact Nat.cast_pos.mpr (NeZero.pos m)
  have h := IsExactBlockEncoding.weightedLcu hpos hU
  rw [hsum, Complex.ofReal_natCast] at h
  exact h

/-- Approximate version of Lemma B.3 (`lemma: sumencoding`). -/
theorem IsApproxBlockEncoding.lcu {m : ℕ} [NeZero m] {α σ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {a₀ : α} {s : Fin m → ℂ} (hs : ∀ k, ‖s k‖ = 1) {ε : ℝ}
    {U : Fin m → Matrix (α × σ) (α × σ) ℂ} {A : Fin m → Matrix σ σ ℂ}
    (hU : ∀ k, IsApproxBlockEncoding a₀ ε (U k) (A k)) :
    IsApproxBlockEncoding ((0 : Fin m), a₀) ε (lcuBlockEncoding s U)
      ((m : ℂ)⁻¹ • ∑ k, s k • A k) := by
  have hsum : ∑ k : Fin m, ‖s k‖ = (m : ℝ) := by simp [hs]
  have hpos : 0 < ∑ k : Fin m, ‖s k‖ := by
    rw [hsum]; exact Nat.cast_pos.mpr (NeZero.pos m)
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h := IsApproxBlockEncoding.weightedLcu hpos hU
  have herr : (∑ k : Fin m, ‖s k‖)⁻¹ * ∑ k : Fin m, ‖s k‖ * ε = ε := by
    rw [hsum]
    simp only [hs, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmne]
  rw [herr, hsum, Complex.ofReal_natCast] at h
  exact h

/-- Hermitianization of any block encoding `U` via 2-term LCU of `U` and `Uᴴ`, ensuring the
encoded top-left block is exactly Hermitian while preserving approximation error to any Hermitian
target `A`. -/
noncomputable def hermitianizeBlockEncoding {α σ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (U : Matrix (α × σ) (α × σ) ℂ) :
    Matrix ((Fin 2 × α) × σ) ((Fin 2 × α) × σ) ℂ :=
  lcuBlockEncoding ![1, 1] ![U, Uᴴ]

theorem hermitianizeBlockEncoding_mem_unitaryGroup {α σ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {U : Matrix (α × σ) (α × σ) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    hermitianizeBlockEncoding U ∈ Matrix.unitaryGroup ((Fin 2 × α) × σ) ℂ :=
  weightedLcuBlockEncoding_mem_unitaryGroup _ _ fun k ↦ by
    fin_cases k
    · exact hU
    · rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU

theorem isHermitian_topLeftBlock_hermitianize {α σ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (a₀ : α) (U : Matrix (α × σ) (α × σ) ℂ) :
    (topLeftBlock ((0 : Fin 2), a₀) (hermitianizeBlockEncoding U)).IsHermitian := by
  have hpos : (0 : ℝ) < ∑ k : Fin 2, ‖(![(1 : ℂ), 1] : Fin 2 → ℂ) k‖ := by
    simp [Fin.sum_univ_two]
  have hblk := topLeftBlock_weightedLcuBlockEncoding a₀ ![1, 1] hpos ![U, Uᴴ]
  rw [hermitianizeBlockEncoding, lcuBlockEncoding, hblk]
  have hsum : ∑ k : Fin 2, ‖(![(1 : ℂ), 1] : Fin 2 → ℂ) k‖ = 2 := by
    simp [Fin.sum_univ_two]; norm_num
  rw [hsum, Matrix.IsHermitian, Matrix.conjTranspose_smul, Fin.sum_univ_two]
  simp [Matrix.conjTranspose_add, add_comm]

theorem IsApproxBlockEncoding.hermitianize {α σ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {a₀ : α} {ε : ℝ} {U : Matrix (α × σ) (α × σ) ℂ} {A : Matrix σ σ ℂ}
    (hU : IsApproxBlockEncoding a₀ ε U A) (hA : A.IsHermitian) :
    IsApproxBlockEncoding ((0 : Fin 2), a₀) ε (hermitianizeBlockEncoding U) A := by
  have hpair : ∀ k : Fin 2, IsApproxBlockEncoding a₀ ε (![U, Uᴴ] k) (![A, A] k) := by
    intro k; fin_cases k
    · exact hU
    · simpa [hA.eq] using hU.conjTranspose
  have h1 := IsApproxBlockEncoding.lcu (s := ![(1 : ℂ), 1]) (fun k ↦ by fin_cases k <;> simp) hpair
  have havg : ((2 : ℕ) : ℂ)⁻¹ • ∑ k : Fin 2, (![(1 : ℂ), 1] k) • (![A, A] k) = A := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      Nat.cast_ofNat]
    ext i j; simp; ring
  rw [havg] at h1
  exact h1

/-! ### Lemma B.4: Scaling multiplication of block-encoded operators (`main.tex:714-717`) -/

/-- The `R_Y(2 arccos(1 / p))` rotation unitary with top-left entry `1 / p` (`p ≥ 1`). -/
noncomputable def ryUnitary (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ((p⁻¹ : ℝ) : ℂ)
    | 0, 1 => ((-Real.sqrt (1 - p⁻¹ ^ 2) : ℝ) : ℂ)
    | 1, 0 => ((Real.sqrt (1 - p⁻¹ ^ 2) : ℝ) : ℂ)
    | 1, 1 => ((p⁻¹ : ℝ) : ℂ)

theorem ryUnitary_mem_unitaryGroup {p : ℝ} (hp : 1 ≤ p) :
    ryUnitary p ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hinv_le : p⁻¹ ^ 2 ≤ 1 := by
    have hpos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have hle1 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
    nlinarith [inv_nonneg.mpr hpos.le]
  have hsq : Real.sqrt (1 - p⁻¹ ^ 2) ^ 2 = 1 - p⁻¹ ^ 2 := Real.sq_sqrt (by linarith)
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      ryUnitary, Matrix.of_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, ↓reduceIte]
  · norm_cast; nlinarith [hsq]
  · simp; ring
  · simp; ring
  · norm_cast; nlinarith [hsq]

/-- Scaling block encoding `(R_Y ⊗ U)` producing `A / p` with 1 extra qubit and 1 extra gate. -/
noncomputable def scaleBlockEncoding {α σ : Type*} (p : ℝ) (U : Matrix (α × σ) (α × σ) ℂ) :
    Matrix ((Fin 2 × α) × σ) ((Fin 2 × α) × σ) ℂ :=
  (ryUnitary p ⊗ₖ U).reindex
    (Equiv.prodAssoc (Fin 2) α σ).symm (Equiv.prodAssoc (Fin 2) α σ).symm

/-- **Lemma B.4 (exact, `lemma: scale`, `main.tex:714-717`)**: Given an exact block encoding `U`
of `A` and `p ≥ 1`, `scaleBlockEncoding p U` is an exact block encoding of `A / p`. -/
theorem IsExactBlockEncoding.scale {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (hU : IsExactBlockEncoding a₀ U A) {p : ℝ} (hp : 1 ≤ p) :
    IsExactBlockEncoding ((0 : Fin 2), a₀) (scaleBlockEncoding p U) (((p⁻¹ : ℝ) : ℂ) • A) where
  unitary := reindex_mem_unitaryGroup _
    (kronecker_mem_unitaryGroup (ryUnitary_mem_unitaryGroup hp) hU.unitary)
  block_eq := by
    ext i j
    simp [scaleBlockEncoding, ryUnitary, ← hU.block_eq]

/-- **Lemma B.4 (approximate, `lemma: scale`, `main.tex:714-717`)**: Scaling divides the
approximation error by `p ≥ 1`. -/
theorem IsApproxBlockEncoding.scale {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {ε : ℝ} {U : Matrix (α × σ) (α × σ) ℂ}
    {A : Matrix σ σ ℂ} (hU : IsApproxBlockEncoding a₀ ε U A) {p : ℝ} (hp : 1 ≤ p) :
    IsApproxBlockEncoding ((0 : Fin 2), a₀) (ε / p)
      (scaleBlockEncoding p U) (((p⁻¹ : ℝ) : ℂ) • A) where
  unitary := reindex_mem_unitaryGroup _
    (kronecker_mem_unitaryGroup (ryUnitary_mem_unitaryGroup hp) hU.unitary)
  error_nonneg := div_nonneg hU.error_nonneg (lt_of_lt_of_le zero_lt_one hp).le
  norm_sub_le := by
    have hblk : topLeftBlock ((0 : Fin 2), a₀) (scaleBlockEncoding p U) =
        ((p⁻¹ : ℝ) : ℂ) • topLeftBlock a₀ U := by
      ext i j; simp [scaleBlockEncoding, ryUnitary]
    rw [hblk, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one hp).le),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hU.norm_sub_le
      (inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one hp).le)

end Papers.arxiv_2512_09822
