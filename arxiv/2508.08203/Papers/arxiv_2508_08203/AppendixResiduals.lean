module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Kwong Li, Ren-Cang Li, "A Note on
   Eigenvalues of Perturbed Hermitian Matrices", arXiv:2508.08203,
   https://arxiv.org/abs/2508.08203, DOI: https://doi.org/10.1016/j.laa.2004.08.026. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2508_08203.HermitianBlockPerturbation

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Rayleigh-Quotient Residuals and Eigenvalue Perturbation Bounds (`arXiv:2508.08203v1`)

Formalization of Part 1 of the Appendix ("Discussions", August 10, 2025) of Chi-Kwong Li and
Ren-Cang Li, *A Note on Eigenvalues of Perturbed Hermitian Matrices*
(`lili4arXiv.tex`, `arXiv:2508.08203v1`, lines 692–745),
reformulating Theorem 2 and the Weyl bound in terms of the Rayleigh-quotient residual
`R = A * X₁ - X₁ * (X₁ᴴ * A * X₁)`. (Part 2 of the Appendix, covering individual column-residual
bounds `\label{eq:ri}` and `\label{eq:bdi}`, is formalized in
`Papers.arxiv_2508_08203.AppendixColumnBounds`.)

## Main declarations

* `isHermitian_rayleigh`, `fromCols_conjTranspose_mul_self_eq_one_iff`,
  `conjTranspose_mul_self_left_of_fromCols`, `conjTranspose_mul_left_right_of_fromCols`,
  `conjTranspose_mul_right_left_of_fromCols`, `conjTranspose_mul_self_right_of_fromCols`:
  Hermitian structure of `X₁ᴴ * A * X₁` and block column-orthonormality equivalences.
* `card_eq_of_unitary_rect`, `card_sum_eq_of_fromCols_unitary`,
  `eigenvalues₀_conjTranspose_mul_mul_of_unitary`, `eigenvalues₀_fromCols_conjTranspose_mul_mul`,
  `exists_unitary_fromCols_extension`:
  dimension equality, unitary conjugation invariance of `eigenvalues₀`, and extension of an
  orthonormal-column matrix `X₁` (`X₁ᴴ * X₁ = 1`) to a two-sided unitary `fromCols X₁ X₂`.
* `fromCols_conjTranspose_mul_mul_fromCols`, `fromCols_conjTranspose_mul_rayleighResidual`,
  `l2_opNorm_fromRows_zero`, `l2_opNorm_conjTranspose_mul_of_mul_conjTranspose_eq_one`,
  `l2_opNorm_rayleighResidual_eq_offDiag`, `eigenvalues₀_fromBlocks_rayleigh_eq`:
  block expansion `\label{eq:XAX}`, residual identity `\label{eq:R}`, and `‖R‖ = ‖E‖`.
* `appendix_rayleigh_abs_eigenvalues₀_sub_le_blockEigenGap`,
  `appendix_rayleigh_abs_eigenvalues₀_sub_le_spectralMinGap`,
  `appendix_rayleigh_abs_eigenvalues₀_sub_le_norm`,
  `appendix_rayleigh_exists_extension_bound`,
  `appendix_rayleigh_eigenvalues₀_eq_of_card_eq`:
  residual forms of Theorem 2 and the Weyl bound, the existential unitary-extension bound
  requiring only `X₁ᴴ * X₁ = 1` (`card κ < card ι`), and the full-subspace boundary case
  (`card κ = card ι`, zero residual and exact eigenvalue equality).
* `appendix_rayleigh_nonvacuity`:
  concrete `(2 + 1) × (2 + 1)` complex Hermitian witness verifying `‖R‖ = ‖E‖ > 0` and
  nontriviality of `appendix_rayleigh_abs_eigenvalues₀_sub_le_blockEigenGap`.

## Source correspondence

* `lili4arXiv.tex` (`arXiv:2508.08203v1`, Appendix, lines 692–745):
  * `\label{eq:R}` (line 703): `fromCols_conjTranspose_mul_rayleighResidual`.
  * `\label{eq:XAX}` (lines 706–715): `isHermitian_rayleigh`, `exists_unitary_fromCols_extension`,
    `fromCols_conjTranspose_mul_mul_fromCols`.
  * `\label{eq:E=R}` (lines 718–734): `l2_opNorm_fromRows_zero`,
    `l2_opNorm_rayleighResidual_eq_offDiag`,
    `appendix_rayleigh_abs_eigenvalues₀_sub_le_blockEigenGap`,
    `appendix_rayleigh_abs_eigenvalues₀_sub_le_spectralMinGap`,
    `appendix_rayleigh_abs_eigenvalues₀_sub_le_norm`,
    `appendix_rayleigh_exists_extension_bound`,
    `appendix_rayleigh_eigenvalues₀_eq_of_card_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_08203

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Rayleigh Quotient, Unitary Extension, and Residual Norm Equality -/

section RayleighSetup

variable {𝕜 ι κ ν : Type*} [RCLike 𝕜]

/-- The Rayleigh quotient matrix `X₁ᴴ * A * X₁` of a Hermitian matrix `A` is Hermitian. -/
theorem isHermitian_rayleigh [Fintype ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (X₁ : Matrix ι κ 𝕜) : (X₁ᴴ * A * X₁).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hA.eq, Matrix.mul_assoc]

/-- Block characterization of column orthonormality `(fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1`. -/
theorem fromCols_conjTranspose_mul_self_eq_one_iff [Fintype ι] [DecidableEq κ] [DecidableEq ν]
    (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜) :
    (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1 ↔
      X₁ᴴ * X₁ = 1 ∧ X₁ᴴ * X₂ = 0 ∧ X₂ᴴ * X₁ = 0 ∧ X₂ᴴ * X₂ = 1 := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    ← fromBlocks_one, fromBlocks_inj]

/-- Extracting `X₁ᴴ * X₁ = 1` from `(fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1`. -/
theorem conjTranspose_mul_self_left_of_fromCols [Fintype ι] [DecidableEq κ] [DecidableEq ν]
    {X₁ : Matrix ι κ 𝕜} {X₂ : Matrix ι ν 𝕜}
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1) : X₁ᴴ * X₁ = 1 :=
  ((fromCols_conjTranspose_mul_self_eq_one_iff X₁ X₂).mp hX₁).1

/-- Extracting `X₁ᴴ * X₂ = 0` from `(fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1`. -/
theorem conjTranspose_mul_left_right_of_fromCols [Fintype ι] [DecidableEq κ] [DecidableEq ν]
    {X₁ : Matrix ι κ 𝕜} {X₂ : Matrix ι ν 𝕜}
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1) : X₁ᴴ * X₂ = 0 :=
  ((fromCols_conjTranspose_mul_self_eq_one_iff X₁ X₂).mp hX₁).2.1

/-- Extracting `X₂ᴴ * X₁ = 0` from `(fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1`. -/
theorem conjTranspose_mul_right_left_of_fromCols [Fintype ι] [DecidableEq κ] [DecidableEq ν]
    {X₁ : Matrix ι κ 𝕜} {X₂ : Matrix ι ν 𝕜}
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1) : X₂ᴴ * X₁ = 0 :=
  ((fromCols_conjTranspose_mul_self_eq_one_iff X₁ X₂).mp hX₁).2.2.1

/-- Extracting `X₂ᴴ * X₂ = 1` from `(fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1`. -/
theorem conjTranspose_mul_self_right_of_fromCols [Fintype ι] [DecidableEq κ] [DecidableEq ν]
    {X₁ : Matrix ι κ 𝕜} {X₂ : Matrix ι ν 𝕜}
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1) : X₂ᴴ * X₂ = 1 :=
  ((fromCols_conjTranspose_mul_self_eq_one_iff X₁ X₂).mp hX₁).2.2.2

/-- A two-sided unitary rectangular matrix `X : Matrix ι α 𝕜` forces `Fintype.card α =
Fintype.card ι` via `trace (Xᴴ * X) = trace (X * Xᴴ)`. -/
theorem card_eq_of_unitary_rect {α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {X : Matrix ι α 𝕜}
    (hX₁ : Xᴴ * X = 1) (hX₂ : X * Xᴴ = 1) : Fintype.card α = Fintype.card ι := by
  have htr : (Fintype.card α : 𝕜) = (Fintype.card ι : 𝕜) := by
    simpa [hX₁, hX₂] using Matrix.trace_mul_comm Xᴴ X
  exact Nat.cast_injective htr

/-- Extending `X₁` by `X₂` to a two-sided unitary matrix `fromCols X₁ X₂` forces
`Fintype.card (κ ⊕ ν) = Fintype.card ι`. -/
theorem card_sum_eq_of_fromCols_unitary [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {X₁ : Matrix ι κ 𝕜} {X₂ : Matrix ι ν 𝕜}
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) :
    Fintype.card (κ ⊕ ν) = Fintype.card ι :=
  card_eq_of_unitary_rect hX₁ hX₂

/-- Conjugating a Hermitian matrix `A` by a two-sided unitary rectangular matrix `X` preserves its
decreasingly sorted eigenvalues `eigenvalues₀`. -/
theorem eigenvalues₀_conjTranspose_mul_mul_of_unitary {α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {X : Matrix ι α 𝕜}
    (hX₁ : Xᴴ * X = 1) (hX₂ : X * Xᴴ = 1) (i : Fin (Fintype.card α)) :
    (isHermitian_rayleigh hA X).eigenvalues₀ i =
      hA.eigenvalues₀ (Fin.cast (card_eq_of_unitary_rect hX₁ hX₂) i) := by
  have hcard := card_eq_of_unitary_rect hX₁ hX₂
  let e : α ≃ ι := Fintype.equivOfCardEq hcard
  let U : Matrix ι ι 𝕜 := X.submatrix id e.symm
  have hU_mem : U ∈ unitaryGroup ι 𝕜 := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; ext a b
    have h : (Uᴴ * U) a b = (Xᴴ * X) (e.symm a) (e.symm b) := by
      simp [U, Matrix.mul_apply, conjTranspose_apply]
    rw [h, hX₁, Matrix.one_apply, Matrix.one_apply]; simp [e.symm.injective.eq_iff]
  have hsub : (Xᴴ * A * X).submatrix e.symm e.symm = Uᴴ * A * U := by
    ext a b; simp [submatrix_apply, Matrix.mul_apply, conjTranspose_apply, U, Finset.sum_mul]
  have hsub_eig :=
    eigenvalues₀_submatrix_equiv (isHermitian_rayleigh hA X) e.symm (Fin.cast hcard i)
  rw [show Fin.cast (Fintype.card_congr e.symm) (Fin.cast hcard i) = i from Fin.ext rfl] at hsub_eig
  have hU_eig := eigenvalues₀_conj_unitary hA ⟨U, hU_mem⟩
    (by rw [← hsub]; exact (isHermitian_rayleigh hA X).submatrix e.symm)
  have hcon := congrFun (Matrix.IsHermitian.eigenvalues₀_congr hsub
    ((isHermitian_rayleigh hA X).submatrix e.symm)
    (by rw [← hsub]; exact (isHermitian_rayleigh hA X).submatrix e.symm)) (Fin.cast hcard i)
  exact hsub_eig.symm.trans (hcon.trans (congrFun hU_eig (Fin.cast hcard i)))

/-- Conjugating a Hermitian matrix `A` by `fromCols X₁ X₂` preserves `eigenvalues₀`. -/
theorem eigenvalues₀_fromCols_conjTranspose_mul_mul [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {X₁ : Matrix ι κ 𝕜} {X₂ : Matrix ι ν 𝕜}
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) (i : Fin (Fintype.card (κ ⊕ ν))) :
    (isHermitian_rayleigh hA (fromCols X₁ X₂)).eigenvalues₀ i =
      hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_fromCols_unitary hX₁ hX₂) i) :=
  eigenvalues₀_conjTranspose_mul_mul_of_unitary hA hX₁ hX₂ i

/-- Any matrix `X₁ : Matrix ι κ 𝕜` with orthonormal columns (`X₁ᴴ * X₁ = 1`) extends to a
two-sided unitary matrix `fromCols X₁ X₂ : Matrix ι (κ ⊕ ν) 𝕜` with
`ν := {j : Fin (Fintype.card ι) // Fintype.card κ ≤ j.val}`. -/
theorem exists_unitary_fromCols_extension [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (X₁ : Matrix ι κ 𝕜) (hX₁ : X₁ᴴ * X₁ = 1) :
    ∃ X₂ : Matrix ι {j : Fin (Fintype.card ι) // Fintype.card κ ≤ j.val} 𝕜,
      (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1 ∧ fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1 := by
  let v : κ → EuclideanSpace 𝕜 ι := fun a ↦ WithLp.toLp 2 (fun i ↦ X₁ i a)
  have hv : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]; intro a b
    have hdot : ⟪v a, v b⟫_𝕜 = (X₁ᴴ * X₁) a b := by
      simp [v, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, conjTranspose_apply,
        mul_comm]
    rw [hdot, hX₁, Matrix.one_apply]
  have hle : Fintype.card κ ≤ Fintype.card ι := by
    simpa only [finrank_euclideanSpace] using hv.linearIndependent.fintype_card_le_finrank
  let ν := {j : Fin (Fintype.card ι) // Fintype.card κ ≤ j.val}
  let eκ := Fintype.equivFin κ
  let eLt : κ ≃ {j : Fin (Fintype.card ι) // j.val < Fintype.card κ} :=
    { toFun := fun a ↦ ⟨⟨(eκ a).val, (eκ a).isLt.trans_le hle⟩, (eκ a).isLt⟩
      invFun := fun j ↦ eκ.symm ⟨j.1.val, j.2⟩
      left_inv := fun a ↦ by simp
      right_inv := fun j ↦ by ext; simp }
  let eSum : κ ⊕ ν ≃ Fin (Fintype.card ι) :=
    (Equiv.sumCongr eLt (Equiv.subtypeEquivRight fun _ ↦ Nat.not_lt.symm)).trans
      (Equiv.sumCompl fun j : Fin (Fintype.card ι) ↦ j.val < Fintype.card κ)
  have hcard : Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) = Fintype.card (κ ⊕ ν) := by
    rw [finrank_euclideanSpace, Fintype.card_congr eSum, Fintype.card_fin]
  have hw_orth : Orthonormal 𝕜 ((Set.range Sum.inl).domRestrict (Sum.elim v (0 : ν → _))) := by
    rw [orthonormal_iff_ite]; rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    simp only [Set.domRestrict_apply, Sum.elim_inl]
    by_cases hab : a = b
    · subst hab; simpa using (orthonormal_iff_ite.mp hv a a)
    · have hne : (⟨Sum.inl a, Set.mem_range_self a⟩ : ↥(Set.range (Sum.inl : κ → κ ⊕ ν))) ≠
          ⟨Sum.inl b, Set.mem_range_self b⟩ := fun h ↦ hab (Sum.inl.inj (congrArg Subtype.val h))
      simpa [hab, hne] using (orthonormal_iff_ite.mp hv a b)
  obtain ⟨b, hb⟩ := hw_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let X : Matrix ι (κ ⊕ ν) 𝕜 := (EuclideanSpace.basisFun ι 𝕜).toBasis.toMatrix b.toBasis
  have hX_inl : X.toCols₁ = X₁ := by
    ext i a; simp [X, Module.Basis.toMatrix_apply, hb (Sum.inl a) (Set.mem_range_self a), v]
  have hXeq : fromCols X₁ X.toCols₂ = X := by rw [← hX_inl, fromCols_toCols]
  refine ⟨X.toCols₂, ?_, ?_⟩ <;> rw [hXeq]
  · exact OrthonormalBasis.toMatrix_orthonormalBasis_conjTranspose_mul_self
      (EuclideanSpace.basisFun ι 𝕜) b
  · exact OrthonormalBasis.toMatrix_orthonormalBasis_self_mul_conjTranspose
      (EuclideanSpace.basisFun ι 𝕜) b

/-- Block expansion of `(fromCols X₁ X₂)ᴴ * A * fromCols X₁ X₂` when `A` is Hermitian. -/
theorem fromCols_conjTranspose_mul_mul_fromCols [Fintype ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜) :
    (fromCols X₁ X₂)ᴴ * A * fromCols X₁ X₂ =
      fromBlocks (X₁ᴴ * A * X₁) (X₂ᴴ * A * X₁)ᴴ (X₂ᴴ * A * X₁) (X₂ᴴ * A * X₂) := by
  have h12 : (X₂ᴴ * A * X₁)ᴴ = X₁ᴴ * A * X₂ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols, h12]

/-- Multiplying the Rayleigh residual `A * X₁ - X₁ * (X₁ᴴ * A * X₁)` on the left by
`(fromCols X₁ X₂)ᴴ` zeroes out the top block and leaves `X₂ᴴ * A * X₁` below. -/
theorem fromCols_conjTranspose_mul_rayleighResidual [Fintype ι] [Fintype κ] [DecidableEq κ]
    [DecidableEq ν] {A : Matrix ι ι 𝕜} (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜)
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1) :
    (fromCols X₁ X₂)ᴴ * (A * X₁ - X₁ * (X₁ᴴ * A * X₁)) = fromRows 0 (X₂ᴴ * A * X₁) := by
  have h11 := conjTranspose_mul_self_left_of_fromCols hX₁
  have h21 := conjTranspose_mul_right_left_of_fromCols hX₁
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, Matrix.mul_sub,
    Matrix.mul_sub, ← Matrix.mul_assoc X₁ᴴ A X₁, ← Matrix.mul_assoc X₁ᴴ X₁, h11, Matrix.one_mul,
    sub_self, ← Matrix.mul_assoc X₂ᴴ A X₁, ← Matrix.mul_assoc X₂ᴴ X₁, h21, Matrix.zero_mul,
    sub_zero]

/-- Padding a matrix on top with zero rows preserves its `ℓ²` operator norm:
`‖fromRows (0 : Matrix α κ 𝕜) E‖ = ‖E‖`. -/
theorem l2_opNorm_fromRows_zero {α : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    [Fintype ν] (E : Matrix ν κ 𝕜) :
    ‖fromRows (0 : Matrix α κ 𝕜) E‖ = ‖E‖ := by
  classical
  have hsq : ‖fromRows (0 : Matrix α κ 𝕜) E‖ * ‖fromRows (0 : Matrix α κ 𝕜) E‖ = ‖E‖ * ‖E‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self E,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero,
      fromCols_mul_fromRows, Matrix.zero_mul, zero_add]
  nlinarith [norm_nonneg (fromRows (0 : Matrix α κ 𝕜) E), norm_nonneg E]

/-- Left multiplication by `Xᴴ` preserves `ℓ²` operator norm whenever `X * Xᴴ = 1`. -/
theorem l2_opNorm_conjTranspose_mul_of_mul_conjTranspose_eq_one {α β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [DecidableEq β]
    {X : Matrix ι α 𝕜} (hX₂ : X * Xᴴ = 1) (R : Matrix ι β 𝕜) :
    ‖Xᴴ * R‖ = ‖R‖ := by
  classical
  have hsq : ‖Xᴴ * R‖ * ‖Xᴴ * R‖ = ‖R‖ * ‖R‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self R]
    congr 1; simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X Xᴴ R, hX₂, Matrix.one_mul]
  nlinarith [norm_nonneg (Xᴴ * R), norm_nonneg R]

/-- Residual norm identity: `‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖ = ‖X₂ᴴ * A * X₁‖`. -/
theorem l2_opNorm_rayleighResidual_eq_offDiag [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (A : Matrix ι ι 𝕜) (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜)
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) :
    ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖ = ‖X₂ᴴ * A * X₁‖ := by
  rw [← l2_opNorm_conjTranspose_mul_of_mul_conjTranspose_eq_one hX₂,
    fromCols_conjTranspose_mul_rayleighResidual X₁ X₂ hX₁, l2_opNorm_fromRows_zero]

/-- Sorted eigenvalues of the block Hermitian matrix `fromBlocks H₁ Eᴴ E H₂` formed from
`H₁ = X₁ᴴ * A * X₁`, `H₂ = X₂ᴴ * A * X₂`, and `E = X₂ᴴ * A * X₁` coincide with those of `A`. -/
theorem eigenvalues₀_fromBlocks_rayleigh_eq [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜)
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) (i : Fin (Fintype.card (κ ⊕ ν))) :
    ((isHermitian_rayleigh hA X₁).fromBlocks_conjTranspose
      (isHermitian_rayleigh hA X₂) (X₂ᴴ * A * X₁)).eigenvalues₀ i =
      hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_fromCols_unitary hX₁ hX₂) i) := by
  have h1 := congrFun (Matrix.IsHermitian.eigenvalues₀_congr
    (fromCols_conjTranspose_mul_mul_fromCols hA X₁ X₂).symm
    ((isHermitian_rayleigh hA X₁).fromBlocks_conjTranspose
      (isHermitian_rayleigh hA X₂) (X₂ᴴ * A * X₁))
    (isHermitian_rayleigh hA (fromCols X₁ X₂))) i
  exact h1.trans (eigenvalues₀_fromCols_conjTranspose_mul_mul hA hX₁ hX₂ i)

/-- **Rayleigh-residual quadratic perturbation bound (individual spectral gap)**: quadratic bound
for every ordered eigenvalue difference between `A` and `diag(X₁ᴴ * A * X₁, X₂ᴴ * A * X₂)` in
terms of `‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖`. -/
theorem appendix_rayleigh_abs_eigenvalues₀_sub_le_blockEigenGap
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    [Nonempty κ] [Nonempty ν]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜)
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) (i : Fin (Fintype.card (κ ⊕ ν))) :
    |hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_fromCols_unitary hX₁ hX₂) i) -
        ((isHermitian_rayleigh hA X₁).fromBlocks_zero
          (isHermitian_rayleigh hA X₂)).eigenvalues₀ i| ≤
      Matrix.liLiBound
        ((isHermitian_rayleigh hA X₁).blockEigenGap (isHermitian_rayleigh hA X₂) i)
        ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖ := by
  have h := hermitianBlock_abs_eigenvalues₀_sub_le_blockEigenGap (X₂ᴴ * A * X₁)
    (isHermitian_rayleigh hA X₁) (isHermitian_rayleigh hA X₂) i
  rwa [eigenvalues₀_fromBlocks_rayleigh_eq hA X₁ X₂ hX₁ hX₂ i,
    ← l2_opNorm_rayleighResidual_eq_offDiag A X₁ X₂ hX₁ hX₂] at h

/-- **Rayleigh-residual quadratic perturbation bound (global spectral gap)**: quadratic bound
using `spectralMinGap` and `‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖`. -/
theorem appendix_rayleigh_abs_eigenvalues₀_sub_le_spectralMinGap
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    [Nonempty κ] [Nonempty ν]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜)
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) (i : Fin (Fintype.card (κ ⊕ ν))) :
    |hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_fromCols_unitary hX₁ hX₂) i) -
        ((isHermitian_rayleigh hA X₁).fromBlocks_zero
          (isHermitian_rayleigh hA X₂)).eigenvalues₀ i| ≤
      Matrix.liLiBound
        (spectralMinGap (isHermitian_rayleigh hA X₁) (isHermitian_rayleigh hA X₂))
        ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖ := by
  have h := hermitianBlock_abs_eigenvalues₀_sub_le_spectralMinGap (X₂ᴴ * A * X₁)
    (isHermitian_rayleigh hA X₁) (isHermitian_rayleigh hA X₂) i
  rwa [eigenvalues₀_fromBlocks_rayleigh_eq hA X₁ X₂ hX₁ hX₂ i,
    ← l2_opNorm_rayleighResidual_eq_offDiag A X₁ X₂ hX₁ hX₂] at h

/-- **Residual form of the Weyl norm bound**:
`|λ_i(A) - λ̃_i(diag(H₁, H₂))| ≤ ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖`. -/
theorem appendix_rayleigh_abs_eigenvalues₀_sub_le_norm
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜)
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) (i : Fin (Fintype.card (κ ⊕ ν))) :
    |hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_fromCols_unitary hX₁ hX₂) i) -
        ((isHermitian_rayleigh hA X₁).fromBlocks_zero
          (isHermitian_rayleigh hA X₂)).eigenvalues₀ i| ≤
      ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖ := by
  have h := hermitianBlock_abs_eigenvalues₀_sub_le_norm (X₂ᴴ * A * X₁)
    (isHermitian_rayleigh hA X₁) (isHermitian_rayleigh hA X₂) i
  rwa [eigenvalues₀_fromBlocks_rayleigh_eq hA X₁ X₂ hX₁ hX₂ i,
    ← l2_opNorm_rayleighResidual_eq_offDiag A X₁ X₂ hX₁ hX₂] at h

/-- Existential Rayleigh-residual perturbation bound: given solely `hA : A.IsHermitian` and
`X₁ : Matrix ι κ 𝕜` with `X₁ᴴ * X₁ = 1` (`0 < card κ < card ι`), produces an orthonormal
complement `X₂` via `exists_unitary_fromCols_extension` such that `fromCols X₁ X₂` is two-sided
unitary, `‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖ = ‖X₂ᴴ * A * X₁‖`, and the individual-gap and
global-gap quadratic Rayleigh-residual perturbation bounds hold. -/
theorem appendix_rayleigh_exists_extension_bound
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (h_lt : Fintype.card κ < Fintype.card ι)
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (X₁ : Matrix ι κ 𝕜) (hX₁ : X₁ᴴ * X₁ = 1) :
    let ν := {j : Fin (Fintype.card ι) // Fintype.card κ ≤ j.val}
    let _ : Nonempty ν := ⟨⟨⟨Fintype.card κ, h_lt⟩, le_rfl⟩⟩
    ∃ (X₂ : Matrix ι ν 𝕜)
      (hU₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
      (hU₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1),
      ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖ = ‖X₂ᴴ * A * X₁‖ ∧
      (∀ i : Fin (Fintype.card (κ ⊕ ν)),
        |hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_fromCols_unitary hU₁ hU₂) i) -
            ((isHermitian_rayleigh hA X₁).fromBlocks_zero
              (isHermitian_rayleigh hA X₂)).eigenvalues₀ i| ≤
          Matrix.liLiBound
            ((isHermitian_rayleigh hA X₁).blockEigenGap (isHermitian_rayleigh hA X₂) i)
            ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖) ∧
      (∀ i : Fin (Fintype.card (κ ⊕ ν)),
        |hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_fromCols_unitary hU₁ hU₂) i) -
            ((isHermitian_rayleigh hA X₁).fromBlocks_zero
              (isHermitian_rayleigh hA X₂)).eigenvalues₀ i| ≤
          Matrix.liLiBound
            (spectralMinGap (isHermitian_rayleigh hA X₁) (isHermitian_rayleigh hA X₂))
            ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖) := by
  intro ν _
  obtain ⟨X₂, hU₁, hU₂⟩ := exists_unitary_fromCols_extension X₁ hX₁
  exact ⟨X₂, hU₁, hU₂,
    l2_opNorm_rayleighResidual_eq_offDiag A X₁ X₂ hU₁ hU₂,
    appendix_rayleigh_abs_eigenvalues₀_sub_le_blockEigenGap hA X₁ X₂ hU₁ hU₂,
    appendix_rayleigh_abs_eigenvalues₀_sub_le_spectralMinGap hA X₁ X₂ hU₁ hU₂⟩

/-- Full-subspace boundary case (`card κ = card ι`, corresponding to `m = N`): when `X₁` has
orthonormal columns (`X₁ᴴ * X₁ = 1`), `X₁` is two-sided unitary (`X₁ * X₁ᴴ = 1`), the Rayleigh
residual vanishes (`A * X₁ - X₁ * (X₁ᴴ * A * X₁) = 0`), and `X₁ᴴ * A * X₁` has the exact same
sorted eigenvalues as `A`. -/
theorem appendix_rayleigh_eigenvalues₀_eq_of_card_eq
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hcard : Fintype.card κ = Fintype.card ι)
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (X₁ : Matrix ι κ 𝕜) (hX₁ : X₁ᴴ * X₁ = 1) :
    A * X₁ - X₁ * (X₁ᴴ * A * X₁) = 0 ∧
      ∀ i : Fin (Fintype.card κ),
        (isHermitian_rayleigh hA X₁).eigenvalues₀ i = hA.eigenvalues₀ (Fin.cast hcard i) := by
  have hX₂ : X₁ * X₁ᴴ = 1 := (Matrix.mul_eq_one_comm_of_card_eq κ ι 𝕜 hcard).mp hX₁
  refine ⟨?_, fun i ↦ eigenvalues₀_conjTranspose_mul_mul_of_unitary hA hX₁ hX₂ i⟩
  rw [← Matrix.mul_assoc X₁ (X₁ᴴ * A) X₁, ← Matrix.mul_assoc X₁ X₁ᴴ A, hX₂, Matrix.one_mul,
    sub_self]

end RayleighSetup

/-! ### 2. Concrete Complex Non-Vacuity Witness -/

section NonVacuity

/-- Concrete `(2 + 1) × (2 + 1)` complex Hermitian witness demonstrating `‖R‖ = ‖E‖ > 0` and
nontriviality (with exact equality and strict improvement over the Weyl norm bound) of
`appendix_rayleigh_abs_eigenvalues₀_sub_le_blockEigenGap`. -/
theorem appendix_rayleigh_nonvacuity :
    ∃ (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) (hA : A.IsHermitian)
      (X₁ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℂ) (X₂ : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℂ)
      (hU₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
      (hU₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1),
      A (Sum.inl 0) (Sum.inl 1) ≠ 0 ∧
      A (Sum.inr 0) (Sum.inl 1) ≠ 0 ∧
      ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖ = ‖X₂ᴴ * A * X₁‖ ∧
      0 < ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖ ∧
      0 < |hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_fromCols_unitary hU₁ hU₂) ⟨0, by decide⟩) -
        ((isHermitian_rayleigh hA X₁).fromBlocks_zero
          (isHermitian_rayleigh hA X₂)).eigenvalues₀ ⟨0, by decide⟩| ∧
      |hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_fromCols_unitary hU₁ hU₂) ⟨0, by decide⟩) -
        ((isHermitian_rayleigh hA X₁).fromBlocks_zero
          (isHermitian_rayleigh hA X₂)).eigenvalues₀ ⟨0, by decide⟩| =
        Matrix.liLiBound
          ((isHermitian_rayleigh hA X₁).blockEigenGap
            (isHermitian_rayleigh hA X₂) ⟨0, by decide⟩)
          ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖ ∧
      Matrix.liLiBound
          ((isHermitian_rayleigh hA X₁).blockEigenGap
            (isHermitian_rayleigh hA X₂) ⟨0, by decide⟩)
          ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖ <
        ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖ := by
  let H₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 2 | 0, 1 => Complex.I | 1, 0 => -Complex.I | 1, 1 => 2
  let H₂ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (-1 : ℂ)
  let E : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℂ) else Complex.I
  let A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ := fromBlocks H₁ Eᴴ E H₂
  let X₁ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℂ := fromRows 1 0
  let X₂ : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℂ := fromRows 0 1
  have hH₁ : H₁.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H₁]
  have hH₂ : H₂.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp [H₂]
  have hA : A.IsHermitian := hH₁.fromBlocks_conjTranspose hH₂ E
  have hX : fromCols X₁ X₂ = 1 := by
    ext a b; rcases a with i | i <;> rcases b with j | j <;> simp [X₁, X₂, Matrix.one_apply]
  have hU₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1 := by rw [hX]; simp
  have hU₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1 := by rw [hX]; simp
  have hR₁ : X₁ᴴ * A * X₁ = H₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, X₁, H₁, Matrix.mul_apply]
  have hR₂ : X₂ᴴ * A * X₂ = H₂ := by
    ext i j; fin_cases i; fin_cases j; simp [A, X₂, H₂, Matrix.mul_apply]
  have hE : X₂ᴴ * A * X₁ = E := by
    ext i j; fin_cases i; fin_cases j <;> simp [A, X₁, X₂, E, Matrix.mul_apply]
  have hI2' : Polynomial.C Complex.I ^ 2 = -1 := by
    rw [sq, ← Polynomial.C_mul, Complex.I_mul_I, map_neg, map_one]
  have hcp₁ : (X₁ᴴ * A * X₁).charpoly =
      (([3, 1] : List ℝ).map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ)).prod := by
    rw [hR₁, charpoly, det_fin_two, charmatrix_apply_eq, charmatrix_apply_eq,
      charmatrix_apply_ne _ 0 1 (by decide), charmatrix_apply_ne _ 1 0 (by decide)]
    simp only [H₁, Matrix.of_apply, Fin.isValue, map_neg, map_ofNat, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Complex.ofReal_ofNat, Complex.ofReal_one,
      Polynomial.C_1]
    linear_combination hI2'
  have hl₁ := list_ofFn_eigenvalues₀_eq (isHermitian_rayleigh hA X₁) (by norm_num) hcp₁
  have hcp₂ : (X₂ᴴ * A * X₂).charpoly =
      (([-1] : List ℝ).map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ)).prod := by
    rw [hR₂, charpoly, det_fin_one, charmatrix_apply_eq]
    simp only [H₂, Matrix.of_apply, map_neg, Polynomial.C_1, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Complex.ofReal_neg, Complex.ofReal_one,
      sub_neg_eq_add]
  have hl₂ := list_ofFn_eigenvalues₀_eq (isHermitian_rayleigh hA X₂) (by norm_num) hcp₂
  have hms₁ : Finset.univ.val.map (isHermitian_rayleigh hA X₁).eigenvalues =
      (([3, 1] : List ℝ) : Multiset ℝ) := by
    rw [← map_eigenvalues₀_eq_map_eigenvalues, Fin.univ_val_map, hl₁]
  have heig₂_rng : ∀ b : Fin 1, (isHermitian_rayleigh hA X₂).eigenvalues b = -1 := fun b ↦ by
    have hm : (isHermitian_rayleigh hA X₂).eigenvalues b ∈
        Finset.univ.val.map (isHermitian_rayleigh hA X₂).eigenvalues :=
      Multiset.mem_map_of_mem _ (Finset.mem_univ b)
    rw [← map_eigenvalues₀_eq_map_eigenvalues, Fin.univ_val_map, hl₂] at hm; simpa using hm
  have hlAt : List.ofFn ((isHermitian_rayleigh hA X₁).fromBlocks_zero
      (isHermitian_rayleigh hA X₂)).eigenvalues₀ = [3, 1, -1] := by
    refine list_ofFn_eigenvalues₀_eq
      ((isHermitian_rayleigh hA X₁).fromBlocks_zero (isHermitian_rayleigh hA X₂))
      (by norm_num) ?_
    rw [charpoly_fromBlocks_zero₁₂, hcp₁, hcp₂]; simp [mul_assoc]
  have hAt0 := eigenvalues₀_getElem_eq_of_list hlAt ⟨0, by decide⟩ 3 rfl
  have hmem3 : ((isHermitian_rayleigh hA X₁).fromBlocks_zero
      (isHermitian_rayleigh hA X₂)).eigenvalues₀ ⟨0, by decide⟩ ∈
      Set.range (isHermitian_rayleigh hA X₁).eigenvalues := by
    have hm : (3 : ℝ) ∈ Finset.univ.val.map (isHermitian_rayleigh hA X₁).eigenvalues := by
      rw [hms₁]; simp
    obtain ⟨a, -, ha⟩ := Multiset.mem_map.mp hm; exact ⟨a, hAt0 ▸ ha⟩
  have hgap0 : (isHermitian_rayleigh hA X₁).blockEigenGap
      (isHermitian_rayleigh hA X₂) ⟨0, by decide⟩ = 4 := by
    rw [blockEigenGap_eq_ite_spectralDist, ite_eq_left_iff.mpr fun h ↦ absurd hmem3 h, hAt0]
    refine le_antisymm ((spectralDist_le 3 _ 0).trans_eq (by rw [heig₂_rng 0]; norm_num)) ?_
    refine le_spectralDist _ fun b ↦ ?_; rw [heig₂_rng b]; norm_num
  have hnormE : ‖X₂ᴴ * A * X₁‖ = √2 := by
    rw [hE]
    have hE' : ‖E‖ ^ 2 = (isHermitian_conjTranspose_mul_self Eᴴ).eigenvalues₀ 0 := by
      rw [← l2_opNorm_conjTranspose E]
      exact Eᴴ.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self
    have hEE : (Eᴴ)ᴴ * Eᴴ = Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two, E]; norm_num
    have hcpEE : ((Eᴴ)ᴴ * Eᴴ).charpoly =
        (([2] : List ℝ).map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ)).prod := by
      rw [hEE, charpoly, det_fin_one, charmatrix_apply_eq]; simp
    have hlEE := list_ofFn_eigenvalues₀_eq (isHermitian_conjTranspose_mul_self Eᴴ)
      (by norm_num) hcpEE
    rw [eigenvalues₀_getElem_eq_of_list hlEE 0 2 rfl] at hE'
    rw [← Real.sqrt_sq (norm_nonneg E), hE']
  have hnormR : ‖A * X₁ - X₁ * (X₁ᴴ * A * X₁)‖ = √2 :=
    (l2_opNorm_rayleighResidual_eq_offDiag A X₁ X₂ hU₁ hU₂).trans hnormE
  let A3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => Complex.I | 0, 2 => 1
    | 1, 0 => -Complex.I | 1, 1 => 2 | 1, 2 => -Complex.I
    | 2, 0 => 1 | 2, 1 => Complex.I | 2, 2 => -1
  have hA3_eq : A.reindex finSumFinEquiv finSumFinEquiv = A3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, A3, H₁, H₂, E, finSumFinEquiv, Fin.addCases]
  have hs6 : (√6 : ℂ) ^ 2 = 6 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hA_cp : A.charpoly =
      (([1 + √6, 1, 1 - √6] : List ℝ).map
        fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ)).prod := by
    rw [← charpoly_reindex finSumFinEquiv A, hA3_eq, charpoly, det_fin_three,
      charmatrix_apply_eq, charmatrix_apply_eq, charmatrix_apply_eq,
      charmatrix_apply_ne _ 0 1 (by decide), charmatrix_apply_ne _ 1 0 (by decide),
      charmatrix_apply_ne _ 0 2 (by decide), charmatrix_apply_ne _ 2 0 (by decide),
      charmatrix_apply_ne _ 1 2 (by decide), charmatrix_apply_ne _ 2 1 (by decide)]
    simp only [A3, Matrix.of_apply, Fin.isValue, map_neg, map_ofNat, neg_neg,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Polynomial.C_add,
      Polynomial.C_sub, Polynomial.C_1]
    have hsq : (Polynomial.C (√6 : ℂ)) ^ 2 = 6 := by rw [← map_pow, hs6, map_ofNat]
    linear_combination (2 * Polynomial.X + 1) * hI2' + (Polynomial.X - 1) * hsq
  have hl_sorted : ([1 + √6, 1, 1 - √6] : List ℝ).Pairwise (· ≥ ·) := by
    have hpos : 0 ≤ √6 := Real.sqrt_nonneg 6
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
      List.pairwise_singleton _ _⟩⟩ <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> linarith
  have hlA := list_ofFn_eigenvalues₀_eq hA hl_sorted hA_cp
  have hA0 := eigenvalues₀_getElem_eq_of_list hlA ⟨0, by decide⟩ (1 + √6) rfl
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_6 : 2 < √6 := (Real.sqrt_sq (by norm_num)).symm.trans_lt
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have h6_5 : √6 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h1_2 : 1 < √2 := (Real.sqrt_sq (by norm_num)).symm.trans_lt
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hqb4 : Matrix.liLiBound 4 (√2) = √6 - 2 := by
    rw [Matrix.liLiBound_eq_sqrt_sub_div (by norm_num) (√2),
      show √(4 ^ 2 + 4 * (√2) ^ 2) = 2 * √6 by
        rw [hsq2, show (4 : ℝ) ^ 2 + 4 * 2 = 2 ^ 2 * 6 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    ring
  refine ⟨A, hA, X₁, X₂, hU₁, hU₂, by simp [A, H₁], by simp [A, E],
    l2_opNorm_rayleighResidual_eq_offDiag A X₁ X₂ hU₁ hU₂,
    by rw [hnormR]; positivity, ?_, ?_, ?_⟩
  · rw [show Fin.cast (card_sum_eq_of_fromCols_unitary hU₁ hU₂) ⟨0, by decide⟩ = ⟨0, by decide⟩
        from Fin.ext rfl, hA0, hAt0,
      show (1 + √6 : ℝ) - 3 = √6 - 2 by ring, abs_of_pos (sub_pos.mpr h2_6)]
    linarith
  · rw [show Fin.cast (card_sum_eq_of_fromCols_unitary hU₁ hU₂) ⟨0, by decide⟩ = ⟨0, by decide⟩
        from Fin.ext rfl, hA0, hAt0, hgap0, hnormR, hqb4,
      show (1 + √6 : ℝ) - 3 = √6 - 2 by ring, abs_of_pos (sub_pos.mpr h2_6)]
  · rw [hgap0, hnormR, hqb4]; linarith

end NonVacuity

end Papers.arxiv_2508_08203
