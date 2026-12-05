module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali, Akhil Prakash, Amita,
   Prabhat Kumar, "A New Perspective on Eigenvalues and Eigenvectors of Bicomplex Linear
   Operators", arXiv:2503.18020, https://arxiv.org/abs/2503.18020. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18020.Preliminaries
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Eigenvalues, Modified Eigenvalues, and Eigenspaces of Bicomplex Linear Operators

This module formalizes Sections 2, 3, and 4 of `arXiv:2503.18020` ("A New Perspective on
Eigenvalues and Eigenvectors of Bicomplex Linear Operators" by Anjali, Akhil Prakash,
Amita, and Prabhat Kumar).

## Main declarations

- `Papers.arxiv_2503_18020.IsNonSingularVec`, `IsSingularVec`, `vec_ne_zero_iff`: singular and
  non-singular vectors in `ℂ₂^n` and nonzero vector characterization.
- `Papers.arxiv_2503_18020.IsEigenvalue`, `IsEigenvector`, `IsModEigenvalue`,
  `IsModEigenvector`: eigenvalues/eigenvectors (`λ ∈ ℂ₁`) and modified
  eigenvalues/eigenvectors (`κ ∈ ℂ₂`) of bicomplex linear operators.
- `Papers.arxiv_2503_18020.IsSingularComplexOp`, `IsSingularBicomplexOp`, `smulOp`,
  `isSingularOp_idemOp_iff`, `isSingularOp_sub_idemOp_iff`, `isSingularOp_sub_complex_idemOp_iff`:
  operator singularity and scalar action `η • T`.
- `Papers.arxiv_2503_18020.modEigenvalueSet`, `eigenvalueSet`, `idemProdComplex`,
  `isModEigenvalue_idemOp_iff_isSingularOp`, `isEigenvalue_iff_isSingularOp`,
  `idemProdComplex_eigenvalueSet_subset`, `isEigenvalue_idemOp_iff`,
  `mem_modEigenvalueSet_idemOp_iff`, `exists_modEigenvalue_iff_exists_eigenvalue`,
  `modEigenvalue_of_eigenvalue_left`, `modEigenvalue_of_eigenvalue_right`,
  `modEigenvalueSet_idemOp_eq`, `idemProdComplex_eigenvalueSet_ssubset`: exact relationship between
  `Υ`, `Υ₁`, and `Υ₂`.
- `Papers.arxiv_2503_18020.eigenspace`, `modEigenspace`, `complexEigenspace`,
  `modEigenspace_eq_left`, `modEigenspace_left_singular_and_eq`, `modEigenspace_eq_right`,
  `modEigenspace_right_singular_and_eq`, `modEigenspace_eq_both`: structure of eigenspaces and
  modified eigenspaces.
- `Papers.arxiv_2503_18020.Problem4_1`, `disjoint_modEigenspace_iff`, `not_problem4_1`:
  formalization and resolution of Open Problem 4.1.

## Source correspondence

- Section 2 (`arXiv:2503.18020`):
  - Definition 2.1 and Example 2.2: `IsNonSingularVec`, `IsSingularVec`,
    `isNonSingularVec_imp_ne_zero`, `example_singularVec`.
  - Remark 2.3: `vec_ne_zero_iff`.
  - Definition 2.4, Remark 2.5, Example 2.6: `IsEigenvalue`,
    `IsEigenvector`, `IsModEigenvalue`, `IsModEigenvector`, `IsEigenvector.isModEigenvector`,
    `IsEigenvalue.isModEigenvalue`, `example26_eigenvector`, `example26_modEigenvector`,
    `example26_not_eigenvector`.
  - Theorem 2.7: `isSingularOp_idemOp_iff`.
  - Definition 2.8: `smulOp`, `smulOp_idemOp`, `smulOp_id`.
  - Theorem 2.9, Corollary 2.10: `isSingularOp_sub_idemOp_iff`,
    `isSingularOp_sub_complex_idemOp_iff`.
- Section 3 (`arXiv:2503.18020`):
  - Theorem 3.1, Corollary 3.2: `isModEigenvalue_iff_isSingularOp`,
    `isModEigenvalue_idemOp_iff_isSingularOp`, `isEigenvalue_iff_isSingularOp`.
  - Theorem 3.4, Remark 3.5: `idemProdComplex_eigenvalueSet_subset`,
    `example26_ssubset`.
  - Corollary 3.6, Corollary 3.7: `isEigenvalue_idemOp_iff`,
    `mem_modEigenvalueSet_idemOp_iff`.
  - Theorem 3.8: `exists_modEigenvalue_iff_exists_eigenvalue`.
  - Theorem 3.9, Corollary 3.10: `modEigenvalue_of_eigenvalue_left`,
    `modEigenvalue_of_eigenvalue_right`.
  - Theorem 3.11, Remark 3.12: `modEigenvalueSet_idemOp_eq`,
    `idemProdComplex_eigenvalueSet_ssubset`.
  - Definition 3.13, Theorems 3.14, 3.16, 3.18,
    Corollaries 3.15, 3.17: `eigenspace`, `modEigenspace`, `complexEigenspace`,
    `modEigenspace_eq_left`, `coe_modEigenspace_eq_left`, `modEigenspace_left_singular_and_eq`,
    `modEigenspace_eq_right`, `coe_modEigenspace_eq_right`, `modEigenspace_right_singular_and_eq`,
    `modEigenspace_eq_both`, `coe_modEigenspace_eq_both`.
- Section 4 (`Problem 4.1`, `arXiv:2503.18020`): `Problem4_1`, `disjoint_modEigenspace_iff`,
  `not_problem4_1`.
-/

@[expose] public section

namespace Papers.arxiv_2503_18020

section SingularVectorsAndOperators

/-- A vector `ξ ∈ ℂ₂^n` is non-singular if at least one coordinate `ξ i` is non-singular. -/
def IsNonSingularVec {n : ℕ} (ξ : BicomplexVec n) : Prop :=
  ∃ i : Fin n, IsNonSingular (ξ i)

/-- A vector `ξ ∈ ℂ₂^n` is singular if it is not non-singular (all coordinates are singular). -/
def IsSingularVec {n : ℕ} (ξ : BicomplexVec n) : Prop :=
  ¬ IsNonSingularVec ξ

/-- `IsSingularVec ξ ↔ ∀ i, IsSingular (ξ i)`. -/
@[simp]
theorem isSingularVec_iff {n : ℕ} (ξ : BicomplexVec n) :
    IsSingularVec ξ ↔ ∀ i : Fin n, IsSingular (ξ i) := by
  simp only [IsSingularVec, IsNonSingularVec, not_exists, isSingular_iff, isNonSingular_iff,
    not_and_or, not_not]

/-- If `ξ ∈ ℂ₂^n` is non-singular, then `ξ⁻ ≠ 0` and `ξ⁺ ≠ 0`. -/
theorem isNonSingularVec_imp_ne_zero {n : ℕ} {ξ : BicomplexVec n} (h : IsNonSingularVec ξ) :
    vecMinus n ξ ≠ 0 ∧ vecPlus n ξ ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  rw [isNonSingular_iff] at hi
  constructor
  · intro hm
    exact hi.1 (congrFun hm i)
  · intro hp
    exact hi.2 (congrFun hp i)

/-- For `n ≥ 2`, `(1, 0, ..., 0)` and `(0, 1, ..., 0)` are nonzero in `ℂ₁^n`, while
`e₁ (1, 0, ..., 0) + e₂ (0, 1, ..., 0)` is singular in `ℂ₂^n`. -/
theorem example_singularVec {n : ℕ} (hn : 2 ≤ n) :
    let v₁ : ComplexVec n := Pi.single ⟨0, by omega⟩ 1
    let v₂ : ComplexVec n := Pi.single ⟨1, by omega⟩ 1
    v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ IsSingularVec (e₁ • embedComplexVec n v₁ + e₂ • embedComplexVec n v₂) := by
  intro v₁ v₂
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [v₁] at h0
  · intro h
    have h1 := congrFun h ⟨1, by omega⟩
    simp [v₂] at h1
  · rw [isSingularVec_iff]
    intro i
    rw [isSingular_iff]
    by_cases hi0 : i = ⟨0, by omega⟩
    · right
      subst hi0
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      simp [v₂, h01]
    · left
      simp [v₁, hi0]

/-- Nonzero vector characterization: `ξ ≠ 0 ↔ ξ⁻ ≠ 0 ∨ ξ⁺ ≠ 0`. -/
theorem vec_ne_zero_iff {n : ℕ} (ξ : BicomplexVec n) :
    ξ ≠ 0 ↔ vecMinus n ξ ≠ 0 ∨ vecPlus n ξ ≠ 0 := by
  rw [← not_iff_not]
  push Not
  constructor
  · rintro rfl
    simp
  · rintro ⟨hm, hp⟩
    exact vec_ext (by simpa using hm) (by simpa using hp)

/-- `ℂ₁`-linear scalar action `η • T` on `L₂^{mn}` given by `(η T)(ξ) = η • T(ξ)`. -/
noncomputable def smulOp {m n : ℕ} (η : Bicomplex) (T : L₂ m n) : L₂ m n where
  toFun ξ := η • T ξ
  map_add' ξ₁ ξ₂ := by rw [map_add, smul_add]
  map_smul' z ξ := by simp only [map_smul, RingHom.id_apply, smul_comm η z]

/-- Evaluation of `smulOp η T`. -/
@[simp]
theorem smulOp_apply {m n : ℕ} (η : Bicomplex) (T : L₂ m n) (ξ : BicomplexVec n) :
    smulOp η T ξ = η • T ξ :=
  rfl

/-- Idempotent action of a bicomplex scalar: `η (e₁ T₁ + e₂ T₂) = e₁ (η⁻ T₁) + e₂ (η⁺ T₂)`. -/
theorem smulOp_idemOp {m n : ℕ} (η : Bicomplex) (T₁ T₂ : L₁ m n) :
    smulOp η (idemOp T₁ T₂) = idemOp (idemMinus η • T₁) (idemPlus η • T₂) := by
  refine LinearMap.ext fun ξ ↦ vec_ext ?_ ?_ <;> simp

/-- Bicomplex scalar multiple of the identity: `η I = e₁ (η⁻ I) + e₂ (η⁺ I)`. -/
theorem smulOp_id {n : ℕ} (η : Bicomplex) :
    smulOp η (LinearMap.id : L₂ n n) =
      idemOp (idemMinus η • LinearMap.id) (idemPlus η • LinearMap.id) := by
  conv_lhs => rw [← idemOp_id]
  exact smulOp_idemOp η LinearMap.id LinearMap.id

/-- Complex-scalar specialization: `smulOp (embedComplex λ) T = λ • T`. -/
theorem smulOp_embedComplex {m n : ℕ} (z : ℂ) (T : L₂ m n) :
    smulOp (embedComplex z) T = z • T := by
  refine LinearMap.ext fun ξ ↦ funext fun i ↦ ?_
  simp only [smulOp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, embedComplex_apply,
    Algebra.smul_def]

/-- A complex linear operator `T₁ : L₁^{nn}` is singular if `ker T₁ ≠ ⊥`. -/
def IsSingularComplexOp {n : ℕ} (T₁ : L₁ n n) : Prop :=
  LinearMap.ker T₁ ≠ ⊥

/-- A bicomplex linear operator `T : L₂^{nn}` is singular if `ker T ≠ ⊥`. -/
def IsSingularBicomplexOp {n : ℕ} (T : L₂ n n) : Prop :=
  LinearMap.ker T ≠ ⊥

/-- `IsSingularBicomplexOp T ↔ ∃ ξ ≠ 0, T ξ = 0`. -/
theorem isSingularBicomplexOp_iff {n : ℕ} (T : L₂ n n) :
    IsSingularBicomplexOp T ↔ ∃ ξ : BicomplexVec n, ξ ≠ 0 ∧ T ξ = 0 := by
  rw [IsSingularBicomplexOp, Submodule.ne_bot_iff]
  exact exists_congr fun ξ ↦ by simp [LinearMap.mem_ker, and_comm]

/-- `IsSingularComplexOp T₁ ↔ ∃ v ≠ 0, T₁ v = 0`. -/
theorem isSingularComplexOp_iff {n : ℕ} (T₁ : L₁ n n) :
    IsSingularComplexOp T₁ ↔ ∃ v : ComplexVec n, v ≠ 0 ∧ T₁ v = 0 := by
  rw [IsSingularComplexOp, Submodule.ne_bot_iff]
  exact exists_congr fun v ↦ by simp [LinearMap.mem_ker, and_comm]

/-- Singularity of `T = e₁ T₁ + e₂ T₂`: `T` is singular iff `T₁` is singular or `T₂` is
singular. -/
theorem isSingularOp_idemOp_iff {n : ℕ} (T₁ T₂ : L₁ n n) :
    IsSingularBicomplexOp (idemOp T₁ T₂) ↔ IsSingularComplexOp T₁ ∨ IsSingularComplexOp T₂ := by
  rw [isSingularBicomplexOp_iff, isSingularComplexOp_iff, isSingularComplexOp_iff]
  constructor
  · rintro ⟨ξ, hξ0, hT⟩
    have hm : T₁ (vecMinus n ξ) = 0 := by
      have := congrArg (vecMinus n) hT
      simpa using this
    have hp : T₂ (vecPlus n ξ) = 0 := by
      have := congrArg (vecPlus n) hT
      simpa using this
    rcases (vec_ne_zero_iff ξ).mp hξ0 with hmnz | hpnz
    · exact Or.inl ⟨vecMinus n ξ, hmnz, hm⟩
    · exact Or.inr ⟨vecPlus n ξ, hpnz, hp⟩
  · rintro (⟨v, hv0, hv⟩ | ⟨w, hw0, hw⟩)
    · refine ⟨e₁ • embedComplexVec n v, ?_, ?_⟩
      · intro h0
        have hm := congrArg (vecMinus n) h0
        apply hv0
        simpa only [vecMinus_smul, vecMinus_embedComplexVec, idemMinus_e₁, one_smul,
          map_zero] using hm
      · apply vec_ext <;> simp [hv]
    · refine ⟨e₂ • embedComplexVec n w, ?_, ?_⟩
      · intro h0
        have hp := congrArg (vecPlus n) h0
        apply hw0
        simpa only [vecPlus_smul, vecPlus_embedComplexVec, idemPlus_e₂, one_smul,
          map_zero] using hp
      · apply vec_ext <;> simp [hw]

/-- Shifted singularity: `(T - κ I)` is singular iff `(T₁ - κ⁻ I)` is singular or
`(T₂ - κ⁺ I)` is singular for `T = e₁ T₁ + e₂ T₂`. -/
theorem isSingularOp_sub_idemOp_iff {n : ℕ} (T₁ T₂ : L₁ n n) (κ : Bicomplex) :
    IsSingularBicomplexOp (idemOp T₁ T₂ - smulOp κ LinearMap.id) ↔
      IsSingularComplexOp (T₁ - idemMinus κ • LinearMap.id) ∨
        IsSingularComplexOp (T₂ - idemPlus κ • LinearMap.id) := by
  rw [smulOp_id, ← idemOp_sub]
  exact isSingularOp_idemOp_iff (T₁ - idemMinus κ • LinearMap.id) (T₂ - idemPlus κ • LinearMap.id)

/-- Complex shifted singularity: for `λ ∈ ℂ₁`, `(T - λ I)` is singular iff `(T₁ - λ I)` is
singular or `(T₂ - λ I)` is singular for `T = e₁ T₁ + e₂ T₂`. -/
theorem isSingularOp_sub_complex_idemOp_iff {n : ℕ} (T₁ T₂ : L₁ n n) (z : ℂ) :
    IsSingularBicomplexOp (idemOp T₁ T₂ - z • LinearMap.id) ↔
      IsSingularComplexOp (T₁ - z • LinearMap.id) ∨
        IsSingularComplexOp (T₂ - z • LinearMap.id) := by
  have h := isSingularOp_sub_idemOp_iff T₁ T₂ (embedComplex z)
  rw [smulOp_embedComplex] at h
  simpa [embedComplex_apply] using h

end SingularVectorsAndOperators

section EigenvaluesAndModifiedEigenvalues

/-- A complex scalar `λ ∈ ℂ₁` is an eigenvalue of `T : L₂^{nn}` if there exists `0 ≠ ξ ∈ ℂ₂^n`
such that `T ξ = λ • ξ`. -/
def IsEigenvalue {n : ℕ} (T : L₂ n n) (z : ℂ) : Prop :=
  ∃ ξ : BicomplexVec n, ξ ≠ 0 ∧ T ξ = z • ξ

/-- `ξ ∈ ℂ₂^n` is an eigenvector of `T : L₂^{nn}` associated with `λ ∈ ℂ₁`. -/
def IsEigenvector {n : ℕ} (T : L₂ n n) (z : ℂ) (ξ : BicomplexVec n) : Prop :=
  ξ ≠ 0 ∧ T ξ = z • ξ

/-- A bicomplex scalar `κ ∈ ℂ₂` is a modified eigenvalue of `T : L₂^{nn}` if there exists
`0 ≠ ξ ∈ ℂ₂^n` such that `T ξ = κ • ξ`. -/
def IsModEigenvalue {n : ℕ} (T : L₂ n n) (κ : Bicomplex) : Prop :=
  ∃ ξ : BicomplexVec n, ξ ≠ 0 ∧ T ξ = κ • ξ

/-- `ξ ∈ ℂ₂^n` is a modified eigenvector of `T : L₂^{nn}` associated with `κ ∈ ℂ₂`. -/
def IsModEigenvector {n : ℕ} (T : L₂ n n) (κ : Bicomplex) (ξ : BicomplexVec n) : Prop :=
  ξ ≠ 0 ∧ T ξ = κ • ξ

/-- `IsEigenvalue T z` coincides with `Module.End.HasEigenvalue T z`. -/
theorem isEigenvalue_iff_hasEigenvalue {n : ℕ} (T : L₂ n n) (z : ℂ) :
    IsEigenvalue T z ↔ Module.End.HasEigenvalue T z := by
  rw [IsEigenvalue, Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  simp only [Module.End.mem_eigenspace_iff, ne_eq, and_comm]

/-- Every eigenvector of `T` for `λ ∈ ℂ₁` is a modified eigenvector for `embedComplex λ`. -/
theorem IsEigenvector.isModEigenvector {n : ℕ} {T : L₂ n n} {z : ℂ} {ξ : BicomplexVec n}
    (h : IsEigenvector T z ξ) : IsModEigenvector T (embedComplex z) ξ :=
  ⟨h.1, h.2.trans (embedComplex_smul_vec z ξ).symm⟩

/-- Every eigenvalue `λ ∈ ℂ₁` of `T` is a modified eigenvalue `embedComplex λ` of `T`. -/
theorem IsEigenvalue.isModEigenvalue {n : ℕ} {T : L₂ n n} {z : ℂ} (h : IsEigenvalue T z) :
    IsModEigenvalue T (embedComplex z) :=
  let ⟨ξ, hξ⟩ := h
  ⟨ξ, IsEigenvector.isModEigenvector hξ⟩

/-- Benchmark operator component `T₁(x, y) = (x, 0)` on `ℂ₁^2`. -/
noncomputable def example26T₁ : L₁ 2 2 where
  toFun v := ![v 0, 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' z v := by ext i; fin_cases i <;> simp

/-- Benchmark operator component `T₂(x, y) = (x, y)` (identity on `ℂ₁^2`). -/
noncomputable def example26T₂ : L₁ 2 2 := LinearMap.id

/-- Benchmark operator `T = e₁ T₁ + e₂ T₂` acting by `T(ξ, η) = (ξ, η * e₂)`. -/
noncomputable def example26T : L₂ 2 2 := idemOp example26T₁ example26T₂

/-- Explicit formula `example26T ![ξ, η] = ![ξ, η * e₂]`. -/
theorem example26T_apply (ξ η : Bicomplex) :
    example26T ![ξ, η] = ![ξ, η * e₂] := by
  refine vec_ext ?_ ?_
  · simp only [example26T, vecMinus_idemOp]
    refine funext fun i ↦ ?_
    fin_cases i <;> simp [example26T₁, vecMinus_apply]
  · simp only [example26T, vecPlus_idemOp]
    refine funext fun i ↦ ?_
    fin_cases i <;> simp [example26T₂, vecPlus_apply]

/-- `(1, e₂)` is an eigenvector of `example26T` for eigenvalue `1`. -/
theorem example26_eigenvector : IsEigenvector example26T 1 ![1, e₂] := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · rw [example26T_apply, e₂_mul_self, one_smul]

/-- `(e₁, 0)` is a modified eigenvector of `example26T` for `1 • e₁ + r • e₂` for every
`r : ℂ`. -/
theorem example26_modEigenvector (r : ℂ) :
    IsModEigenvector example26T ((1 : ℂ) • e₁ + r • e₂) ![e₁, 0] := by
  constructor
  · intro h
    have h0 := congrFun h 0
    exact e₁_ne_zero (by simpa only [Matrix.cons_val_zero, Pi.zero_apply] using h0)
  · rw [example26T_apply, zero_mul]
    refine vec_ext ?_ ?_ <;> refine funext fun i ↦ ?_ <;> fin_cases i <;>
      simp [vecMinus_apply, vecPlus_apply]

/-- A modified eigenvalue and modified eigenvector need not arise from an ordinary complex
eigenvalue or eigenvector: for `example26T`, `![e₂, e₁]` is a modified eigenvector with
modified eigenvalue `0 • e₁ + 1 • e₂` (which lies outside `ℂ₁`), and `![e₂, e₁]` is not an
eigenvector for any `z : ℂ`. -/
theorem example26_not_eigenvector :
    let κ : Bicomplex := (0 : ℂ) • e₁ + (1 : ℂ) • e₂
    IsModEigenvector example26T κ ![e₂, e₁] ∧
      (∀ z : ℂ, κ ≠ embedComplex z) ∧
      (∀ z : ℂ, ¬ IsEigenvector example26T z ![e₂, e₁]) := by
  intro κ
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h0 := congrFun h 0
      exact e₂_ne_zero (by simpa only [Matrix.cons_val_zero, Pi.zero_apply] using h0)
    · rw [example26T_apply, e₁_mul_e₂]
      refine vec_ext ?_ ?_ <;> refine funext fun i ↦ ?_ <;> fin_cases i <;>
        simp [κ, vecMinus_apply, vecPlus_apply]
  · intro z hz
    have hm := congrArg idemMinus hz
    have hp := congrArg idemPlus hz
    simp only [κ, map_add, map_smul, idemMinus_e₁, idemMinus_e₂, idemPlus_e₁, idemPlus_e₂,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, embedComplex_apply,
      AlgHom.commutes] at hm hp
    exact zero_ne_one (hm.trans hp.symm)
  · rintro z ⟨_, hT⟩
    have h0p := congrArg (fun v : BicomplexVec 2 ↦ idemPlus (v 0)) hT
    have h1m := congrArg (fun v : BicomplexVec 2 ↦ idemMinus (v 1)) hT
    rw [example26T_apply, e₁_mul_e₂] at h0p h1m
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
      map_zero, map_smul, idemPlus_e₂, idemMinus_e₁, smul_eq_mul, mul_one] at h0p h1m
    exact zero_ne_one (h1m.trans h0p.symm)

/-- `κ ∈ ℂ₂` is a modified eigenvalue of `T : L₂^{nn}` iff `(T - κ I)` is singular. -/
theorem isModEigenvalue_iff_isSingularOp {n : ℕ} (T : L₂ n n) (κ : Bicomplex) :
    IsModEigenvalue T κ ↔ IsSingularBicomplexOp (T - smulOp κ LinearMap.id) := by
  rw [IsModEigenvalue, isSingularBicomplexOp_iff]
  refine exists_congr fun ξ ↦ and_congr_right fun _ ↦ ?_
  rw [LinearMap.sub_apply, smulOp_apply, LinearMap.id_apply, sub_eq_zero]

/-- For `T = e₁ T₁ + e₂ T₂`, `κ ∈ ℂ₂` is a modified eigenvalue of `T` iff `(T - κ I)` is
singular. -/
theorem isModEigenvalue_idemOp_iff_isSingularOp {n : ℕ} (T₁ T₂ : L₁ n n) (κ : Bicomplex) :
    IsModEigenvalue (idemOp T₁ T₂) κ ↔
      IsSingularBicomplexOp (idemOp T₁ T₂ - smulOp κ LinearMap.id) :=
  isModEigenvalue_iff_isSingularOp (idemOp T₁ T₂) κ

/-- `λ ∈ ℂ₁` is an eigenvalue of `T : L₂^{nn}` iff `(T - λ I)` is singular. -/
theorem isEigenvalue_iff_isSingularOp {n : ℕ} (T : L₂ n n) (z : ℂ) :
    IsEigenvalue T z ↔ IsSingularBicomplexOp (T - z • LinearMap.id) := by
  have h := isModEigenvalue_iff_isSingularOp T (embedComplex z)
  rw [smulOp_embedComplex] at h
  refine Iff.trans ?_ h
  refine exists_congr fun ξ ↦ and_congr_right fun _ ↦ ?_
  rw [embedComplex_smul_vec]

/-- Set `Υ` of all modified eigenvalues of `T : L₂^{nn}`. -/
def modEigenvalueSet {n : ℕ} (T : L₂ n n) : Set Bicomplex :=
  { κ | IsModEigenvalue T κ }

/-- Set `Υ₁` of all eigenvalues of `T₁ : L₁^{nn}`. -/
def eigenvalueSet {n : ℕ} (T₁ : L₁ n n) : Set ℂ :=
  { z | Module.End.HasEigenvalue T₁ z }

/-- Membership in `eigenvalueSet T₁` iff `IsSingularComplexOp (T₁ - z • I)`. -/
theorem mem_eigenvalueSet_iff {n : ℕ} (T₁ : L₁ n n) (z : ℂ) :
    z ∈ eigenvalueSet T₁ ↔ IsSingularComplexOp (T₁ - z • LinearMap.id) := by
  rw [eigenvalueSet, Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff,
    Module.End.eigenspace_def, isSingularComplexOp_iff, Submodule.ne_bot_iff]
  exact exists_congr fun v ↦ by simp [LinearMap.mem_ker, eq_comm, and_comm]

/-- Idempotent product `S₁ ×_e S₂ = { z • e₁ + w • e₂ | z ∈ S₁, w ∈ S₂ }` of complex subsets
`S₁, S₂ ⊆ ℂ₁`. -/
def idemProdComplex (S₁ S₂ : Set ℂ) : Set Bicomplex :=
  { κ | ∃ z ∈ S₁, ∃ w ∈ S₂, κ = z • e₁ + w • e₂ }

/-- `κ ∈ idemProdComplex S₁ S₂ ↔ idemMinus κ ∈ S₁ ∧ idemPlus κ ∈ S₂`. -/
@[simp]
theorem mem_idemProdComplex_iff {S₁ S₂ : Set ℂ} {κ : Bicomplex} :
    κ ∈ idemProdComplex S₁ S₂ ↔ idemMinus κ ∈ S₁ ∧ idemPlus κ ∈ S₂ := by
  constructor
  · rintro ⟨z, hz, w, hw, rfl⟩
    simpa using ⟨hz, hw⟩
  · rintro ⟨hm, hp⟩
    exact ⟨idemMinus κ, hm, idemPlus κ, hp, idem_decomp κ⟩

/-- `λ ∈ ℂ₁` is an eigenvalue of `T = e₁ T₁ + e₂ T₂` iff `λ ∈ Υ₁ ∪ Υ₂`. -/
theorem isEigenvalue_idemOp_iff {n : ℕ} (T₁ T₂ : L₁ n n) (z : ℂ) :
    IsEigenvalue (idemOp T₁ T₂) z ↔ z ∈ eigenvalueSet T₁ ∪ eigenvalueSet T₂ := by
  rw [isEigenvalue_iff_isSingularOp, isSingularOp_sub_complex_idemOp_iff,
    ← mem_eigenvalueSet_iff, ← mem_eigenvalueSet_iff, Set.mem_union]

/-- `κ ∈ ℂ₂` is a modified eigenvalue of `T = e₁ T₁ + e₂ T₂` iff `κ⁻ ∈ Υ₁ ∨ κ⁺ ∈ Υ₂`. -/
theorem mem_modEigenvalueSet_idemOp_iff {n : ℕ} (T₁ T₂ : L₁ n n) (κ : Bicomplex) :
    κ ∈ modEigenvalueSet (idemOp T₁ T₂) ↔
      idemMinus κ ∈ eigenvalueSet T₁ ∨ idemPlus κ ∈ eigenvalueSet T₂ := by
  rw [modEigenvalueSet, Set.mem_ofPred_eq, isModEigenvalue_idemOp_iff_isSingularOp,
    isSingularOp_sub_idemOp_iff, ← mem_eigenvalueSet_iff, ← mem_eigenvalueSet_iff]

/-- Containment of the idempotent product of eigenvalues: `Υ₁ ×_e Υ₂ ⊆ Υ`. -/
theorem idemProdComplex_eigenvalueSet_subset {n : ℕ} (T₁ T₂ : L₁ n n) :
    idemProdComplex (eigenvalueSet T₁) (eigenvalueSet T₂) ⊆
      modEigenvalueSet (idemOp T₁ T₂) := by
  intro κ hκ
  rw [mem_idemProdComplex_iff] at hκ
  rw [mem_modEigenvalueSet_idemOp_iff]
  exact Or.inl hκ.1

/-- For `example26T`, `Υ₁ = {0, 1}`, `Υ₂ = {1}`, `1 e₁ + 2 e₂ ∈ Υ`, and
`Υ₁ ×_e Υ₂ ⊂ Υ` strictly. -/
theorem example26_ssubset :
    eigenvalueSet example26T₁ = {0, 1} ∧
      eigenvalueSet example26T₂ = {1} ∧
      (1 : ℂ) • e₁ + (2 : ℂ) • e₂ ∈ modEigenvalueSet example26T ∧
      idemProdComplex (eigenvalueSet example26T₁) (eigenvalueSet example26T₂) ⊂
        modEigenvalueSet example26T := by
  have h1 : eigenvalueSet example26T₁ = {0, 1} := by
    ext z
    simp only [eigenvalueSet, Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff,
      Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, hne⟩
      have h0 := congrFun hv 0
      have h1' := congrFun hv 1
      simp only [example26T₁, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at h0 h1'
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := by
          intro hv1
          apply hne
          ext i
          fin_cases i <;> assumption
        left
        exact (mul_eq_zero.mp h1'.symm).resolve_right hv1
      · right
        have hz : 1 * v 0 = z * v 0 := by simpa using h0
        exact (mul_right_cancel₀ hv0 hz).symm
    · rintro (rfl | rfl)
      · refine ⟨![0, 1], ?_, ?_⟩
        · ext i; fin_cases i <;> simp [example26T₁]
        · intro h0; have := congrFun h0 1; simp at this
      · refine ⟨![1, 0], ?_, ?_⟩
        · ext i; fin_cases i <;> simp [example26T₁]
        · intro h0; have := congrFun h0 0; simp at this
  have h2 : eigenvalueSet example26T₂ = {1} := by
    ext z
    simp only [eigenvalueSet, Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff,
      Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, hne⟩
      have hne' : ∃ i : Fin 2, v i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨i, hi⟩ := hne'
      have hvi := congrFun hv i
      simp only [example26T₂, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul] at hvi
      have hmul : 1 * v i = z * v i := by simpa using hvi
      exact (mul_right_cancel₀ hi hmul).symm
    · rintro rfl
      refine ⟨![1, 0], ?_, ?_⟩
      · simp [example26T₂]
      · intro h0; have := congrFun h0 0; simp at this
  have hmem : (1 : ℂ) • e₁ + (2 : ℂ) • e₂ ∈ modEigenvalueSet example26T :=
    ⟨![e₁, 0], (example26_modEigenvector 2).1, (example26_modEigenvector 2).2⟩
  refine ⟨h1, h2, hmem, ?_⟩
  change idemProdComplex (eigenvalueSet example26T₁) (eigenvalueSet example26T₂) ⊂
    modEigenvalueSet (idemOp example26T₁ example26T₂)
  rw [Set.ssubset_iff_of_subset (idemProdComplex_eigenvalueSet_subset example26T₁ example26T₂)]
  refine ⟨(1 : ℂ) • e₁ + (2 : ℂ) • e₂, hmem, fun hsub ↦ ?_⟩
  rw [mem_idemProdComplex_iff, h2] at hsub
  have hp : idemPlus ((1 : ℂ) • e₁ + (2 : ℂ) • e₂) = 2 := by simp
  rw [hp, Set.mem_singleton_iff] at hsub
  norm_num at hsub

/-- Existence of a modified eigenvalue of `T = e₁ T₁ + e₂ T₂` is equivalent to existence of an
eigenvalue of `T`. -/
theorem exists_modEigenvalue_iff_exists_eigenvalue {n : ℕ} (T₁ T₂ : L₁ n n) :
    (∃ κ : Bicomplex, IsModEigenvalue (idemOp T₁ T₂) κ) ↔
      (∃ z : ℂ, IsEigenvalue (idemOp T₁ T₂) z) := by
  constructor
  · rintro ⟨κ, hκ⟩
    have hmem : κ ∈ modEigenvalueSet (idemOp T₁ T₂) := hκ
    rw [mem_modEigenvalueSet_idemOp_iff] at hmem
    rcases hmem with h1 | h2
    · exact ⟨idemMinus κ, (isEigenvalue_idemOp_iff T₁ T₂ (idemMinus κ)).mpr (Or.inl h1)⟩
    · exact ⟨idemPlus κ, (isEigenvalue_idemOp_iff T₁ T₂ (idemPlus κ)).mpr (Or.inr h2)⟩
  · rintro ⟨z, hz⟩
    exact ⟨embedComplex z, hz.isModEigenvalue⟩

/-- If `κ₁ ∈ ℂ₁` is an eigenvalue of `T₁`, then `κ₁ e₁ + w e₂` is a modified eigenvalue of
`T = e₁ T₁ + e₂ T₂` for every `w ∈ ℂ₁`. -/
theorem modEigenvalue_of_eigenvalue_left {n : ℕ} (T₁ T₂ : L₁ n n) {κ₁ : ℂ}
    (hκ₁ : κ₁ ∈ eigenvalueSet T₁) (w : ℂ) :
    κ₁ • e₁ + w • e₂ ∈ modEigenvalueSet (idemOp T₁ T₂) := by
  rw [mem_modEigenvalueSet_idemOp_iff]
  left
  simpa using hκ₁

/-- If `κ₂ ∈ ℂ₁` is an eigenvalue of `T₂`, then `z e₁ + κ₂ e₂` is a modified eigenvalue of
`T = e₁ T₁ + e₂ T₂` for every `z ∈ ℂ₁`. -/
theorem modEigenvalue_of_eigenvalue_right {n : ℕ} (T₁ T₂ : L₁ n n) {κ₂ : ℂ}
    (hκ₂ : κ₂ ∈ eigenvalueSet T₂) (z : ℂ) :
    z • e₁ + κ₂ • e₂ ∈ modEigenvalueSet (idemOp T₁ T₂) := by
  rw [mem_modEigenvalueSet_idemOp_iff]
  right
  simpa using hκ₂

/-- Modified eigenvalue set decomposition: `Υ = (Υ₁ ×_e ℂ₁) ∪ (ℂ₁ ×_e Υ₂)`. -/
theorem modEigenvalueSet_idemOp_eq {n : ℕ} (T₁ T₂ : L₁ n n) :
    modEigenvalueSet (idemOp T₁ T₂) =
      idemProdComplex (eigenvalueSet T₁) Set.univ ∪
        idemProdComplex Set.univ (eigenvalueSet T₂) := by
  ext κ
  rw [Set.mem_union, mem_idemProdComplex_iff, mem_idemProdComplex_iff,
    mem_modEigenvalueSet_idemOp_iff]
  simp

/-- On any positive-dimensional space `ℂ₂^n` (`[NeZero n]`), the inclusion
`Υ₁ ×_e Υ₂ ⊂ Υ` is strict for arbitrary operators `T₁, T₂ ∈ L₁^{nn}`. -/
theorem idemProdComplex_eigenvalueSet_ssubset {n : ℕ} [NeZero n] (T₁ T₂ : L₁ n n) :
    idemProdComplex (eigenvalueSet T₁) (eigenvalueSet T₂) ⊂
      modEigenvalueSet (idemOp T₁ T₂) := by
  rw [Set.ssubset_iff_of_subset (idemProdComplex_eigenvalueSet_subset T₁ T₂)]
  have hpos : 0 < n := NeZero.pos n
  have _ : Nontrivial (ComplexVec n) := ⟨⟨Pi.single ⟨0, hpos⟩ 1, 0, fun h ↦ by
    have := congrFun h ⟨0, hpos⟩
    simp at this⟩⟩
  obtain ⟨κ₁, hκ₁⟩ := Module.End.exists_eigenvalue T₁
  have hfin : (eigenvalueSet T₂).Finite := by
    have hex : ∀ μ : eigenvalueSet T₂,
        ∃ v : ComplexVec n, Module.End.HasEigenvector T₂ μ.1 v := by
      rintro ⟨μ, hμ⟩
      exact Module.End.HasEigenvalue.exists_hasEigenvector hμ
    choose xs hxs using hex
    have hli : LinearIndependent ℂ xs :=
      Module.End.eigenvectors_linearIndependent T₂ (eigenvalueSet T₂) xs hxs
    have _ : Finite (eigenvalueSet T₂) :=
      Cardinal.lt_aleph0_iff_finite.mp hli.lt_aleph0_of_finite
    exact Set.toFinite (eigenvalueSet T₂)
  obtain ⟨w, hw⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  refine ⟨κ₁ • e₁ + w • e₂, modEigenvalue_of_eigenvalue_left T₁ T₂ hκ₁ w, fun hmem ↦ ?_⟩
  rw [mem_idemProdComplex_iff] at hmem
  simp only [map_add, map_smul, idemPlus_e₁, idemPlus_e₂, smul_eq_mul, mul_zero, mul_one,
    zero_add] at hmem
  exact hw.2 hmem.2

end EigenvaluesAndModifiedEigenvalues

section Eigenspaces

/-- Eigenspace `^T(E)_λ = { ξ ∈ ℂ₂^n : T ξ = λ • ξ }` of `T : L₂^{nn}` for `λ ∈ ℂ₁`. -/
noncomputable def eigenspace {n : ℕ} (T : L₂ n n) (z : ℂ) : Submodule ℂ (BicomplexVec n) :=
  Module.End.eigenspace T z

/-- Modified eigenspace `^T(ME)_κ = { η ∈ ℂ₂^n : T η = κ • η }` of `T : L₂^{nn}` for
`κ ∈ ℂ₂`, forming a `ℂ₁`-subspace of `ℂ₂^n`. -/
noncomputable def modEigenspace {n : ℕ} (T : L₂ n n) (κ : Bicomplex) :
    Submodule ℂ (BicomplexVec n) :=
  LinearMap.ker (T - smulOp κ LinearMap.id)

/-- Complex eigenspace `^{T₁}(E)_z` of `T₁ : L₁^{nn}` for `z ∈ ℂ₁`. -/
noncomputable def complexEigenspace {n : ℕ} (T₁ : L₁ n n) (z : ℂ) :
    Submodule ℂ (ComplexVec n) :=
  Module.End.eigenspace T₁ z

/-- Membership in `modEigenspace T κ` iff `T η = κ • η`. -/
@[simp]
theorem mem_modEigenspace_iff {n : ℕ} (T : L₂ n n) (κ : Bicomplex) (η : BicomplexVec n) :
    η ∈ modEigenspace T κ ↔ T η = κ • η := by
  rw [modEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, smulOp_apply, LinearMap.id_apply,
    sub_eq_zero]

/-- Component characterization of `modEigenspace (idemOp T₁ T₂) κ`. -/
theorem mem_modEigenspace_idemOp_iff {n : ℕ} (T₁ T₂ : L₁ n n) (κ : Bicomplex)
    (η : BicomplexVec n) :
    η ∈ modEigenspace (idemOp T₁ T₂) κ ↔
      vecMinus n η ∈ complexEigenspace T₁ (idemMinus κ) ∧
        vecPlus n η ∈ complexEigenspace T₂ (idemPlus κ) := by
  rw [mem_modEigenspace_iff, complexEigenspace, complexEigenspace,
    Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  constructor
  · intro h
    have hm := congrArg (vecMinus n) h
    have hp := congrArg (vecPlus n) h
    simp only [vecMinus_idemOp, vecMinus_smul, vecPlus_idemOp, vecPlus_smul] at hm hp
    exact ⟨hm, hp⟩
  · rintro ⟨hm, hp⟩
    apply vec_ext
    · simpa using hm
    · simpa using hp

/-- If `κ⁺ ∉ Υ₂`, then `^T(ME)_κ = ^{T₁}(E)_{κ₁} ×_e {0}` for `T = e₁ T₁ + e₂ T₂`. -/
theorem modEigenspace_eq_left {n : ℕ} (T₁ T₂ : L₁ n n) (κ : Bicomplex)
    (h₂ : idemPlus κ ∉ eigenvalueSet T₂) :
    modEigenspace (idemOp T₁ T₂) κ =
      idemProdSubmodule (complexEigenspace T₁ (idemMinus κ)) ⊥ := by
  ext η
  rw [mem_modEigenspace_idemOp_iff, mem_idemProdSubmodule_iff, Submodule.mem_bot]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hnz
  exact h₂ (Module.End.hasEigenvalue_of_hasEigenvector ⟨h, hnz⟩)

/-- Set-level form of `^T(ME)_κ = ^{T₁}(E)_{κ₁} ×_e {0}` when `κ⁺ ∉ Υ₂`. -/
theorem coe_modEigenspace_eq_left {n : ℕ} (T₁ T₂ : L₁ n n) (κ : Bicomplex)
    (h₂ : idemPlus κ ∉ eigenvalueSet T₂) :
    (modEigenspace (idemOp T₁ T₂) κ : Set (BicomplexVec n)) =
      idemProdVec (complexEigenspace T₁ (idemMinus κ) : Set (ComplexVec n)) {0} := by
  rw [modEigenspace_eq_left T₁ T₂ κ h₂, coe_idemProdSubmodule]
  rfl

/-- When `κ⁺ ∉ Υ₂`, every vector in `^T(ME)_κ` is singular and fixed by `e₁ • ·`, and
`^T(ME)_κ = e₁ ⋅ ^{T₁}(E)_{κ₁}`. -/
theorem modEigenspace_left_singular_and_eq {n : ℕ} (T₁ T₂ : L₁ n n) (κ : Bicomplex)
    (h₂ : idemPlus κ ∉ eigenvalueSet T₂) :
    (∀ η ∈ modEigenspace (idemOp T₁ T₂) κ, IsSingularVec η ∧ e₁ • η = η) ∧
      (modEigenspace (idemOp T₁ T₂) κ : Set (BicomplexVec n)) =
        (fun v ↦ e₁ • embedComplexVec n v) ''
          (complexEigenspace T₁ (idemMinus κ) : Set (ComplexVec n)) := by
  have heq := coe_modEigenspace_eq_left T₁ T₂ κ h₂
  constructor
  · intro η hη
    have hη' : η ∈ (modEigenspace (idemOp T₁ T₂) κ : Set (BicomplexVec n)) := hη
    rw [heq, mem_idemProdVec_iff, Set.mem_singleton_iff] at hη'
    constructor
    · rw [isSingularVec_iff]
      intro i
      rw [isSingular_iff]
      right
      exact congrFun hη'.2 i
    · apply vec_ext
      · simp
      · simp [hη'.2]
  · rw [heq]
    ext η
    simp only [mem_idemProdVec_iff, SetLike.mem_coe, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro ⟨hm, hp⟩
      refine ⟨vecMinus n η, hm, ?_⟩
      apply vec_ext <;> simp [hp]
    · rintro ⟨v, hv, rfl⟩
      simpa using hv

/-- If `κ⁻ ∉ Υ₁`, then `^T(ME)_κ = {0} ×_e ^{T₂}(E)_{κ₂}` for `T = e₁ T₁ + e₂ T₂`. -/
theorem modEigenspace_eq_right {n : ℕ} (T₁ T₂ : L₁ n n) (κ : Bicomplex)
    (h₁ : idemMinus κ ∉ eigenvalueSet T₁) :
    modEigenspace (idemOp T₁ T₂) κ =
      idemProdSubmodule ⊥ (complexEigenspace T₂ (idemPlus κ)) := by
  ext η
  rw [mem_modEigenspace_idemOp_iff, mem_idemProdSubmodule_iff, Submodule.mem_bot]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hnz
  exact h₁ (Module.End.hasEigenvalue_of_hasEigenvector ⟨h, hnz⟩)

/-- Set-level form of `^T(ME)_κ = {0} ×_e ^{T₂}(E)_{κ₂}` when `κ⁻ ∉ Υ₁`. -/
theorem coe_modEigenspace_eq_right {n : ℕ} (T₁ T₂ : L₁ n n) (κ : Bicomplex)
    (h₁ : idemMinus κ ∉ eigenvalueSet T₁) :
    (modEigenspace (idemOp T₁ T₂) κ : Set (BicomplexVec n)) =
      idemProdVec {0} (complexEigenspace T₂ (idemPlus κ) : Set (ComplexVec n)) := by
  rw [modEigenspace_eq_right T₁ T₂ κ h₁, coe_idemProdSubmodule]
  rfl

/-- When `κ⁻ ∉ Υ₁`, every vector in `^T(ME)_κ` is singular and fixed by `e₂ • ·`, and
`^T(ME)_κ = e₂ ⋅ ^{T₂}(E)_{κ₂}`. -/
theorem modEigenspace_right_singular_and_eq {n : ℕ} (T₁ T₂ : L₁ n n) (κ : Bicomplex)
    (h₁ : idemMinus κ ∉ eigenvalueSet T₁) :
    (∀ η ∈ modEigenspace (idemOp T₁ T₂) κ, IsSingularVec η ∧ e₂ • η = η) ∧
      (modEigenspace (idemOp T₁ T₂) κ : Set (BicomplexVec n)) =
        (fun v ↦ e₂ • embedComplexVec n v) ''
          (complexEigenspace T₂ (idemPlus κ) : Set (ComplexVec n)) := by
  have heq := coe_modEigenspace_eq_right T₁ T₂ κ h₁
  constructor
  · intro η hη
    have hη' : η ∈ (modEigenspace (idemOp T₁ T₂) κ : Set (BicomplexVec n)) := hη
    rw [heq, mem_idemProdVec_iff, Set.mem_singleton_iff] at hη'
    constructor
    · rw [isSingularVec_iff]
      intro i
      rw [isSingular_iff]
      left
      exact congrFun hη'.1 i
    · apply vec_ext
      · simp [hη'.1]
      · simp
  · rw [heq]
    ext η
    simp only [mem_idemProdVec_iff, SetLike.mem_coe, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro ⟨hm, hp⟩
      refine ⟨vecPlus n η, hp, ?_⟩
      apply vec_ext <;> simp [hm]
    · rintro ⟨v, hv, rfl⟩
      simpa using hv

/-- For every `κ ∈ ℂ₂` and `T = e₁ T₁ + e₂ T₂`,
`^T(ME)_κ = ^{T₁}(E)_{κ₁} ×_e ^{T₂}(E)_{κ₂}`. -/
theorem modEigenspace_eq_both {n : ℕ} (T₁ T₂ : L₁ n n) (κ : Bicomplex) :
    modEigenspace (idemOp T₁ T₂) κ =
      idemProdSubmodule (complexEigenspace T₁ (idemMinus κ))
        (complexEigenspace T₂ (idemPlus κ)) := by
  ext η
  rw [mem_modEigenspace_idemOp_iff, mem_idemProdSubmodule_iff]

/-- Set-level form of `^T(ME)_κ = ^{T₁}(E)_{κ₁} ×_e ^{T₂}(E)_{κ₂}`. -/
theorem coe_modEigenspace_eq_both {n : ℕ} (T₁ T₂ : L₁ n n) (κ : Bicomplex) :
    (modEigenspace (idemOp T₁ T₂) κ : Set (BicomplexVec n)) =
      idemProdVec (complexEigenspace T₁ (idemMinus κ) : Set (ComplexVec n))
        (complexEigenspace T₂ (idemPlus κ) : Set (ComplexVec n)) := by
  rw [modEigenspace_eq_both T₁ T₂ κ, coe_idemProdSubmodule]

end Eigenspaces

section OpenProblem

/-- Statement asking whether every pair of distinct modified eigenvalues `κ ≠ κ'` of
`T = e₁ T₁ + e₂ T₂` on `ℂ₂^n` has disjoint modified eigenspaces (making their sum a direct
sum). -/
def Problem4_1 (n : ℕ) : Prop :=
  ∀ (T₁ T₂ : L₁ n n) (κ κ' : Bicomplex),
    κ ∈ modEigenvalueSet (idemOp T₁ T₂) →
    κ' ∈ modEigenvalueSet (idemOp T₁ T₂) →
    κ ≠ κ' →
    Disjoint (modEigenspace (idemOp T₁ T₂) κ) (modEigenspace (idemOp T₁ T₂) κ')

/-- Exact characterization of when `^T(ME)_κ ∩ ^T(ME)_{κ'} = {0}`:
disjoint iff any shared idempotent component is not an eigenvalue of the corresponding
component operator. -/
theorem disjoint_modEigenspace_iff {n : ℕ} (T₁ T₂ : L₁ n n) (κ κ' : Bicomplex) :
    Disjoint (modEigenspace (idemOp T₁ T₂) κ) (modEigenspace (idemOp T₁ T₂) κ') ↔
      (idemMinus κ = idemMinus κ' → idemMinus κ ∉ eigenvalueSet T₁) ∧
        (idemPlus κ = idemPlus κ' → idemPlus κ ∉ eigenvalueSet T₂) := by
  rw [Submodule.disjoint_def]
  constructor
  · intro hdisj
    constructor
    · intro hm heig
      obtain ⟨v, hv, hvnz⟩ := Module.End.HasEigenvalue.exists_hasEigenvector heig
      let η : BicomplexVec n := e₁ • embedComplexVec n v
      have hη1 : η ∈ modEigenspace (idemOp T₁ T₂) κ := by
        rw [mem_modEigenspace_idemOp_iff, complexEigenspace, Module.End.mem_eigenspace_iff]
        exact ⟨by simpa [η] using hv, by simp [η]⟩
      have hη2 : η ∈ modEigenspace (idemOp T₁ T₂) κ' := by
        rw [mem_modEigenspace_idemOp_iff, ← hm, complexEigenspace, Module.End.mem_eigenspace_iff]
        exact ⟨by simpa [η] using hv, by simp [η]⟩
      have h0 := hdisj η hη1 hη2
      have hvm := congrArg (vecMinus n) h0
      simp only [η, vecMinus_smul, vecMinus_embedComplexVec, idemMinus_e₁, one_smul, map_zero]
        at hvm
      exact hvnz hvm
    · intro hp heig
      obtain ⟨w, hw, hwnz⟩ := Module.End.HasEigenvalue.exists_hasEigenvector heig
      let η : BicomplexVec n := e₂ • embedComplexVec n w
      have hη1 : η ∈ modEigenspace (idemOp T₁ T₂) κ := by
        rw [mem_modEigenspace_idemOp_iff, complexEigenspace, complexEigenspace,
          Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
        exact ⟨by simp [η], by simpa [η] using hw⟩
      have hη2 : η ∈ modEigenspace (idemOp T₁ T₂) κ' := by
        rw [mem_modEigenspace_idemOp_iff, ← hp, complexEigenspace, complexEigenspace,
          Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
        exact ⟨by simp [η], by simpa [η] using hw⟩
      have h0 := hdisj η hη1 hη2
      have hvp := congrArg (vecPlus n) h0
      simp only [η, vecPlus_smul, vecPlus_embedComplexVec, idemPlus_e₂, one_smul, map_zero]
        at hvp
      exact hwnz hvp
  · rintro ⟨h1, h2⟩ η hη1 hη2
    rw [mem_modEigenspace_idemOp_iff] at hη1 hη2
    have h1m := Module.End.mem_eigenspace_iff.mp hη1.1
    have h2m := Module.End.mem_eigenspace_iff.mp hη2.1
    have h1p := Module.End.mem_eigenspace_iff.mp hη1.2
    have h2p := Module.End.mem_eigenspace_iff.mp hη2.2
    apply vec_ext
    · rw [map_zero]
      by_cases hm : idemMinus κ = idemMinus κ'
      · by_contra hmnz
        exact h1 hm (Module.End.hasEigenvalue_of_hasEigenvector ⟨hη1.1, hmnz⟩)
      · have hsub : (idemMinus κ - idemMinus κ') • vecMinus n η = 0 := by
          rw [sub_smul, ← h1m, ← h2m, sub_self]
        exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hm)
    · rw [map_zero]
      by_cases hp : idemPlus κ = idemPlus κ'
      · by_contra hpnz
        exact h2 hp (Module.End.hasEigenvalue_of_hasEigenvector ⟨hη1.2, hpnz⟩)
      · have hsub : (idemPlus κ - idemPlus κ') • vecPlus n η = 0 := by
          rw [sub_smul, ← h1p, ← h2p, sub_self]
        exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hp)

/-- Negative resolution of `Problem4_1 n`: for every `n ≥ 1`, distinct modified eigenvalues need
not have disjoint modified eigenspaces. -/
theorem not_problem4_1 {n : ℕ} [NeZero n] : ¬ Problem4_1 n := by
  intro h
  let T : L₂ n n := idemOp LinearMap.id LinearMap.id
  let κ : Bicomplex := (1 : ℂ) • e₁ + (1 : ℂ) • e₂
  let κ' : Bicomplex := (1 : ℂ) • e₁ + (2 : ℂ) • e₂
  have h1 : (1 : ℂ) ∈ eigenvalueSet (LinearMap.id : L₁ n n) := by
    rw [eigenvalueSet, Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨Pi.single ⟨0, NeZero.pos n⟩ 1, ?_, fun h0 ↦ ?_⟩
    · simp
    · have := congrFun h0 ⟨0, NeZero.pos n⟩
      simp at this
  have hκ : κ ∈ modEigenvalueSet T := modEigenvalue_of_eigenvalue_left _ _ h1 1
  have hκ' : κ' ∈ modEigenvalueSet T := modEigenvalue_of_eigenvalue_left _ _ h1 2
  have hne : κ ≠ κ' := by
    intro heq
    have hp := congrArg idemPlus heq
    simp [κ, κ'] at hp
  have hdisj := h LinearMap.id LinearMap.id κ κ' hκ hκ' hne
  rw [disjoint_modEigenspace_iff] at hdisj
  have hm : idemMinus κ = idemMinus κ' := by simp [κ, κ']
  exact hdisj.1 hm (by simpa [κ] using h1)

end OpenProblem

end Papers.arxiv_2503_18020
