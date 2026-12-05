module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amita Amita, Akhil Prakash, Mamta Amol
   Wagh, Suman Kumar, "Rank Of bicomplex matrices and system of algebraic equations",
   arXiv:2505.12295, https://arxiv.org/abs/2505.12295. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12295.Bicomplex
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Idempotent Linear Maps and Matrix Representations

This module formalizes the remaining definitions and theorems of Section 1 of
`arXiv:2505.12295` (Theorem 1.10, Definitions 1.11–1.13, and Theorems 1.14–1.15):

1. Range of a linear map over a field equals the column space of its standard-basis matrix
   (`range_eq_colSpace_of_field`).
2. Idempotent linear maps `T = T₁ e₁ + T₂ e₂` on `ℂ₂ⁿ → ℂ₂ᵐ`, the idempotent product
   subspace `idemProductSpace` (`L₁^{nm} ×_e L₁^{nm}`), its `ℂ`-dimension `2mn`, and its
   canonical `ℂ`-linear isomorphism with `Matrix m n Bicomplex`.
3. Standard matrix representation `[T]_{ℬ₁, ℬ₂} ∈ ℂ^{2m × 2n}` (`matrixRep`) and idempotent
   matrix representation `[T]_{ℬ₂}^{ℬ₁} ∈ ℂ₂^{m × n}` (`idemMatrixRep`).
4. Homogeneous systems over a field (`mulVecLin_mem_ker_iff`) and the kernel and range
   decompositions `ker (T₁ e₁ + T₂ e₂) = ker T₁ ×_e ker T₂` and
   `range (T₁ e₁ + T₂ e₂) = range T₁ ×_e range T₂`.

## Main declarations

- `Papers.arxiv_2505_12295.range_eq_colSpace_of_field`: Theorem 1.10.
- `Papers.arxiv_2505_12295.idemLinearMap`,
  `Papers.arxiv_2505_12295.idemProductSpace`,
  `Papers.arxiv_2505_12295.idemProductEquiv`,
  `Papers.arxiv_2505_12295.finrank_idemProductSpace`,
  `Papers.arxiv_2505_12295.matrixEquivIdemProduct`: Definition 1.11.
- `Papers.arxiv_2505_12295.matrixRep`: Definition 1.12.
- `Papers.arxiv_2505_12295.idemMatrixRep`,
  `Papers.arxiv_2505_12295.idemMatrixRepOfMem`: Definition 1.13.
- `Papers.arxiv_2505_12295.mulVecLin_mem_ker_iff`: Theorem 1.14.
- `Papers.arxiv_2505_12295.ker_idemLinearMap`,
  `Papers.arxiv_2505_12295.range_idemLinearMap`: Theorem 1.15.

## Source correspondence

- `\label{290}` (Theorem 1.10): `range_eq_colSpace_of_field`.
- `\label{28}` (Definition 1.11): `idemLinearMap`, `idemProductSpace`, `idemProductEquiv`,
  `finrank_idemProductSpace`, `matrixEquivIdemProduct`.
- `\label{29}` (Definition 1.12): `matrixRep`.
- `\label{210}` (Definition 1.13): `idemMatrixRep`, `idemMatrixRepOfMem`.
- `\label{214}` (Theorem 1.14): `mulVecLin_mem_ker_iff`.
- `\label{215}` (Theorem 1.15): `ker_idemLinearMap`, `range_idemLinearMap`.

## Formalization Notes

Definition 1.11 prints `T₁(¹ξ) e₂ + T₂(²ξ) e₂` in its displayed formula, with
`e₂` in place of `e₁` in the first term, whereas the surrounding text and Theorems 1.15 and 2.7
use `T₁ e₁ + T₂ e₂`. This module formalizes the intended `T₁(¹ξ) e₁ + T₂(²ξ) e₂`.
-/

@[expose] public section

namespace Papers.arxiv_2505_12295

open Matrix

/-! ### Field linear maps and column space -/

/-- Over a field `F`, the range of a linear map `T : (n → F) →ₗ[F] (m → F)` equals the column
space of its matrix `A` with respect to the standard bases. -/
theorem range_eq_colSpace_of_field {F n m : Type*} [Field F] [Fintype n] [DecidableEq n]
    [Finite m] (T : (n → F) →ₗ[F] (m → F)) (A : Matrix m n F)
    (hA : LinearMap.toMatrix (Pi.basisFun F n) (Pi.basisFun F m) T = A) :
    LinearMap.range T = Submodule.span F (Set.range A.col) := by
  have hT : T = A.mulVecLin := by
    rw [← hA, ← Matrix.toLin'_apply', ← Matrix.toLin_eq_toLin', Matrix.toLin_toMatrix]
  rw [hT, Matrix.range_mulVecLin]

/-- Over a field `F`, `Y : n → F` solves the homogeneous system `A *ᵥ X = 0` iff `Y` belongs to
the kernel of `A.mulVecLin`. -/
theorem mulVecLin_mem_ker_iff {F m n : Type*} [Field F] [Fintype n] (A : Matrix m n F)
    (Y : n → F) : A *ᵥ Y = 0 ↔ Y ∈ LinearMap.ker A.mulVecLin :=
  (LinearMap.mem_ker (f := A.mulVecLin)).symm

/-! ### Idempotent product of linear maps -/

section IdempotentMaps

/-- Projection `(n → Bicomplex) →ₗ[ℂ] (n → ℂ)` onto the first idempotent component. -/
noncomputable def vecComp1Linear {n : Type*} : (n → Bicomplex) →ₗ[ℂ] (n → ℂ) where
  toFun := vecComp1
  map_add' := vecComp1_add
  map_smul' := vecComp1_smul

/-- Projection `(n → Bicomplex) →ₗ[ℂ] (n → ℂ)` onto the second idempotent component. -/
noncomputable def vecComp2Linear {n : Type*} : (n → Bicomplex) →ₗ[ℂ] (n → ℂ) where
  toFun := vecComp2
  map_add' := vecComp2_add
  map_smul' := vecComp2_smul

@[simp, grind =]
theorem vecComp1Linear_apply {n : Type*} (x : n → Bicomplex) :
    vecComp1Linear x = vecComp1 x := rfl

@[simp, grind =]
theorem vecComp2Linear_apply {n : Type*} (x : n → Bicomplex) :
    vecComp2Linear x = vecComp2 x := rfl

/-- The idempotent linear map `T₁ e₁ + T₂ e₂ : (n → Bicomplex) →ₗ[ℂ] (m → Bicomplex)`
acting on `x = ¹x e₁ + ²x e₂` by `T₁(¹x) e₁ + T₂(²x) e₂`. -/
noncomputable def idemLinearMap {n m : Type*} (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ)) :
    (n → Bicomplex) →ₗ[ℂ] (m → Bicomplex) :=
  embedE1.comp (T₁.comp vecComp1Linear) + embedE2.comp (T₂.comp vecComp2Linear)

/-- Definitional formula for `idemLinearMap`. -/
theorem idemLinearMap_def {n m : Type*} (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ)) :
    idemLinearMap T₁ T₂ =
      embedE1.comp (T₁.comp vecComp1Linear) + embedE2.comp (T₂.comp vecComp2Linear) := rfl

@[simp, grind =]
theorem idemLinearMap_apply {n m : Type*} (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ))
    (x : n → Bicomplex) :
    idemLinearMap T₁ T₂ x = embedE1 (T₁ (vecComp1 x)) + embedE2 (T₂ (vecComp2 x)) := rfl

/-- First idempotent component of `idemLinearMap T₁ T₂ x`. -/
theorem vecComp1_idemLinearMap {n m : Type*} (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ))
    (x : n → Bicomplex) :
    vecComp1 (idemLinearMap T₁ T₂ x) = T₁ (vecComp1 x) := by
  simp

/-- Second idempotent component of `idemLinearMap T₁ T₂ x`. -/
theorem vecComp2_idemLinearMap {n m : Type*} (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ))
    (x : n → Bicomplex) :
    vecComp2 (idemLinearMap T₁ T₂ x) = T₂ (vecComp2 x) := by
  simp

/-- `ℂ`-linear map `(T₁, T₂) ↦ T₁ e₁ + T₂ e₂` from `L₁^{nm} × L₁^{nm}` to `L₂^{nm}`. -/
noncomputable def idemPairToLinearMap (n m : Type*) :
    (((n → ℂ) →ₗ[ℂ] (m → ℂ)) × ((n → ℂ) →ₗ[ℂ] (m → ℂ))) →ₗ[ℂ]
      ((n → Bicomplex) →ₗ[ℂ] (m → Bicomplex)) where
  toFun p := idemLinearMap p.1 p.2
  map_add' p q := by
    ext1 x
    simp [add_add_add_comm]
  map_smul' c p := by
    ext1 x
    simp [smul_add]

@[simp, grind =]
theorem idemPairToLinearMap_apply {n m : Type*}
    (p : ((n → ℂ) →ₗ[ℂ] (m → ℂ)) × ((n → ℂ) →ₗ[ℂ] (m → ℂ))) :
    idemPairToLinearMap n m p = idemLinearMap p.1 p.2 := rfl

/-- The pairing `(T₁, T₂) ↦ T₁ e₁ + T₂ e₂` is injective. -/
theorem idemPairToLinearMap_injective (n m : Type*) :
    Function.Injective (idemPairToLinearMap n m) := by
  rintro ⟨T₁, T₂⟩ ⟨S₁, S₂⟩ h
  ext v i
  · have h1 := congrArg (fun f : (n → Bicomplex) →ₗ[ℂ] (m → Bicomplex) ↦
        vecComp1 (f (embedE1 v)) i) h
    simpa using h1
  · have h2 := congrArg (fun f : (n → Bicomplex) →ₗ[ℂ] (m → Bicomplex) ↦
        vecComp2 (f (embedE2 v)) i) h
    simpa using h2

/-- The idempotent product subspace `L₁^{nm} ×_e L₁^{nm}` of `ℂ`-linear maps
`(n → Bicomplex) →ₗ[ℂ] (m → Bicomplex)`. -/
noncomputable def idemProductSpace (n m : Type*) :
    Submodule ℂ ((n → Bicomplex) →ₗ[ℂ] (m → Bicomplex)) :=
  LinearMap.range (idemPairToLinearMap n m)

/-- Definitional formula for `idemProductSpace`. -/
theorem idemProductSpace_def (n m : Type*) :
    idemProductSpace n m = LinearMap.range (idemPairToLinearMap n m) := rfl

/-- Membership characterization for `L₁^{nm} ×_e L₁^{nm}`. -/
theorem mem_idemProductSpace_iff {n m : Type*}
    (T : (n → Bicomplex) →ₗ[ℂ] (m → Bicomplex)) :
    T ∈ idemProductSpace n m ↔ ∃ T₁ T₂, T = idemLinearMap T₁ T₂ := by
  rw [idemProductSpace_def, LinearMap.mem_range]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, hp.symm⟩, fun ⟨T₁, T₂, hT⟩ ↦ ⟨(T₁, T₂), hT.symm⟩⟩

/-- Canonical `ℂ`-linear equivalence between pairs `(T₁, T₂)` and `L₁^{nm} ×_e L₁^{nm}`. -/
noncomputable def idemProductEquiv (n m : Type*) :
    (((n → ℂ) →ₗ[ℂ] (m → ℂ)) × ((n → ℂ) →ₗ[ℂ] (m → ℂ))) ≃ₗ[ℂ] idemProductSpace n m :=
  LinearEquiv.ofInjective (idemPairToLinearMap n m) (idemPairToLinearMap_injective n m)

@[simp, grind =]
theorem idemProductEquiv_apply {n m : Type*} (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ)) :
    (idemProductEquiv n m (T₁, T₂) : (n → Bicomplex) →ₗ[ℂ] (m → Bicomplex)) =
      idemLinearMap T₁ T₂ := rfl

/-- Over `ℂ`, the idempotent product space `L₁^{nm} ×_e L₁^{nm}` has dimension `2 * m * n`. -/
theorem finrank_idemProductSpace (n m : ℕ) :
    Module.finrank ℂ (idemProductSpace (Fin n) (Fin m)) = 2 * m * n := by
  rw [← (idemProductEquiv (Fin n) (Fin m)).finrank_eq, Module.finrank_prod,
    (LinearMap.toMatrix' (R := ℂ) (m := Fin m) (n := Fin n)).finrank_eq,
    Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Canonical `ℂ`-linear isomorphism between `ℂ₂^{m × n}` and `L₁^{nm} ×_e L₁^{nm}`. -/
noncomputable def matrixEquivIdemProduct (m n : Type*) [Fintype n] [DecidableEq n] :
    Matrix m n Bicomplex ≃ₗ[ℂ] idemProductSpace n m :=
  (matIdemEquiv m n).trans
    ((Matrix.toLin'.prodCongr Matrix.toLin').trans (idemProductEquiv n m))

@[simp, grind =]
theorem matrixEquivIdemProduct_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n Bicomplex) :
    (matrixEquivIdemProduct m n A : (n → Bicomplex) →ₗ[ℂ] (m → Bicomplex)) =
      idemLinearMap (matComp1 A).mulVecLin (matComp2 A).mulVecLin := rfl

/-! ### Matrix and idempotent matrix representations -/

/-- Standard complex matrix representation `[T]_{ℬ₁, ℬ₂} ∈ ℂ^{2m × 2n}` of a `ℂ`-linear map
`T : ℂ₂ⁿ → ℂ₂ᵐ` with respect to ordered `ℂ`-bases `ℬ₁` of `ℂ₂ⁿ` and `ℬ₂` of `ℂ₂ᵐ`. -/
noncomputable def matrixRep {n m : ℕ}
    (ℬ₁ : Module.Basis (Fin (2 * n)) ℂ (Fin n → Bicomplex))
    (ℬ₂ : Module.Basis (Fin (2 * m)) ℂ (Fin m → Bicomplex))
    (T : (Fin n → Bicomplex) →ₗ[ℂ] (Fin m → Bicomplex)) :
    Matrix (Fin (2 * m)) (Fin (2 * n)) ℂ :=
  LinearMap.toMatrix ℬ₁ ℬ₂ T

/-- Definitional formula for `matrixRep`. -/
theorem matrixRep_def {n m : ℕ}
    (ℬ₁ : Module.Basis (Fin (2 * n)) ℂ (Fin n → Bicomplex))
    (ℬ₂ : Module.Basis (Fin (2 * m)) ℂ (Fin m → Bicomplex))
    (T : (Fin n → Bicomplex) →ₗ[ℂ] (Fin m → Bicomplex)) :
    matrixRep ℬ₁ ℬ₂ T = LinearMap.toMatrix ℬ₁ ℬ₂ T := rfl

/-- Idempotent matrix representation
`[T]_{ℬ₂}^{ℬ₁} = [T₁]_{ℬ₂}^{ℬ₁} e₁ + [T₂]_{ℬ₂}^{ℬ₁} e₂ ∈ ℂ₂^{m × n}` of `T₁ e₁ + T₂ e₂`
with respect to ordered `ℂ`-bases `ℬ₁` of `ℂⁿ` and `ℬ₂` of `ℂᵐ`. -/
noncomputable def idemMatrixRep {n m : Type*} [Fintype n] [DecidableEq n] [Finite m]
    (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ))
    (ℬ₁ : Module.Basis n ℂ (n → ℂ)) (ℬ₂ : Module.Basis m ℂ (m → ℂ)) :
    Matrix m n Bicomplex :=
  matEmbedE1 (LinearMap.toMatrix ℬ₁ ℬ₂ T₁) + matEmbedE2 (LinearMap.toMatrix ℬ₁ ℬ₂ T₂)

/-- Definitional formula for `idemMatrixRep`. -/
theorem idemMatrixRep_def {n m : Type*} [Fintype n] [DecidableEq n] [Finite m]
    (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ))
    (ℬ₁ : Module.Basis n ℂ (n → ℂ)) (ℬ₂ : Module.Basis m ℂ (m → ℂ)) :
    idemMatrixRep T₁ T₂ ℬ₁ ℬ₂ =
      matEmbedE1 (LinearMap.toMatrix ℬ₁ ℬ₂ T₁) +
        matEmbedE2 (LinearMap.toMatrix ℬ₁ ℬ₂ T₂) := rfl

/-- Idempotent matrix representation packaged directly on elements of `idemProductSpace n m`. -/
noncomputable def idemMatrixRepOfMem {n m : Type*} [Fintype n] [DecidableEq n] [Finite m]
    (T : idemProductSpace n m)
    (ℬ₁ : Module.Basis n ℂ (n → ℂ)) (ℬ₂ : Module.Basis m ℂ (m → ℂ)) :
    Matrix m n Bicomplex :=
  let p := (idemProductEquiv n m).symm T
  idemMatrixRep p.1 p.2 ℬ₁ ℬ₂

/-- Definitional formula for `idemMatrixRepOfMem`. -/
theorem idemMatrixRepOfMem_def {n m : Type*} [Fintype n] [DecidableEq n] [Finite m]
    (T : idemProductSpace n m)
    (ℬ₁ : Module.Basis n ℂ (n → ℂ)) (ℬ₂ : Module.Basis m ℂ (m → ℂ)) :
    idemMatrixRepOfMem T ℬ₁ ℬ₂ =
      idemMatrixRep ((idemProductEquiv n m).symm T).1
        ((idemProductEquiv n m).symm T).2 ℬ₁ ℬ₂ := rfl

@[simp]
theorem matComp1_idemMatrixRep {n m : Type*} [Fintype n] [DecidableEq n] [Finite m]
    (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ))
    (ℬ₁ : Module.Basis n ℂ (n → ℂ)) (ℬ₂ : Module.Basis m ℂ (m → ℂ)) :
    matComp1 (idemMatrixRep T₁ T₂ ℬ₁ ℬ₂) = LinearMap.toMatrix ℬ₁ ℬ₂ T₁ := by
  ext i j
  simp [idemMatrixRep]

@[simp]
theorem matComp2_idemMatrixRep {n m : Type*} [Fintype n] [DecidableEq n] [Finite m]
    (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ))
    (ℬ₁ : Module.Basis n ℂ (n → ℂ)) (ℬ₂ : Module.Basis m ℂ (m → ℂ)) :
    matComp2 (idemMatrixRep T₁ T₂ ℬ₁ ℬ₂) = LinearMap.toMatrix ℬ₁ ℬ₂ T₂ := by
  ext i j
  simp [idemMatrixRep]

@[simp]
theorem matComp1_idemMatrixRepOfMem {n m : Type*} [Fintype n] [DecidableEq n] [Finite m]
    (T : idemProductSpace n m)
    (ℬ₁ : Module.Basis n ℂ (n → ℂ)) (ℬ₂ : Module.Basis m ℂ (m → ℂ)) :
    matComp1 (idemMatrixRepOfMem T ℬ₁ ℬ₂) =
      LinearMap.toMatrix ℬ₁ ℬ₂ ((idemProductEquiv n m).symm T).1 :=
  matComp1_idemMatrixRep _ _ ℬ₁ ℬ₂

@[simp]
theorem matComp2_idemMatrixRepOfMem {n m : Type*} [Fintype n] [DecidableEq n] [Finite m]
    (T : idemProductSpace n m)
    (ℬ₁ : Module.Basis n ℂ (n → ℂ)) (ℬ₂ : Module.Basis m ℂ (m → ℂ)) :
    matComp2 (idemMatrixRepOfMem T ℬ₁ ℬ₂) =
      LinearMap.toMatrix ℬ₁ ℬ₂ ((idemProductEquiv n m).symm T).2 :=
  matComp2_idemMatrixRep _ _ ℬ₁ ℬ₂

/-! ### Kernel and range of idempotent linear maps -/

/-- Kernel decomposition `ker (T₁ e₁ + T₂ e₂) = ker T₁ ×_e ker T₂`. -/
theorem ker_idemLinearMap {n m : Type*} (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ)) :
    LinearMap.ker (idemLinearMap T₁ T₂) =
      (LinearMap.ker T₁).map embedE1 ⊔ (LinearMap.ker T₂).map embedE2 := by
  ext x
  rw [LinearMap.mem_ker, vec_ext_comp, vecComp1_idemLinearMap, vecComp2_idemLinearMap,
    vecComp1_zero, vecComp2_zero, Submodule.mem_sup]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · exact ⟨embedE1 (vecComp1 x), ⟨vecComp1 x, h1, rfl⟩,
      embedE2 (vecComp2 x), ⟨vecComp2 x, h2, rfl⟩, (vec_eq_embedE1_add_embedE2 x).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hxy⟩
    have h1 := congrArg vecComp1 hxy
    have h2 := congrArg vecComp2 hxy
    simp only [vecComp1_add, vecComp1_embedE1, vecComp1_embedE2, add_zero,
      vecComp2_add, vecComp2_embedE1, vecComp2_embedE2, zero_add] at h1 h2
    exact ⟨h1 ▸ hu, h2 ▸ hv⟩

/-- Range decomposition `range (T₁ e₁ + T₂ e₂) = range T₁ ×_e range T₂`. -/
theorem range_idemLinearMap {n m : Type*} (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ)) :
    LinearMap.range (idemLinearMap T₁ T₂) =
      (LinearMap.range T₁).map embedE1 ⊔ (LinearMap.range T₂).map embedE2 := by
  ext y
  rw [LinearMap.mem_range, Submodule.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨embedE1 (T₁ (vecComp1 x)), ⟨T₁ (vecComp1 x), ⟨vecComp1 x, rfl⟩, rfl⟩,
      embedE2 (T₂ (vecComp2 x)), ⟨T₂ (vecComp2 x), ⟨vecComp2 x, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, _, ⟨_, ⟨v, rfl⟩, rfl⟩, hy⟩
    refine ⟨embedE1 u + embedE2 v, ?_⟩
    simpa [idemLinearMap_apply] using hy

end IdempotentMaps

end Papers.arxiv_2505_12295
