module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Starčić, "Isotropy groups of the
   action of orthogonal similarity on skew-symmetric and on complex orthogonal matrices",
   arXiv:2512.14871 (v1, 2025-12-16), https://arxiv.org/abs/2512.14871. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Core Orthogonal-Similarity Actions, Isotropy Subgroups, and Block Matrix Builders

Orthogonal-similarity actions, complex and real orthogonal isotropy subgroups, Lie-algebra
characterization, and inhomogeneous/homogeneous block-matrix builders for Tadej Starčić,
*Isotropy groups of the action of orthogonal similarity on skew-symmetric and on complex
orthogonal matrices* (`arXiv:2512.14871v1`).

## Main declarations

- `Papers.arxiv_2512_14871.orthSimAction`, `Papers.arxiv_2512_14871.IsSkewSymm`,
  `Papers.arxiv_2512_14871.IsPseudoOrthogonal`: orthogonal similarity `(1.1)–(1.2)`,
  skew-symmetry, and `B`-pseudo-orthogonality.
- `Papers.arxiv_2512_14871.isotropySubgroup`, `Papers.arxiv_2512_14871.realIsotropySubgroup`,
  `Papers.arxiv_2512_14871.isotropyLieSubmodule`: isotropy subgroups `Σ_M` in `Oₙ(R)` and
  `Oₙ(ℝ)` and the complex Lie algebra `{X | X + Xᵀ = 0 ∧ X M = M X}`.
- `Papers.arxiv_2512_14871.blockDiagFin`, `Papers.arxiv_2512_14871.blockMatrixFin`,
  `Papers.arxiv_2512_14871.hBlockMatrix`: inhomogeneous and homogeneous block-matrix builders.

## Source correspondence

- Equations `(1.1)–(1.2)`: `orthSimAction`,
  `orthSimAction_isSkewSymm`, `orthSimAction_mem_orthogonalGroup`, `isotropySubgroup`,
  `realIsotropySubgroup`.

## Source notes

- None in this module.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_14871

open Matrix

/-! ### 1. Orthogonal similarity, isotropy subgroups, and Lie algebra -/

section Isotropy

/-- The orthogonal similarity action `(Q, M) ↦ Qᵀ M Q` (coinciding with `Q⁻¹ M Q` for
orthogonal `Q`). -/
def orthSimAction {n : ℕ} {R : Type*} [CommRing R] (Q M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Qᵀ * M * Q

theorem orthSimAction_def {n : ℕ} {R : Type*} [CommRing R] (Q M : Matrix (Fin n) (Fin n) R) :
    orthSimAction Q M = Qᵀ * M * Q := by
  rfl

@[simp]
theorem orthSimAction_one {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    orthSimAction 1 M = M := by
  simp [orthSimAction]

theorem orthSimAction_mul {n : ℕ} {R : Type*} [CommRing R]
    (Q₁ Q₂ M : Matrix (Fin n) (Fin n) R) :
    orthSimAction (Q₁ * Q₂) M = orthSimAction Q₂ (orthSimAction Q₁ M) := by
  simp [orthSimAction, Matrix.transpose_mul, Matrix.mul_assoc]

section
attribute [local instance] starRingOfComm

/-- For `Q ∈ Oₙ(R)`, orthogonal similarity coincides with conjugation `Q⁻¹ M Q`. -/
theorem orthSimAction_eq_inv_mul_mul {n : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix.orthogonalGroup (Fin n) R) (M : Matrix (Fin n) (Fin n) R) :
    orthSimAction (Q : Matrix (Fin n) (Fin n) R) M =
      ((Unitary.toUnits Q : GL (Fin n) R)⁻¹ : Matrix (Fin n) (Fin n) R) * M *
        (Q : Matrix (Fin n) (Fin n) R) := by
  have hQ : (Q : Matrix (Fin n) (Fin n) R) ∈ Matrix.orthogonalGroup (Fin n) R := Q.2
  have hinv : ((Unitary.toUnits Q : GL (Fin n) R)⁻¹ : Matrix (Fin n) (Fin n) R) =
      (Q : Matrix (Fin n) (Fin n) R)ᵀ := by
    apply Matrix.inv_eq_right_inv
    simpa [Unitary.val_toUnits_apply] using (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  rw [orthSimAction_def, hinv]

end

/-- A matrix `M` over a commutative ring `R` is skew-symmetric when `Mᵀ = -M`. -/
def IsSkewSymm {n : Type*} {R : Type*} [CommRing R] (M : Matrix n n R) : Prop :=
  Mᵀ = -M

@[simp, grind =]
theorem isSkewSymm_iff {n : Type*} {R : Type*} [CommRing R]
    (M : Matrix n n R) : IsSkewSymm M ↔ Mᵀ = -M := by
  rfl

theorem isSkewSymm_def {n : Type*} {R : Type*} [CommRing R]
    (M : Matrix n n R) : IsSkewSymm M ↔ Mᵀ = -M := by
  rfl

/-- Orthogonal congruence/similarity `(1.1)` preserves skew-symmetry. -/
theorem orthSimAction_isSkewSymm {n : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin n) (Fin n) R) {M : Matrix (Fin n) (Fin n) R} (hM : IsSkewSymm M) :
    IsSkewSymm (orthSimAction Q M) := by
  rw [isSkewSymm_iff, orthSimAction_def]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM]
  simp [Matrix.mul_assoc]

/-- Orthogonal similarity `(1.2)` preserves `Matrix.orthogonalGroup`. -/
theorem orthSimAction_mem_orthogonalGroup {n : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix.orthogonalGroup (Fin n) R) {M : Matrix (Fin n) (Fin n) R}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n) R) :
    orthSimAction (Q : Matrix (Fin n) (Fin n) R) M ∈ Matrix.orthogonalGroup (Fin n) R := by
  rw [Matrix.mem_orthogonalGroup_iff] at hM ⊢
  have hQQT : (Q : Matrix (Fin n) (Fin n) R) * (Q : Matrix (Fin n) (Fin n) R)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2
  have hQTQ : (Q : Matrix (Fin n) (Fin n) R)ᵀ * (Q : Matrix (Fin n) (Fin n) R) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp Q.2
  rw [orthSimAction_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    (Q : Matrix (Fin n) (Fin n) R)ᵀ * M * (Q : Matrix (Fin n) (Fin n) R) *
        ((Q : Matrix (Fin n) (Fin n) R)ᵀ * (Mᵀ * (Q : Matrix (Fin n) (Fin n) R)))
      = (Q : Matrix (Fin n) (Fin n) R)ᵀ * M *
          ((Q : Matrix (Fin n) (Fin n) R) * (Q : Matrix (Fin n) (Fin n) R)ᵀ) * Mᵀ *
          (Q : Matrix (Fin n) (Fin n) R) := by
        simp only [Matrix.mul_assoc]
    _ = (Q : Matrix (Fin n) (Fin n) R)ᵀ * (M * Mᵀ) * (Q : Matrix (Fin n) (Fin n) R) := by
        simp only [hQQT, Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := by rw [hM, Matrix.mul_one, hQTQ]

/-- A matrix `Q` is `B`-pseudo-orthogonal when `Qᵀ B Q = B`. -/
def IsPseudoOrthogonal {n : ℕ} {R : Type*} [CommRing R]
    (B Q : Matrix (Fin n) (Fin n) R) : Prop :=
  Qᵀ * B * Q = B

@[simp, grind =]
theorem isPseudoOrthogonal_iff {n : ℕ} {R : Type*} [CommRing R]
    (B Q : Matrix (Fin n) (Fin n) R) :
    IsPseudoOrthogonal B Q ↔ Qᵀ * B * Q = B := by
  rfl

/-- The isotropy subgroup `Σ_M = {Q ∈ Oₙ(R) | Qᵀ M Q = M}` inside `Matrix.orthogonalGroup`. -/
def isotropySubgroup {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) : Subgroup (Matrix.orthogonalGroup (Fin n) R) where
  carrier := {Q | (Q : Matrix (Fin n) (Fin n) R)ᵀ * M * (Q : Matrix (Fin n) (Fin n) R) = M}
  mul_mem' {Q₁ Q₂} hQ₁ hQ₂ := by
    simp only [Set.mem_ofPred_eq, Submonoid.coe_mul, Matrix.transpose_mul]
    calc
      (Q₂ : Matrix (Fin n) (Fin n) R)ᵀ * (Q₁ : Matrix (Fin n) (Fin n) R)ᵀ * M *
          ((Q₁ : Matrix (Fin n) (Fin n) R) * (Q₂ : Matrix (Fin n) (Fin n) R)) =
          (Q₂ : Matrix (Fin n) (Fin n) R)ᵀ *
            ((Q₁ : Matrix (Fin n) (Fin n) R)ᵀ * M * (Q₁ : Matrix (Fin n) (Fin n) R)) *
            (Q₂ : Matrix (Fin n) (Fin n) R) := by
          simp only [Matrix.mul_assoc]
      _ = (Q₂ : Matrix (Fin n) (Fin n) R)ᵀ * M * (Q₂ : Matrix (Fin n) (Fin n) R) := by
          rw [hQ₁]
      _ = M := hQ₂
  one_mem' := by simp
  inv_mem' {Q} hQ := by
    have hQQT : (Q : Matrix (Fin n) (Fin n) R) * (Q : Matrix (Fin n) (Fin n) R)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2
    have hinv_coe : ((Q⁻¹ : Matrix.orthogonalGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
        (Q : Matrix (Fin n) (Fin n) R)ᵀ := rfl
    simp only [Set.mem_ofPred_eq, hinv_coe, Matrix.transpose_transpose]
    calc
      (Q : Matrix (Fin n) (Fin n) R) * M * (Q : Matrix (Fin n) (Fin n) R)ᵀ =
          (Q : Matrix (Fin n) (Fin n) R) *
            ((Q : Matrix (Fin n) (Fin n) R)ᵀ * M * (Q : Matrix (Fin n) (Fin n) R)) *
            (Q : Matrix (Fin n) (Fin n) R)ᵀ := by
          rw [hQ]
      _ = ((Q : Matrix (Fin n) (Fin n) R) * (Q : Matrix (Fin n) (Fin n) R)ᵀ) * M *
            ((Q : Matrix (Fin n) (Fin n) R) * (Q : Matrix (Fin n) (Fin n) R)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = M := by rw [hQQT, Matrix.one_mul, Matrix.mul_one]

@[simp, grind =]
theorem mem_isotropySubgroup_iff {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (Q : Matrix.orthogonalGroup (Fin n) R) :
    Q ∈ isotropySubgroup M ↔
      (Q : Matrix (Fin n) (Fin n) R)ᵀ * M * (Q : Matrix (Fin n) (Fin n) R) = M := by
  rfl

/-- Commuting characterization of `isotropySubgroup`: `Q ∈ Σ_M ↔ M Q = Q M`. -/
theorem mem_isotropySubgroup_iff_commute {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (Q : Matrix.orthogonalGroup (Fin n) R) :
    Q ∈ isotropySubgroup M ↔
      M * (Q : Matrix (Fin n) (Fin n) R) = (Q : Matrix (Fin n) (Fin n) R) * M := by
  have hQTQ : (Q : Matrix (Fin n) (Fin n) R)ᵀ * (Q : Matrix (Fin n) (Fin n) R) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp Q.2
  have hQQT : (Q : Matrix (Fin n) (Fin n) R) * (Q : Matrix (Fin n) (Fin n) R)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2
  rw [mem_isotropySubgroup_iff]
  constructor
  · intro h
    calc
      M * (Q : Matrix (Fin n) (Fin n) R) =
          ((Q : Matrix (Fin n) (Fin n) R) * (Q : Matrix (Fin n) (Fin n) R)ᵀ) * M *
            (Q : Matrix (Fin n) (Fin n) R) := by rw [hQQT, Matrix.one_mul]
      _ = (Q : Matrix (Fin n) (Fin n) R) *
            ((Q : Matrix (Fin n) (Fin n) R)ᵀ * M * (Q : Matrix (Fin n) (Fin n) R)) := by
          simp only [Matrix.mul_assoc]
      _ = (Q : Matrix (Fin n) (Fin n) R) * M := by rw [h]
  · intro h
    calc
      (Q : Matrix (Fin n) (Fin n) R)ᵀ * M * (Q : Matrix (Fin n) (Fin n) R) =
          (Q : Matrix (Fin n) (Fin n) R)ᵀ * (M * (Q : Matrix (Fin n) (Fin n) R)) := by
          rw [Matrix.mul_assoc]
      _ = (Q : Matrix (Fin n) (Fin n) R)ᵀ * ((Q : Matrix (Fin n) (Fin n) R) * M) := by rw [h]
      _ = M := by rw [← Matrix.mul_assoc, hQTQ, Matrix.one_mul]

section
attribute [local instance] starRingOfComm

/-- The group homomorphism embedding `Oₙ(R)` into `GLₙ(R)`. -/
def orthogonalToGLHom {n : ℕ} {R : Type*} [CommRing R] :
    Matrix.orthogonalGroup (Fin n) R →* GL (Fin n) R :=
  Unitary.toUnits

end

@[simp]
theorem coe_orthogonalToGLHom {n : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix.orthogonalGroup (Fin n) R) :
    ((orthogonalToGLHom Q : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (Q : Matrix (Fin n) (Fin n) R) := by
  rfl

/-- Conjugation by an invertible matrix `U` transporting a subgroup of `Oₙ(R)` to `GLₙ(R)`
via `Q ↦ U Q U⁻¹`. -/
def conjToGLHom {n : ℕ} {R : Type*} [CommRing R] (U : GL (Fin n) R) :
    Matrix.orthogonalGroup (Fin n) R →* GL (Fin n) R :=
  (MulAut.conj U).toMonoidHom.comp orthogonalToGLHom

@[simp]
theorem coe_conjToGLHom {n : ℕ} {R : Type*} [CommRing R] (U : GL (Fin n) R)
    (Q : Matrix.orthogonalGroup (Fin n) R) :
    ((conjToGLHom U Q : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (U : Matrix (Fin n) (Fin n) R) * (Q : Matrix (Fin n) (Fin n) R) *
        ((U⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
  simp [conjToGLHom, MulAut.conj_apply, Matrix.mul_assoc]

theorem conjToGLHom_injective {n : ℕ} {R : Type*} [CommRing R] (U : GL (Fin n) R) :
    Function.Injective (conjToGLHom U) := by
  intro Q₁ Q₂ h
  apply Subtype.ext
  have h1 : (U : Matrix (Fin n) (Fin n) R) * (Q₁ : Matrix (Fin n) (Fin n) R) *
      ((U⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (U : Matrix (Fin n) (Fin n) R) * (Q₂ : Matrix (Fin n) (Fin n) R) *
        ((U⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
    simpa [coe_conjToGLHom] using congrArg Units.val h
  have h2 := congrArg (fun M => ((U⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * M *
    (U : Matrix (Fin n) (Fin n) R)) h1
  simpa [Matrix.mul_assoc] using h2

/-- Embedding `Oₙ(R)` into `Oₙ(S)` along a ring homomorphism `R →+* S`. -/
def orthogonalGroupMap {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Matrix.orthogonalGroup (Fin n) R →* Matrix.orthogonalGroup (Fin n) S where
  toFun Q := ⟨(Q : Matrix (Fin n) (Fin n) R).map f, by
    rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.transpose_map, ← Matrix.map_mul,
      (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2, Matrix.map_one f (map_zero f) (map_one f)]⟩
  map_one' := Subtype.ext (Matrix.map_one f (map_zero f) (map_one f))
  map_mul' _ _ := Subtype.ext Matrix.map_mul

@[simp]
theorem coe_orthogonalGroupMap {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Q : Matrix.orthogonalGroup (Fin n) R) :
    (orthogonalGroupMap f Q : Matrix (Fin n) (Fin n) S) =
      (Q : Matrix (Fin n) (Fin n) R).map f := by
  rfl

/-- Real orthogonal isotropy subgroup `Σ_M ∩ Oₙ(ℝ)` inside `Matrix.orthogonalGroup (Fin n) ℝ`,
defined as the preimage of `Σ_{M.map ℝ→ℂ}` along `Oₙ(ℝ) → Oₙ(ℂ)`. -/
noncomputable def realIsotropySubgroup {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Subgroup (Matrix.orthogonalGroup (Fin n) ℝ) :=
  (isotropySubgroup (M.map (algebraMap ℝ ℂ))).comap (orthogonalGroupMap (algebraMap ℝ ℂ))

theorem realIsotropySubgroup_eq_isotropySubgroup {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    realIsotropySubgroup M = isotropySubgroup M := by
  ext Q
  simp only [realIsotropySubgroup, Subgroup.mem_comap, mem_isotropySubgroup_iff,
    coe_orthogonalGroupMap]
  rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
  exact (Matrix.map_injective Complex.ofReal_injective).eq_iff

@[simp]
theorem mem_realIsotropySubgroup_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Q ∈ realIsotropySubgroup M ↔
      (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * M * (Q : Matrix (Fin n) (Fin n) ℝ) = M := by
  rw [realIsotropySubgroup_eq_isotropySubgroup, mem_isotropySubgroup_iff]

/-- The complex Lie algebra of `Σ_M` inside `Matrix (Fin n) (Fin n) ℂ`: matrices `X` with
`X + Xᵀ = 0` and `X M = M X`. -/
def isotropyLieSubmodule {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | X + Xᵀ = 0 ∧ X * M = M * X}
  add_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.transpose_add]
      calc
        A + B + (Aᵀ + Bᵀ) = (A + Aᵀ) + (B + Bᵀ) := by abel
        _ = 0 := by rw [hA.1, hB.1, add_zero]
    · rw [Matrix.add_mul, Matrix.mul_add, hA.2, hB.2]
  zero_mem' := by simp
  smul_mem' c A hA := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.transpose_smul, ← smul_add, hA.1, smul_zero]
    · simp [hA.2]

@[simp, grind =]
theorem mem_isotropyLieSubmodule_iff {n : ℕ} (M X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ isotropyLieSubmodule M ↔ X + Xᵀ = 0 ∧ X * M = M * X := by
  rfl

end Isotropy

/-! ### 2. Block-diagonal & block-matrix builders over inhomogeneous partitions -/

section BlockBuilders

/-- Total dimension `∑ r, dims r` for a partition `dims : Fin N → ℕ`. -/
@[expose]
def sumDims {N : ℕ} (dims : Fin N → ℕ) : ℕ :=
  ∑ r, dims r

theorem sumDims_def {N : ℕ} (dims : Fin N → ℕ) : sumDims dims = ∑ r, dims r := rfl

/-- Canonical equivalence between the sigma type `Σ r : Fin N, Fin (dims r)` and
`Fin (sumDims dims)` via `finSigmaFinEquiv`. -/
@[expose]
def blockFinEquiv {N : ℕ} (dims : Fin N → ℕ) :
    (Σ r : Fin N, Fin (dims r)) ≃ Fin (sumDims dims) :=
  finSigmaFinEquiv

/-- Inhomogeneous block-diagonal matrix `⨁ r, M r` on `Fin (sumDims dims)`. -/
def blockDiagFin {N : ℕ} {dims : Fin N → ℕ} {R : Type*} [Zero R]
    (M : ∀ r : Fin N, Matrix (Fin (dims r)) (Fin (dims r)) R) :
    Matrix (Fin (sumDims dims)) (Fin (sumDims dims)) R :=
  (Matrix.blockDiagonal' M).submatrix (blockFinEquiv dims).symm (blockFinEquiv dims).symm

/-- Inhomogeneous block matrix `[M r s]_{r, s}` on `Fin (sumDims rdims) × Fin (sumDims cdims)`. -/
def blockMatrixFin {N₁ N₂ : ℕ} {rdims : Fin N₁ → ℕ} {cdims : Fin N₂ → ℕ} {R : Type*}
    (M : ∀ r : Fin N₁, ∀ s : Fin N₂, Matrix (Fin (rdims r)) (Fin (cdims s)) R) :
    Matrix (Fin (sumDims rdims)) (Fin (sumDims cdims)) R :=
  Matrix.of fun i j =>
    let ⟨r, a⟩ := (blockFinEquiv rdims).symm i
    let ⟨s, b⟩ := (blockFinEquiv cdims).symm j
    M r s a b

@[simp]
theorem blockMatrixFin_apply {N₁ N₂ : ℕ} {rdims : Fin N₁ → ℕ} {cdims : Fin N₂ → ℕ} {R : Type*}
    (M : ∀ r : Fin N₁, ∀ s : Fin N₂, Matrix (Fin (rdims r)) (Fin (cdims s)) R)
    (r : Fin N₁) (a : Fin (rdims r)) (s : Fin N₂) (b : Fin (cdims s)) :
    blockMatrixFin M (blockFinEquiv rdims ⟨r, a⟩) (blockFinEquiv cdims ⟨s, b⟩) = M r s a b := by
  dsimp only [blockMatrixFin, Matrix.of_apply]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp]
theorem blockDiagFin_apply {N : ℕ} {dims : Fin N → ℕ} {R : Type*} [Zero R]
    (M : ∀ r : Fin N, Matrix (Fin (dims r)) (Fin (dims r)) R)
    (r : Fin N) (a : Fin (dims r)) (s : Fin N) (b : Fin (dims s)) :
    blockDiagFin M (blockFinEquiv dims ⟨r, a⟩) (blockFinEquiv dims ⟨s, b⟩) =
      if h : r = s then M r a (h ▸ b) else 0 := by
  simp only [blockDiagFin, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.blockDiagonal'_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem blockDiagFin_eq_blockMatrixFin {N : ℕ} {dims : Fin N → ℕ} {R : Type*} [Zero R]
    (M : ∀ r : Fin N, Matrix (Fin (dims r)) (Fin (dims r)) R) :
    blockDiagFin M = blockMatrixFin (fun r s =>
      if h : r = s then (h ▸ M r : Matrix (Fin (dims r)) (Fin (dims s)) R) else 0) := by
  ext i j
  obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv dims).surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv dims).surjective j
  simp only [blockDiagFin_apply, blockMatrixFin_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem blockMatrixFin_ext {N₁ N₂ : ℕ} {rdims : Fin N₁ → ℕ} {cdims : Fin N₂ → ℕ} {R : Type*}
    {M₁ M₂ : ∀ r s, Matrix (Fin (rdims r)) (Fin (cdims s)) R}
    (h : blockMatrixFin M₁ = blockMatrixFin M₂) (r : Fin N₁) (s : Fin N₂) :
    M₁ r s = M₂ r s := by
  ext a b
  have hab := congr_fun (congr_fun h (blockFinEquiv rdims ⟨r, a⟩)) (blockFinEquiv cdims ⟨s, b⟩)
  simpa only [blockMatrixFin_apply] using hab

theorem eq_blockMatrixFin_extract {N₁ N₂ : ℕ} {rdims : Fin N₁ → ℕ} {cdims : Fin N₂ → ℕ} {R : Type*}
    (X : Matrix (Fin (sumDims rdims)) (Fin (sumDims cdims)) R) :
    X = blockMatrixFin (fun r s => Matrix.of fun a b =>
      X (blockFinEquiv rdims ⟨r, a⟩) (blockFinEquiv cdims ⟨s, b⟩)) := by
  ext i j
  obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv rdims).surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv cdims).surjective j
  simp

theorem blockMatrixFin_mul {N₁ N₂ N₃ : ℕ} {d₁ : Fin N₁ → ℕ} {d₂ : Fin N₂ → ℕ} {d₃ : Fin N₃ → ℕ}
    {R : Type*} [Semiring R]
    (A : ∀ r s, Matrix (Fin (d₁ r)) (Fin (d₂ s)) R)
    (B : ∀ s t, Matrix (Fin (d₂ s)) (Fin (d₃ t)) R) :
    blockMatrixFin A * blockMatrixFin B =
      blockMatrixFin (fun r t => ∑ s, A r s * B s t) := by
  ext i j
  obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv d₁).surjective i
  obtain ⟨⟨t, c⟩, rfl⟩ := (blockFinEquiv d₃).surjective j
  simp only [Matrix.mul_apply, blockMatrixFin_apply, Matrix.sum_apply]
  rw [← (blockFinEquiv d₂).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [blockMatrixFin_apply]

theorem blockMatrixFin_add {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℕ} {d₂ : Fin N₂ → ℕ}
    {R : Type*} [Add R] (A B : ∀ r s, Matrix (Fin (d₁ r)) (Fin (d₂ s)) R) :
    blockMatrixFin A + blockMatrixFin B = blockMatrixFin (fun r s => A r s + B r s) := by
  ext i j
  obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv d₁).surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv d₂).surjective j
  simp

@[simp]
theorem blockMatrixFin_zero {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℕ} {d₂ : Fin N₂ → ℕ}
    {R : Type*} [Zero R] :
    blockMatrixFin (fun (r : Fin N₁) (s : Fin N₂) =>
      (0 : Matrix (Fin (d₁ r)) (Fin (d₂ s)) R)) = 0 := by
  ext i j
  obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv d₁).surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv d₂).surjective j
  simp

theorem blockMatrixFin_transpose {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℕ} {d₂ : Fin N₂ → ℕ} {R : Type*}
    (A : ∀ r s, Matrix (Fin (d₁ r)) (Fin (d₂ s)) R) :
    (blockMatrixFin A)ᵀ = blockMatrixFin (fun s r => (A r s)ᵀ) := by
  ext i j
  obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv d₂).surjective i
  obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv d₁).surjective j
  simp only [Matrix.transpose_apply, blockMatrixFin_apply]

theorem blockDiagFin_mul {N : ℕ} {dims : Fin N → ℕ} {R : Type*} [Semiring R]
    (A B : ∀ r, Matrix (Fin (dims r)) (Fin (dims r)) R) :
    blockDiagFin A * blockDiagFin B = blockDiagFin (fun r => A r * B r) := by
  ext i j
  obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv dims).surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv dims).surjective j
  simp only [Matrix.mul_apply]
  rw [← (blockFinEquiv dims).sum_comp, Fintype.sum_sigma]
  rw [Finset.sum_eq_single r]
  · simp only [blockDiagFin_apply, ↓reduceDIte]
    split_ifs with h
    · subst h; simp [Matrix.mul_apply]
    · simp
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro x _
    rw [blockDiagFin_apply, dite_eq_right_iff.mpr (fun h => (hu h.symm).elim), zero_mul]
  · simp

theorem blockDiagFin_mul_blockMatrixFin {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℕ} {d₂ : Fin N₂ → ℕ}
    {R : Type*} [Semiring R]
    (D : ∀ r, Matrix (Fin (d₁ r)) (Fin (d₁ r)) R)
    (M : ∀ r s, Matrix (Fin (d₁ r)) (Fin (d₂ s)) R) :
    blockDiagFin D * blockMatrixFin M = blockMatrixFin (fun r s => D r * M r s) := by
  rw [blockDiagFin_eq_blockMatrixFin, blockMatrixFin_mul]
  congr 1; ext r s
  rw [Finset.sum_eq_single r]
  · simp
  · intro u _ hu
    have hne : r ≠ u := hu.symm
    simp [hne]
  · simp

theorem blockMatrixFin_mul_blockDiagFin {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℕ} {d₂ : Fin N₂ → ℕ}
    {R : Type*} [Semiring R]
    (M : ∀ r s, Matrix (Fin (d₁ r)) (Fin (d₂ s)) R)
    (D : ∀ s, Matrix (Fin (d₂ s)) (Fin (d₂ s)) R) :
    blockMatrixFin M * blockDiagFin D = blockMatrixFin (fun r s => M r s * D s) := by
  rw [blockDiagFin_eq_blockMatrixFin, blockMatrixFin_mul]
  congr 1; ext r s
  rw [Finset.sum_eq_single s]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

@[simp]
theorem blockDiagFin_one {N : ℕ} {dims : Fin N → ℕ} {R : Type*} [Zero R] [One R] :
    (blockDiagFin (fun r => (1 : Matrix (Fin (dims r)) (Fin (dims r)) R))) = 1 := by
  ext i j
  obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv dims).surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv dims).surjective j
  rw [blockDiagFin_apply, Matrix.one_apply]
  split_ifs with h h2 h3
  · subst h
    rw [EmbeddingLike.apply_eq_iff_eq, Sigma.mk.inj_iff] at h2
    simp [Matrix.one_apply, eq_of_heq h2.2]
  · subst h
    rw [EmbeddingLike.apply_eq_iff_eq, Sigma.mk.inj_iff] at h2
    have hne : a ≠ b := fun hab => h2 ⟨rfl, heq_of_eq hab⟩
    simp [hne]
  · exfalso
    rw [EmbeddingLike.apply_eq_iff_eq, Sigma.ext_iff] at h3
    exact h h3.1
  · rfl

theorem blockDiagFin_add {N : ℕ} {dims : Fin N → ℕ} {R : Type*} [AddZeroClass R]
    (A B : ∀ r, Matrix (Fin (dims r)) (Fin (dims r)) R) :
    blockDiagFin A + blockDiagFin B = blockDiagFin (fun r => A r + B r) := by
  ext i j
  obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv dims).surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv dims).surjective j
  simp only [Matrix.add_apply, blockDiagFin_apply]
  split_ifs with h
  · subst h; rfl
  · simp

theorem blockDiagFin_smul {N : ℕ} {dims : Fin N → ℕ} {S R : Type*} [Zero R] [SMulZeroClass S R]
    (c : S) (A : ∀ r, Matrix (Fin (dims r)) (Fin (dims r)) R) :
    c • blockDiagFin A = blockDiagFin (fun r => c • A r) := by
  ext i j
  obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv dims).surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv dims).surjective j
  simp only [Matrix.smul_apply, blockDiagFin_apply]
  split_ifs with h
  · subst h; rfl
  · simp

theorem blockDiagFin_transpose {N : ℕ} {dims : Fin N → ℕ} {R : Type*} [Zero R]
    (A : ∀ r, Matrix (Fin (dims r)) (Fin (dims r)) R) :
    (blockDiagFin A)ᵀ = blockDiagFin (fun r => (A r)ᵀ) := by
  ext i j
  obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv dims).surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv dims).surjective j
  simp only [Matrix.transpose_apply, blockDiagFin_apply]
  split_ifs with h1 h2 h2
  · subst h1; rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem det_blockDiagFin {N : ℕ} {dims : Fin N → ℕ} {R : Type*} [CommRing R]
    (A : ∀ r, Matrix (Fin (dims r)) (Fin (dims r)) R) :
    (blockDiagFin A).det = ∏ r, (A r).det := by
  rw [blockDiagFin, Matrix.det_submatrix_equiv_self]
  exact Matrix.det_blockDiagonal' A

/-- Equivalence identifying `Fin m ⊕ Fin m` with `Fin (2 * m)`. -/
@[expose]
def twoMulFinEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Equivalence splitting `Fin (α * m)` into `Fin α × Fin m` (row-major). -/
@[expose]
def mulFinEquiv (α m : ℕ) : Fin α × Fin m ≃ Fin (α * m) :=
  finProdFinEquiv

/-- Homogeneous block matrix of `α₁ × α₂` blocks of size `m₁ × m₂` on
`Fin (α₁ * m₁) × Fin (α₂ * m₂)`. -/
def hBlockMatrix {α₁ α₂ m₁ m₂ : ℕ} {R : Type*}
    (A : Fin α₁ → Fin α₂ → Matrix (Fin m₁) (Fin m₂) R) :
    Matrix (Fin (α₁ * m₁)) (Fin (α₂ * m₂)) R :=
  Matrix.of fun i j =>
    let ⟨a, x⟩ := (mulFinEquiv α₁ m₁).symm i
    let ⟨b, y⟩ := (mulFinEquiv α₂ m₂).symm j
    A a b x y

@[simp]
theorem hBlockMatrix_apply {α₁ α₂ m₁ m₂ : ℕ} {R : Type*}
    (A : Fin α₁ → Fin α₂ → Matrix (Fin m₁) (Fin m₂) R)
    (a : Fin α₁) (x : Fin m₁) (b : Fin α₂) (y : Fin m₂) :
    hBlockMatrix A (mulFinEquiv α₁ m₁ (a, x)) (mulFinEquiv α₂ m₂ (b, y)) = A a b x y := by
  simp only [hBlockMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

theorem hBlockMatrix_ext {α₁ α₂ m₁ m₂ : ℕ} {R : Type*}
    {A B : Fin α₁ → Fin α₂ → Matrix (Fin m₁) (Fin m₂) R}
    (h : hBlockMatrix A = hBlockMatrix B) (a : Fin α₁) (b : Fin α₂) :
    A a b = B a b := by
  ext x y
  have hxy := congr_fun (congr_fun h (mulFinEquiv α₁ m₁ (a, x))) (mulFinEquiv α₂ m₂ (b, y))
  simpa only [hBlockMatrix_apply] using hxy

theorem eq_hBlockMatrix_extract {α₁ α₂ m₁ m₂ : ℕ} {R : Type*}
    (X : Matrix (Fin (α₁ * m₁)) (Fin (α₂ * m₂)) R) :
    X = hBlockMatrix (fun a b => Matrix.of fun x y =>
      X (mulFinEquiv α₁ m₁ (a, x)) (mulFinEquiv α₂ m₂ (b, y))) := by
  ext i j
  obtain ⟨⟨a, x⟩, rfl⟩ := (mulFinEquiv α₁ m₁).surjective i
  obtain ⟨⟨b, y⟩, rfl⟩ := (mulFinEquiv α₂ m₂).surjective j
  simp

theorem hBlockMatrix_mul {α₁ α₂ α₃ m₁ m₂ m₃ : ℕ} {R : Type*} [Semiring R]
    (A : Fin α₁ → Fin α₂ → Matrix (Fin m₁) (Fin m₂) R)
    (B : Fin α₂ → Fin α₃ → Matrix (Fin m₂) (Fin m₃) R) :
    hBlockMatrix A * hBlockMatrix B =
      hBlockMatrix (fun a c => ∑ b : Fin α₂, A a b * B b c) := by
  ext i j
  obtain ⟨⟨a, x⟩, rfl⟩ := (mulFinEquiv α₁ m₁).surjective i
  obtain ⟨⟨c, z⟩, rfl⟩ := (mulFinEquiv α₃ m₃).surjective j
  simp only [Matrix.mul_apply, hBlockMatrix_apply, Matrix.sum_apply]
  rw [← (mulFinEquiv α₂ m₂).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hBlockMatrix_apply]

theorem hBlockMatrix_add {α₁ α₂ m₁ m₂ : ℕ} {R : Type*} [Add R]
    (A B : Fin α₁ → Fin α₂ → Matrix (Fin m₁) (Fin m₂) R) :
    hBlockMatrix A + hBlockMatrix B = hBlockMatrix (fun a b => A a b + B a b) := by
  ext i j
  obtain ⟨⟨a, x⟩, rfl⟩ := (mulFinEquiv α₁ m₁).surjective i
  obtain ⟨⟨b, y⟩, rfl⟩ := (mulFinEquiv α₂ m₂).surjective j
  simp

@[simp]
theorem hBlockMatrix_zero {α₁ α₂ m₁ m₂ : ℕ} {R : Type*} [Zero R] :
    hBlockMatrix (fun (_ : Fin α₁) (_ : Fin α₂) => (0 : Matrix (Fin m₁) (Fin m₂) R)) = 0 := by
  ext i j
  obtain ⟨⟨a, x⟩, rfl⟩ := (mulFinEquiv α₁ m₁).surjective i
  obtain ⟨⟨b, y⟩, rfl⟩ := (mulFinEquiv α₂ m₂).surjective j
  simp

@[simp]
theorem hBlockMatrix_one {α m : ℕ} {R : Type*} [Zero R] [One R] :
    hBlockMatrix (fun (a b : Fin α) =>
      if a = b then (1 : Matrix (Fin m) (Fin m) R) else 0) = 1 := by
  ext i j
  obtain ⟨⟨a, x⟩, rfl⟩ := (mulFinEquiv α m).surjective i
  obtain ⟨⟨b, y⟩, rfl⟩ := (mulFinEquiv α m).surjective j
  rw [hBlockMatrix_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  · simp [hab, EmbeddingLike.apply_eq_iff_eq]

theorem hBlockMatrix_transpose {α₁ α₂ m₁ m₂ : ℕ} {R : Type*}
    (A : Fin α₁ → Fin α₂ → Matrix (Fin m₁) (Fin m₂) R) :
    (hBlockMatrix A)ᵀ = hBlockMatrix (fun b a => (A a b)ᵀ) := by
  ext i j
  obtain ⟨⟨b, y⟩, rfl⟩ := (mulFinEquiv α₂ m₂).surjective i
  obtain ⟨⟨a, x⟩, rfl⟩ := (mulFinEquiv α₁ m₁).surjective j
  simp

end BlockBuilders

end Papers.arxiv_2512_14871
