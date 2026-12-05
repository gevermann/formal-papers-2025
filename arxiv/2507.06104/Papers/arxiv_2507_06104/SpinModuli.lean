module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Gabriele Peluso, "Moduli
   space of spin connections on three-dimensional homogeneous spaces", arXiv:2507.06104 (v1),
   https://arxiv.org/abs/2507.06104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.SpecialOrthogonalThree
public import PaperLib.Topology.Covering.DoubleCover
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Geometry.Lie.Adjoint.Smooth
public import TauCeti.RepresentationTheory.SU2.LieAlgebra
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Dimension-Three Spin/SU(2) Identifications and Homogeneous SU(2) Moduli Spaces

Formalizes the dimension-three Lie group, Lie algebra, and adjoint-representation isomorphisms
together with the moduli space `ℳ` of homogeneous `SU(2)` connections from Subsection 2.1 of
Matteo Bruno and Gabriele Peluso, *"Moduli space of spin connections on three-dimensional
homogeneous spaces"* (`arXiv:2507.06104v1`), under standard Lean axioms.

## Main declarations

* `su2LieAlgebra`, `isDoubleCover_su2ToSO3`: the Lie algebra `su(2)` of `SU(2)` and the
  twofold covering property of `TauCeti.SU2.toSO3 : SU(2) →* SO(3)`.
* `soThreeAdjoint`, `su2ToSo3LinearEquiv`, `su2ToSo3LinearEquiv_adjoint`, `su2ToSo3LieEquiv`,
  `so3LieAlgebraLE`, `soThreeLieAlgebraEquiv`, `su2VecToSo3MatCLE`: adjoint-equivariant
  identifications between `su(2)`, `so(3)`, `GroupLieAlgebra (𝓡 3) SO(3)`, and `ℝ³` and the
  induced identification `Hom_ℝ(ℝ³, su(2)) ≃ₗ[ℝ] M₃(ℝ)`.
* `HomogeneousSU2Pair`, `HomogeneousSU2Moduli`, `ContinuousHomogeneousSU2Pair`,
  `ContinuousHomogeneousSU2Moduli`: pairs `(μ, Λ)` satisfying `Λ ∘ λ(h) = Ad_{μ(h)} ∘ Λ`
  and their `SU(2)`-conjugation quotient moduli spaces.

## Source correspondence

`arXiv:2507.06104v1`, Section 2 & Subsection 2.1 (`paper.tex`,
lines 166–196): the moduli space `ℳ` of homogeneous `SU(2)` connections, double cover
`SU(2) → SO(3)`, and equivariant isomorphisms `su(2) ≅ so(3) ≅ ℝ³`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_06104

open Function Topology TauCeti
open scoped ContDiff Matrix Manifold

section DimensionThreeModuli

section Su2LieContext

open scoped Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- The native real Lie algebra `su(2)` of `SU(2)`. -/
abbrev su2LieAlgebra : Type :=
  TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
    (TauCeti.GLSpecialUnitary (Fin 2) ℂ)

/-- The canonical double cover `SU(2) →* SO(3)` is a `2`-sheeted covering map. -/
theorem isDoubleCover_su2ToSO3 : IsDoubleCover TauCeti.SU2.toSO3 := by
  rw [isDoubleCover_iff]
  refine ⟨TauCeti.SU2.isCoveringMap_toSO3, fun O ↦ ?_⟩
  obtain ⟨g, rfl⟩ := TauCeti.SU2.toSO3_surjective O
  let negOne : TauCeti.SU2 := ⟨(-1 : Matrix (Fin 2) (Fin 2) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · rw [star_neg, star_one, neg_mul_neg, mul_one]
    · rw [Matrix.det_neg, Matrix.det_one]; norm_num⟩
  have hneq : g ≠ g * negOne := by
    intro h
    have h1 := congrArg
      (fun u : TauCeti.SU2 ↦ ((g⁻¹ * u : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp [negOne] at h1
    norm_num at h1
  have hfib : (TauCeti.SU2.toSO3 ⁻¹' {TauCeti.SU2.toSO3 g}) = {g, g * negOne} := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
    have heq : TauCeti.SU2.toSO3 h = TauCeti.SU2.toSO3 g ↔
        TauCeti.SU2.toSO3 (g⁻¹ * h) = 1 := by
      rw [map_mul, map_inv, inv_mul_eq_one, eq_comm]
    rw [heq, TauCeti.SU2.toSO3_eq_one_iff]
    constructor
    · rintro (hc | hc)
      · left; exact (inv_mul_eq_one.mp (Subtype.ext hc)).symm
      · right; have hm : g⁻¹ * h = negOne := Subtype.ext hc; rw [← hm, mul_inv_cancel_left]
    · rintro (rfl | rfl)
      · left; simp
      · right; simp [negOne]
  have hfin : ({g, g * negOne} : Set TauCeti.SU2) =
      (({g, g * negOne} : Finset TauCeti.SU2) : Set TauCeti.SU2) := by
    ext x; simp
  rw [hfib, hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hneq]

/-- Adjoint action of `SO(3)` on `so(3)` by matrix conjugation `O * A * Oᵀ`. -/
def soThreeAdjoint :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →*
      (LieAlgebra.Orthogonal.so (Fin 3) ℝ ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ) where
  toFun O :=
    { toFun := fun A ↦ ⟨(O : Matrix (Fin 3) (Fin 3) ℝ) * A.1 * (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ, by
        rw [LieAlgebra.Orthogonal.mem_so]
        have hA := (LieAlgebra.Orthogonal.mem_so _ _ _).mp A.2
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_neg,
          Matrix.neg_mul, Matrix.mul_assoc]⟩
      invFun := fun A ↦ ⟨(O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * A.1 * (O : Matrix (Fin 3) (Fin 3) ℝ), by
        rw [LieAlgebra.Orthogonal.mem_so]
        have hA := (LieAlgebra.Orthogonal.mem_so _ _ _).mp A.2
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_neg,
          Matrix.neg_mul, Matrix.mul_assoc]⟩
      left_inv := fun A ↦ by
        apply Subtype.ext
        have hO : (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (O : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
          (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp O.2.1
        calc (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * ((O : Matrix (Fin 3) (Fin 3) ℝ) * A.1 *
              (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) * (O : Matrix (Fin 3) (Fin 3) ℝ)
            = ((O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (O : Matrix (Fin 3) (Fin 3) ℝ)) * A.1 *
                ((O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (O : Matrix (Fin 3) (Fin 3) ℝ)) := by
              simp only [Matrix.mul_assoc]
          _ = A.1 := by rw [hO, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun A ↦ by
        apply Subtype.ext
        have hO : (O : Matrix (Fin 3) (Fin 3) ℝ) * (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
          (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp O.2.1
        calc (O : Matrix (Fin 3) (Fin 3) ℝ) * ((O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * A.1 *
              (O : Matrix (Fin 3) (Fin 3) ℝ)) * (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
            = ((O : Matrix (Fin 3) (Fin 3) ℝ) * (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) * A.1 *
                ((O : Matrix (Fin 3) (Fin 3) ℝ) * (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = A.1 := by rw [hO, Matrix.one_mul, Matrix.mul_one]
      map_add' := fun A B ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c A ↦ Subtype.ext (by simp) }
  map_one' := by
    ext A i j
    change (((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * A.1 *
      ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i j = A.1 i j
    simp
  map_mul' O₁ O₂ := by
    ext A i j
    change (((O₁ * O₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
      A.1 * ((O₁ * O₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i j =
      ((O₁ : Matrix (Fin 3) (Fin 3) ℝ) * ((O₂ : Matrix (Fin 3) (Fin 3) ℝ) * A.1 *
        (O₂ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) * (O₁ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i j
    simp only [Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]

@[simp]
theorem coe_soThreeAdjoint_apply (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    (soThreeAdjoint O A : Matrix (Fin 3) (Fin 3) ℝ) =
      (O : Matrix (Fin 3) (Fin 3) ℝ) * (A : Matrix (Fin 3) (Fin 3) ℝ) *
        (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by rfl

@[simp]
theorem soThreeAdjoint_soThreeEquiv (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u : Fin 3 → ℝ) :
    soThreeAdjoint O (TauCeti.soThreeEquiv ℝ u) =
      TauCeti.soThreeEquiv ℝ ((O : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) := by
  apply Subtype.ext
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [coe_soThreeAdjoint_apply, TauCeti.coe_soThreeEquiv, TauCeti.coe_soThreeEquiv,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
    TauCeti.crossProductMatrix_mulVec]
  have hcross := Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup O.2 u
    ((O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ v)
  have hOv : (O : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ((O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp O.2.1,
      Matrix.one_mulVec]
  rw [show (O.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (O.1ᵀ *ᵥ v) = v from hOv] at hcross
  exact hcross.symm

/-- Canonical `SU(2)`-equivariant linear isomorphism `su(2) ≃ₗ[ℝ] so(3)` via Pauli and
hat coordinates. -/
def su2ToSo3LinearEquiv : su2LieAlgebra ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  TauCeti.SU2.pauliLieAlgebraEquiv.symm.trans (TauCeti.soThreeEquiv ℝ)

@[simp]
theorem su2ToSo3LinearEquiv_pauli (x : Fin 3 → ℝ) :
    su2ToSo3LinearEquiv (TauCeti.SU2.pauliLieAlgebraEquiv x) = TauCeti.soThreeEquiv ℝ x := by
  dsimp only [su2ToSo3LinearEquiv]
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- `su2ToSo3LinearEquiv` intertwines the adjoint action of `SU(2)` with that of `SO(3)`. -/
theorem su2ToSo3LinearEquiv_adjoint (g : TauCeti.SU2) (X : su2LieAlgebra) :
    su2ToSo3LinearEquiv (TauCeti.SU2.adjointRepresentation g X) =
      soThreeAdjoint (TauCeti.SU2.toSO3 g) (su2ToSo3LinearEquiv X) := by
  obtain ⟨x, rfl⟩ := TauCeti.SU2.pauliLieAlgebraEquiv.surjective X
  rw [TauCeti.SU2.adjointRepresentation_pauliLieAlgebraEquiv, su2ToSo3LinearEquiv_pauli,
    su2ToSo3LinearEquiv_pauli, soThreeAdjoint_soThreeEquiv]

/-- Lie-algebra isomorphism `su(2) ≃ₗ⁅ℝ⁆ so(3)` induced by the differential of `SU(2) → SO(3)`. -/
def su2ToSo3LieEquiv : su2LieAlgebra ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ where
  toFun X := (-2 : ℝ) • su2ToSo3LinearEquiv X
  invFun A := (-1 / 2 : ℝ) • su2ToSo3LinearEquiv.symm A
  left_inv X := by
    dsimp only
    rw [map_smul, LinearEquiv.symm_apply_apply, smul_smul]
    norm_num
  right_inv A := by
    dsimp only
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_smul]
    norm_num
  map_add' X Y := by
    rw [map_add, smul_add]
  map_smul' c X := by
    rw [map_smul, smul_comm]; rfl
  map_lie' {X Y} := by
    obtain ⟨x, rfl⟩ := TauCeti.SU2.pauliLieAlgebraEquiv.surjective X
    obtain ⟨y, rfl⟩ := TauCeti.SU2.pauliLieAlgebraEquiv.surjective Y
    change (-2 : ℝ) • su2ToSo3LinearEquiv
        ⁅TauCeti.SU2.pauliLieAlgebraEquiv x, TauCeti.SU2.pauliLieAlgebraEquiv y⁆ =
      ⁅(-2 : ℝ) • su2ToSo3LinearEquiv (TauCeti.SU2.pauliLieAlgebraEquiv x),
        (-2 : ℝ) • su2ToSo3LinearEquiv (TauCeti.SU2.pauliLieAlgebraEquiv y)⁆
    rw [su2ToSo3LinearEquiv_pauli, su2ToSo3LinearEquiv_pauli, TauCeti.SU2.lie_pauliLieAlgebraEquiv,
      map_smul, map_smul, su2ToSo3LinearEquiv_pauli, smul_lie, lie_smul, TauCeti.lie_soThreeEquiv]

theorem su2Adjoint_coe_matrix_star (g : TauCeti.SU2) (X : su2LieAlgebra) :
    TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℂ)
        (TauCeti.SU2.adjointRepresentation g X).1 =
      (g : Matrix (Fin 2) (Fin 2) ℂ) *
        TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℂ) X.1 *
        star (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [TauCeti.SU2.coe_adjointRepresentation_apply, TauCeti.Lie.unitsLieAlgebraLieEquiv_apply,
    TauCeti.Lie.unitsLieAlgebraEquiv_Ad, TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]
  rfl

theorem su2Adjoint_coe_matrix (g : TauCeti.SU2) (X : su2LieAlgebra) :
    TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℂ)
        (TauCeti.SU2.adjointRepresentation g X).1 =
      (g : Matrix (Fin 2) (Fin 2) ℂ) *
        TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℂ) X.1 *
        ((g⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) :=
  su2Adjoint_coe_matrix_star g X

/-- Underlying `ℝ`-linear map of `TauCeti.SU2.adjointRepresentation g`, isolated from the operator
topology on `su2LieAlgebra`. -/
def su2AdjointLM (g : TauCeti.SU2) : su2LieAlgebra →ₗ[ℝ] su2LieAlgebra :=
  (TauCeti.SU2.adjointRepresentation g : su2LieAlgebra →L[ℝ] su2LieAlgebra).toLinearMap

@[simp]
theorem su2AdjointLM_apply (g : TauCeti.SU2) (X : su2LieAlgebra) :
    su2AdjointLM g X = TauCeti.SU2.adjointRepresentation g X := by rfl

theorem su2Adjoint_one (X : su2LieAlgebra) :
    TauCeti.SU2.adjointRepresentation (1 : TauCeti.SU2) X = X := by
  rw [map_one]; rfl

theorem su2Adjoint_mul (g₁ g₂ : TauCeti.SU2) (X : su2LieAlgebra) :
    TauCeti.SU2.adjointRepresentation (g₁ * g₂) X =
      TauCeti.SU2.adjointRepresentation g₁ (TauCeti.SU2.adjointRepresentation g₂ X) := by
  rw [map_mul]; rfl

/-- Coordinate identification `((Fin 3 → ℝ) →ₗ[ℝ] su(2)) ≃ₗ[ℝ] M₃(ℝ)` via Pauli coordinates. -/
def su2VecToSo3MatCLE :
    ((Fin 3 → ℝ) →ₗ[ℝ] su2LieAlgebra) ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun Λ := LinearMap.toMatrix' (TauCeti.SU2.pauliLieAlgebraEquiv.symm.toLinearMap.comp Λ)
  invFun M := TauCeti.SU2.pauliLieAlgebraEquiv.toLinearMap.comp (Matrix.toLin' M)
  left_inv Λ := by
    apply LinearMap.ext; intro v
    change TauCeti.SU2.pauliLieAlgebraEquiv (Matrix.toLin'
      (LinearMap.toMatrix' (TauCeti.SU2.pauliLieAlgebraEquiv.symm.toLinearMap.comp Λ)) v) = Λ v
    rw [Matrix.toLin'_toMatrix']
    simp
  right_inv M := by
    apply LinearMap.toMatrix'.symm.injective
    apply LinearMap.ext; intro v
    simp [LinearMap.toMatrix'_symm]
  map_add' Λ₁ Λ₂ := by
    rw [LinearMap.comp_add, map_add]
  map_smul' c Λ := by
    rw [LinearMap.comp_smul, map_smul, RingHom.id_apply]

@[simp]
theorem su2VecToSo3MatCLE_mulVec (Λ : (Fin 3 → ℝ) →ₗ[ℝ] su2LieAlgebra) (v : Fin 3 → ℝ) :
    su2VecToSo3MatCLE Λ *ᵥ v = TauCeti.SU2.pauliLieAlgebraEquiv.symm (Λ v) := by
  change LinearMap.toMatrix' (TauCeti.SU2.pauliLieAlgebraEquiv.symm.toLinearMap.comp Λ) *ᵥ v = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

@[simp]
theorem su2VecToSo3MatCLE_symm_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    (su2VecToSo3MatCLE.symm M) v = TauCeti.SU2.pauliLieAlgebraEquiv (M *ᵥ v) := by rfl

@[simp]
theorem su2VecToSo3MatCLE_adjoint (g : TauCeti.SU2) (Λ : (Fin 3 → ℝ) →ₗ[ℝ] su2LieAlgebra) :
    su2VecToSo3MatCLE ((su2AdjointLM g).comp Λ) =
      (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) * su2VecToSo3MatCLE Λ := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [su2VecToSo3MatCLE_mulVec, LinearMap.comp_apply, su2AdjointLM_apply,
    ← Matrix.mulVec_mulVec, su2VecToSo3MatCLE_mulVec]
  conv_lhs =>
    rw [← TauCeti.SU2.pauliLieAlgebraEquiv.apply_symm_apply (Λ v),
      TauCeti.SU2.adjointRepresentation_pauliLieAlgebraEquiv,
      TauCeti.SU2.pauliLieAlgebraEquiv.symm_apply_apply]

@[simp]
theorem su2VecToSo3MatCLE_comp_toLin' (Λ : (Fin 3 → ℝ) →ₗ[ℝ] su2LieAlgebra)
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    su2VecToSo3MatCLE (Λ.comp (Matrix.toLin' R)) = su2VecToSo3MatCLE Λ * R := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [su2VecToSo3MatCLE_mulVec, LinearMap.comp_apply, Matrix.toLin'_apply,
    ← Matrix.mulVec_mulVec, su2VecToSo3MatCLE_mulVec]

end Su2LieContext

section SO3LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private def so3ToMatrixLM :
    GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) →ₗ[ℝ]
      Matrix (Fin 3) (Fin 3) ℝ where
  toFun ξ := Matrix.of (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ)
    Matrix.specialOrthogonalGroup.coeEntries 1 ξ)
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

private theorem so3ToMatrixLM_mem_so
    (ξ : GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    so3ToMatrixLM ξ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, ← add_eq_zero_iff_eq_neg]
  let g : Matrix.specialOrthogonalGroup (Fin 3) ℝ → ℝ :=
    fun O ↦ ∑ k : Fin 3, Matrix.specialOrthogonalGroup.coeEntries O k i *
      Matrix.specialOrthogonalGroup.coeEntries O k j
  have hg_const : g = fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := funext fun O ↦ by
    have hO : (O : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (O : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp O.2.1
    simpa only [g, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.specialOrthogonalGroup.coeEntries_apply] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) hO
  have hg0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g 1 ξ = 0 := by
    rw [hg_const, mfderiv_const, zero_apply]
  let φ : (Fin 3 → Fin 3 → ℝ) → ℝ := fun M ↦ ∑ k : Fin 3, M k i * M k j
  let proj (a b : Fin 3) : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) a)
  let M₀ : Fin 3 → Fin 3 → ℝ := Matrix.specialOrthogonalGroup.coeEntries 1
  have hφ_deriv : HasFDerivAt φ
      (∑ k : Fin 3, ((M₀ k i) • proj k j + (M₀ k j) • proj k i)) M₀ :=
    HasFDerivAt.fun_sum fun k _ ↦ by
      have hk1 : HasFDerivAt (fun M ↦ M k i) (proj k i) M₀ := (proj k i).hasFDerivAt
      have hk2 : HasFDerivAt (fun M ↦ M k j) (proj k j) M₀ := (proj k j).hasFDerivAt
      simpa only [add_comm] using hk1.fun_mul hk2
  have hcoe_diff : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ)
      Matrix.specialOrthogonalGroup.coeEntries 1 :=
    Matrix.specialOrthogonalGroup.contMDiff_coe.mdifferentiable (by simp) 1
  have hcomp : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (φ ∘ Matrix.specialOrthogonalGroup.coeEntries) 1 =
      (∑ k : Fin 3, ((M₀ k i) • proj k j + (M₀ k j) • proj k i)).comp
        (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ)
          Matrix.specialOrthogonalGroup.coeEntries 1) :=
    (hφ_deriv.hasMFDerivAt.comp 1 hcoe_diff.hasMFDerivAt).mfderiv
  have hg_eq : g = φ ∘ Matrix.specialOrthogonalGroup.coeEntries := rfl
  have hval := DFunLike.congr_fun hcomp ξ
  change (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (φ ∘ Matrix.specialOrthogonalGroup.coeEntries) 1) ξ =
      (∑ k : Fin 3, ((M₀ k i) • proj k j + (M₀ k j) • proj k i))
        ((mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ)
          Matrix.specialOrthogonalGroup.coeEntries 1) ξ) at hval
  rw [← hg_eq, hg0] at hval
  have hM₀ (a b : Fin 3) : M₀ a b = if a = b then (1 : ℝ) else 0 := by
    change ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) a b = _
    simp [Matrix.one_apply]
  let v : Fin 3 → Fin 3 → ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) Matrix.specialOrthogonalGroup.coeEntries 1 ξ
  have hsum : (∑ k : Fin 3, ((M₀ k i) • proj k j + (M₀ k j) • proj k i)) v =
      so3ToMatrixLM ξ j i + so3ToMatrixLM ξ i j := by
    have hclm : (∑ k : Fin 3, ((M₀ k i) • proj k j + (M₀ k j) • proj k i)) =
        proj j i + proj i j := by
      simp only [Finset.sum_add_distrib, hM₀, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [add_comm]
    rw [hclm, add_apply]
    rfl
  change 0 = (∑ k : Fin 3, ((M₀ k i) • proj k j + (M₀ k j) • proj k i)) v at hval
  rw [hsum] at hval
  exact hval.symm

private def so3LieAlgebraLM :
    GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) →ₗ[ℝ]
      LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  so3ToMatrixLM.codRestrict (LieAlgebra.Orthogonal.so (Fin 3) ℝ).toSubmodule so3ToMatrixLM_mem_so

/-- Canonical `Ad`-equivariant linear isomorphism
`GroupLieAlgebra (𝓡 3) SO(3) ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ` induced by
differentiating matrix entry inclusion at `1`. -/
def so3LieAlgebraLE :
    GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) ≃ₗ[ℝ]
      LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  let hinj : Function.Injective so3LieAlgebraLM := fun _ _ h ↦
    Matrix.specialOrthogonalGroup.injective_mfderiv_coe 1
      (congrArg (fun A : LieAlgebra.Orthogonal.so (Fin 3) ℝ ↦
        Matrix.of.symm (A : Matrix (Fin 3) (Fin 3) ℝ)) h)
  let hfin : Module.finrank ℝ
      (GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) =
      Module.finrank ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) := by
    rw [show Module.finrank ℝ
        (GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) = 3 from
      finrank_euclideanSpace_fin, TauCeti.finrank_so_three]
  LinearEquiv.ofBijective so3LieAlgebraLM
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

@[simp]
theorem coe_so3LieAlgebraLE_apply
    (ξ : GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    (so3LieAlgebraLE ξ : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ)
        Matrix.specialOrthogonalGroup.coeEntries 1 ξ) := by
  rfl

/-- `so3LieAlgebraLE` intertwines `Ad_O` with matrix conjugation `O * · * Oᵀ`. -/
theorem so3LieAlgebraLE_adjoint (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (ξ : GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    so3LieAlgebraLE (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓡 3) O ξ) =
      soThreeAdjoint O (so3LieAlgebraLE ξ) := by
  apply Subtype.ext
  rw [coe_so3LieAlgebraLE_apply, coe_soThreeAdjoint_apply, coe_so3LieAlgebraLE_apply]
  let conjL : (Fin 3 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → Fin 3 → ℝ) :=
    { toFun := fun M ↦ Matrix.of.symm (O.1 * Matrix.of M * O.1ᵀ)
      map_add' := fun M₁ M₂ ↦ by
        change Matrix.of.symm (O.1 * (Matrix.of M₁ + Matrix.of M₂) * O.1ᵀ) = _
        rw [Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun c M ↦ by
        change Matrix.of.symm (O.1 * (c • Matrix.of M) * O.1ᵀ) = _
        rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
      cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
  have hfeq : Matrix.specialOrthogonalGroup.coeEntries ∘
      (TauCeti.Lie.conjDiffeomorph (I := 𝓡 3) (n := 1) O) =
      conjL ∘ Matrix.specialOrthogonalGroup.coeEntries := by
    ext B i j
    simp only [Function.comp_apply, TauCeti.Lie.conjDiffeomorph_apply,
      Matrix.specialOrthogonalGroup.coeEntries_apply, conjL]
    have hinv : ((O⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        O.1ᵀ := by
      calc ((O⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
          = (O⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 * (O.1 * O.1ᵀ) := by
            rw [(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp O.2.1, Matrix.mul_one]
        _ = ((O⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 * O.1) * O.1ᵀ := by
            rw [Matrix.mul_assoc]
        _ = O.1ᵀ := by
            rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, Matrix.one_mul]
    simp only [Submonoid.coe_mul, hinv, Matrix.mul_assoc]; rfl
  have hconj_one : TauCeti.Lie.conjDiffeomorph (I := 𝓡 3) (n := 1) O 1 = 1 := by
    simp [TauCeti.Lie.conjDiffeomorph_apply]
  have hcoe_diff : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ)
      Matrix.specialOrthogonalGroup.coeEntries 1 :=
    Matrix.specialOrthogonalGroup.contMDiff_coe.mdifferentiable (by simp) 1
  have h1 := mfderiv_comp_apply_of_eq (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    hcoe_diff
    ((TauCeti.Lie.conjDiffeomorph (I := 𝓡 3) (n := 1) O).contMDiff.mdifferentiable
      one_ne_zero 1) hconj_one ξ
  have h2 := DFunLike.congr_fun
    (conjL.hasMFDerivAt.comp (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      hcoe_diff.hasMFDerivAt).mfderiv ξ
  change _ = conjL ((mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ)
    Matrix.specialOrthogonalGroup.coeEntries 1) ξ) at h2
  have hfeq_val : mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ)
      (Matrix.specialOrthogonalGroup.coeEntries ∘
        (TauCeti.Lie.conjDiffeomorph (I := 𝓡 3) (n := 1) O)) 1 ξ =
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ)
        (conjL ∘ Matrix.specialOrthogonalGroup.coeEntries) 1 ξ := by
    rw [hfeq]
  have hξ := (h1.symm.trans hfeq_val).trans h2
  rw [← TauCeti.Lie.adjointContinuousLinearMap_apply] at hξ
  exact congrArg Matrix.of hξ

/-- `Ad`-equivariant linear isomorphism `GroupLieAlgebra (𝓡 3) SO(3) ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
def soThreeLieAlgebraEquiv :
    GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  so3LieAlgebraLE.trans (TauCeti.soThreeEquiv ℝ).symm

theorem soThreeLieAlgebraEquiv_adjoint (O : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (ξ : GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    soThreeLieAlgebraEquiv (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓡 3) O ξ) =
      (O : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ soThreeLieAlgebraEquiv ξ := by
  dsimp only [soThreeLieAlgebraEquiv, LinearEquiv.trans_apply]
  rw [so3LieAlgebraLE_adjoint]
  conv_lhs => rw [← (TauCeti.soThreeEquiv ℝ).apply_symm_apply (so3LieAlgebraLE ξ)]
  rw [soThreeAdjoint_soThreeEquiv, LinearEquiv.symm_apply_apply]

end SO3LieAlgebra

/-- A pair `(μ, Λ) ∈ Hom(H, SU(2)) × Hom_ℝ(ℝ³, su(2))` satisfying the Wang equivariance
condition `Λ ∘ λ(h) = Ad_{μ(h)} ∘ Λ`. -/
structure HomogeneousSU2Pair {H : Type*} [Group H]
    (lam : H →* Matrix.specialOrthogonalGroup (Fin 3) ℝ) where
  /-- Isotropy lift `μ : H →* SU(2)`. -/
  μ : H →* TauCeti.SU2
  /-- Linear map `Λ : ℝ³ →ₗ[ℝ] su(2)`. -/
  Λ : (Fin 3 → ℝ) →ₗ[ℝ] su2LieAlgebra
  /-- Wang equivariance `Λ (λ(h) v) = Ad_{μ(h)} (Λ v)`. -/
  equivariant : ∀ (h : H) (v : Fin 3 → ℝ),
    Λ ((lam h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
      TauCeti.SU2.adjointRepresentation (μ h) (Λ v)

namespace HomogeneousSU2Pair

variable {H : Type*} [Group H] {lam : H →* Matrix.specialOrthogonalGroup (Fin 3) ℝ}

@[ext]
theorem ext {p q : HomogeneousSU2Pair lam} (hμ : p.μ = q.μ) (hΛ : p.Λ = q.Λ) : p = q := by
  cases p; cases q; congr

instance instMulActionSU2HomogeneousSU2Pair :
    MulAction TauCeti.SU2 (HomogeneousSU2Pair lam) where
  smul g p :=
    { μ :=
        { toFun := fun h ↦ g * p.μ h * g⁻¹
          map_one' := by simp
          map_mul' := fun h₁ h₂ ↦ by simp [mul_assoc] }
      Λ := (su2AdjointLM g).comp p.Λ
      equivariant := fun h v ↦ by
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply, su2AdjointLM_apply]
        rw [p.equivariant h v, ← su2Adjoint_mul, ← su2Adjoint_mul, mul_assoc (g * p.μ h),
          inv_mul_cancel, mul_one] }
  one_smul p := by
    apply HomogeneousSU2Pair.ext
    · apply MonoidHom.ext; intro h
      change (1 : TauCeti.SU2) * p.μ h * (1 : TauCeti.SU2)⁻¹ = p.μ h; simp
    · apply LinearMap.ext; intro v
      change su2AdjointLM (1 : TauCeti.SU2) (p.Λ v) = p.Λ v
      rw [su2AdjointLM_apply, su2Adjoint_one]
  mul_smul g₁ g₂ p := by
    apply HomogeneousSU2Pair.ext
    · apply MonoidHom.ext; intro h
      change (g₁ * g₂) * p.μ h * (g₁ * g₂)⁻¹ = g₁ * (g₂ * p.μ h * g₂⁻¹) * g₁⁻¹
      simp [mul_assoc]
    · apply LinearMap.ext; intro v
      change su2AdjointLM (g₁ * g₂) (p.Λ v) = su2AdjointLM g₁ (su2AdjointLM g₂ (p.Λ v))
      rw [su2AdjointLM_apply, su2AdjointLM_apply, su2AdjointLM_apply, su2Adjoint_mul]

@[simp]
theorem smul_μ (g : TauCeti.SU2) (p : HomogeneousSU2Pair lam) (h : H) :
    (g • p).μ h = g * p.μ h * g⁻¹ := by rfl

@[simp]
theorem smul_Λ (g : TauCeti.SU2) (p : HomogeneousSU2Pair lam) (v : Fin 3 → ℝ) :
    (g • p).Λ v = TauCeti.SU2.adjointRepresentation g (p.Λ v) := by
  change su2AdjointLM g (p.Λ v) = _
  rw [su2AdjointLM_apply]

end HomogeneousSU2Pair

/-- Set-theoretic moduli space `ℳ` of homogeneous `SU(2)` connections associated to `lam`. -/
abbrev HomogeneousSU2Moduli (H : Type*) [Group H]
    (lam : H →* Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Type _ :=
  MulAction.orbitRel.Quotient TauCeti.SU2 (HomogeneousSU2Pair lam)

/-- A continuous pair `(μ, Λ) ∈ Hom_cts(H, SU(2)) × Hom_ℝ(ℝ³, su(2))` satisfying Wang's
equivariance condition `Λ ∘ λ(h) = Ad_{μ(h)} ∘ Λ`. -/
structure ContinuousHomogeneousSU2Pair (H : Type*) [Group H] [TopologicalSpace H]
    (lam : H →* Matrix.specialOrthogonalGroup (Fin 3) ℝ) where
  /-- Continuous isotropy lift `μ : H →ₜ* SU(2)`. -/
  μ : ContinuousMonoidHom H TauCeti.SU2
  /-- Linear map `Λ : ℝ³ →ₗ[ℝ] su(2)`. -/
  Λ : (Fin 3 → ℝ) →ₗ[ℝ] su2LieAlgebra
  /-- Wang equivariance `Λ (λ(h) v) = Ad_{μ(h)} (Λ v)`. -/
  equivariant : ∀ (h : H) (v : Fin 3 → ℝ),
    Λ ((lam h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
      TauCeti.SU2.adjointRepresentation (μ h) (Λ v)

namespace ContinuousHomogeneousSU2Pair

variable {H : Type*} [Group H] [TopologicalSpace H]
  {lam : H →* Matrix.specialOrthogonalGroup (Fin 3) ℝ}

@[ext]
theorem ext {p q : ContinuousHomogeneousSU2Pair H lam} (hμ : p.μ = q.μ) (hΛ : p.Λ = q.Λ) :
    p = q := by
  cases p; cases q; congr

/-- Forget continuity of `μ` to obtain a `HomogeneousSU2Pair`. -/
def toHomogeneousSU2Pair (p : ContinuousHomogeneousSU2Pair H lam) : HomogeneousSU2Pair lam where
  μ := p.μ.toMonoidHom
  Λ := p.Λ
  equivariant := p.equivariant

/-- Canonical embedding `(μ, su2VecToSo3MatCLE Λ)` into `C_hom(H, SU(2)) × M₃(ℝ)`. -/
def toProd (p : ContinuousHomogeneousSU2Pair H lam) :
    ContinuousMonoidHom H TauCeti.SU2 × Matrix (Fin 3) (Fin 3) ℝ :=
  (p.μ, su2VecToSo3MatCLE p.Λ)

@[simp]
theorem toProd_apply (p : ContinuousHomogeneousSU2Pair H lam) :
    p.toProd = (p.μ, su2VecToSo3MatCLE p.Λ) :=
  (rfl)

theorem toProd_injective : Function.Injective (toProd (H := H) (lam := lam)) := by
  intro p q hpq
  have h1 : p.μ = q.μ := congrArg Prod.fst hpq
  have h2 : p.Λ = q.Λ := su2VecToSo3MatCLE.injective (congrArg Prod.snd hpq)
  exact ext h1 h2

instance instTopologicalSpaceContinuousHomogeneousSU2Pair :
    TopologicalSpace (ContinuousHomogeneousSU2Pair H lam) :=
  TopologicalSpace.induced toProd inferInstance

theorem isInducing_toProd :
    Topology.IsInducing (toProd (H := H) (lam := lam)) := ⟨rfl⟩

theorem isEmbedding_toProd :
    Topology.IsEmbedding (toProd (H := H) (lam := lam)) :=
  ⟨isInducing_toProd, toProd_injective⟩

theorem continuous_mu :
    Continuous (fun p : ContinuousHomogeneousSU2Pair H lam ↦ p.μ) :=
  continuous_fst.comp isInducing_toProd.continuous

theorem continuous_eval_μ (h : H) :
    Continuous (fun p : ContinuousHomogeneousSU2Pair H lam ↦ p.μ h) :=
  (continuous_eval_const h).comp continuous_mu

theorem continuous_su2VecToSo3MatCLE_Λ :
    Continuous (fun p : ContinuousHomogeneousSU2Pair H lam ↦ su2VecToSo3MatCLE p.Λ) :=
  continuous_snd.comp isInducing_toProd.continuous

instance instMulActionSU2ContinuousHomogeneousSU2Pair :
    MulAction TauCeti.SU2 (ContinuousHomogeneousSU2Pair H lam) where
  smul g p :=
    { μ :=
        { toFun := fun h ↦ g * p.μ h * g⁻¹
          map_one' := by simp
          map_mul' := fun h₁ h₂ ↦ by simp [mul_assoc]
          continuous_toFun :=
            (continuous_const.mul (map_continuous p.μ)).mul continuous_const }
      Λ := (su2AdjointLM g).comp p.Λ
      equivariant := fun h v ↦ by
        simp only [ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          LinearMap.comp_apply, su2AdjointLM_apply]
        rw [p.equivariant h v, ← su2Adjoint_mul, ← su2Adjoint_mul, mul_assoc (g * p.μ h),
          inv_mul_cancel, mul_one] }
  one_smul p := by
    apply ContinuousHomogeneousSU2Pair.ext
    · apply ContinuousMonoidHom.ext; intro h
      change (1 : TauCeti.SU2) * p.μ h * (1 : TauCeti.SU2)⁻¹ = p.μ h; simp
    · apply LinearMap.ext; intro v
      change su2AdjointLM (1 : TauCeti.SU2) (p.Λ v) = p.Λ v
      rw [su2AdjointLM_apply, su2Adjoint_one]
  mul_smul g₁ g₂ p := by
    apply ContinuousHomogeneousSU2Pair.ext
    · apply ContinuousMonoidHom.ext; intro h
      change (g₁ * g₂) * p.μ h * (g₁ * g₂)⁻¹ = g₁ * (g₂ * p.μ h * g₂⁻¹) * g₁⁻¹
      simp [mul_assoc]
    · apply LinearMap.ext; intro v
      change su2AdjointLM (g₁ * g₂) (p.Λ v) = su2AdjointLM g₁ (su2AdjointLM g₂ (p.Λ v))
      rw [su2AdjointLM_apply, su2AdjointLM_apply, su2AdjointLM_apply, su2Adjoint_mul]

@[simp]
theorem smul_μ (g : TauCeti.SU2) (p : ContinuousHomogeneousSU2Pair H lam) (h : H) :
    (g • p).μ h = g * p.μ h * g⁻¹ := by rfl

@[simp]
theorem smul_Λ (g : TauCeti.SU2) (p : ContinuousHomogeneousSU2Pair H lam) (v : Fin 3 → ℝ) :
    (g • p).Λ v = TauCeti.SU2.adjointRepresentation g (p.Λ v) := by
  change su2AdjointLM g (p.Λ v) = _
  rw [su2AdjointLM_apply]

theorem pauli_symm_smul_Λ (g : TauCeti.SU2) (p : ContinuousHomogeneousSU2Pair H lam)
    (v : Fin 3 → ℝ) :
    TauCeti.SU2.pauliLieAlgebraEquiv.symm ((g • p).Λ v) =
      (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        TauCeti.SU2.pauliLieAlgebraEquiv.symm (p.Λ v) := by
  rw [smul_Λ, ← TauCeti.SU2.pauliLieAlgebraEquiv.apply_symm_apply (p.Λ v),
    TauCeti.SU2.adjointRepresentation_pauliLieAlgebraEquiv,
    TauCeti.SU2.pauliLieAlgebraEquiv.symm_apply_apply,
    TauCeti.SU2.pauliLieAlgebraEquiv.symm_apply_apply]

@[simp]
theorem su2VecToSo3MatCLE_smul_Λ (g : TauCeti.SU2) (p : ContinuousHomogeneousSU2Pair H lam) :
    su2VecToSo3MatCLE (g • p).Λ =
      (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) * su2VecToSo3MatCLE p.Λ :=
  su2VecToSo3MatCLE_adjoint g p.Λ

instance continuous_smul_continuousHomogeneousSU2Pair :
    ContinuousSMul TauCeti.SU2 (ContinuousHomogeneousSU2Pair H lam) where
  continuous_smul := by
    rw [isInducing_toProd.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · let conjCont : TauCeti.SU2 → ContinuousMonoidHom TauCeti.SU2 TauCeti.SU2 := fun g ↦
        { toFun := fun s ↦ g * s * g⁻¹
          map_one' := by simp
          map_mul' := fun s₁ s₂ ↦ by simp [mul_assoc]
          continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const }
      have hconj : Continuous conjCont := by
        apply ContinuousMonoidHom.continuous_of_continuous_uncurry
        exact (continuous_fst.mul continuous_snd).mul
          ((continuous_inv (G := TauCeti.SU2)).comp continuous_fst)
      have hcomp : Continuous (fun q : TauCeti.SU2 × ContinuousHomogeneousSU2Pair H lam ↦
          (conjCont q.1).comp q.2.μ) :=
        ContinuousMonoidHom.continuous_comp.comp
          ((continuous_mu.comp continuous_snd).prodMk (hconj.comp continuous_fst))
      have heq : (fun q : TauCeti.SU2 × ContinuousHomogeneousSU2Pair H lam ↦ (q.1 • q.2).μ) =
          (fun q ↦ (conjCont q.1).comp q.2.μ) :=
        funext fun ⟨g, p⟩ ↦ ContinuousMonoidHom.ext fun _ ↦ rfl
      exact heq ▸ hcomp
    · have hso3 : Continuous (fun g : TauCeti.SU2 ↦
          (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ)) :=
        continuous_subtype_val.comp TauCeti.SU2.continuous_toSO3
      have hmul : Continuous (fun q : TauCeti.SU2 × ContinuousHomogeneousSU2Pair H lam ↦
          (TauCeti.SU2.toSO3 q.1 : Matrix (Fin 3) (Fin 3) ℝ) * su2VecToSo3MatCLE q.2.Λ) :=
        (hso3.comp continuous_fst).mul
          ((continuous_su2VecToSo3MatCLE_Λ (H := H) (lam := lam)).comp continuous_snd)
      simpa only [toProd, su2VecToSo3MatCLE_smul_Λ] using hmul

section Su2Topology

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

theorem continuous_eval_Λ (v : Fin 3 → ℝ) :
    Continuous (fun p : ContinuousHomogeneousSU2Pair H lam ↦ p.Λ v) := by
  have h1 : Continuous (fun p : ContinuousHomogeneousSU2Pair H lam ↦
      TauCeti.SU2.pauliLieAlgebraEquiv.symm (p.Λ v)) := by
    simpa only [← su2VecToSo3MatCLE_mulVec] using
      (Continuous.matrix_mulVec
        (continuous_su2VecToSo3MatCLE_Λ (H := H) (lam := lam)) continuous_const)
  exact ((LinearMap.continuous_of_finiteDimensional
    (TauCeti.SU2.pauliLieAlgebraEquiv : (Fin 3 → ℝ) →ₗ[ℝ] su2LieAlgebra)).comp h1).congr
    fun p ↦ TauCeti.SU2.pauliLieAlgebraEquiv.apply_symm_apply (p.Λ v)

end Su2Topology

end ContinuousHomogeneousSU2Pair

/-- Topological moduli space `ℳ` of continuous homogeneous `SU(2)` connections associated to
`lam`, carrying the quotient topology from `ContinuousHomogeneousSU2Pair H lam`. -/
abbrev ContinuousHomogeneousSU2Moduli (H : Type*) [Group H] [TopologicalSpace H]
    (lam : H →* Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Type _ :=
  MulAction.orbitRel.Quotient TauCeti.SU2 (ContinuousHomogeneousSU2Pair H lam)

/-- Continuity criterion for invariant maps out of `ContinuousHomogeneousSU2Moduli H lam`. -/
theorem continuous_quotient_lift_continuousHomogeneousSU2Moduli {H : Type*} [Group H]
    [TopologicalSpace H] {lam : H →* Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {Z : Type*} [TopologicalSpace Z]
    (φ : ContinuousHomogeneousSU2Pair H lam → Z)
    (hφ_inv : ∀ (g : TauCeti.SU2) (p : ContinuousHomogeneousSU2Pair H lam), φ (g • p) = φ p)
    (hφ_cont : Continuous φ) :
    Continuous (Quotient.lift
      (s := MulAction.orbitRel TauCeti.SU2 (ContinuousHomogeneousSU2Pair H lam))
      φ (fun _ q h ↦ by obtain ⟨g, hg⟩ := h; exact hg ▸ hφ_inv g q)) :=
  hφ_cont.quotient_lift (fun _ q h ↦ by obtain ⟨g, hg⟩ := h; exact hg ▸ hφ_inv g q)

end DimensionThreeModuli

end Papers.arxiv_2507_06104
