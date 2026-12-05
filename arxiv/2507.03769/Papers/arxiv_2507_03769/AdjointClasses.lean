module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov,
   "Representations of the group of two-diagonal triangular matrices", arXiv:2507.03769,
   https://arxiv.org/abs/2507.03769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_2507_03769.OrderedPartitions
public import Papers.arxiv_2507_03769.TwoDiagonalGroup

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Adjoint Classes, Dimension Recurrences, M-Classes, and Containers

This module formalizes the geometry, invariants, and enumeration of adjoint orbits ("classes") of
`TD_n(K) = G_n` on its Lie algebra `𝔤_n`, their correspondence with group conjugacy classes, and
the theory of `M`-classes, involutions, containers `C(I)`, and stabilizers `\mathrm{Stab}(I)`,
proved under standard Lean axioms.

## Main declarations (in namespace `Papers.arxiv_2507_03769`)

- **Adjoint classes, conjugacy classes, and intrinsic affine dimension**: `adjointClassSetoid`,
  `AdjointClass`, `mkAdjointClass`, `classCarrier`, `classACoord`, `adjointClassEquivConjClasses`,
  `classCarrierEquivConjCarrier`, `affineSpan_classCarrier`, `adjointClassDim`, `card_classCarrier`.
- **Invariants and classification**: `adjZeroSet`, `isoZeroSet`, `bInvariantSet`,
  `bInvariantCount`, `adjZero_bInvariant_eq`, `zeroString_bInvariant_eq`,
  `isolatedZero_bInvariant_eq`, `mkAdjointClass_lieElem_eq_iff`, `classCarrier_of_forall_ne_zero`,
  `adjointClassDim_of_forall_ne_zero`, `adjointClassDim_eq`, `supportAdjointClassesEquiv`,
  `card_adjointClasses_with_support`.
- **Dimension counts and recurrence**: `classCount`, `classCountHeavy`, `classCountLight`,
  `classCount_eq_add`, `classCountLight_zero`, `classCountHeavy_zero`, `classCountLight_three_zero`,
  `classCountHeavy_three_zero`, `classCountLight_three_one`, `classCountHeavy_three_one`,
  `classCountLight_three_two`, `classCountHeavy_three_two`, `classCountLight_rec`,
  `classCountHeavy_rec_split`, `classCountHeavy_rec`, `theorem_3_1_light_disproof`,
  `theorem_3_1_heavy_disproof`.
- **`M`-classes, involutions, containers, and stabilizers**: `mSet`,
  `mSet_eq_involutions_of_charTwo`, `involutions_eq_singleton_one_of_two_ne_zero`,
  `involutions_eq_singleton_one_of_ringChar_ne_two`, `IsMClass`, `MClass`,
  `mClassEquivSparseAdjointClass`, `container`, `mSet_eq_biUnion_container`, `containerStabilizer`,
  `instNormalContainerStabilizer`, `centralizer_eq_containerStabilizer`,
  `mem_commutator_containerStabilizer_iff`, `card_containers`, `card_containerStabilizer`,
  `card_conjClass_of_subset_container`, `bInvariantCount_eq_card_sparsePlus_sub_one`,
  `prop_3_3_iv_disproof`, `prop_3_3_iv_concrete_disproof`, `containerClassesEquiv`,
  `card_containerClasses`.

## Source correspondence (`twodiagonal5new.tex`)
- `arXiv:2507.03769v1`, Section 3.1 (lines 446–467): adjoint classes, `b`-invariants, dimension.
- Section 3.2 (lines 468–598): heavy/light counts `d_n(k)`, `d_n^•(k)`, `d_n^∘(k)`, Theorem 3.1.
- Section 3.3 (lines 599–648) & Sections 5.1–5.2 (lines 1162–1172): `M`-classes, involutions,
  containers `C(I)`, normal stabilizer `\mathrm{Stab}(I)`, commutator subgroup, Proposition 3.3.
## Formalization Notes
- **Section 3.2, Theorem 3.1 (`twodiagonal5new.tex`, lines 548–550)**: In `arXiv:2507.03769v1`, the
  recurrence omits `q` and `q - 1` from `(q - 1)^m q^ℓ`. For `3 ≤ n` and `1 ≤ k`,
  `d_n^∘(k) = d_{n-1}^•(k - 1) + q d_{n-1}^∘(k)` (`classCountLight_rec`,
  `theorem_3_1_light_disproof`) and `d_n^•(k) = (q - 1) d_{n-1}^•(k - 1) + q (q - 1) d_{n-2}(k - 1)`
  (`classCountHeavy_rec`, `theorem_3_1_heavy_disproof`). (Minor slips on lines 472, 546, 597.)
- **Section 3.3.2, Proposition 3.3(iv) (`twodiagonal5new.tex`, line 633)**: Part (iv) prints
  `|I^+| + 1`, whereas lines 645–647 derive `|I^+| - 1`
  (`bInvariantCount_eq_card_sparsePlus_sub_one`, `prop_3_3_iv_disproof`).
-/
public section
open scoped commutatorElement
namespace Papers.arxiv_2507_03769
/-! ### 1. Adjoint Classes, Conjugacy Classes, and Intrinsic Affine Structure -/
/-- Equivalence relation on `TwoDiagonalLieAlgebra n K` given by the adjoint action of `TD_n(K)`. -/
def adjointClassSetoid (n : ℕ) (K : Type*) [CommRing K] : Setoid (TwoDiagonalLieAlgebra n K) where
  r A₁ A₂ := ∃ g : TwoDiagonalGroup n K, adjointRep n K g A₁ = A₂
  iseqv :=
    { refl := fun A ↦ ⟨1, by simp⟩
      symm := fun {A₁ _} ⟨g, hg⟩ ↦ ⟨g⁻¹, by
        rw [← hg]; change (adjointRep n K g⁻¹ * adjointRep n K g) A₁ = A₁
        rw [← map_mul, inv_mul_cancel, map_one]; rfl⟩
      trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₂ * g₁, by rw [← h₂, ← h₁, map_mul]; rfl⟩ }
/-- Orbit quotient `𝔤_n / G_n` of adjoint classes of `TwoDiagonalLieAlgebra n K`. -/
@[expose] def AdjointClass (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  Quotient (adjointClassSetoid n K)
/-- Unfolding lemma for the relation of `adjointClassSetoid`. -/
theorem adjointClassSetoid_rel_iff {n : ℕ} {K : Type*} [CommRing K]
    {A₁ A₂ : TwoDiagonalLieAlgebra n K} : (adjointClassSetoid n K).r A₁ A₂ ↔
      ∃ g : TwoDiagonalGroup n K, adjointRep n K g A₁ = A₂ := by rfl
/-- Canonical quotient map `𝔤_n → AdjointClass n K`. -/
def mkAdjointClass {n : ℕ} {K : Type*} [CommRing K] (A : TwoDiagonalLieAlgebra n K) :
    AdjointClass n K := Quotient.mk (adjointClassSetoid n K) A
/-- Unfolding identity for `mkAdjointClass`. -/
theorem mkAdjointClass_def {n : ℕ} {K : Type*} [CommRing K] (A : TwoDiagonalLieAlgebra n K) :
    mkAdjointClass A = Quotient.mk (adjointClassSetoid n K) A := by rfl
/-- Default element of `AdjointClass n K` given by `mkAdjointClass 0`. -/
instance instInhabitedAdjointClass (n : ℕ) (K : Type*) [CommRing K] :
    Inhabited (AdjointClass n K) := ⟨mkAdjointClass 0⟩
/-- `mkAdjointClass` is surjective. -/
theorem mkAdjointClass_surjective (n : ℕ) (K : Type*) [CommRing K] :
    Function.Surjective (mkAdjointClass (n := n) (K := K)) := Quotient.mk_surjective
/-- Finiteness of `AdjointClass n K` over a finite commutative ring `K`. -/
instance instFiniteAdjointClass (n : ℕ) (K : Type*) [CommRing K] [Finite K] :
    Finite (AdjointClass n K) :=
  have : Finite (TwoDiagonalLieAlgebra n K) := Finite.of_equiv _ (lieElemEquiv n K).toEquiv
  Finite.of_surjective _ (mkAdjointClass_surjective n K)
section Basic
variable {n : ℕ} {K : Type*} [CommRing K]
/-- Two Lie algebra elements determine the same `AdjointClass` iff they are `TD_n(K)`-conjugate. -/
@[simp, grind =] theorem mkAdjointClass_eq_iff {A₁ A₂ : TwoDiagonalLieAlgebra n K} :
    mkAdjointClass A₁ = mkAdjointClass A₂ ↔
      ∃ g : TwoDiagonalGroup n K, adjointRep n K g A₁ = A₂ := Quotient.eq
/-- Subset of `TwoDiagonalLieAlgebra n K` consisting of elements belonging to `c`. -/
def classCarrier (c : AdjointClass n K) : Set (TwoDiagonalLieAlgebra n K) :=
  {A | mkAdjointClass A = c}
/-- Unfolding identity for `classCarrier`. -/
theorem classCarrier_def (c : AdjointClass n K) :
    classCarrier c = {A | mkAdjointClass A = c} := by rfl
/-- Membership characterization for `classCarrier`. -/
@[simp, grind =] theorem mem_classCarrier_iff {c : AdjointClass n K}
    {A : TwoDiagonalLieAlgebra n K} : A ∈ classCarrier c ↔ mkAdjointClass A = c := by
  simp [classCarrier]
/-- Every Lie algebra element belongs to `classCarrier (mkAdjointClass A)`. -/
theorem self_mem_classCarrier_mkAdjointClass (A : TwoDiagonalLieAlgebra n K) :
    A ∈ classCarrier (mkAdjointClass A) := by simp
/-- Every adjoint class carrier is nonempty. -/
theorem classCarrier_nonempty (c : AdjointClass n K) : (classCarrier c).Nonempty := by
  obtain ⟨A, rfl⟩ := mkAdjointClass_surjective n K c; exact ⟨A, rfl⟩
/-- `classCarrier` is injective. -/
theorem classCarrier_injective : Function.Injective (classCarrier (n := n) (K := K)) :=
  fun c₁ c₂ h ↦ by
    obtain ⟨A, hA⟩ := classCarrier_nonempty c₁
    have hA₂ : A ∈ classCarrier c₂ := h ▸ hA; exact hA.symm.trans hA₂
/-- The `a`-coordinate vector `Fin n → K` well-defined on `AdjointClass n K`. -/
def classACoord (c : AdjointClass n K) : Fin n → K :=
  Quotient.lift (s := adjointClassSetoid n K) (fun A ↦ aCoord A)
    (fun _ _ h ↦ by rcases h with ⟨g, hg⟩; rw [← hg, aCoord_adjointRep]) c
/-- Unfolding identity for `classACoord`. -/
theorem classACoord_def (c : AdjointClass n K) : classACoord c = Quotient.lift (s :=
    adjointClassSetoid n K) (fun A ↦ aCoord A) (fun _ _ h ↦ by rcases h with ⟨g, hg⟩; rw [← hg,
    aCoord_adjointRep]) c := by rfl
/-- Evaluating `classACoord` on `mkAdjointClass A` yields `aCoord A`. -/
@[simp] theorem classACoord_mkAdjointClass (A : TwoDiagonalLieAlgebra n K) :
    classACoord (mkAdjointClass A) = aCoord A := by rfl
/-- Any element `A ∈ classCarrier c` has `aCoord A = classACoord c`. -/
theorem aCoord_eq_classACoord {c : AdjointClass n K} {A : TwoDiagonalLieAlgebra n K}
    (hA : A ∈ classCarrier c) : aCoord A = classACoord c := by
  rw [← mem_classCarrier_iff.mp hA, classACoord_mkAdjointClass]
end Basic
/-- Coordinate-preserving bijection `lieElem a b ↦ elem a b` from `𝔤_n` to `TD_n(K)`. -/
noncomputable def lieToGroupEquiv (n : ℕ) (K : Type*) [CommRing K] :
    TwoDiagonalLieAlgebra n K ≃ TwoDiagonalGroup n K :=
  (lieElemEquiv n K).toEquiv.symm.trans (elemEquiv n K)
/-- Unfolding identity for `lieToGroupEquiv`. -/
theorem lieToGroupEquiv_def (n : ℕ) (K : Type*) [CommRing K] :
    lieToGroupEquiv n K = (lieElemEquiv n K).toEquiv.symm.trans (elemEquiv n K) := by rfl
section ConjugacyBridge1
variable {n : ℕ} {K : Type*} [CommRing K]
@[simp] theorem lieToGroupEquiv_apply (A : TwoDiagonalLieAlgebra n K) :
    lieToGroupEquiv n K A = elem (aCoord A) (bCoord A) := by simp [lieToGroupEquiv]
theorem lieToGroupEquiv_lieElem (a : Fin n → K) (b : Fin (n - 1) → K) :
    lieToGroupEquiv n K (lieElem a b) = elem a b := by simp
@[simp] theorem lieToGroupEquiv_symm_apply (g : TwoDiagonalGroup n K) :
    (lieToGroupEquiv n K).symm g = lieElem (alphaCoord g) (betaCoord g) := by simp [lieToGroupEquiv]
/-- `lieToGroupEquiv` intertwines `adjointRep` with group conjugation `g * · * g⁻¹`. -/
theorem conj_lieToGroupEquiv (g : TwoDiagonalGroup n K) (A : TwoDiagonalLieAlgebra n K) :
    g * lieToGroupEquiv n K A * g⁻¹ = lieToGroupEquiv n K (adjointRep n K g A) := by
  conv_lhs => rw [← elem_alphaCoord_betaCoord g, ← lieElem_aCoord_bCoord A]
  conv_rhs => rw [← elem_alphaCoord_betaCoord g, ← lieElem_aCoord_bCoord A]
  rw [lieToGroupEquiv_lieElem, adjointRep_elem_lieElem, lieToGroupEquiv_lieElem]
  conv_lhs => arg 1; arg 1; rw [← inv_inv (elem (alphaCoord g) (betaCoord g))]
  rw [elem_inv, elem_conj_elem]; refine TwoDiagonalGroup.ext (by simp) (funext fun _ ↦ ?_)
  simp only [betaCoord_elem, Pi.neg_apply]; ring
private lemma adjointRel_iff_isConj (A₁ A₂ : TwoDiagonalLieAlgebra n K) :
    (adjointClassSetoid n K).r A₁ A₂ ↔
      IsConj (lieToGroupEquiv n K A₁) (lieToGroupEquiv n K A₂) := by
  rw [adjointClassSetoid_rel_iff, isConj_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, by rw [conj_lieToGroupEquiv, hg]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g, (lieToGroupEquiv n K).injective (by rw [← conj_lieToGroupEquiv, hg])⟩⟩
end ConjugacyBridge1
/-- Canonical bijection between `AdjointClass n K` and `ConjClasses (TwoDiagonalGroup n K)`
  induced by `lieElem a b ↦ elem a b`. -/
noncomputable def adjointClassEquivConjClasses (n : ℕ) (K : Type*) [CommRing K] :
    AdjointClass n K ≃ ConjClasses (TwoDiagonalGroup n K) where
  toFun := Quotient.lift (s := adjointClassSetoid n K)
    (fun A ↦ ConjClasses.mk (lieToGroupEquiv n K A))
    fun A₁ A₂ h ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr ((adjointRel_iff_isConj A₁ A₂).mp h)
  invFun := Quotient.lift (s := IsConj.setoid (TwoDiagonalGroup n K))
    (fun g ↦ mkAdjointClass ((lieToGroupEquiv n K).symm g))
    fun g₁ g₂ h ↦ mkAdjointClass_eq_iff.mpr <| (adjointRel_iff_isConj _ _).mpr <| by
      have hc : IsConj g₁ g₂ := h; simpa using hc
  left_inv c := by
    induction c using Quotient.inductionOn with | _ A =>
    change mkAdjointClass ((lieToGroupEquiv n K).symm (lieToGroupEquiv n K A)) = mkAdjointClass A
    simp
  right_inv c := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    change ConjClasses.mk (lieToGroupEquiv n K ((lieToGroupEquiv n K).symm g)) = ConjClasses.mk g
    simp
section ConjugacyBridge2
variable {n : ℕ} {K : Type*} [CommRing K]
/-- Unfolding evaluation of `adjointClassEquivConjClasses` on `mkAdjointClass A`. -/
@[simp] theorem adjointClassEquivConjClasses_mkAdjointClass (A : TwoDiagonalLieAlgebra n K) :
    adjointClassEquivConjClasses n K (mkAdjointClass A) =
      ConjClasses.mk (lieToGroupEquiv n K A) := by rfl
/-- Evaluation of `(adjointClassEquivConjClasses n K).symm` on `ConjClasses.mk g`. -/
@[simp] theorem adjointClassEquivConjClasses_symm_mk (g : TwoDiagonalGroup n K) :
    (adjointClassEquivConjClasses n K).symm (ConjClasses.mk g) =
      mkAdjointClass ((lieToGroupEquiv n K).symm g) := by rfl
/-- Canonical carrier bijection `classCarrier c ≃ (adjointClassEquivConjClasses n K c).carrier`. -/
noncomputable def classCarrierEquivConjCarrier (c : AdjointClass n K) :
    classCarrier c ≃ (adjointClassEquivConjClasses n K c).carrier where
  toFun x := ⟨lieToGroupEquiv n K x.1, by
    rw [ConjClasses.mem_carrier_iff_mk_eq, ← adjointClassEquivConjClasses_mkAdjointClass, x.2]⟩
  invFun y := ⟨(lieToGroupEquiv n K).symm y.1, (adjointClassEquivConjClasses n K).injective <| by
    rw [adjointClassEquivConjClasses_mkAdjointClass, Equiv.apply_symm_apply,
      ConjClasses.mem_carrier_iff_mk_eq.mp y.2]⟩
  left_inv _ := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (Equiv.apply_symm_apply _ _)
/-- `adjointClassEquivConjClasses` preserves carrier cardinalities. -/
theorem card_classCarrier_eq_card_conjClass (c : AdjointClass n K) :
    Nat.card (classCarrier c) = Nat.card (adjointClassEquivConjClasses n K c).carrier :=
  Nat.card_congr (classCarrierEquivConjCarrier c)
end ConjugacyBridge2
section AffineStructure
variable {n : ℕ} {K : Type*} [CommRing K]
private def adjointShiftMap (a : Fin n → K) : (Fin n → K) →ₗ[K] (Fin (n - 1) → K) where
  toFun α j :=
    α ⟨j.1, by omega⟩ * a ⟨j.1 + 1, by omega⟩ - α ⟨j.1 + 1, by omega⟩ * a ⟨j.1, by omega⟩
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
private def zeroALieLinear : (Fin (n - 1) → K) →ₗ[K] TwoDiagonalLieAlgebra n K where
  toFun b := lieElem 0 b
  map_add' _ _ := by rw [← lieElem_add, add_zero]
  map_smul' _ _ := by simp [← lieElem_smul]
private lemma zeroALieLinear_injective : Function.Injective (zeroALieLinear (n := n) (K := K)) :=
  fun _ _ h ↦ by simpa [zeroALieLinear] using congrArg bCoord h
private def adjointDirMap (a : Fin n → K) : (Fin n → K) →ₗ[K] TwoDiagonalLieAlgebra n K :=
  zeroALieLinear.comp (adjointShiftMap a)
private lemma classCarrier_eq_mk' (A₀ : TwoDiagonalLieAlgebra n K) :
    classCarrier (mkAdjointClass A₀) =
      (AffineSubspace.mk' A₀ (LinearMap.range (adjointDirMap (aCoord A₀))) :
        Set (TwoDiagonalLieAlgebra n K)) := by
  ext A; simp only [mem_classCarrier_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    LinearMap.mem_range]; rw [eq_comm, mkAdjointClass_eq_iff]; constructor
  · rintro ⟨g, rfl⟩; refine ⟨alphaCoord g, ?_⟩
    conv_rhs => rw [← elem_alphaCoord_betaCoord g, ← lieElem_aCoord_bCoord A₀]
    rw [adjointRep_elem_lieElem]
    refine TwoDiagonalLieAlgebra.ext (by simp [adjointDirMap, zeroALieLinear]) (funext fun _ ↦ ?_)
    simp only [map_sub, bCoord_lieElem, adjointDirMap, LinearMap.comp_apply, zeroALieLinear,
      LinearMap.coe_mk, AddHom.coe_mk, adjointShiftMap, Pi.sub_apply]; ring
  · rintro ⟨α, hα⟩; refine ⟨elem α 0, ?_⟩; rw [eq_add_of_sub_eq hα.symm]
    conv_lhs => rw [← lieElem_aCoord_bCoord A₀, adjointRep_elem_lieElem]
    refine TwoDiagonalLieAlgebra.ext (by simp [adjointDirMap, zeroALieLinear]) (funext fun _ ↦ ?_)
    simp only [map_add, bCoord_lieElem, adjointDirMap, LinearMap.comp_apply,
      zeroALieLinear, LinearMap.coe_mk, AddHom.coe_mk, adjointShiftMap, Pi.add_apply]; ring
/-- Every adjoint class in `𝔤_n` is an affine subspace, so its `affineSpan` equals itself. -/
@[simp] theorem affineSpan_classCarrier (c : AdjointClass n K) :
    (affineSpan K (classCarrier c) : Set (TwoDiagonalLieAlgebra n K)) = classCarrier c := by
  obtain ⟨A₀, rfl⟩ := mkAdjointClass_surjective n K c
  rw [classCarrier_eq_mk', (AffineSubspace.gi K _ _).l_u_eq]
private lemma direction_affineSpan_classCarrier (c : AdjointClass n K) :
    (affineSpan K (classCarrier c)).direction =
      LinearMap.range (adjointDirMap (classACoord c)) := by
  obtain ⟨A₀, rfl⟩ := mkAdjointClass_surjective n K c
  have hsp : affineSpan K (classCarrier (mkAdjointClass A₀)) =
      AffineSubspace.mk' A₀ (LinearMap.range (adjointDirMap (aCoord A₀))) := by
    rw [classCarrier_eq_mk', (AffineSubspace.gi K _ _).l_u_eq]
  rw [hsp, AffineSubspace.direction_mk', classACoord_mkAdjointClass]
private noncomputable def directionEquivRangeShift (c : AdjointClass n K) :
    (affineSpan K (classCarrier c)).direction ≃ₗ[K]
      LinearMap.range (adjointShiftMap (classACoord c)) :=
  (LinearEquiv.ofEq (R := K) _ _ (direction_affineSpan_classCarrier c)).trans
    ((LinearEquiv.ofEq (R := K) _ _
      (LinearMap.range_comp (adjointShiftMap (classACoord c)) zeroALieLinear)).trans
      (Submodule.equivMapOfInjective zeroALieLinear zeroALieLinear_injective _).symm)
end AffineStructure
/-- Intrinsic geometric dimension of an adjoint class `c : AdjointClass n K` over a field `K`. -/
noncomputable def adjointClassDim {n : ℕ} {K : Type*} [Field K] (c : AdjointClass n K) : ℕ :=
    Module.finrank K (affineSpan K (classCarrier c)).direction
/-- Unfolding identity for `adjointClassDim`. -/
theorem adjointClassDim_def {n : ℕ} {K : Type*} [Field K] (c : AdjointClass n K) : adjointClassDim c
    = Module.finrank K (affineSpan K (classCarrier c)).direction := by rfl
private lemma adjointClassDim_eq_finrank_rangeShift {n : ℕ} {K : Type*} [Field K] (c : AdjointClass
    n K) : adjointClassDim c = Module.finrank K (LinearMap.range (adjointShiftMap (classACoord c)))
    := (directionEquivRangeShift c).finrank_eq
/-- Over a finite field `K`, the cardinality of `classCarrier c` is `|K| ^ adjointClassDim c`. -/
theorem card_classCarrier {n : ℕ} {K : Type*} [Field K] [Fintype K] (c : AdjointClass n K) :
    Nat.card (classCarrier c) = Fintype.card K ^ adjointClassDim c := by
  obtain ⟨A₀, hA₀⟩ := classCarrier_nonempty c; let s := affineSpan K (classCarrier c)
  have hA₀s : A₀ ∈ s := by rw [← AffineSubspace.mem_coe, affineSpan_classCarrier]; exact hA₀
  let e : s.direction ≃ classCarrier c :=
    ⟨fun v ↦ ⟨v.1 + A₀, by rw [← affineSpan_classCarrier (K := K)]
                           exact AffineSubspace.vadd_mem_of_mem_direction v.2 hA₀s⟩,
      fun x ↦ ⟨x.1 - A₀, AffineSubspace.vsub_mem_direction
        (by rw [← AffineSubspace.mem_coe, affineSpan_classCarrier]; exact x.2) hA₀s⟩,
      fun v ↦ Subtype.ext (add_sub_cancel_right v.1 A₀),
      fun x ↦ Subtype.ext (sub_add_cancel x.1 A₀)⟩
  have : Fintype (TwoDiagonalLieAlgebra n K) := Fintype.ofEquiv _ (lieElemEquiv n K).toEquiv
  have : Finite s.direction := Subtype.finite
  let _ : Fintype s.direction := Fintype.ofFinite s.direction
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K),
    adjointClassDim_def]

/-! ### 2. Combinatorial `b`-Invariants, Classification, and Dimension Formula -/
section CombinatorialInvariants
variable {n : ℕ}
/-- Adjacent zero positions `j : Fin (n - 1)` where neither `j` nor `j + 1` lies in `S`. -/
def adjZeroSet (S : Finset (Fin n)) : Finset (Fin (n - 1)) := Finset.univ.filter fun j ↦ (⟨j.1, by
    omega⟩ : Fin n) ∉ S ∧ (⟨j.1 + 1, by omega⟩ : Fin n) ∉ S
/-- Unfolding identity for `adjZeroSet`. -/
theorem adjZeroSet_def (S : Finset (Fin n)) : adjZeroSet S = Finset.univ.filter fun j ↦ (⟨j.1, by
    omega⟩ : Fin n) ∉ S ∧ (⟨j.1 + 1, by omega⟩ : Fin n) ∉ S := by rfl
/-- Membership characterization for `adjZeroSet`. -/
@[simp, grind =] theorem mem_adjZeroSet_iff {S : Finset (Fin n)} {j : Fin (n - 1)} : j ∈ adjZeroSet
    S ↔ (⟨j.1, by omega⟩ : Fin n) ∉ S ∧ (⟨j.1 + 1, by omega⟩ : Fin n) ∉ S := by simp [adjZeroSet]
/-- Interior isolated zero positions `j : Fin (n - 1)` (`0 < j.1`, `j ± 1 ∈ S`, `j ∉ S`). -/
def isoZeroSet (S : Finset (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun j ↦ ∃ _ : 0 < j.1, (⟨j.1 - 1, by omega⟩ : Fin n) ∈ S ∧
    (⟨j.1, by omega⟩ : Fin n) ∉ S ∧ (⟨j.1 + 1, by omega⟩ : Fin n) ∈ S
/-- Unfolding identity for `isoZeroSet`. -/
theorem isoZeroSet_def (S : Finset (Fin n)) : isoZeroSet S = Finset.univ.filter fun j ↦ ∃ _ : 0 <
    j.1, (⟨j.1 - 1, by omega⟩ : Fin n) ∈ S ∧ (⟨j.1, by omega⟩ : Fin n) ∉ S ∧ (⟨j.1 + 1, by omega⟩ :
    Fin n) ∈ S := by rfl
/-- Membership characterization for `isoZeroSet`. -/
@[simp, grind =] theorem mem_isoZeroSet_iff {S : Finset (Fin n)} {j : Fin (n - 1)} :
    j ∈ isoZeroSet S ↔ ∃ _ : 0 < j.1, (⟨j.1 - 1, by omega⟩ : Fin n) ∈ S ∧
      (⟨j.1, by omega⟩ : Fin n) ∉ S ∧ (⟨j.1 + 1, by omega⟩ : Fin n) ∈ S := by simp [isoZeroSet]
/-- `adjZeroSet S` and `isoZeroSet S` are disjoint subsets of `Fin (n - 1)`. -/
theorem disjoint_adjZeroSet_isoZeroSet (S : Finset (Fin n)) : Disjoint (adjZeroSet S) (isoZeroSet S)
    := by
  rw [Finset.disjoint_left]; intro _ ha hi
  rcases mem_isoZeroSet_iff.mp hi with ⟨_, _, _, hs⟩; exact (mem_adjZeroSet_iff.mp ha).2 hs
/-- Combined index set of `b`-invariants in `Fin (n - 1)` attached to the nonzero support `S`. -/
def bInvariantSet (S : Finset (Fin n)) : Finset (Fin (n - 1)) := adjZeroSet S ∪ isoZeroSet S
/-- Unfolding identity for `bInvariantSet`. -/
theorem bInvariantSet_def (S : Finset (Fin n)) : bInvariantSet S = adjZeroSet S ∪ isoZeroSet S := by
  rfl
/-- Number `ℓ` of `b`-invariants attached to a heavy-dot support `S : Finset (Fin n)`. -/
def bInvariantCount (S : Finset (Fin n)) : ℕ := (adjZeroSet S).card + (isoZeroSet S).card
/-- Unfolding identity for `bInvariantCount`. -/
theorem bInvariantCount_def (S : Finset (Fin n)) : bInvariantCount S = (adjZeroSet S).card +
    (isoZeroSet S).card := by rfl
/-- `bInvariantCount S` equals the cardinality of `bInvariantSet S`. -/
@[simp] theorem card_bInvariantSet_eq_bInvariantCount (S : Finset (Fin n)) : (bInvariantSet S).card
    = bInvariantCount S := Finset.card_union_of_disjoint (disjoint_adjZeroSet_isoZeroSet S)
/-- For every `S : Finset (Fin n)`, `bInvariantCount S ≤ n - 1`. -/
theorem bInvariantCount_le_sub_one (S : Finset (Fin n)) : bInvariantCount S ≤ n - 1 := by
  rw [← card_bInvariantSet_eq_bInvariantCount]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n - 1))
/-- When all positions are nonzero (`S = Finset.univ`), there are zero `b`-invariants. -/
@[simp] theorem bInvariantCount_univ (n : ℕ) : bInvariantCount (Finset.univ : Finset (Fin n)) = 0 :=
  by simp [bInvariantCount, adjZeroSet, isoZeroSet]
/-- When all positions are zero (`S = ∅`), all `n - 1` `b`-coordinates are invariants. -/
@[simp] theorem bInvariantCount_empty (n : ℕ) : bInvariantCount (∅ : Finset (Fin n)) = n - 1 := by
  have hadj : adjZeroSet (∅ : Finset (Fin n)) = Finset.univ := by ext; simp
  have hiso : isoZeroSet (∅ : Finset (Fin n)) = ∅ := by ext; simp
  rw [bInvariantCount, hadj, hiso, Finset.card_univ, Fintype.card_fin, Finset.card_empty, add_zero]
end CombinatorialInvariants
/-- Adjacent-zero `b`-invariant: if `a_j = 0` and `a_{j+1} = 0`, then `b_j` is constant on `c`. -/
theorem adjZero_bInvariant_eq {n : ℕ} {K : Type*} [CommRing K] {a a' : Fin n → K} {b b' : Fin (n -
    1) → K} (h : mkAdjointClass (lieElem a b) = mkAdjointClass (lieElem a' b')) (j : Fin (n - 1))
    (hj0 : a ⟨j.1, by omega⟩ = 0) (hj1 : a ⟨j.1 + 1, by omega⟩ = 0) : b j = b' j := by
  obtain ⟨g, hg⟩ := mkAdjointClass_eq_iff.mp h
  rw [← elem_alphaCoord_betaCoord g, adjointRep_elem_lieElem] at hg
  simpa [hj0, hj1] using congrFun (congrArg bCoord hg) j
/-- String-of-zeros `b`-invariants for a zero string `{a_s, ..., a_{s+m-1}}` of length `2 ≤ m`. -/
theorem zeroString_bInvariant_eq {n s m : ℕ} {K : Type*} [CommRing K] {a a' : Fin n → K} {b b' : Fin
    (n - 1) → K} (hm : 2 ≤ m) (hsm : s + m ≤ n) (hz : ∀ r : Fin m, a ⟨s + r.1, by omega⟩ = 0) (h :
    mkAdjointClass (lieElem a b) = mkAdjointClass (lieElem a' b')) (t : Fin (m - 1)) : b ⟨s + t.1,
    by omega⟩ = b' ⟨s + t.1, by omega⟩ :=
  adjZero_bInvariant_eq h ⟨s + t.1, by omega⟩ (hz ⟨t.1, by omega⟩)
    (by simpa [Nat.add_assoc] using hz ⟨t.1 + 1, by omega⟩)
/-- Isolated-zero `b`-invariant: if `0 < i < n - 1` and `a_i = 0`, `b_{i-1} a_{i+1} + b_i a_{i-1}`
  is constant on the adjoint class of `lieElem a b`. -/
theorem isolatedZero_bInvariant_eq {n : ℕ} {K : Type*} [CommRing K] {a a' : Fin n → K} {b b' : Fin
    (n - 1) → K} (h : mkAdjointClass (lieElem a b) = mkAdjointClass (lieElem a' b')) (i : Fin n)
    (hi0 : 0 < i.1) (hin : i.1 + 1 < n) (hai : a i = 0) : b ⟨i.1 - 1, by omega⟩ * a ⟨i.1 + 1, hin⟩ +
    b ⟨i.1, by omega⟩ * a ⟨i.1 - 1, by omega⟩ = b' ⟨i.1 - 1, by omega⟩ * a ⟨i.1 + 1, hin⟩ + b' ⟨i.1,
    by omega⟩ * a ⟨i.1 - 1, by omega⟩ := by
  obtain ⟨g, hg⟩ := mkAdjointClass_eq_iff.mp h
  rw [← elem_alphaCoord_betaCoord g, adjointRep_elem_lieElem] at hg
  have hb1 := congrFun (congrArg bCoord hg) ⟨i.1 - 1, by omega⟩
  have hb2 := congrFun (congrArg bCoord hg) ⟨i.1, by omega⟩; simp only [bCoord_lieElem] at hb1 hb2
  have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  have hi_eq2 : (⟨(⟨i.1, by omega⟩ : Fin (n - 1)).1, by omega⟩ : Fin n) = i := Fin.ext rfl
  have hi_eq3 : (⟨(⟨i.1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) = ⟨i.1 + 1, hin⟩ :=
    Fin.ext rfl
  rw [hi_eq, hai] at hb1; rw [hi_eq2, hai, hi_eq3] at hb2; rw [← hb1, ← hb2]; ring
section FieldInvariants
variable {n : ℕ} {K : Type*} [Field K]
private lemma mem_bInvariantSet_notMem_support {S : Finset (Fin n)} {j : Fin (n - 1)} (hj : j ∈
    bInvariantSet S) : (⟨j.1, by omega⟩ : Fin n) ∉ S := by
  rcases Finset.mem_union.mp hj with hadj | hiso; · exact (mem_adjZeroSet_iff.mp hadj).1
  · rcases mem_isoZeroSet_iff.mp hiso with ⟨_, _, hj0, _⟩; exact hj0
private def bInvariantLinearOn (S : Finset (Fin n)) (a : Fin n → K) : (Fin (n - 1) → K) →ₗ[K]
    (bInvariantSet S → K) where
  toFun b j := if _ : 0 < j.1.1 ∧ (⟨j.1.1 + 1, by omega⟩ : Fin n) ∈ S then
      b ⟨j.1.1 - 1, by omega⟩ * a ⟨j.1.1 + 1, by omega⟩ + b j.1 * a ⟨j.1.1 - 1, by omega⟩
    else b j.1
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
private noncomputable def bInvariantSectionOn (S : Finset (Fin n)) (a : Fin n → K) : (bInvariantSet
    S → K) →ₗ[K] (Fin (n - 1) → K) where
  toFun w k := if hk : k ∈ bInvariantSet S then
      if _ : 0 < k.1 ∧ (⟨k.1 + 1, by omega⟩ : Fin n) ∈ S then
        w ⟨k, hk⟩ * (a ⟨k.1 - 1, by omega⟩)⁻¹ else w ⟨k, hk⟩
    else 0
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
private lemma bInvariantLinearOn_section {S : Finset (Fin n)} {a : Fin n → K} (hS : ∀ i : Fin n, i ∈
    S ↔ a i ≠ 0) (w : bInvariantSet S → K) : bInvariantLinearOn S a (bInvariantSectionOn S a w) = w
    := by
  ext ⟨j, hj⟩; dsimp only [bInvariantLinearOn, bInvariantSectionOn, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h0 : 0 < j.1 ∧ (⟨j.1 + 1, by omega⟩ : Fin n) ∈ S
  · rcases mem_isoZeroSet_iff.mp ((Finset.mem_union.mp hj).resolve_left
      fun ha ↦ (mem_adjZeroSet_iff.mp ha).2 h0.2) with ⟨_, hp, _, _⟩
    simp [h0, hj, show (⟨j.1 - 1, by omega⟩ : Fin (n - 1)) ∉ bInvariantSet S from
      fun hm ↦ mem_bInvariantSet_notMem_support hm hp, mul_assoc, inv_mul_cancel₀ ((hS _).mp hp)]
  · simp [h0, hj]
private lemma bInvariantLinearOn_surjective {S : Finset (Fin n)} {a : Fin n → K} (hS : ∀ i : Fin n,
    i ∈ S ↔ a i ≠ 0) : Function.Surjective (bInvariantLinearOn S a) :=
  fun w ↦ ⟨bInvariantSectionOn S a w, bInvariantLinearOn_section hS w⟩
private lemma bInvariantLinearOn_comp_shift {S : Finset (Fin n)} {a : Fin n → K} (hS : ∀ i : Fin n,
    i ∈ S ↔ a i ≠ 0) (α : Fin n → K) : bInvariantLinearOn S a (adjointShiftMap a α) = 0 := by
  ext ⟨j, hj⟩
  dsimp only [bInvariantLinearOn, adjointShiftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  have hj0 : a ⟨j.1, by omega⟩ = 0 :=
    not_not.mp (mt (hS _).mpr (mem_bInvariantSet_notMem_support hj))
  split_ifs with h0
  · rw [show (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = ⟨j.1, by omega⟩ from Fin.ext (by dsimp; omega),
      hj0]; ring
  · have hj_adj : j ∈ adjZeroSet S := (Finset.mem_union.mp hj).resolve_right fun hi ↦ by
      rcases mem_isoZeroSet_iff.mp hi with ⟨hpos, _, _, hsucc⟩; exact h0 ⟨hpos, hsucc⟩
    rw [hj0, not_not.mp (mt (hS _).mpr (mem_adjZeroSet_iff.mp hj_adj).2)]; ring
private lemma mem_ker_bInvariantLinearOn_iff {S : Finset (Fin n)} {a : Fin n → K} (hS : ∀ i : Fin n,
    i ∈ S ↔ a i ≠ 0) (v : Fin (n - 1) → K) : v ∈ LinearMap.ker (bInvariantLinearOn S a) ↔ (∀ j : Fin
    (n - 1), a ⟨j.1, by omega⟩ = 0 → a ⟨j.1 + 1, by omega⟩ = 0 → v j = 0) ∧ (∀ i : Fin n, ∀ _ : 0 <
    i.1, ∀ hn : i.1 + 1 < n, a ⟨i.1 - 1, by omega⟩ ≠ 0 → a i = 0 → a ⟨i.1 + 1, hn⟩ ≠ 0 → v ⟨i.1 - 1,
    by omega⟩ * a ⟨i.1 + 1, hn⟩ + v ⟨i.1, by omega⟩ * a ⟨i.1 - 1, by omega⟩ = 0) := by
  rw [LinearMap.mem_ker, funext_iff]; constructor
  · intro h; refine ⟨fun j hj0 hj1 ↦ ?_, fun i hi0 hin hapred hai hasucc ↦ ?_⟩
    · have hn0 : (⟨j.1, by omega⟩ : Fin n) ∉ S := fun hm ↦ (hS _).mp hm hj0
      have hn1 : (⟨j.1 + 1, by omega⟩ : Fin n) ∉ S := fun hm ↦ (hS _).mp hm hj1
      simpa [bInvariantLinearOn, show ¬ (0 < j.1 ∧ (⟨j.1 + 1, by omega⟩ : Fin n) ∈ S)
        from fun hc ↦ hn1 hc.2] using
        h ⟨j, Finset.mem_union_left _ (mem_adjZeroSet_iff.mpr ⟨hn0, hn1⟩)⟩
    · let j : Fin (n - 1) := ⟨i.1, by omega⟩
      have hzS : (⟨j.1, by omega⟩ : Fin n) ∉ S := fun hm ↦ (hS _).mp hm (by simpa [j] using hai)
      have hsS : (⟨j.1 + 1, by omega⟩ : Fin n) ∈ S := (hS _).mpr hasucc
      have hj_eval := h ⟨j, Finset.mem_union_right _
        (mem_isoZeroSet_iff.mpr ⟨hi0, (hS _).mpr hapred, hzS, hsS⟩)⟩
      dsimp only [bInvariantLinearOn, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj_eval
      split_ifs at hj_eval with hc; · exact hj_eval
      · exact absurd ⟨hi0, hsS⟩ hc
  · rintro ⟨hadj, hiso⟩ ⟨j, hj⟩; have hjlt : j.1 < n - 1 := j.2
    dsimp only [bInvariantLinearOn, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with h0
    · rcases mem_isoZeroSet_iff.mp ((Finset.mem_union.mp hj).resolve_left
        fun ha ↦ (mem_adjZeroSet_iff.mp ha).2 h0.2) with ⟨hpos, hpred, hj0, hsucc⟩
      exact hiso ⟨j.1, by omega⟩ hpos (by dsimp; omega) ((hS _).mp hpred)
        (not_not.mp (mt (hS _).mpr hj0)) ((hS _).mp hsucc)
    · rcases mem_adjZeroSet_iff.mp ((Finset.mem_union.mp hj).resolve_right fun hi ↦ by
        rcases mem_isoZeroSet_iff.mp hi with ⟨hpos, _, _, hsucc⟩; exact h0 ⟨hpos, hsucc⟩)
        with ⟨hj0, hj1⟩
      exact hadj j (not_not.mp (mt (hS _).mpr hj0)) (not_not.mp (mt (hS _).mpr hj1))
end FieldInvariants
private lemma exists_shift_of_invariants :
    ∀ (n : ℕ) {K : Type*} [Field K] (a : Fin n → K) (v : Fin (n - 1) → K),
      (∀ j : Fin (n - 1), a ⟨j.1, by omega⟩ = 0 → a ⟨j.1 + 1, by omega⟩ = 0 → v j = 0) →
      (∀ i : Fin n, ∀ _ : 0 < i.1, ∀ hn : i.1 + 1 < n,
        a ⟨i.1 - 1, by omega⟩ ≠ 0 → a i = 0 → a ⟨i.1 + 1, hn⟩ ≠ 0 →
        v ⟨i.1 - 1, by omega⟩ * a ⟨i.1 + 1, hn⟩ + v ⟨i.1, by omega⟩ * a ⟨i.1 - 1, by omega⟩ = 0) →
      ∃ α : Fin n → K, adjointShiftMap a α = v
  | 0, _, _, _, _, _, _ => ⟨0, funext fun j ↦ Fin.elim0 j⟩
  | 1, _, _, _, _, _, _ => ⟨0, funext fun j ↦ Fin.elim0 j⟩
  | m + 2, K, _, a, v, hadj, hiso => by
      let v₀ : Fin (m + 1) → K := v; let a' : Fin (m + 1) → K := fun i ↦ a i.succ
      let v' : Fin m → K := fun j ↦ v₀ j.succ
      have hiso' : ∀ i : Fin (m + 1), ∀ _ : 0 < i.1, ∀ hn : i.1 + 1 < m + 1,
          a' ⟨i.1 - 1, by omega⟩ ≠ 0 → a' i = 0 → a' ⟨i.1 + 1, hn⟩ ≠ 0 →
          v' ⟨i.1 - 1, by omega⟩ * a' ⟨i.1 + 1, hn⟩ +
            v' ⟨i.1, by omega⟩ * a' ⟨i.1 - 1, by omega⟩ = 0 := fun i hi0 hin hp hz hs ↦ by
        have := i.2
        have hp' : a ⟨(i.succ).1 - 1, by omega⟩ ≠ 0 := by
          rwa [show (⟨(i.succ).1 - 1, by omega⟩ : Fin (m + 2)) =
            (⟨i.1 - 1, by omega⟩ : Fin (m + 1)).succ from Fin.ext (by dsimp; omega)]
        have hstep := hiso i.succ (by dsimp; omega) (by dsimp; omega) hp' hz hs
        have hv1 : v ⟨(i.succ).1 - 1, by dsimp; omega⟩ = v' ⟨i.1 - 1, by omega⟩ := by
          change v₀ _ = v₀ _; congr 1; ext; dsimp; omega
        have ha_p : a ⟨(i.succ).1 - 1, by dsimp; omega⟩ = a' ⟨i.1 - 1, by omega⟩ := by
          change a _ = a _; congr 1; ext; dsimp; omega
        rwa [hv1, ha_p] at hstep
      obtain ⟨α', hα'⟩ := exists_shift_of_invariants (m + 1) a' v'
        (fun j h0 h1 ↦ hadj j.succ h0 h1) hiso'
      have htail : ∀ α₀ : K, ∀ k : Fin m,
          adjointShiftMap a (Fin.cons α₀ α') k.succ = v₀ k.succ := fun α₀ k ↦ by
        have := k.2; have hk := congrFun hα' k
        have hc1 : (Fin.cons α₀ α' : Fin (m + 2) → K) ⟨(k.succ).1, by dsimp; omega⟩ =
            α' ⟨k.1, by omega⟩ := rfl
        have hc2 : (Fin.cons α₀ α' : Fin (m + 2) → K) ⟨(k.succ).1 + 1, by dsimp; omega⟩ =
            α' ⟨k.1 + 1, by omega⟩ := rfl
        dsimp only [adjointShiftMap, LinearMap.coe_mk, AddHom.coe_mk] at hk ⊢
        rw [hc1, hc2]; exact hk
      change ∃ α : Fin (m + 2) → K, adjointShiftMap a α = v₀
      by_cases ha1 : a 1 ≠ 0
      · refine ⟨Fin.cons ((v₀ 0 + α' 0 * a 0) * (a 1)⁻¹) α', funext (Fin.cases ?_ (htail _))⟩
        change ((v₀ 0 + α' 0 * a 0) * (a 1)⁻¹) * a 1 - α' 0 * a 0 = v₀ 0
        rw [mul_assoc, inv_mul_cancel₀ ha1, mul_one, add_sub_cancel_right]
      · push Not at ha1; by_cases ha0 : a 0 = 0
        · refine ⟨Fin.cons 0 α', funext (Fin.cases ?_ (htail 0))⟩
          have hv0 : v₀ 0 = 0 := hadj (0 : Fin (m + 1)) ha0 ha1
          change (0 : K) * a 1 - α' 0 * a 0 = v₀ 0; rw [ha0, hv0]; ring
        · cases m with
          | zero =>
              refine ⟨Fin.cons 0 (fun _ ↦ -(v₀ 0 * (a 0)⁻¹)),
                funext (Fin.cases ?_ (fun k ↦ Fin.elim0 k))⟩
              change (0 : K) * a 1 - (-(v₀ 0 * (a 0)⁻¹)) * a 0 = v₀ 0
              rw [zero_mul, zero_sub, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
          | succ r =>
              let v₁ : Fin (r + 2) → K := v₀; change ∃ α : Fin (r + 3) → K, adjointShiftMap a α = v₁
              by_cases ha2 : a 2 = 0
              · let α'' : Fin (r + 2) → K := Fin.cons (-(v₁ 0 * (a 0)⁻¹)) (Fin.tail α')
                refine ⟨Fin.cons 0 α'', funext (Fin.cases ?_ (Fin.cases ?_ fun l ↦ ?_))⟩
                · change (0 : K) * a 1 - α'' 0 * a 0 = v₁ 0
                  rw [show α'' 0 = -(v₁ 0 * (a 0)⁻¹) from Fin.cons_zero _ _, zero_mul, zero_sub,
                    neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
                · have hk0 := congrFun hα' (0 : Fin (r + 1))
                  change α' 0 * a 2 - α' 1 * a 1 = v₁ 1 at hk0; rw [ha1, ha2] at hk0
                  change α'' 0 * a 2 - α'' 1 * a 1 = v₁ 1; rw [ha1, ha2, ← hk0]; ring
                · have hkl := congrFun hα' l.succ
                  dsimp only [adjointShiftMap, LinearMap.coe_mk, AddHom.coe_mk] at hkl ⊢
                  have hc1 : (Fin.cons 0 α'' : Fin (r + 3) → K)
                      ⟨((l.succ).succ).1, by dsimp; omega⟩ = α' ⟨(l.succ).1, by dsimp; omega⟩ := by
                    change α'' (⟨l.1, by omega⟩ : Fin (r + 1)).succ = _; simp [α'']; rfl
                  have hc2 : (Fin.cons 0 α'' : Fin (r + 3) → K)
                      ⟨((l.succ).succ).1 + 1, by dsimp; omega⟩ =
                      α' ⟨(l.succ).1 + 1, by dsimp; omega⟩ := by
                    change α'' (⟨l.1 + 1, by omega⟩ : Fin (r + 1)).succ = _; simp [α'']; rfl
                  rw [hc1, hc2]; exact hkl
              · have hiso1 := hiso (1 : Fin (r + 3)) (by simp) (by change 1 + 1 < r + 3; omega)
                  ha0 ha1 ha2
                have hk0 := congrFun hα' (0 : Fin (r + 1))
                change α' 0 * a 2 - α' 1 * a 1 = v₁ 1 at hk0; rw [ha1, mul_zero, sub_zero] at hk0
                change v₁ 0 * a 2 + v₁ 1 * a 0 = 0 at hiso1; rw [← hk0] at hiso1
                have hv0 : v₁ 0 + α' 0 * a 0 = 0 := (mul_eq_zero.mp
                  (by linear_combination hiso1 : (v₁ 0 + α' 0 * a 0) * a 2 = 0)).resolve_right ha2
                refine ⟨Fin.cons 0 α', funext (Fin.cases ?_ (htail 0))⟩
                change (0 : K) * a 1 - α' 0 * a 0 = v₁ 0; linear_combination -hv0
private lemma range_adjointShiftMap_eq_ker {n : ℕ} {K : Type*} [Field K] {S : Finset (Fin n)} {a :
    Fin n → K} (hS : ∀ i : Fin n, i ∈ S ↔ a i ≠ 0) : LinearMap.range (adjointShiftMap a) =
    LinearMap.ker (bInvariantLinearOn S a) :=
  le_antisymm
    (by rintro _ ⟨α, rfl⟩; exact LinearMap.mem_ker.mpr (bInvariantLinearOn_comp_shift hS α))
    fun v hv ↦ by
      rcases (mem_ker_bInvariantLinearOn_iff hS v).mp hv with ⟨hadj, hiso⟩
      exact LinearMap.mem_range.mpr (exists_shift_of_invariants n a v hadj hiso)
private lemma mkAdjointClass_lieElem_eq_of_sub_mem_ker {n : ℕ} {K : Type*} [Field K] {S : Finset
    (Fin n)} {a : Fin n → K} (hS : ∀ i : Fin n, i ∈ S ↔ a i ≠ 0) {b b' : Fin (n - 1) → K} (hv : b' -
    b ∈ LinearMap.ker (bInvariantLinearOn S a)) : mkAdjointClass (lieElem a b) = mkAdjointClass
    (lieElem a b') := by
  rw [← range_adjointShiftMap_eq_ker hS] at hv; rcases hv with ⟨α, hα⟩
  rw [mkAdjointClass_eq_iff]; refine ⟨elem α 0, ?_⟩; rw [adjointRep_elem_lieElem]
  refine TwoDiagonalLieAlgebra.ext (by simp) (funext fun j ↦ ?_); have hj := congrFun hα j
  change α ⟨j.1, by omega⟩ * a ⟨j.1 + 1, by omega⟩ -
    α ⟨j.1 + 1, by omega⟩ * a ⟨j.1, by omega⟩ = b' j - b j at hj
  simp only [bCoord_lieElem]; linear_combination hj

/-- Complete invariant characterization of adjoint classes over a field `K`: `lieElem a b` and
  `lieElem a' b'` lie in the same class iff `a = a'` and all `b`-invariants agree. -/
theorem mkAdjointClass_lieElem_eq_iff {n : ℕ} {K : Type*} [Field K] {a a' : Fin n → K} {b b' : Fin
    (n - 1) → K} : mkAdjointClass (lieElem a b) = mkAdjointClass (lieElem a' b') ↔ a = a' ∧ (∀ j :
    Fin (n - 1), a ⟨j.1, by omega⟩ = 0 → a ⟨j.1 + 1, by omega⟩ = 0 → b j = b' j) ∧ (∀ i : Fin n, ∀ _
    : 0 < i.1, ∀ hn : i.1 + 1 < n, a ⟨i.1 - 1, by omega⟩ ≠ 0 → a i = 0 → a ⟨i.1 + 1, hn⟩ ≠ 0 → b
    ⟨i.1 - 1, by omega⟩ * a ⟨i.1 + 1, hn⟩ + b ⟨i.1, by omega⟩ * a ⟨i.1 - 1, by omega⟩ = b' ⟨i.1 - 1,
    by omega⟩ * a ⟨i.1 + 1, hn⟩ + b' ⟨i.1, by omega⟩ * a ⟨i.1 - 1, by omega⟩) := by
  classical
  refine ⟨fun h ↦ ⟨by simpa using congrArg classACoord h,
      fun j hj0 hj1 ↦ adjZero_bInvariant_eq h j hj0 hj1,
      fun i hi0 hin _ hai _ ↦ isolatedZero_bInvariant_eq h i hi0 hin hai⟩, ?_⟩
  rintro ⟨rfl, hadj, hiso⟩
  have hS : ∀ i : Fin n, i ∈ Finset.univ.filter (a · ≠ 0) ↔ a i ≠ 0 := fun i ↦ by simp
  refine mkAdjointClass_lieElem_eq_of_sub_mem_ker hS ((mem_ker_bInvariantLinearOn_iff hS _).mpr
    ⟨fun j hj0 hj1 ↦ sub_eq_zero.mpr (hadj j hj0 hj1).symm, fun i hi0 hin hp hz hs ↦ ?_⟩)
  simp only [Pi.sub_apply]; linear_combination -(hiso i hi0 hin hp hz hs)
/-- When all entries of `a` are nonzero over `K`, `classCarrier (mkAdjointClass (lieElem a b))` is
  `{A | aCoord A = a}`. -/
theorem classCarrier_of_forall_ne_zero {n : ℕ} {K : Type*} [Field K] {a : Fin n → K} (ha : ∀ i : Fin
    n, a i ≠ 0) (b : Fin (n - 1) → K) : classCarrier (mkAdjointClass (lieElem a b)) = {A | aCoord A
    = a} := by
  ext A; rw [mem_classCarrier_iff, Set.mem_ofPred, ← lieElem_aCoord_bCoord A,
    mkAdjointClass_lieElem_eq_iff]; simp only [aCoord_lieElem]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hj0 _ ↦ absurd (h ▸ hj0) (ha _),
    fun i _ _ _ hai _ ↦ absurd (h ▸ hai) (ha i)⟩⟩
/-- For `1 ≤ n` over a field `K`, `adjointClassDim c = (n - 1) - bInvariantCount S`. -/
theorem adjointClassDim_eq {n : ℕ} {K : Type*} [Field K] [DecidableEq K] (hn : 1 ≤ n) (c :
    AdjointClass n K) : adjointClassDim c = (n - 1) - bInvariantCount (Finset.univ.filter fun i ↦
    classACoord c i ≠ 0) := by
  let a := classACoord c; let S := Finset.univ.filter fun i : Fin n ↦ a i ≠ 0
  have hS : ∀ i : Fin n, i ∈ S ↔ a i ≠ 0 := fun i ↦ by simp [S]
  rw [adjointClassDim_eq_finrank_rangeShift, range_adjointShiftMap_eq_ker hS]
  have hrk := LinearMap.finrank_range_add_finrank_ker (bInvariantLinearOn S a)
  rw [LinearMap.range_eq_top.mpr (bInvariantLinearOn_surjective hS), finrank_top,
    Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe,
    card_bInvariantSet_eq_bInvariantCount] at hrk
  change Module.finrank K (LinearMap.ker (bInvariantLinearOn S a)) = (n - 1) - bInvariantCount S
  omega
/-- For `1 ≤ n` over `K`, any class with all `a`-coordinates nonzero has dimension `n - 1`. -/
theorem adjointClassDim_of_forall_ne_zero {n : ℕ} {K : Type*} [Field K] (hn : 1 ≤ n) {c :
    AdjointClass n K} (ha : ∀ i : Fin n, classACoord c i ≠ 0) : adjointClassDim c = n - 1 := by
  classical
  rw [adjointClassDim_eq hn, show (Finset.univ.filter fun i : Fin n ↦ classACoord c i ≠ 0) =
    Finset.univ by ext i; simp [ha i], bInvariantCount_univ, Nat.sub_zero]
section SupportParameterization
private def vecFromUnits {n : ℕ} {K : Type*} [Field K] (S : Finset (Fin n))
    (u : S → Kˣ) (i : Fin n) : K := if hi : i ∈ S then (u ⟨i, hi⟩ : K) else 0
private lemma mem_iff_vecFromUnits_ne_zero {n : ℕ} {K : Type*} [Field K] (S : Finset (Fin n)) (u : S
    → Kˣ) (i : Fin n) : i ∈ S ↔ vecFromUnits S u i ≠ 0 := by
  dsimp [vecFromUnits]; by_cases hi : i ∈ S <;> simp [hi, Units.ne_zero]
private lemma vecFromUnits_extract {n : ℕ} {K : Type*} [Field K] {S : Finset (Fin n)} {a : Fin n →
    K} (hS : ∀ i : Fin n, i ∈ S ↔ a i ≠ 0) : vecFromUnits S (fun i ↦ Units.mk0 (a i.1) ((hS i.1).mp
    i.2)) = a := by
  ext i; dsimp [vecFromUnits]
  by_cases hi : i ∈ S; · simp [hi]
  · simp [hi, not_not.mp (mt (hS i).mpr hi)]
private noncomputable def supportClassesPredEquiv {n : ℕ} (K : Type*) [Field K] (S : Finset (Fin n))
    : {c : AdjointClass n K // ∀ i : Fin n, i ∈ S ↔ classACoord c i ≠ 0} ≃ (S → Kˣ) × (Fin
    (bInvariantCount S) → K) := by
  classical
  let eFin : bInvariantSet S ≃ Fin (bInvariantCount S) :=
    (bInvariantSet S).equivFin.trans (finCongr (card_bInvariantSet_eq_bInvariantCount S))
  let liftW : AdjointClass n K → (bInvariantSet S → K) :=
    Quotient.lift (s := adjointClassSetoid n K)
      (fun A ↦ if _ : ∀ i : Fin n, i ∈ S ↔ aCoord A i ≠ 0 then
        bInvariantLinearOn S (aCoord A) (bCoord A) else 0)
      (fun A₁ _ hrel ↦ by
        rcases hrel with ⟨g, hg⟩; subst hg; rw [aCoord_adjointRep]; split_ifs with hA
        · have hsh : bCoord (adjointRep n K g A₁) =
              bCoord A₁ + adjointShiftMap (aCoord A₁) (alphaCoord g) := by
            conv_lhs => rw [← elem_alphaCoord_betaCoord g, ← lieElem_aCoord_bCoord A₁,
              adjointRep_elem_lieElem]
            ext k; simp only [bCoord_lieElem, Pi.add_apply, adjointShiftMap, LinearMap.coe_mk,
              AddHom.coe_mk]; ring
          rw [hsh, map_add, bInvariantLinearOn_comp_shift hA, add_zero]
        · rfl)
  refine
    { toFun := fun ⟨c, hc⟩ ↦
        (fun i ↦ Units.mk0 (classACoord c i.1) ((hc i.1).mp i.2), liftW c ∘ eFin.symm)
      invFun := fun ⟨u, w⟩ ↦ ⟨mkAdjointClass (lieElem (vecFromUnits S u)
          (bInvariantSectionOn S (vecFromUnits S u) (w ∘ eFin))),
        fun i ↦ by simpa using mem_iff_vecFromUnits_ne_zero S u i⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        obtain ⟨A, rfl⟩ := mkAdjointClass_surjective n K c; apply Subtype.ext
        have hc' : ∀ i : Fin n, i ∈ S ↔ aCoord A i ≠ 0 := hc
        have hlw : liftW (mkAdjointClass A) = bInvariantLinearOn S (aCoord A) (bCoord A) := by
          change (if _ : ∀ i : Fin n, i ∈ S ↔ aCoord A i ≠ 0 then _ else 0) = _; split_ifs; rfl
        have hcomp : (liftW (mkAdjointClass A) ∘ eFin.symm) ∘ eFin =
            bInvariantLinearOn S (aCoord A) (bCoord A) := by ext j; simp [hlw]
        change mkAdjointClass (lieElem (vecFromUnits S fun i ↦ Units.mk0 (aCoord A i.1) _)
          (bInvariantSectionOn S (vecFromUnits S fun i ↦ Units.mk0 (aCoord A i.1) _)
            ((liftW (mkAdjointClass A) ∘ eFin.symm) ∘ eFin))) = mkAdjointClass A
        rw [hcomp, vecFromUnits_extract hc']; conv_rhs => rw [← lieElem_aCoord_bCoord A]
        exact mkAdjointClass_lieElem_eq_of_sub_mem_ker hc'
          (by rw [LinearMap.mem_ker, map_sub, bInvariantLinearOn_section hc', sub_self])
      right_inv := fun ⟨u, w⟩ ↦ Prod.ext (by ext ⟨i, hi⟩; simp [vecFromUnits, hi]) (by
        ext r; have hSu := mem_iff_vecFromUnits_ne_zero S u
        have hlw : liftW (mkAdjointClass (lieElem (vecFromUnits S u)
            (bInvariantSectionOn S (vecFromUnits S u) (w ∘ eFin)))) = w ∘ eFin := by
          change (if _ : ∀ i : Fin n, i ∈ S ↔ aCoord (lieElem _ _) i ≠ 0 then _ else 0) = _
          rw [aCoord_lieElem, bCoord_lieElem]; split_ifs; exact bInvariantLinearOn_section hSu _
        simp [hlw]) }
/-- Parameterization of adjoint classes with heavy-dot support `S` by `(S → Kˣ) × K^ℓ`. -/
noncomputable def supportAdjointClassesEquiv {n : ℕ} (K : Type*) [Field K] [DecidableEq K] (S :
    Finset (Fin n)) : {c : AdjointClass n K // (Finset.univ.filter fun i ↦ classACoord c i ≠ 0) = S}
    ≃ (S → Kˣ) × (Fin (bInvariantCount S) → K) :=
  (Equiv.subtypeEquivRight fun _ ↦ by
    simp [Finset.ext_iff, iff_comm]).trans (supportClassesPredEquiv K S)
/-- Over `Fq`, a heavy-dot support `S` contributes `(q - 1)^|S| q^(bInvariantCount S)` classes. -/
theorem card_adjointClasses_with_support {n : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq
    Fq] (S : Finset (Fin n)) : Nat.card {c : AdjointClass n Fq // (Finset.univ.filter fun i ↦
    classACoord c i ≠ 0) = S} = (Fintype.card Fq - 1) ^ S.card * Fintype.card Fq ^ bInvariantCount S
    := by
  rw [Nat.card_congr (supportAdjointClassesEquiv Fq S), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_units,
    Fintype.card_coe, Fintype.card_fin]
end SupportParameterization
/-! ### 3. Class Counts by Dimension, `n = 3` Table, and Recurrence -/

/-- Number `d_n(k)` of adjoint classes in `AdjointClass n Fq` of intrinsic dimension `k`. -/
noncomputable def classCount (n : ℕ) (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) : ℕ :=
  @Fintype.card {c : AdjointClass n Fq // adjointClassDim c = k} (Fintype.ofFinite _)
/-- Unfolding identity for `classCount`. -/
theorem classCount_def (n : ℕ) (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) : classCount n Fq k =
    Nat.card {c : AdjointClass n Fq // adjointClassDim c = k} :=
  @Nat.card_eq_fintype_card _ (Fintype.ofFinite _) |>.symm
/-- Number `d_n^•(k)` of heavy-initial adjoint classes (`classACoord c 0 ≠ 0`) of dimension `k`. -/
noncomputable def classCountHeavy (n : ℕ) (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) : ℕ :=
  @Fintype.card {c : AdjointClass n Fq // adjointClassDim c = k ∧
    ∃ h : 0 < n, classACoord c ⟨0, h⟩ ≠ 0} (Fintype.ofFinite _)
/-- Unfolding identity for `classCountHeavy`. -/
theorem classCountHeavy_def (n : ℕ) (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) : classCountHeavy n
    Fq k = Nat.card {c : AdjointClass n Fq // adjointClassDim c = k ∧ ∃ h : 0 < n, classACoord c ⟨0,
    h⟩ ≠ 0} :=
  @Nat.card_eq_fintype_card _ (Fintype.ofFinite _) |>.symm
/-- Number `d_n^∘(k)` of light-initial adjoint classes (`classACoord c 0 = 0`) of dimension `k`. -/
noncomputable def classCountLight (n : ℕ) (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) : ℕ :=
  @Fintype.card {c : AdjointClass n Fq // adjointClassDim c = k ∧
    ∀ h : 0 < n, classACoord c ⟨0, h⟩ = 0} (Fintype.ofFinite _)
/-- Unfolding identity for `classCountLight`. -/
theorem classCountLight_def (n : ℕ) (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) : classCountLight n
    Fq k = Nat.card {c : AdjointClass n Fq // adjointClassDim c = k ∧ ∀ h : 0 < n, classACoord c ⟨0,
    h⟩ = 0} :=
  @Nat.card_eq_fintype_card _ (Fintype.ofFinite _) |>.symm
/-- Partition of `d_n(k)` into heavy-initial and light-initial class counts. -/
theorem classCount_eq_add (n : ℕ) (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) : classCount n Fq k =
    classCountHeavy n Fq k + classCountLight n Fq k := by
  classical
  let P : {c : AdjointClass n Fq // adjointClassDim c = k} → Prop :=
    fun x ↦ ∃ h : 0 < n, classACoord x.1 ⟨0, h⟩ ≠ 0
  let e1 : {x : {c : AdjointClass n Fq // adjointClassDim c = k} // P x} ≃
      {c : AdjointClass n Fq // adjointClassDim c = k ∧ ∃ h : 0 < n, classACoord c ⟨0, h⟩ ≠ 0} :=
    ⟨fun ⟨⟨c, hc⟩, hp⟩ ↦ ⟨c, hc, hp⟩, fun ⟨c, hc, hp⟩ ↦ ⟨⟨c, hc⟩, hp⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  let e2 : {x : {c : AdjointClass n Fq // adjointClassDim c = k} // ¬ P x} ≃
      {c : AdjointClass n Fq // adjointClassDim c = k ∧ ∀ h : 0 < n, classACoord c ⟨0, h⟩ = 0} :=
    ⟨fun ⟨⟨c, hc⟩, hp⟩ ↦ ⟨c, hc, by simpa [P] using hp⟩,
      fun ⟨c, hc, hp⟩ ↦ ⟨⟨c, hc⟩, by simpa [P] using hp⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  rw [classCount_def, ← Nat.card_congr (Equiv.sumCompl P), Nat.card_sum,
    Nat.card_congr e1, Nat.card_congr e2, classCountHeavy_def, classCountLight_def]
section RecurrenceHelpers
private def dotWeight {n : ℕ} (q : ℕ) (S : Finset (Fin n)) : ℕ := (q - 1) ^ S.card * q ^
    bInvariantCount S
private lemma card_classes_of_support_pred {n : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq
    Fq] (P : Finset (Fin n) → Prop) [DecidablePred P] : Nat.card {c : AdjointClass n Fq // P
    (Finset.univ.filter fun i ↦ classACoord c i ≠ 0)} = ∑ S ∈ Finset.univ.filter P, dotWeight
    (Fintype.card Fq) S := by
  let supOf (c : AdjointClass n Fq) : Finset (Fin n) := Finset.univ.filter (classACoord c · ≠ 0)
  let e : {c : AdjointClass n Fq // P (supOf c)} ≃
      Σ S : Finset.univ.filter P, {c : AdjointClass n Fq // supOf c = S.1} :=
    ⟨fun ⟨c, hc⟩ ↦ ⟨⟨supOf c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩, ⟨c, rfl⟩⟩,
      fun ⟨⟨_, hS⟩, ⟨c, hc⟩⟩ ↦ ⟨c, hc.symm ▸ (Finset.mem_filter.mp hS).2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> simp_all⟩
  let _ : Fintype (AdjointClass n Fq) := Fintype.ofFinite _
  have hfib : ∀ S : Finset.univ.filter P,
      Fintype.card {c : AdjointClass n Fq // supOf c = S.1} = dotWeight (Fintype.card Fq) S.1 :=
    fun S ↦ by rw [← Nat.card_eq_fintype_card]; exact card_adjointClasses_with_support Fq S.1
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]; simp_rw [hfib]
  exact Finset.sum_coe_sort (Finset.univ.filter P) (dotWeight (Fintype.card Fq))
private lemma classCount_succ_eq_sum {m : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) :
    classCount (m + 1) Fq k = ∑ S : Finset (Fin (m + 1)), if m - bInvariantCount S = k then
    dotWeight (Fintype.card Fq) S else 0 := by
  classical
  rw [classCount_def, ← Finset.sum_filter, ← card_classes_of_support_pred Fq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ by
    rw [adjointClassDim_eq (by omega : 1 ≤ m + 1)]; rfl)
private lemma classCountHeavy_succ_eq_sum {m : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) :
    classCountHeavy (m + 1) Fq k = ∑ S : Finset (Fin (m + 1)), if m - bInvariantCount S = k ∧ (0 :
    Fin (m + 1)) ∈ S then dotWeight (Fintype.card Fq) S else 0 := by
  classical
  rw [classCountHeavy_def, ← Finset.sum_filter, ← card_classes_of_support_pred Fq]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ ?_)
  rw [adjointClassDim_eq (by omega : 1 ≤ m + 1)]
  simp only [Nat.add_sub_cancel, Nat.zero_lt_succ, exists_true_left, Finset.mem_filter,
    Finset.mem_univ, true_and]; rfl
private lemma classCountLight_succ_eq_sum {m : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) :
    classCountLight (m + 1) Fq k = ∑ S : Finset (Fin (m + 1)), if m - bInvariantCount S = k ∧ (0 :
    Fin (m + 1)) ∉ S then dotWeight (Fintype.card Fq) S else 0 := by
  classical
  rw [classCountLight_def, ← Finset.sum_filter, ← card_classes_of_support_pred Fq]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ ?_)
  rw [adjointClassDim_eq (by omega : 1 ≤ m + 1)]
  simp only [Nat.add_sub_cancel, Nat.zero_lt_succ, forall_true_left, Finset.mem_filter,
    Finset.mem_univ, true_and, not_not]; rfl
private def consFinset {m : ℕ} (b : Bool) (T : Finset (Fin m)) : Finset (Fin (m + 1)) := if b then
    insert 0 (T.map (Fin.succEmb m)) else T.map (Fin.succEmb m)
private lemma zero_mem_consFinset {m : ℕ} (b : Bool) (T : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∈ consFinset b T ↔ b = true := by cases b <;> simp [consFinset]
private lemma succ_mem_consFinset {m : ℕ} (b : Bool) (T : Finset (Fin m)) (i : Fin m) :
    i.succ ∈ consFinset b T ↔ i ∈ T := by cases b <;> simp [consFinset, Fin.succ_ne_zero]
private lemma card_consFinset_false {m : ℕ} (T : Finset (Fin m)) :
    (consFinset false T).card = T.card := by simp [consFinset]
private lemma card_consFinset_true {m : ℕ} (T : Finset (Fin m)) :
    (consFinset true T).card = T.card + 1 := by simp [consFinset]
private def consFinsetEquiv (m : ℕ) : Bool × Finset (Fin m) ≃ Finset (Fin (m + 1)) where
  toFun p := consFinset p.1 p.2
  invFun S := (decide ((0 : Fin (m + 1)) ∈ S), Finset.univ.filter fun i : Fin m ↦ i.succ ∈ S)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp [zero_mem_consFinset])
    (by ext; simp [succ_mem_consFinset])
  right_inv S := by
    ext x; refine Fin.cases ?_ (fun i ↦ ?_) x <;>
      by_cases h0 : (0 : Fin (m + 1)) ∈ S <;> simp [h0, zero_mem_consFinset, succ_mem_consFinset]
private lemma sum_finset_succ {m : ℕ} (f : Finset (Fin (m + 1)) → ℕ) :
    (∑ S : Finset (Fin (m + 1)), f S) =
      (∑ T : Finset (Fin m), f (consFinset true T)) +
        (∑ T : Finset (Fin m), f (consFinset false T)) := by
  rw [← (consFinsetEquiv m).sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool]; rfl
private lemma sum_finset_one (f : Finset (Fin 1) → ℕ) :
    (∑ T : Finset (Fin 1), f T) = f ∅ + f {0} := by
  rw [show (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} by decide,
    Finset.sum_pair (by decide)]
private lemma mk_zero_mem_consFinset {m : ℕ} (b : Bool) (T : Finset (Fin m)) (h : 0 < m + 1) :
    (⟨0, h⟩ : Fin (m + 1)) ∈ consFinset b T ↔ b = true := zero_mem_consFinset b T
private lemma mk_succ_mem_consFinset {m : ℕ} (b : Bool) (T : Finset (Fin m)) (k : ℕ)
    (hk : k + 1 < m + 1) :
    (⟨k + 1, hk⟩ : Fin (m + 1)) ∈ consFinset b T ↔ (⟨k, by omega⟩ : Fin m) ∈ T :=
  succ_mem_consFinset b T ⟨k, by omega⟩
private lemma bInvariantCount_consFinset {r : ℕ} (b : Bool) (T : Finset (Fin (r + 1))) :
    bInvariantCount (consFinset b T) = bInvariantCount T +
      (if b = false ∧ (0 : Fin (r + 1)) ∉ T then 1 else 0) +
      (if ∃ _ : 0 < r, b = true ∧ (0 : Fin (r + 1)) ∉ T ∧
          (⟨1, by omega⟩ : Fin (r + 1)) ∈ T then 1 else 0) := by
  let S := consFinset b T
  have hadj : (adjZeroSet S).card =
      (if b = false ∧ (0 : Fin (r + 1)) ∉ T then 1 else 0) + (adjZeroSet T).card := by
    rw [adjZeroSet_def, adjZeroSet_def, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
      Finset.sum_filter, Finset.sum_filter]
    change (∑ x : Fin (r + 1), _) = _ + ∑ x : Fin r, _; rw [Fin.sum_univ_succ]; congr 1
    · dsimp only [S]
      simp only [Fin.val_zero, zero_add, mk_zero_mem_consFinset, mk_succ_mem_consFinset]
      cases b <;> by_cases hT : (0 : Fin (r + 1)) ∈ T <;> simp [hT]
    · refine Finset.sum_congr rfl fun _ _ ↦ ?_
      dsimp only [S]; simp only [Fin.val_succ, mk_succ_mem_consFinset]
  have hiso : (isoZeroSet S).card =
      (if ∃ _ : 0 < r, b = true ∧ (0 : Fin (r + 1)) ∉ T ∧
          (⟨1, by omega⟩ : Fin (r + 1)) ∈ T then 1 else 0) + (isoZeroSet T).card := by
    cases r with
    | zero =>
        have hS0 : isoZeroSet S = ∅ := by
          ext x; rw [mem_isoZeroSet_iff]; simp only [Finset.notMem_empty, iff_false]
          rintro ⟨h, _⟩; fin_cases x; exact Nat.lt_irrefl 0 h
        have hT0 : isoZeroSet T = ∅ := by ext x; exact Fin.elim0 x
        rw [hS0, hT0]; split_ifs with hc; · rcases hc with ⟨h, _⟩; exact absurd h (Nat.lt_irrefl 0)
        · rfl
    | succ s =>
        rw [isoZeroSet_def, isoZeroSet_def, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
          Finset.sum_filter, Finset.sum_filter]
        change (∑ x : Fin (s + 2), _) = _ + ∑ x : Fin (s + 1), _
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hz0 : (if ∃ _ : 0 < (0 : Fin (s + 2)).1,
            (⟨(0 : Fin (s + 2)).1 - 1, by omega⟩ : Fin (s + 3)) ∈ S ∧
            (⟨(0 : Fin (s + 2)).1, by omega⟩ : Fin (s + 3)) ∉ S ∧
            (⟨(0 : Fin (s + 2)).1 + 1, by omega⟩ : Fin (s + 3)) ∈ S then 1 else 0) = 0 := by simp
        have hzT0 : (if ∃ _ : 0 < (0 : Fin (s + 1)).1,
            (⟨(0 : Fin (s + 1)).1 - 1, by omega⟩ : Fin (s + 2)) ∈ T ∧
            (⟨(0 : Fin (s + 1)).1, by omega⟩ : Fin (s + 2)) ∉ T ∧
            (⟨(0 : Fin (s + 1)).1 + 1, by omega⟩ : Fin (s + 2)) ∈ T then 1 else 0) = 0 := by simp
        rw [hz0, zero_add, hzT0, zero_add]; congr 1
        · dsimp only [S]
          simp only [Nat.zero_lt_succ, exists_true_left, Fin.val_succ, Fin.val_zero, zero_add,
            Nat.sub_self, mk_zero_mem_consFinset, mk_succ_mem_consFinset]
          rfl
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [S]
          simp only [Fin.val_succ, Nat.zero_lt_succ, exists_true_left, add_tsub_cancel_right,
            mk_succ_mem_consFinset]
  rw [bInvariantCount_def, bInvariantCount_def, hadj, hiso]; omega
private lemma bInvariantCount_cons_false {r : ℕ} (T : Finset (Fin (r + 1))) : bInvariantCount
    (consFinset false T) = bInvariantCount T + if (0 : Fin (r + 1)) ∈ T then 0 else 1 := by
  rw [bInvariantCount_consFinset]; by_cases h0 : (0 : Fin (r + 1)) ∈ T <;> simp [h0]
private lemma bInvariantCount_cons_true_of_zero_mem {r : ℕ} {T : Finset (Fin (r + 1))} (h0 : (0 :
    Fin (r + 1)) ∈ T) : bInvariantCount (consFinset true T) = bInvariantCount T := by
  rw [bInvariantCount_consFinset]; simp [h0]
private lemma bInvariantCount_cons_true_cons_false {r : ℕ} (U : Finset (Fin (r + 1))) :
    bInvariantCount (consFinset true (consFinset false U)) = bInvariantCount U + 1 := by
  rw [bInvariantCount_consFinset, bInvariantCount_cons_false]
  have h0 : (0 : Fin (r + 2)) ∉ consFinset false U := by simp [zero_mem_consFinset]
  have h1 : (⟨1, by omega⟩ : Fin (r + 2)) ∈ consFinset false U ↔ (0 : Fin (r + 1)) ∈ U :=
    succ_mem_consFinset false U 0
  simp only [Nat.zero_lt_succ, exists_true_left, h0, not_false_eq_true, true_and, h1]
  by_cases hU : (0 : Fin (r + 1)) ∈ U <;> simp [hU]
end RecurrenceHelpers
/-- For `1 ≤ n` and `n - 1 < k`, `classCount n Fq k = 0`. -/
theorem classCount_eq_zero_of_gt {n k : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] (hn : 1 ≤ n) (hk : n
    - 1 < k) : classCount n Fq k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rw [classCount_succ_eq_sum]
  exact Finset.sum_eq_zero fun S _ ↦ by simp [show m - bInvariantCount S ≠ k by omega]
/-- For `1 ≤ n` and `n - 1 < k`, `classCountHeavy n Fq k = 0`. -/
theorem classCountHeavy_eq_zero_of_gt {n k : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] (hn : 1 ≤ n)
    (hk : n - 1 < k) : classCountHeavy n Fq k = 0 := by
  have := classCount_eq_add n Fq k; have := classCount_eq_zero_of_gt Fq hn hk; omega
/-- For `1 ≤ n` and `n - 1 < k`, `classCountLight n Fq k = 0`. -/
theorem classCountLight_eq_zero_of_gt {n k : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] (hn : 1 ≤ n)
    (hk : n - 1 < k) : classCountLight n Fq k = 0 := by
  have := classCount_eq_add n Fq k; have := classCount_eq_zero_of_gt Fq hn hk; omega
/-- Base value `d_1^∘(0) = 1`. -/
@[simp] theorem classCountLight_one_zero (Fq : Type*) [Field Fq] [Fintype Fq] : classCountLight 1 Fq
    0 = 1 := by rw [classCountLight_succ_eq_sum, sum_finset_one]; simp [dotWeight]
/-- Base value `d_1^•(0) = q - 1`. -/
@[simp] theorem classCountHeavy_one_zero (Fq : Type*) [Field Fq] [Fintype Fq] : classCountHeavy 1 Fq
    0 = Fintype.card Fq - 1 := by
  rw [classCountHeavy_succ_eq_sum, sum_finset_one]
  simp [dotWeight, show bInvariantCount ({0} : Finset (Fin 1)) = 0 by decide]
/-- Base value `d_1(0) = q`. -/
@[simp] theorem classCount_one_zero (Fq : Type*) [Field Fq] [Fintype Fq] : classCount 1 Fq 0 =
    Fintype.card Fq := by
  rw [classCount_eq_add, classCountHeavy_one_zero, classCountLight_one_zero]
  have := Fintype.one_lt_card (α := Fq); omega
/-- For `1 ≤ n`, `d_n^∘(0) = q ^ (n - 1)`. -/
theorem classCountLight_zero {n : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] (hn : 1 ≤ n) :
    classCountLight n Fq 0 = Fintype.card Fq ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; clear hn
  induction m with
  | zero => simp
  | succ r ih =>
      rw [classCountLight_succ_eq_sum, sum_finset_succ]
      have htrue : (∑ T : Finset (Fin (r + 1)),
          if (r + 1) - bInvariantCount (consFinset true T) = 0 ∧
            (0 : Fin (r + 2)) ∉ consFinset true T
          then dotWeight (Fintype.card Fq) (consFinset true T) else 0) = 0 := by
        simp [zero_mem_consFinset]
      rw [htrue, zero_add]
      have hfalse : (∑ T : Finset (Fin (r + 1)),
          if (r + 1) - bInvariantCount (consFinset false T) = 0 ∧
            (0 : Fin (r + 2)) ∉ consFinset false T
          then dotWeight (Fintype.card Fq) (consFinset false T) else 0) =
          Fintype.card Fq * classCountLight (r + 1) Fq 0 := by
        rw [classCountLight_succ_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
        have hle := bInvariantCount_le_sub_one T
        simp only [zero_mem_consFinset, Bool.false_eq_true, not_false_eq_true, and_true,
          bInvariantCount_cons_false]
        by_cases h0 : (0 : Fin (r + 1)) ∈ T
        · simp [h0, show r + 1 - bInvariantCount T ≠ 0 by omega]
        · simp only [h0, ↓reduceIte, not_false_eq_true, and_true,
            show r + 1 - (bInvariantCount T + 1) = 0 ↔ r - bInvariantCount T = 0 by omega]
          split_ifs
          · simp only [dotWeight, card_consFinset_false, bInvariantCount_cons_false, h0, ↓reduceIte,
              pow_succ]; ring
          · rfl
      rw [hfalse, ih, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ']
/-- For `2 ≤ n`, there are zero heavy-initial adjoint classes of dimension `0`: `d_n^•(0) = 0`. -/
theorem classCountHeavy_zero {n : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] (hn : 2 ≤ n) :
    classCountHeavy n Fq 0 = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  rw [classCountHeavy_succ_eq_sum, sum_finset_succ]
  have hf : (∑ T : Finset (Fin (r + 1)),
      if (r + 1) - bInvariantCount (consFinset false T) = 0 ∧ (0 : Fin (r + 2)) ∈ consFinset false T
      then dotWeight (Fintype.card Fq) (consFinset false T) else 0) = 0 := by
    simp [zero_mem_consFinset]
  rw [hf, add_zero]; refine Finset.sum_eq_zero fun T _ ↦ ?_
  by_cases h0T : (0 : Fin (r + 1)) ∈ T
  · have hle := bInvariantCount_le_sub_one T; rw [bInvariantCount_cons_true_of_zero_mem h0T]
    split_ifs with hc <;> [omega; rfl]
  · cases r with
    | zero =>
        have hTeq : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          fin_cases x; exact h0T hx
        subst hTeq; rw [show bInvariantCount (consFinset true (∅ : Finset (Fin 1))) = 0 by decide]
        simp
    | succ s =>
        obtain ⟨⟨b', U⟩, hTU⟩ := (consFinsetEquiv (s + 1)).surjective T
        change consFinset b' U = T at hTU; subst hTU
        have hb' : b' = false := by
          cases b'; · rfl
          · exact absurd ((zero_mem_consFinset true U).mpr rfl) h0T
        subst hb'; have hle := bInvariantCount_le_sub_one U
        rw [bInvariantCount_cons_true_cons_false]; split_ifs with hc <;> [omega; rfl]
/-- For `2 ≤ n`, `d_n(0) = q ^ (n - 1)`. -/
theorem classCount_zero {n : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] (hn : 2 ≤ n) : classCount n Fq
    0 = Fintype.card Fq ^ (n - 1) := by
  rw [classCount_eq_add, classCountHeavy_zero Fq hn, zero_add, classCountLight_zero Fq (by omega)]
/-- Repaired recurrence for light-initial adjoint class counts (`3 ≤ n`, `1 ≤ k`):
  `d_n^∘(k) = d_{n-1}^•(k - 1) + q * d_{n-1}^∘(k)`. -/
theorem classCountLight_rec {n k : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] (hn : 3 ≤ n) (hk : 1 ≤ k)
    : classCountLight n Fq k = classCountHeavy (n - 1) Fq (k - 1) + Fintype.card Fq *
    classCountLight (n - 1) Fq k := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  change classCountLight (r + 3) Fq k =
    classCountHeavy (r + 2) Fq (k - 1) + Fintype.card Fq * classCountLight (r + 2) Fq k
  rw [classCountLight_succ_eq_sum, classCountHeavy_succ_eq_sum, classCountLight_succ_eq_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, sum_finset_succ]
  have htrue : (∑ T : Finset (Fin (r + 2)),
      if (r + 2) - bInvariantCount (consFinset true T) = k ∧ (0 : Fin (r + 3)) ∉ consFinset true T
      then dotWeight (Fintype.card Fq) (consFinset true T) else 0) = 0 := by
    simp [zero_mem_consFinset]
  rw [htrue, zero_add]; refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hle := bInvariantCount_le_sub_one T
  simp only [zero_mem_consFinset, Bool.false_eq_true, not_false_eq_true, and_true]
  by_cases h0 : (0 : Fin (r + 2)) ∈ T
  · simp only [h0, and_true, not_true_eq_false, and_false, ↓reduceIte, add_zero,
      bInvariantCount_cons_false,
      show r + 2 - bInvariantCount T = k ↔ r + 1 - bInvariantCount T = k - 1 by omega]
    split_ifs <;> simp [dotWeight, card_consFinset_false, bInvariantCount_cons_false, h0]
  · simp only [h0, and_false, ↓reduceIte, zero_add, not_false_eq_true, and_true,
      bInvariantCount_cons_false,
      show r + 2 - (bInvariantCount T + 1) = k ↔ r + 1 - bInvariantCount T = k by omega]
    split_ifs
    · simp only [dotWeight, card_consFinset_false, bInvariantCount_cons_false, h0, ↓reduceIte,
        pow_succ]; ring
    · rfl
/-- Repaired recurrence for heavy-initial adjoint class counts (`3 ≤ n`, `1 ≤ k`):
  `d_n^•(k) = (q - 1) * d_{n-1}^•(k - 1) + q * (q - 1) * d_{n-2}(k - 1)`. -/
theorem classCountHeavy_rec {n k : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] (hn : 3 ≤ n) (hk : 1 ≤ k)
    : classCountHeavy n Fq k = (Fintype.card Fq - 1) * classCountHeavy (n - 1) Fq (k - 1) +
    Fintype.card Fq * (Fintype.card Fq - 1) * classCount (n - 2) Fq (k - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  change classCountHeavy (r + 3) Fq k =
    (Fintype.card Fq - 1) * classCountHeavy (r + 2) Fq (k - 1) +
      Fintype.card Fq * (Fintype.card Fq - 1) * classCount (r + 1) Fq (k - 1)
  rw [classCountHeavy_succ_eq_sum, classCountHeavy_succ_eq_sum, classCount_succ_eq_sum,
    Finset.mul_sum, Finset.mul_sum, sum_finset_succ]
  have hfalse : (∑ T : Finset (Fin (r + 2)),
      if (r + 2) - bInvariantCount (consFinset false T) = k ∧ (0 : Fin (r + 3)) ∈ consFinset false T
      then dotWeight (Fintype.card Fq) (consFinset false T) else 0) = 0 := by
    simp [zero_mem_consFinset]
  rw [hfalse, add_zero]; conv_lhs => rw [sum_finset_succ]
  conv_rhs => arg 1; rw [sum_finset_succ]
  have hg_false : (∑ U : Finset (Fin (r + 1)), (Fintype.card Fq - 1) *
      if (r + 1) - bInvariantCount (consFinset false U) = k - 1 ∧
        (0 : Fin (r + 2)) ∈ consFinset false U
      then dotWeight (Fintype.card Fq) (consFinset false U) else 0) = 0 := by
    simp [zero_mem_consFinset]
  rw [hg_false, add_zero]; congr 1
  · refine Finset.sum_congr rfl fun U _ ↦ ?_
    have h0T : (0 : Fin (r + 2)) ∈ consFinset true U := by simp [zero_mem_consFinset]
    have hle := bInvariantCount_le_sub_one (consFinset true U)
    simp only [zero_mem_consFinset, h0T, and_true, bInvariantCount_cons_true_of_zero_mem h0T,
      show r + 2 - bInvariantCount (consFinset true U) = k ↔
        r + 1 - bInvariantCount (consFinset true U) = k - 1 by omega]
    split_ifs
    · simp only [dotWeight, card_consFinset_true, bInvariantCount_cons_true_of_zero_mem h0T,
        pow_succ]; ring
    · simp
  · refine Finset.sum_congr rfl fun U _ ↦ ?_
    have hle := bInvariantCount_le_sub_one U
    simp only [zero_mem_consFinset, and_true, bInvariantCount_cons_true_cons_false,
      show r + 2 - (bInvariantCount U + 1) = k ↔ r - bInvariantCount U = k - 1 by omega]
    split_ifs
    · simp only [dotWeight, card_consFinset_true, card_consFinset_false,
        bInvariantCount_cons_true_cons_false, pow_succ]; ring
    · simp
/-- Split heavy-initial recurrence matching the two-summand form (`3 ≤ n`, `1 ≤ k`). -/
theorem classCountHeavy_rec_split {n k : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] (hn : 3 ≤ n) (hk :
    1 ≤ k) : classCountHeavy n Fq k = (Fintype.card Fq - 1) * classCountHeavy (n - 1) Fq (k - 1) +
    Fintype.card Fq * (Fintype.card Fq - 1) * (classCountLight (n - 2) Fq (k - 1) + classCountHeavy
    (n - 2) Fq (k - 1)) := by
  rw [classCountHeavy_rec Fq hn hk, classCount_eq_add (n - 2) Fq (k - 1),
    add_comm (classCountHeavy ..)]
section ThreeTable
variable (Fq : Type*) [Field Fq] [Fintype Fq]
private lemma classCountLight_two_one : classCountLight 2 Fq 1 = Fintype.card Fq - 1 := by
  rw [classCountLight_succ_eq_sum, sum_finset_succ, sum_finset_one, sum_finset_one]
  simp [zero_mem_consFinset, bInvariantCount_cons_false, dotWeight, card_consFinset_false,
    show bInvariantCount ({0} : Finset (Fin 1)) = 0 by decide]
private lemma classCountHeavy_two_one : classCountHeavy 2 Fq 1 = Fintype.card Fq * (Fintype.card Fq
    - 1) := by
  rw [classCountHeavy_succ_eq_sum, sum_finset_succ, sum_finset_one, sum_finset_one]
  have hb0 : bInvariantCount (consFinset true (∅ : Finset (Fin 1))) = 0 := by decide
  have hb1 : bInvariantCount (consFinset true ({0} : Finset (Fin 1))) = 0 := by decide
  simp only [zero_mem_consFinset, Bool.false_eq_true, and_false, ↓reduceIte, add_zero, and_true,
    hb0, hb1, Nat.sub_zero, dotWeight, card_consFinset_true, Finset.card_empty,
    Finset.card_singleton, pow_zero, mul_one]
  have hq : 1 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  zify [hq]; ring
/-- Explicit `n = 3` table value: `d_3^∘(0) = q^2`. -/
theorem classCountLight_three_zero : classCountLight 3 Fq 0 = Fintype.card Fq ^ 2 :=
    classCountLight_zero Fq (by omega)
/-- Explicit `n = 3` table value: `d_3^•(0) = 0`. -/
theorem classCountHeavy_three_zero : classCountHeavy 3 Fq 0 = 0 := classCountHeavy_zero Fq (by
    omega)
/-- Explicit `n = 3` table value: `d_3(0) = q^2`. -/
theorem classCount_three_zero : classCount 3 Fq 0 = Fintype.card Fq ^ 2 := classCount_zero Fq (by
    omega)
/-- Explicit `n = 3` table value: `d_3^∘(1) = q * (q - 1)`. -/
theorem classCountLight_three_one : classCountLight 3 Fq 1 = Fintype.card Fq * (Fintype.card Fq - 1)
    := by
  rw [classCountLight_rec Fq (by omega) (by omega), classCountHeavy_zero Fq (by omega), zero_add,
    classCountLight_two_one]
/-- Explicit `n = 3` table value: `d_3^•(1) = q^2 * (q - 1)`. -/
theorem classCountHeavy_three_one : classCountHeavy 3 Fq 1 = Fintype.card Fq ^ 2 * (Fintype.card Fq
    - 1) := by
  rw [classCountHeavy_rec Fq (by omega) (by omega), classCountHeavy_zero Fq (by omega), mul_zero,
    zero_add, classCount_one_zero]; ring
/-- Explicit `n = 3` table value: `d_3(1) = q * (q^2 - 1)`. -/
theorem classCount_three_one : classCount 3 Fq 1 = Fintype.card Fq * (Fintype.card Fq ^ 2 - 1) := by
  rw [classCount_eq_add, classCountHeavy_three_one, classCountLight_three_one]
  have hq : 1 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  have hq2 : 1 ≤ Fintype.card Fq ^ 2 := by nlinarith
  zify [hq, hq2]; ring
/-- Explicit `n = 3` table value: `d_3^∘(2) = q * (q - 1)`. -/
theorem classCountLight_three_two : classCountLight 3 Fq 2 = Fintype.card Fq * (Fintype.card Fq - 1)
    := by
  rw [classCountLight_rec Fq (by omega) (by omega), classCountLight_eq_zero_of_gt Fq (by omega)
    (by omega), mul_zero, add_zero, classCountHeavy_two_one]
/-- Explicit `n = 3` table value: `d_3^•(2) = q * (q - 1)^2`. -/
theorem classCountHeavy_three_two : classCountHeavy 3 Fq 2 = Fintype.card Fq * (Fintype.card Fq - 1)
    ^ 2 := by
  rw [classCountHeavy_rec Fq (by omega) (by omega), classCount_eq_zero_of_gt Fq (by omega)
    (by omega), mul_zero, add_zero, classCountHeavy_two_one]; ring
/-- Explicit `n = 3` table value: `d_3(2) = q^2 * (q - 1)`. -/
theorem classCount_three_two : classCount 3 Fq 2 = Fintype.card Fq ^ 2 * (Fintype.card Fq - 1) := by
  rw [classCount_eq_add, classCountHeavy_three_two, classCountLight_three_two]
  have hq : 1 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  zify [hq]; ring
/-- Over `Fq`, the unscaled light recurrence fails at `(3, 1)` and `(4, 2)`. -/
theorem theorem_3_1_light_disproof : classCountLight 3 Fq 1 ≠ classCountHeavy 2 Fq 0 +
    classCountLight 2 Fq 1 ∧ classCountLight 4 Fq 2 ≠ classCountHeavy 3 Fq 1 + classCountLight 3 Fq
    2 := by
  have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card; constructor
  · rw [classCountLight_rec Fq (by omega) (by omega), classCountLight_two_one]
    have hpos : 1 ≤ Fintype.card Fq - 1 := by omega
    intro heq; nlinarith
  · rw [classCountLight_rec Fq (by omega) (by omega), classCountLight_three_two]
    have hpos : 1 ≤ Fintype.card Fq * (Fintype.card Fq - 1) := Nat.mul_pos (by omega) (by omega)
    intro heq; nlinarith
/-- Over `Fq`, the unscaled heavy recurrence fails at `(3, 1)` and `(4, 2)`. -/
theorem theorem_3_1_heavy_disproof : classCountHeavy 3 Fq 1 ≠ classCountHeavy 2 Fq 0 + classCount 1
    Fq 0 ∧ classCountHeavy 4 Fq 2 ≠ classCountHeavy 3 Fq 1 + classCount 2 Fq 1 := by
  have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hqm1 : 1 ≤ Fintype.card Fq - 1 := by omega
  have hqqm1 : 2 ≤ Fintype.card Fq * (Fintype.card Fq - 1) := by nlinarith
  constructor
  · rw [classCountHeavy_rec Fq (by omega) (by omega), classCount_one_zero]; intro heq; nlinarith
  · rw [classCountHeavy_rec Fq (by omega) (by omega)]
    have hc2 : 1 ≤ classCount 2 Fq 1 := by rw [classCount_eq_add, classCountLight_two_one]; omega
    intro heq; nlinarith
end ThreeTable
/-! ### 4. `M`-Classes, Involutions, Containers, and Stabilizers -/

/-- Subset `M ⊆ TD_n(K)` of group elements `g(a; b)` with `a_j * a_{j+1} = 0` for all `j`. -/
def mSet (n : ℕ) (K : Type*) [CommRing K] : Set (TwoDiagonalGroup n K) :=
  {g | ∀ j : Fin (n - 1), alphaCoord g ⟨j.1, by omega⟩ * alphaCoord g ⟨j.1 + 1, by omega⟩ = 0}
/-- Unfolding identity for `mSet`. -/
theorem mSet_def (n : ℕ) (K : Type*) [CommRing K] : mSet n K = {g | ∀ j : Fin (n - 1), alphaCoord g
    ⟨j.1, by omega⟩ * alphaCoord g ⟨j.1 + 1, by omega⟩ = 0} :=
  by rfl
/-- Membership characterization for `mSet`. -/
@[simp, grind =] theorem mem_mSet_iff {n : ℕ} {K : Type*} [CommRing K] {g : TwoDiagonalGroup n K} :
    g ∈ mSet n K ↔ ∀ j : Fin (n - 1), alphaCoord g ⟨j.1, by omega⟩ * alphaCoord g ⟨j.1 + 1, by
    omega⟩ = 0 := by simp [mSet]
/-- In characteristic `2`, `mSet n K` is precisely the set `{g ∈ TD_n(K) | g^2 = 1}`. -/
theorem mSet_eq_involutions_of_charTwo (n : ℕ) (K : Type*) [CommRing K] [CharP K 2] : mSet n K = {g
    : TwoDiagonalGroup n K | g ^ 2 = 1} := by
  have hdbl : ∀ x : K, x + x = 0 := fun x ↦ by
    rw [← two_mul, show (2 : K) = ((2 : ℕ) : K) by norm_num, CharP.cast_eq_zero, zero_mul]
  ext g; rw [mem_mSet_iff, Set.mem_ofPred, sq]
  conv_rhs => rw [← elem_alphaCoord_betaCoord g, elem_mul_elem, ← elem_zero_zero (n := n) (K := K)]
  have ha : alphaCoord g + alphaCoord g = 0 := funext fun i ↦ hdbl (alphaCoord g i)
  exact ⟨fun h ↦ TwoDiagonalGroup.ext (by simp [ha]) (funext fun j ↦ by simp [hdbl, h j]),
    fun h j ↦ by simpa [hdbl] using congrFun (congrArg betaCoord h) j⟩
/-- Over a field `K` with `2 ≠ 0`, the only element `g ∈ TD_n(K)` satisfying `g^2 = 1` is `1`. -/
theorem involutions_eq_singleton_one_of_two_ne_zero (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    : {g : TwoDiagonalGroup n K | g ^ 2 = 1} = {1} := by
  ext g; simp only [Set.mem_ofPred, Set.mem_singleton_iff]
  refine ⟨fun hg ↦ ?_, fun h ↦ by rw [h, one_pow]⟩
  rw [sq, ← elem_alphaCoord_betaCoord g, elem_mul_elem] at hg
  have ha : alphaCoord g = 0 := funext fun i ↦ by
    have hi := congrFun (congrArg alphaCoord hg) i
    simp only [alphaCoord_elem, Pi.add_apply, alphaCoord_one, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp (by linear_combination hi : (2 : K) * alphaCoord g i = 0)).resolve_left h2
  have hb : betaCoord g = 0 := funext fun j ↦ by
    have hj := congrFun (congrArg betaCoord hg) j
    simp only [betaCoord_elem, ha, Pi.zero_apply, mul_zero, add_zero, betaCoord_one] at hj
    exact (mul_eq_zero.mp (by linear_combination hj : (2 : K) * betaCoord g j = 0)).resolve_left h2
  rw [← elem_alphaCoord_betaCoord g, ha, hb, elem_zero_zero]
/-- Over a field `K` with `ringChar K ≠ 2`, `{g ∈ TD_n(K) | g^2 = 1} = {1}`. -/
theorem involutions_eq_singleton_one_of_ringChar_ne_two (n : ℕ) (K : Type*) [Field K] (hchar :
    ringChar K ≠ 2) : {g : TwoDiagonalGroup n K | g ^ 2 = 1} = {1} := by
  refine involutions_eq_singleton_one_of_two_ne_zero n K fun h2 ↦ hchar ?_
  have hdvd : ringChar K ∣ 2 := ringChar.dvd (by exact_mod_cast h2 : ((2 : ℕ) : K) = 0)
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hprime | hzero
  · exact ((Nat.Prime.dvd_iff_eq Nat.prime_two hprime.ne_one).mp hdvd).symm
  · rw [hzero] at hdvd; exact absurd (zero_dvd_iff.mp hdvd) (by decide)
/-- Predicate on `c : AdjointClass n K` stating that adjacent `a`-coordinates vanish pairwise. -/
def IsMClass {n : ℕ} {K : Type*} [Field K] (c : AdjointClass n K) : Prop := ∀ j : Fin (n - 1),
    classACoord c ⟨j.1, by omega⟩ * classACoord c ⟨j.1 + 1, by omega⟩ = 0
/-- Unfolding identity for `IsMClass`. -/
theorem isMClass_def {n : ℕ} {K : Type*} [Field K] (c : AdjointClass n K) : IsMClass c = (∀ j : Fin
    (n - 1), classACoord c ⟨j.1, by omega⟩ * classACoord c ⟨j.1 + 1, by omega⟩ = 0) :=
  by rfl
/-- Subtype of `M`-classes in `AdjointClass n K`. -/
@[expose] def MClass (n : ℕ) (K : Type*) [Field K] : Type _ := {c : AdjointClass n K // IsMClass c}
private lemma forall_adj_mul_eq_zero_iff_sparse {n : ℕ} {K : Type*} [Field K] [DecidableEq K] (a :
    Fin n → K) : (∀ j : Fin (n - 1), a ⟨j.1, by omega⟩ * a ⟨j.1 + 1, by omega⟩ = 0) ↔ IsSparseSubset
    n (Finset.univ.filter fun i ↦ a i ≠ 0) := by
  rw [isSparseSubset_iff_forall_succ_notMem]
  refine ⟨fun h i hi hn hsucc ↦
    mul_ne_zero (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hsucc).2 (h ⟨i.1, by omega⟩),
    fun h j ↦ ?_⟩
  have hjlt := j.2; by_cases hj0 : a ⟨j.1, by omega⟩ = 0; · simp [hj0]
  · simp [not_not.mp fun hj1 ↦ h ⟨j.1, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩) (by dsimp; omega)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩)]
/-- Equivalence between `MClass n K` and adjoint classes with sparse nonzero `a`-support. -/
def mClassEquivSparseAdjointClass (n : ℕ) (K : Type*) [Field K] [DecidableEq K] : MClass n K ≃ {c :
    AdjointClass n K // IsSparseSubset n (Finset.univ.filter fun i ↦ classACoord c i ≠ 0)} :=
    Equiv.subtypeEquivRight fun c ↦ forall_adj_mul_eq_zero_iff_sparse (classACoord c)
/-- Container `C(I) ⊆ TD_n(K)` of elements `g(a; b)` with `a_i ≠ 0 ↔ i ∈ I`. -/
def container {n : ℕ} (K : Type*) [Field K] (I : Finset (Fin n)) : Set (TwoDiagonalGroup n K) :=
  {g | ∀ i : Fin n, alphaCoord g i ≠ 0 ↔ i ∈ I}
/-- Unfolding identity for `container`. -/
theorem container_def {n : ℕ} (K : Type*) [Field K] (I : Finset (Fin n)) : container K I = {g | ∀ i
    : Fin n, alphaCoord g i ≠ 0 ↔ i ∈ I} := by rfl
/-- Membership characterization for `container`. -/
@[simp, grind =] theorem mem_container_iff {n : ℕ} {K : Type*} [Field K] {I : Finset (Fin n)}
    {g : TwoDiagonalGroup n K} :
    g ∈ container K I ↔ ∀ i : Fin n, alphaCoord g i ≠ 0 ↔ i ∈ I := by simp [container]
private lemma indicatorElem_mem_container {n : ℕ} (K : Type*) [Field K] (I : Finset (Fin n)) : elem
    (fun i : Fin n ↦ if i ∈ I then (1 : K) else 0) 0 ∈ container K I := by
  rw [mem_container_iff]; intro i; rw [alphaCoord_elem]; by_cases hi : i ∈ I <;> simp [hi]
private lemma alphaCoord_conj {n : ℕ} {K : Type*} [CommRing K] (u g : TwoDiagonalGroup n K) :
    alphaCoord (u * g * u⁻¹) = alphaCoord g := by
  rw [← elem_alphaCoord_betaCoord u, ← elem_alphaCoord_betaCoord g, elem_inv, elem_mul_elem,
    elem_mul_elem]; ext i; simp
/-- Decomposition of `mSet n K` as the union of containers `C(I)` over sparse subsets `I`. -/
theorem mSet_eq_biUnion_container (n : ℕ) (K : Type*) [Field K] : mSet n K = ⋃ (I : Finset (Fin n))
    (_ : IsSparseSubset n I), container K I := by
  classical
  ext g; simp only [mem_mSet_iff, Set.mem_iUnion, mem_container_iff]
  refine ⟨fun hg ↦ ⟨Finset.univ.filter fun i ↦ alphaCoord g i ≠ 0,
      (forall_adj_mul_eq_zero_iff_sparse (alphaCoord g)).mp hg, fun i ↦ by simp⟩, ?_⟩
  rintro ⟨I, hI, hgI⟩
  have hIf : (Finset.univ.filter fun i ↦ alphaCoord g i ≠ 0) = I := by ext i; simp [hgI i]
  exact (forall_adj_mul_eq_zero_iff_sparse (alphaCoord g)).mpr (hIf ▸ hI)
/-- The number of containers `C(I)` (`I` sparse) in `TD_n(K)` equals `Nat.fib (n + 2)`. -/
theorem card_containers (n : ℕ) (K : Type*) [Field K] : Nat.card {C : Set (TwoDiagonalGroup n K) | ∃
    I : Finset (Fin n), IsSparseSubset n I ∧ C = container K I} = Nat.fib (n + 2) := by
  have hinj : Function.Injective (container K (n := n)) := fun I₁ I₂ h ↦ by
    ext i; have hiff := mem_container_iff.mp (h ▸ indicatorElem_mem_container K I₁) i
    rw [alphaCoord_elem] at hiff; by_cases hi : i ∈ I₁ <;> simp_all
  let f : Finset.univ.filter (IsSparseSubset n) →
      {C : Set (TwoDiagonalGroup n K) | ∃ I, IsSparseSubset n I ∧ C = container K I} :=
    fun I ↦ ⟨container K I.1, I.1, (Finset.mem_filter.mp I.2).2, rfl⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)),
      fun ⟨_, I, hI, rfl⟩ ↦ ⟨⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩⟩, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_sparseSubsets]
/-- Common stabilizer subgroup `\mathrm{Stab}(I) = \bigcap_{g \in C(I)} Z_{G_n}(g)` of `C(I)`. -/
def containerStabilizer {n : ℕ} (K : Type*) [Field K] (I : Finset (Fin n)) :
    Subgroup (TwoDiagonalGroup n K) := ⨅ g ∈ container K I, Subgroup.centralizer {g}
/-- Unfolding identity for `containerStabilizer`. -/
theorem containerStabilizer_def {n : ℕ} (K : Type*) [Field K] (I : Finset (Fin n)) :
    containerStabilizer K I = ⨅ g ∈ container K I, Subgroup.centralizer {g} := by rfl
/-- `\mathrm{Stab}(I)` is a normal subgroup of `TD_n(K)`. -/
instance instNormalContainerStabilizer {n : ℕ} (K : Type*) [Field K] (I : Finset (Fin n)) :
    (containerStabilizer K I).Normal where
  conj_mem h hh x := by
    simp only [containerStabilizer_def, Subgroup.mem_iInf, Subgroup.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq] at hh ⊢
    intro g hg
    have hc := hh (x⁻¹ * g * x) (by
      rw [mem_container_iff] at hg ⊢; intro i
      have ha := alphaCoord_conj x⁻¹ g; simp only [inv_inv] at ha; rw [ha]; exact hg i)
    calc g * (x * h * x⁻¹) = x * ((x⁻¹ * g * x) * h) * x⁻¹ := by group
      _ = x * (h * (x⁻¹ * g * x)) * x⁻¹ := by rw [hc]
      _ = (x * h * x⁻¹) * g := by group
private lemma mem_centralizer_of_mem_container {n : ℕ} {K : Type*} [Field K] {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) {g : TwoDiagonalGroup n K} (hg : g ∈ container K I) (g' :
    TwoDiagonalGroup n K) : g' ∈ Subgroup.centralizer {g} ↔ ∀ i ∈ sparseMinus I, alphaCoord g' i = 0
    := by
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  have heq : g * g' = g' * g ↔ g'⁻¹ * g * g' = g :=
    ⟨fun h ↦ by rw [mul_assoc, h, inv_mul_cancel_left],
      fun h ↦ by calc g * g' = g' * (g'⁻¹ * g * g') := by group
        _ = g' * g := by rw [h]⟩
  rw [heq, ← elem_alphaCoord_betaCoord g]; conv_lhs => rw [← elem_alphaCoord_betaCoord g']
  rw [elem_conj_elem]; have hsp := isSparseSubset_iff_forall_succ_notMem.mp hI; constructor
  · intro hc i hi; have hb := congrArg betaCoord hc
    rcases mem_sparseMinus_iff.mp hi with ⟨hi0, hp⟩ | ⟨hin, hs⟩
    · have hj := congrFun hb ⟨i.1 - 1, by omega⟩; simp only [betaCoord_elem] at hj
      rw [not_not.mp (mt (mem_container_iff.mp hg _).mp
        (hsp ⟨i.1 - 1, by omega⟩ hp (by dsimp; omega)))] at hj
      have hmul0 : alphaCoord g ⟨i.1 - 1, by omega⟩ * alphaCoord g' ⟨i.1 - 1 + 1, by omega⟩ = 0 :=
        by linear_combination hj
      simpa [Fin.ext_iff, show i.1 - 1 + 1 = i.1 by omega] using
        (mul_eq_zero.mp hmul0).resolve_left ((mem_container_iff.mp hg _).mpr hp)
    · have hj := congrFun hb ⟨i.1, by omega⟩; simp only [betaCoord_elem] at hj
      rw [not_not.mp (mt (mem_container_iff.mp hg i).mp (fun hm ↦ hsp i hm hin hs))] at hj
      have hmul0 : alphaCoord g ⟨i.1 + 1, hin⟩ * alphaCoord g' ⟨i.1, by omega⟩ = 0 :=
        by linear_combination -hj
      exact (mul_eq_zero.mp hmul0).resolve_left ((mem_container_iff.mp hg _).mpr hs)
  · intro h; refine TwoDiagonalGroup.ext (by simp) (funext fun j ↦ ?_); simp only [betaCoord_elem]
    have h1 : alphaCoord g ⟨j.1, by omega⟩ * alphaCoord g' ⟨j.1 + 1, by omega⟩ = 0 := by
      by_cases hj : (⟨j.1, by omega⟩ : Fin n) ∈ I
      · rw [h ⟨j.1 + 1, by omega⟩ (mem_sparseMinus_iff.mpr (Or.inl ⟨by dsimp; omega,
          by simpa [Fin.ext_iff] using hj⟩)), mul_zero]
      · rw [not_not.mp (mt (mem_container_iff.mp hg _).mp hj), zero_mul]
    have h2 : alphaCoord g ⟨j.1 + 1, by omega⟩ * alphaCoord g' ⟨j.1, by omega⟩ = 0 := by
      by_cases hj1 : (⟨j.1 + 1, by omega⟩ : Fin n) ∈ I
      · rw [h ⟨j.1, by omega⟩ (mem_sparseMinus_iff.mpr (Or.inr ⟨by dsimp; omega, hj1⟩)), mul_zero]
      · rw [not_not.mp (mt (mem_container_iff.mp hg _).mp hj1), zero_mul]
    rw [h1, h2]; ring
/-- Coordinate characterization of `\mathrm{Stab}(I)` for sparse `I`: `a_i = 0` for all `i ∈ I⁻`. -/
theorem mem_containerStabilizer_iff {n : ℕ} {K : Type*} [Field K] {I : Finset (Fin n)} (hI :
    IsSparseSubset n I) {g' : TwoDiagonalGroup n K} : g' ∈ containerStabilizer K I ↔ ∀ i ∈
    sparseMinus I, alphaCoord g' i = 0 := by
  simp only [containerStabilizer_def, Subgroup.mem_iInf]
  exact ⟨fun h ↦ (mem_centralizer_of_mem_container hI (indicatorElem_mem_container K I) g').mp
      (h _ (indicatorElem_mem_container K I)),
    fun h g hg ↦ (mem_centralizer_of_mem_container hI hg g').mpr h⟩
/-- Every element `g ∈ C(I)` (`I` sparse) has centralizer equal to `containerStabilizer K I`. -/
theorem centralizer_eq_containerStabilizer {n : ℕ} {K : Type*} [Field K] {I : Finset (Fin n)} (hI :
    IsSparseSubset n I) {g : TwoDiagonalGroup n K} (hg : g ∈ container K I) : Subgroup.centralizer
    {g} = containerStabilizer K I := by
  ext g'; rw [mem_centralizer_of_mem_container hI hg, mem_containerStabilizer_iff hI]
private lemma commutatorElement_elem {n : ℕ} {K : Type*} [CommRing K] (α₁ α₂ : Fin n → K) (β₁ β₂ :
    Fin (n - 1) → K) : ⁅elem α₁ β₁, elem α₂ β₂⁆ = elem 0 (fun j ↦ α₁ ⟨j.1, by omega⟩ * α₂ ⟨j.1 + 1,
    by omega⟩ - α₁ ⟨j.1 + 1, by omega⟩ * α₂ ⟨j.1, by omega⟩) := by
  rw [commutatorElement_def, elem_inv, elem_inv, elem_mul_elem, elem_mul_elem, elem_mul_elem]
  refine TwoDiagonalGroup.ext (by ext; simp) (funext fun j ↦ ?_)
  simp only [betaCoord_elem, Pi.add_apply, Pi.neg_apply]; ring
/-- Commutator subgroup `⁅\mathrm{Stab}(I), \mathrm{Stab}(I)⁆` for sparse `I`: elements `g(0; b)`
  where `b_j ≠ 0` only when both `j` and `j + 1` belong to `I⁺`. -/
theorem mem_commutator_containerStabilizer_iff {n : ℕ} {K : Type*} [Field K] {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) {g : TwoDiagonalGroup n K} : g ∈ ⁅containerStabilizer K I,
    containerStabilizer K I⁆ ↔ alphaCoord g = 0 ∧ ∀ j : Fin (n - 1), betaCoord g j ≠ 0 → (⟨j.1, by
    omega⟩ : Fin n) ∈ sparsePlus I ∧ (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I := by
  classical
  let T : Subgroup (TwoDiagonalGroup n K) :=
    { carrier := {x | alphaCoord x = 0 ∧ ∀ j : Fin (n - 1), betaCoord x j ≠ 0 →
        (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I ∧ (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy ↦ by
        rw [← elem_alphaCoord_betaCoord x, ← elem_alphaCoord_betaCoord y, hx.1, hy.1, elem_mul_elem]
        refine ⟨by simp, fun j hj ↦ ?_⟩
        simp only [betaCoord_elem, Pi.zero_apply, zero_mul, add_zero] at hj
        by_cases hxj : betaCoord x j ≠ 0; · exact hx.2 j hxj
        · push Not at hxj; rw [hxj, zero_add] at hj; exact hy.2 j hj
      inv_mem' := fun {x} hx ↦ by
        rw [← elem_alphaCoord_betaCoord x, hx.1, elem_inv]
        exact ⟨by simp, fun j hj ↦ hx.2 j (by simpa using hj)⟩ }
  suffices hEq : ⁅containerStabilizer K I, containerStabilizer K I⁆ = T from
    Subgroup.ext_iff.mp hEq g
  apply le_antisymm
  · rw [Subgroup.commutator_le]; intro g₁ hg₁ g₂ hg₂
    rw [← elem_alphaCoord_betaCoord g₁, ← elem_alphaCoord_betaCoord g₂, commutatorElement_elem]
    refine ⟨alphaCoord_elem _ _, fun j hj ↦ ?_⟩
    rw [betaCoord_elem] at hj; rw [mem_containerStabilizer_iff hI] at hg₁ hg₂
    rw [mem_sparsePlus_iff, mem_sparsePlus_iff]
    exact ⟨fun hm ↦ hj (by rw [hg₁ _ hm, hg₂ _ hm]; ring),
      fun hm ↦ hj (by rw [hg₁ _ hm, hg₂ _ hm]; ring)⟩
  · intro g ⟨ha, hb⟩
    have hsum : ∀ s : Finset (Fin (n - 1)), elem (0 : Fin n → K)
        (∑ j ∈ s, Pi.single j (betaCoord g j)) ∈
        ⁅containerStabilizer K I, containerStabilizer K I⁆ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hjs ih =>
          rw [Finset.sum_insert hjs, show elem (0 : Fin n → K) (Pi.single j (betaCoord g j) +
              ∑ k ∈ s, Pi.single k (betaCoord g k)) = elem 0 (Pi.single j (betaCoord g j)) *
              elem 0 (∑ k ∈ s, Pi.single k (betaCoord g k)) from by
            rw [elem_mul_elem]; exact TwoDiagonalGroup.ext (by simp) (funext fun k ↦ by simp)]
          refine Subgroup.mul_mem _ ?_ ih; by_cases hbj : betaCoord g j = 0
          · simp [hbj, show (Pi.single j (0 : K) : Fin (n - 1) → K) = 0 from Pi.single_zero j]
          · rcases hb j hbj with ⟨hp0, hp1⟩
            let u₁ : Fin n → K := Pi.single ⟨j.1, by omega⟩ (betaCoord g j)
            let u₂ : Fin n → K := Pi.single ⟨j.1 + 1, by omega⟩ 1
            have hu₁ : elem u₁ 0 ∈ containerStabilizer K I := (mem_containerStabilizer_iff hI).mpr
              fun i hi ↦ by rw [alphaCoord_elem]; dsimp only [u₁]; rw [Pi.single_eq_of_ne]
                            rintro rfl; exact mem_sparsePlus_iff.mp hp0 hi
            have hu₂ : elem u₂ 0 ∈ containerStabilizer K I := (mem_containerStabilizer_iff hI).mpr
              fun i hi ↦ by rw [alphaCoord_elem]; dsimp only [u₂]; rw [Pi.single_eq_of_ne]
                            rintro rfl; exact mem_sparsePlus_iff.mp hp1 hi
            have hcomm := Subgroup.commutator_mem_commutator hu₁ hu₂
            rw [commutatorElement_elem] at hcomm; convert hcomm using 2; ext k
            by_cases hkj : k = j
            · subst hkj; simp [u₁, u₂, Pi.single_eq_same]
            · have hne1 : (⟨k.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ :=
                fun h ↦ hkj (Fin.ext (Fin.mk.inj h))
              have hne2 : (⟨k.1, by omega⟩ : Fin n) ≠ ⟨j.1 + 1, by omega⟩ ∨
                  (⟨k.1 + 1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ := by
                by_cases h : k.1 = j.1 + 1
                · right; exact Fin.ne_of_val_ne (by dsimp; omega)
                · left; exact Fin.ne_of_val_ne h
              rcases hne2 with h2 | h2 <;> simp [u₁, u₂, Pi.single_eq_of_ne hkj,
                Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne h2]
    have hbeta : (∑ j ∈ Finset.univ, Pi.single j (betaCoord g j)) = betaCoord g := by ext; simp
    have hg_eq : g = elem 0 (betaCoord g) := by conv_lhs => rw [← elem_alphaCoord_betaCoord g, ha]
    rw [hg_eq, ← hbeta]; exact hsum Finset.univ
/-- For sparse `I`, `|\mathrm{Stab}(I)| = q^{n - 1 + |I^+|}`. -/
theorem card_containerStabilizer {n : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) : Nat.card (containerStabilizer Fq I) = Fintype.card Fq ^ (n - 1 +
    (sparsePlus I).card) := by
  let e : containerStabilizer Fq I ≃ (sparsePlus I → Fq) × (Fin (n - 1) → Fq) :=
    { toFun := fun g ↦ (fun i ↦ alphaCoord g.1 i.1, betaCoord g.1)
      invFun := fun ⟨u, β⟩ ↦ ⟨elem (fun i ↦ if hi : i ∈ sparsePlus I then u ⟨i, hi⟩ else 0) β,
        (mem_containerStabilizer_iff hI).mpr fun i hi ↦ by
          rw [alphaCoord_elem]; simp [mem_sparsePlus_iff.not.mpr (not_not.mpr hi)]⟩
      left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| TwoDiagonalGroup.ext
        (funext fun i ↦ by
          rw [alphaCoord_elem]; by_cases hi : i ∈ sparsePlus I; · simp [hi]
          · simp [hi, ((mem_containerStabilizer_iff hI).mp hg i
              (not_not.mp (mem_sparsePlus_iff.not.mp hi))).symm])
        (betaCoord_elem _ _)
      right_inv := fun ⟨u, β⟩ ↦ Prod.ext
        (funext fun ⟨i, hi⟩ ↦ by dsimp only; rw [alphaCoord_elem]; simp [hi])
        (betaCoord_elem _ _) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, pow_add, mul_comm]
/-- For sparse `I` and any conjugacy class `c ⊆ C(I)` over `Fq`, `|c| = q^{|I^-|}`. -/
theorem card_conjClass_of_subset_container {n : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] {I : Finset
    (Fin n)} (hI : IsSparseSubset n I) {c : ConjClasses (TwoDiagonalGroup n Fq)} (hc : (c.carrier :
    Set (TwoDiagonalGroup n Fq)) ⊆ container Fq I) : Nat.card c.carrier = Fintype.card Fq ^
    (sparseMinus I).card := by
  classical
  let _ : Fintype (TwoDiagonalGroup n Fq) := Fintype.ofEquiv _ (elemEquiv n Fq)
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
  have hgI : g ∈ container Fq I := hc (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)
  have hG : Fintype.card (TwoDiagonalGroup n Fq) = Fintype.card Fq ^ (n - 1 + n) := by
    rw [Fintype.card_congr (elemEquiv n Fq).symm, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, mul_comm]
  let eStab : MulAction.stabilizer (ConjAct (TwoDiagonalGroup n Fq)) g ≃ containerStabilizer Fq I :=
    { toFun := fun x ↦ ⟨ConjAct.ofConjAct x.1, by
        rw [← centralizer_eq_containerStabilizer hI hgI]
        simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
        have hx : ConjAct.ofConjAct x.1 * g * (ConjAct.ofConjAct x.1)⁻¹ = g := x.2
        calc g * ConjAct.ofConjAct x.1
          _ = (ConjAct.ofConjAct x.1 * g * (ConjAct.ofConjAct x.1)⁻¹) * ConjAct.ofConjAct x.1 := by
              rw [hx]
          _ = ConjAct.ofConjAct x.1 * g := by group⟩
      invFun := fun y ↦ ⟨ConjAct.toConjAct y.1, by
        have hy : y.1 ∈ Subgroup.centralizer {g} :=
          (centralizer_eq_containerStabilizer hI hgI).symm ▸ y.2
        simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] at hy
        change y.1 * g * y.1⁻¹ = g; rw [← hy, mul_inv_cancel_right]⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hS : Fintype.card (MulAction.stabilizer (ConjAct (TwoDiagonalGroup n Fq)) g) =
      Fintype.card Fq ^ (n - 1 + (sparsePlus I).card) := by
    rw [Fintype.card_congr eStab, ← Nat.card_eq_fintype_card, card_containerStabilizer Fq hI]
  have hsum := card_sparseMinus_add_card_sparsePlus I
  rw [Nat.card_eq_fintype_card, ConjClasses.card_carrier g, hG, hS,
    Nat.pow_div (by omega) (Fintype.card_pos (α := Fq))]; congr 1; omega
/-- For `1 ≤ n` and sparse `I ⊆ Fin n`, `bInvariantCount I = (sparsePlus I).card - 1`. -/
theorem bInvariantCount_eq_card_sparsePlus_sub_one {n : ℕ} {I : Finset (Fin n)} (hn : 1 ≤ n) (hI :
    IsSparseSubset n I) : bInvariantCount I = (sparsePlus I).card - 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let g₀ : TwoDiagonalGroup n (ZMod 2) := elem (fun i ↦ if i ∈ I then 1 else 0) 0
  have hg₀ : g₀ ∈ container (ZMod 2) I := indicatorElem_mem_container (ZMod 2) I
  let A₀ := (lieToGroupEquiv n (ZMod 2)).symm g₀
  have hsub : ((ConjClasses.mk g₀).carrier : Set _) ⊆ container (ZMod 2) I := fun x hx ↦ by
    rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp hx).symm) with ⟨u, rfl⟩
    rw [mem_container_iff]; intro i; rw [alphaCoord_conj]; exact mem_container_iff.mp hg₀ i
  have hc1 := card_conjClass_of_subset_container (ZMod 2) hI hsub
  have hc2 := card_classCarrier_eq_card_conjClass (mkAdjointClass A₀)
  have hmk : adjointClassEquivConjClasses n (ZMod 2) (mkAdjointClass A₀) = ConjClasses.mk g₀ := by
    simp [A₀]
  have hsup : (Finset.univ.filter fun i ↦ classACoord (mkAdjointClass A₀) i ≠ 0) = I := by
    ext i; simp [A₀, mem_container_iff.mp hg₀ i]
  rw [hmk, hc1, card_classCarrier, ZMod.card, adjointClassDim_eq hn, hsup] at hc2
  have hexp := Nat.pow_right_injective (by decide : 1 < 2) hc2
  have hle := bInvariantCount_le_sub_one I; have hpos := sparsePlus_card_pos hn hI
  have hsum := card_sparseMinus_add_card_sparsePlus I; omega
/-- Disproof of the literal `+ 1` formula: for `1 ≤ n` and sparse `I`,
  `bInvariantCount I ≠ (sparsePlus I).card + 1`. -/
theorem prop_3_3_iv_disproof {n : ℕ} {I : Finset (Fin n)} (hn : 1 ≤ n) (hI : IsSparseSubset n I) :
    bInvariantCount I ≠ (sparsePlus I).card + 1 := by
  rw [bInvariantCount_eq_card_sparsePlus_sub_one hn hI]; have := sparsePlus_card_pos hn hI; omega
/-- Concrete counterexample to the literal `+ 1` formula at `n = 2`, `I = ∅`. -/
theorem prop_3_3_iv_concrete_disproof : IsSparseSubset 2 (∅ : Finset (Fin 2)) ∧ bInvariantCount (∅ :
    Finset (Fin 2)) ≠ (sparsePlus (∅ : Finset (Fin 2))).card + 1 :=
  ⟨isSparseSubset_empty 2, prop_3_3_iv_disproof (by omega) (isSparseSubset_empty 2)⟩
/-- Parameterization of conjugacy classes `c ⊆ C(I)` by `(I → Kˣ) × K^(bInvariantCount I)`. -/
noncomputable def containerClassesEquiv {n : ℕ} (K : Type*) [Field K] [DecidableEq K] (I : Finset
    (Fin n)) : {c : ConjClasses (TwoDiagonalGroup n K) // (c.carrier : Set _) ⊆ container K I} ≃ (I
    → Kˣ) × (Fin (bInvariantCount I) → K) :=
  (Equiv.subtypeEquiv (adjointClassEquivConjClasses n K).symm fun c ↦ by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    simp only [adjointClassEquivConjClasses_symm_mk, classACoord_mkAdjointClass,
      lieToGroupEquiv_symm_apply, aCoord_lieElem, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun h i ↦ mem_container_iff.mp (h (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)) i,
      fun h x hx ↦ mem_container_iff.mpr fun i ↦ by
        rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
          (ConjClasses.mem_carrier_iff_mk_eq.mp hx).symm) with ⟨u, rfl⟩
        rw [alphaCoord_conj]; exact h i⟩).trans (supportAdjointClassesEquiv K I)
/-- For `1 ≤ n` and sparse `I`, `C(I)` is a union of `(q - 1)^{|I|} q^{|I^+| - 1}` classes. -/
theorem card_containerClasses {n : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq] {I : Finset (Fin n)} (hn
    : 1 ≤ n) (hI : IsSparseSubset n I) : Nat.card {c : ConjClasses (TwoDiagonalGroup n Fq) //
    (c.carrier : Set _) ⊆ container Fq I} = (Fintype.card Fq - 1) ^ I.card * Fintype.card Fq ^
    ((sparsePlus I).card - 1) := by
  classical
  rw [Nat.card_congr (containerClassesEquiv Fq I),
    bInvariantCount_eq_card_sparsePlus_sub_one hn hI, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_units,
    Fintype.card_coe, Fintype.card_fin]
end Papers.arxiv_2507_03769
