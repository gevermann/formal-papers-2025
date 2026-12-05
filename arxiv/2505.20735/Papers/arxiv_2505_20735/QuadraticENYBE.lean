module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Yu, Yanyong Hong, "Extended
   $\mathcal{O}$-operators, Novikov Yang-Baxter equations and post-Novikov algebras",
   arXiv:2505.20735 (v1), https://arxiv.org/abs/2505.20735v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Novikov.Quadratic
public import Papers.arxiv_2505_20735.TensorENYBE

/-!
# ENYBE on Quadratic Novikov Algebras

Formalization of Section 3.2 of Jianfeng Yu and Yanyong Hong, *Extended $\mathcal{O}$-operators,
Novikov Yang-Baxter equations and post-Novikov algebras*, `arXiv:2505.20735v1`. All structural
equivalences hold on any finite-dimensional `K`-algebra equipped with a quadratic bilinear form `B`
(and in particular on every finite-dimensional quadratic left Novikov algebra), with `(2 : K) ≠ 0`
where symmetric/skew-symmetric tensor decomposition enters:

1. **Quadratic dual-operator and tensor bridges** (`quadDualOp`, `quadDualTensor`,
   `tensorToHom_quadDualTensor`, `isSymmTensor_quadDualTensor_iff_isSelfAdjointEnd`,
   `isSkewSymmTensor_quadDualTensor_iff_isSkewAdjointEnd`): transporting endomorphisms `T : A →ₗ A`
   to dual maps `P_T = T ∘ φ⁻¹ : A^* →ₗ A` and $2$-tensors `r_T ∈ A ⊗ A` via `φ = hB.toDualEquiv`.
2. **Lemma 3.12**: equivalence between balanced `A`-bimodule endomorphisms
   `β` (self-adjoint for `B`), balanced coadjoint bimodule homomorphisms `quadDualOp hB β`, and
   invariant symmetric $2$-tensors `quadDualTensor hB β`, including the case `β = id`.
3. **Proposition 3.13, repair, and counterexample**: equivalence between
   mass-`(κ, 0)` extended $\mathcal{O}$-operators on `(A, L_A, R_A)`, coadjoint extended
   $\mathcal{O}$-operators `quadDualOp hB T`, and ENYBE solutions `quadDualTensor hB T ±
   quadDualTensor hB β` of mass `(κ + 1) / 4`. Includes the `κ = -1` NYBE specialization, the
   repaired `κ = 0` ENYBE-of-mass-`1/4` characterization (plus the `β = 0` NYBE reduction), and an
   explicit counterexample (`counterexample_prop_dual_exo_kappa_zero_nybe`) on the $3$-dimensional
   non-associative, non-commutative quadratic Novikov algebra `QuadNovikov3 ℚ` showing that `κ = 0`
   does not in general yield an NYBE solution when `β ≠ 0`.
4. **Corollary 3.14**: translating ENYBE and NYBE solutions `r ∈ A ⊗ A` with
   invariant symmetric part into extended $\mathcal{O}$-operators `αBar = rSkewHom r ∘ φ` with
   extension `βBar = rSymmHom r ∘ φ` on `(A, L_A, R_A)`, and into weight-`0` Rota–Baxter operators
   for skew-symmetric `r`.
5. **Non-vacuity witness** (`exists_nonSkew_quadratic_nybeSolution`): a nonzero, non-symmetric,
   non-skew-symmetric NYBE/ENYBE solution built from nonzero `T` and `β` on `QuadNovikov3 ℚ`.
-/

@[expose] public section

namespace Papers.arxiv_2505_20735

open LeftNovikovRing LeftNovikovAlgebra
open scoped TensorProduct

/-! ### 1. Quadratic dual-operator and $2$-tensor bridges -/

section QuadDualBridge
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] [Module.Finite K A]

/-- Transported dual-to-algebra linear map `P_T = T ∘ φ⁻¹ : A^* →ₗ[K] A` induced by an
endomorphism `T : Module.End K A` and a quadratic bilinear form `B` (`φ = hB.toDualEquiv`). -/
noncomputable def quadDualOp {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B)
    (T : Module.End K A) : Module.Dual K A →ₗ[K] A :=
  T.comp hB.toDualEquiv.symm.toLinearMap

/-- Definitional unfolding of `quadDualOp`. -/
theorem quadDualOp_def {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B)
    (T : Module.End K A) :
    quadDualOp hB T = T.comp hB.toDualEquiv.symm.toLinearMap := rfl

/-- Pointwise evaluation of `quadDualOp`. -/
@[simp, grind =] theorem quadDualOp_apply {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (T : Module.End K A) (f : Module.Dual K A) :
    quadDualOp hB T f = T (hB.toDualEquiv.symm f) := rfl

/-- Transport of the zero endomorphism vanishes. -/
@[simp, grind =] theorem quadDualOp_zero {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) :
    quadDualOp hB (0 : Module.End K A) = 0 := LinearMap.zero_comp _

/-- Transport of the identity endomorphism is `hB.toDualEquiv.symm.toLinearMap`. -/
@[simp, grind =] theorem quadDualOp_id {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) :
    quadDualOp hB LinearMap.id = hB.toDualEquiv.symm.toLinearMap := LinearMap.id_comp _

/-- Additivity of `quadDualOp`. -/
@[simp] theorem quadDualOp_add {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B)
    (T S : Module.End K A) :
    quadDualOp hB (T + S) = quadDualOp hB T + quadDualOp hB S := LinearMap.add_comp _ _ _

/-- Negation rule for `quadDualOp`. -/
@[simp] theorem quadDualOp_neg {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B)
    (T : Module.End K A) :
    quadDualOp hB (-T) = -quadDualOp hB T := LinearMap.neg_comp _ _

/-- Subtraction rule for `quadDualOp`. -/
@[simp] theorem quadDualOp_sub {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B)
    (T S : Module.End K A) :
    quadDualOp hB (T - S) = quadDualOp hB T - quadDualOp hB S := LinearMap.sub_comp _ _ _

/-- Scalar linearity of `quadDualOp`. -/
@[simp] theorem quadDualOp_smul {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B)
    (c : K) (T : Module.End K A) :
    quadDualOp hB (c • T) = c • quadDualOp hB T := LinearMap.smul_comp _ _ _

/-- Precomposing `quadDualOp hB T` with `hB.toDualEquiv` recovers `T`. -/
theorem quadDualOp_comp_toDualEquiv {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B)
    (T : Module.End K A) :
    (quadDualOp hB T).comp hB.toDualEquiv.toLinearMap = T := by
  ext x
  change T (hB.toDualEquiv.symm (hB.toDualEquiv x)) = T x
  rw [LinearEquiv.symm_apply_apply]

/-- Applying `quadDualOp hB` to `α ∘ φ` recovers `α : Module.Dual K A →ₗ[K] A`. -/
theorem quadDualOp_comp_toDualEquiv_left {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (α : Module.Dual K A →ₗ[K] A) :
    quadDualOp hB (α.comp hB.toDualEquiv.toLinearMap) = α := by
  ext f
  change α (hB.toDualEquiv (hB.toDualEquiv.symm f)) = α f
  rw [LinearEquiv.apply_symm_apply]

/-- Canonical $2$-tensor `r_T = (tensorEquivDualHom K A A)⁻¹(T ∘ φ⁻¹) : A ⊗[K] A` associated to
`T : Module.End K A` and a quadratic bilinear form `B`. -/
noncomputable def quadDualTensor {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B)
    (T : Module.End K A) : A ⊗[K] A :=
  (tensorEquivDualHom K A A).symm (quadDualOp hB T)

/-- Definitional unfolding of `quadDualTensor`. -/
theorem quadDualTensor_def {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B)
    (T : Module.End K A) :
    quadDualTensor hB T = (tensorEquivDualHom K A A).symm (quadDualOp hB T) := rfl

/-- Contraction of `quadDualTensor hB T` recovers `quadDualOp hB T`. -/
@[simp, grind =] theorem tensorToHom_quadDualTensor {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (T : Module.End K A) :
    tensorToHom (quadDualTensor hB T) = quadDualOp hB T := by
  rw [quadDualTensor_def, ← tensorEquivDualHom_apply, LinearEquiv.apply_symm_apply]

/-- The $2$-tensor associated to `0 : Module.End K A` is `0`. -/
@[simp, grind =] theorem quadDualTensor_zero {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) :
    quadDualTensor hB (0 : Module.End K A) = 0 := by simp [quadDualTensor_def]

/-- Additivity of `quadDualTensor`. -/
@[simp] theorem quadDualTensor_add {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B)
    (T S : Module.End K A) :
    quadDualTensor hB (T + S) = quadDualTensor hB T + quadDualTensor hB S := by
  simp [quadDualTensor_def]

/-- Negation rule for `quadDualTensor`. -/
@[simp] theorem quadDualTensor_neg {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B)
    (T : Module.End K A) :
    quadDualTensor hB (-T) = -quadDualTensor hB T := by simp [quadDualTensor_def]

/-- Subtraction rule for `quadDualTensor`. -/
@[simp] theorem quadDualTensor_sub {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B)
    (T S : Module.End K A) :
    quadDualTensor hB (T - S) = quadDualTensor hB T - quadDualTensor hB S := by
  simp [quadDualTensor_def]

/-- Scalar linearity of `quadDualTensor`. -/
@[simp] theorem quadDualTensor_smul {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B)
    (c : K) (T : Module.End K A) :
    quadDualTensor hB (c • T) = c • quadDualTensor hB T := by simp [quadDualTensor_def]

/-- Reconstructing `r : A ⊗[K] A` from `(tensorToHom r) ∘ φ` via `quadDualTensor`. -/
theorem quadDualTensor_tensorToHom_comp {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (r : A ⊗[K] A) :
    quadDualTensor hB ((tensorToHom r).comp hB.toDualEquiv.toLinearMap) = r := by
  rw [quadDualTensor_def, quadDualOp_comp_toDualEquiv_left, ← tensorEquivDualHom_apply,
    LinearEquiv.symm_apply_apply]

/-- `quadDualTensor hB T` is a symmetric $2$-tensor if and only if `T` is self-adjoint for `B`. -/
theorem isSymmTensor_quadDualTensor_iff_isSelfAdjointEnd {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (T : Module.End K A) :
    IsSymmTensor (quadDualTensor hB T) ↔ IsSelfAdjointEnd B T := by
  rw [isSymmTensor_iff, isSelfAdjointEnd_iff_dual_symm hB T]
  constructor
  · intro h f g
    have hfg := congrArg (pairDualEval f g) h
    rw [pairDualEval_tensorSwap, ← dual_tensorToHom_apply, ← dual_tensorToHom_apply,
      tensorToHom_quadDualTensor] at hfg
    exact hfg.symm
  · intro h
    refine eq_of_forall_pairDualEval_eq fun f g ↦ ?_
    rw [pairDualEval_tensorSwap, ← dual_tensorToHom_apply, ← dual_tensorToHom_apply,
      tensorToHom_quadDualTensor]
    exact (h f g).symm

/-- `quadDualTensor hB T` is a skew-symmetric $2$-tensor if and only if `T` is skew-adjoint for
`B`. -/
theorem isSkewSymmTensor_quadDualTensor_iff_isSkewAdjointEnd {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (T : Module.End K A) :
    IsSkewSymmTensor (quadDualTensor hB T) ↔ IsSkewAdjointEnd B T := by
  rw [isSkewSymmTensor_iff, isSkewAdjointEnd_iff_dual_skew hB T]
  constructor
  · intro h f g
    have hfg := congrArg (pairDualEval f g) h
    rw [pairDualEval_tensorSwap, map_neg, ← dual_tensorToHom_apply, ← dual_tensorToHom_apply,
      tensorToHom_quadDualTensor] at hfg
    exact neg_eq_iff_eq_neg.mp hfg.symm
  · intro h
    refine eq_of_forall_pairDualEval_eq fun f g ↦ ?_
    rw [pairDualEval_tensorSwap, map_neg, ← dual_tensorToHom_apply, ← dual_tensorToHom_apply,
      tensorToHom_quadDualTensor]
    exact (neg_eq_iff_eq_neg.mpr (h f g)).symm

/-- `(tensorToHom r) ∘ φ` is self-adjoint for `B` if and only if `r` is symmetric. -/
theorem isSelfAdjointEnd_tensorToHom_comp_iff {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (r : A ⊗[K] A) :
    IsSelfAdjointEnd B ((tensorToHom r).comp hB.toDualEquiv.toLinearMap) ↔ IsSymmTensor r := by
  rw [← isSymmTensor_quadDualTensor_iff_isSelfAdjointEnd hB, quadDualTensor_tensorToHom_comp]

/-- `(tensorToHom r) ∘ φ` is skew-adjoint for `B` if and only if `r` is skew-symmetric. -/
theorem isSkewAdjointEnd_tensorToHom_comp_iff {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (r : A ⊗[K] A) :
    IsSkewAdjointEnd B ((tensorToHom r).comp hB.toDualEquiv.toLinearMap) ↔ IsSkewSymmTensor r := by
  rw [← isSkewSymmTensor_quadDualTensor_iff_isSkewAdjointEnd hB, quadDualTensor_tensorToHom_comp]
end QuadDualBridge

/-! ### 2. Lemma 3.12: Balanced bimodule endomorphisms and duality -/

section BalancedHelpers
variable {R A V M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Negating a balanced map yields a balanced map. -/
theorem IsBalanced.neg [AddCommGroup V] [Module R V] {lA rA : A →ₗ[R] Module.End R V}
    {β : V →ₗ[R] A} (hβ : IsBalanced lA rA β) : IsBalanced lA rA (-β) := by
  intro u v
  simp only [LinearMap.neg_apply, map_neg, hβ u v]

/-- Negating an `A`-invariant map yields an `A`-invariant map of the same mass. -/
theorem IsAInvariant.neg [AddCommGroup V] [Module R V] {lA rA : A →ₗ[R] Module.End R V} {κ : R}
    {β : V →ₗ[R] A} (hβ : IsAInvariant lA rA κ β) : IsAInvariant lA rA κ (-β) :=
  ⟨fun x u ↦ by simp only [LinearMap.neg_apply, mul_neg, smul_neg, hβ.1 x u],
   fun x u ↦ by simp only [LinearMap.neg_apply, neg_mul, smul_neg, hβ.2 x u]⟩

/-- Negating a balanced `A`-bimodule homomorphism yields a balanced `A`-bimodule homomorphism. -/
theorem IsBalancedBimoduleHom.neg [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup V]
    [Module R V] {lA rA : A →ₗ[R] Module.End R V} {β : V →ₗ[R] A}
    (hβ : IsBalancedBimoduleHom lA rA β) : IsBalancedBimoduleHom lA rA (-β) :=
  ⟨hβ.1.neg,
   ⟨fun a v ↦ by simp only [LinearMap.neg_apply, hβ.2.map_lA a v, LinearMap.mul_apply', mul_neg],
    fun a v ↦ by
      simp only [LinearMap.neg_apply, hβ.2.map_rA a v, LinearMap.flip_apply, LinearMap.mul_apply',
        neg_mul]⟩⟩

/-- Every `A`-bimodule endomorphism of the regular bimodule `(A, L_A, R_A)` is automatically
balanced. -/
theorem isBalanced_self_of_isBimoduleHom [SMulCommClass R A A] [IsScalarTower R A A]
    {β : Module.End R A}
    (hβ : IsBimoduleHom (mulLeft R (A := A)) (mulRight R (A := A)) (mulLeft R) (mulRight R) β) :
    IsBalanced (mulLeft R (A := A)) (mulRight R (A := A)) β := by
  intro x y
  change β x * y = x * β y
  have hL : β (x * y) = x * β y := hβ.map_lA x y
  have hR : β (x * y) = β x * y := hβ.map_rA y x
  exact hR.symm.trans hL

/-- On `(A, L_A, R_A)`, being a balanced `A`-bimodule endomorphism is equivalent to being an
`A`-bimodule endomorphism. -/
theorem isBalancedBimoduleHom_self_iff_isBimoduleHom [SMulCommClass R A A] [IsScalarTower R A A]
    (β : Module.End R A) :
    IsBalancedBimoduleHom (mulLeft R (A := A)) (mulRight R (A := A)) β ↔
      IsBimoduleHom (mulLeft R (A := A)) (mulRight R (A := A)) (mulLeft R) (mulRight R) β :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨isBalanced_self_of_isBimoduleHom h, h⟩⟩

/-- Negating the extension `β` preserves and reflects extended $\mathcal{O}$-operators of mass
`(κ, 0)`. -/
theorem isExtendedOOperator_neg_extension_zero_iff [NonUnitalNonAssocRing M] [Module R M]
    (lA rA : A →ₗ[R] Module.End R M) (lam κ : R) (β α : M →ₗ[R] A) :
    IsExtendedOOperator lA rA lam κ (0 : R) (-β) α ↔
      IsExtendedOOperator lA rA lam κ (0 : R) β α := by
  constructor <;> rintro ⟨hbal, hinv, _, hop⟩
  · refine ⟨by simpa using hbal.neg, by simpa using hinv.neg, isEquivalentMass_zero_mass _ _ _,
      fun u v ↦ ?_⟩
    simpa only [LinearMap.neg_apply, neg_mul_neg, zero_smul, add_zero] using hop u v
  · refine ⟨hbal.neg, hinv.neg, isEquivalentMass_zero_mass _ _ _, fun u v ↦ ?_⟩
    simpa only [LinearMap.neg_apply, neg_mul_neg, zero_smul, add_zero] using hop u v

/-- For a balanced `A`-bimodule endomorphism `β`, an extended $\mathcal{O}$-operator of weight `0`
and mass `(0, 0)` on `(A, L_A, R_A)` is equivalently a Rota–Baxter operator of weight `0`. -/
theorem isExtendedOOperator_self_zero_iff_isRotaBaxter [SMulCommClass R A A] [IsScalarTower R A A]
    {β : Module.End R A}
    (hβ : IsBalancedBimoduleHom (mulLeft R (A := A)) (mulRight R (A := A)) β)
    (T : Module.End R A) :
    IsExtendedOOperator (mulLeft R (A := A)) (mulRight R (A := A)) (0 : R) (0 : R) (0 : R) β T ↔
      IsRotaBaxterOperator R (0 : R) T := by
  simp only [isExtendedOOperator_iff, hβ.1, isAInvariant_zero_mass, isEquivalentMass_zero_mass,
    true_and, zero_smul, add_zero, sub_eq_zero, LinearMap.mul_apply', LinearMap.flip_apply,
    isRotaBaxterOperator_iff]
end BalancedHelpers

section Lemma312
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A] [Module.Finite K A]

/-- Conjugation by `hB.toDualEquiv` identifies `A`-bimodule endomorphisms of `(A, L_A, R_A)` with
coadjoint `A`-bimodule homomorphisms `(A^*, L_{A,\star}^*, -R_A^*) → (A, L_A, R_A)`. -/
theorem isBimoduleHom_quadDualOp_iff {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (β : Module.End K A) :
    IsBimoduleHom (mulLeft K (A := A)) (mulRight K (A := A)) (mulLeft K) (mulRight K) β ↔
      IsBimoduleHom (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
        (mulLeft K) (mulRight K) (quadDualOp hB β) :=
  ⟨fun h ↦ h.comp hB.toDualEquiv_symm_isBimoduleHom,
   fun h ↦ by simpa only [quadDualOp_comp_toDualEquiv] using h.comp hB.toDualEquiv_isBimoduleHom⟩

/-- **Lemma 3.12**: for a self-adjoint endomorphism `β : Module.End K A`
on a finite-dimensional algebra with quadratic bilinear form `B`, `β` is a balanced `A`-bimodule
endomorphism of `(A, L_A, R_A)` if and only if `quadDualOp hB β = β ∘ φ⁻¹` is a balanced
`A`-bimodule homomorphism from `(A^*, L_{A,\star}^*, -R_A^*)` to `(A, L_A, R_A)`. -/
theorem isBalancedBimoduleHom_quadDualOp_iff {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) {β : Module.End K A} (hβ : IsSelfAdjointEnd B β) :
    IsBalancedBimoduleHom (mulLeft K (A := A)) (mulRight K (A := A)) β ↔
      IsBalancedBimoduleHom (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
        (quadDualOp hB β) := by
  have hsymm : IsSymmTensor (quadDualTensor hB β) :=
    (isSymmTensor_quadDualTensor_iff_isSelfAdjointEnd hB β).mpr hβ
  have hbalEquiv := isBalanced_iff_isBimoduleHom_of_isSymm hsymm
  rw [tensorToHom_quadDualTensor] at hbalEquiv
  rw [isBalancedBimoduleHom_self_iff_isBimoduleHom, isBalancedBimoduleHom_iff,
    isBimoduleHom_quadDualOp_iff hB β]
  exact ⟨fun h ↦ ⟨hbalEquiv.mpr h, h⟩, fun h ↦ h.2⟩

/-- **Lemma 3.12 (case `β = id`)**: `φ⁻¹ : A^* →ₗ[K] A` is a balanced `A`-bimodule homomorphism
from `(A^*, L_{A,\star}^*, -R_A^*)` to `(A, L_A, R_A)`. -/
theorem isBalancedBimoduleHom_toDualEquiv_symm {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) :
    IsBalancedBimoduleHom (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
      hB.toDualEquiv.symm.toLinearMap := by
  rw [← quadDualOp_id hB, ← isBalancedBimoduleHom_quadDualOp_iff hB (isSelfAdjointEnd_id B)]
  exact isBalancedBimoduleHom_id

/-- **Lemma 3.12 (tensor invariance form)**: for self-adjoint `β : Module.End K A`, the symmetric
$2$-tensor `quadDualTensor hB β` is invariant if and only if `β` is a balanced `A`-bimodule
endomorphism of `(A, L_A, R_A)`. -/
theorem isInvariantTensor_quadDualTensor_iff {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) {β : Module.End K A} (hβ : IsSelfAdjointEnd B β) :
    IsInvariantTensor (quadDualTensor hB β) ↔
      IsBalancedBimoduleHom (mulLeft K (A := A)) (mulRight K (A := A)) β := by
  have hsymm : IsSymmTensor (quadDualTensor hB β) :=
    (isSymmTensor_quadDualTensor_iff_isSelfAdjointEnd hB β).mpr hβ
  rw [isInvariantTensor_iff_isBalancedBimoduleHom hsymm, tensorToHom_quadDualTensor,
    ← isBalancedBimoduleHom_quadDualOp_iff hB hβ]

/-- The symmetric $2$-tensor `quadDualTensor hB LinearMap.id` associated to `φ⁻¹` is invariant. -/
theorem isInvariantTensor_quadDualTensor_id {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) :
    IsInvariantTensor (quadDualTensor hB LinearMap.id) :=
  (isInvariantTensor_quadDualTensor_iff hB (isSelfAdjointEnd_id B)).mpr isBalancedBimoduleHom_id
end Lemma312

/-! ### 3. Proposition 3.13, repair, and counterexample -/

section Prop313
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A] [Module.Finite K A]

/-- **Proposition 3.13(i)**: for a self-adjoint balanced `A`-bimodule
endomorphism `β`, an endomorphism `T : Module.End K A` is an extended $\mathcal{O}$-operator of
weight `0` with extension `β` of mass `(κ, 0)` on `(A, L_A, R_A)` if and only if `quadDualOp hB T`
is a pure-bimodule extended $\mathcal{O}$-operator with extension `quadDualOp hB β` of mass `κ` on
`(A^*, L_{A,\star}^*, -R_A^*)`. -/
theorem isExtendedOOperator_iff_quadDualOp {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) {β : Module.End K A}
    (hβ_hom : IsBalancedBimoduleHom (mulLeft K (A := A)) (mulRight K (A := A)) β)
    (hβ_sa : IsSelfAdjointEnd B β) (κ : K) (T : Module.End K A) :
    IsExtendedOOperator (mulLeft K (A := A)) (mulRight K (A := A)) (0 : K) κ (0 : K) β T ↔
      IsBimoduleExtendedOOperator (dualRep (mulSymm K (A := A))) (-dualRep (mulRight K (A := A)))
        κ (quadDualOp hB β) (quadDualOp hB T) := by
  have hβ_dual := (isBalancedBimoduleHom_quadDualOp_iff hB hβ_sa).mp hβ_hom
  rw [isExtendedOOperator_iff, isBimoduleExtendedOOperator_iff]
  constructor
  · rintro ⟨_, _, _, hop⟩
    refine ⟨hβ_dual.1, hβ_dual.isAInvariant κ, fun a' b' ↦ ?_⟩
    have h := hop (hB.toDualEquiv.symm a') (hB.toDualEquiv.symm b')
    simp only [LinearMap.mul_apply', LinearMap.flip_apply, zero_smul, add_zero] at h
    simpa only [quadDualOp_apply, map_add, hB.toDualEquiv_symm_dualRep_mulSymm,
      hB.toDualEquiv_symm_neg_dualRep_mulRight] using h
  · rintro ⟨_, _, hop⟩
    refine ⟨hβ_hom.1, hβ_hom.isAInvariant κ, isEquivalentMass_zero_mass _ _ _, fun x y ↦ ?_⟩
    have h := hop (hB.toDualEquiv x) (hB.toDualEquiv y)
    simp only [quadDualOp_apply, map_add, hB.toDualEquiv_symm_dualRep_mulSymm,
      hB.toDualEquiv_symm_neg_dualRep_mulRight, LinearEquiv.symm_apply_apply] at h
    simpa only [LinearMap.mul_apply', LinearMap.flip_apply, zero_smul, add_zero, map_add] using h

/-- **Proposition 3.13(ii) (`+` sign)**: when `2 ≠ 0`, `β` is a self-adjoint balanced `A`-bimodule
endomorphism, and `T` is skew-adjoint for `B`, `quadDualTensor hB T + quadDualTensor hB β` solves
ENYBE of mass `(κ + 1) / 4` if and only if `T` is an extended $\mathcal{O}$-operator of weight `0`
with extension `β` of mass `(κ, 0)` on `(A, L_A, R_A)`. -/
theorem isENYBESolution_quadDualTensor_add_iff {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) {β : Module.End K A}
    (hβ_hom : IsBalancedBimoduleHom (mulLeft K (A := A)) (mulRight K (A := A)) β)
    (hβ_sa : IsSelfAdjointEnd B β) (h2 : (2 : K) ≠ 0) {T : Module.End K A}
    (hT_skew : IsSkewAdjointEnd B T) (κ : K) :
    IsENYBESolution ((κ + 1) / 4) (quadDualTensor hB T + quadDualTensor hB β) ↔
      IsExtendedOOperator (mulLeft K (A := A)) (mulRight K (A := A)) (0 : K) κ (0 : K) β T := by
  have hT_sk : IsSkewSymmTensor (quadDualTensor hB T) :=
    (isSkewSymmTensor_quadDualTensor_iff_isSkewAdjointEnd hB T).mpr hT_skew
  have hβ_sy : IsSymmTensor (quadDualTensor hB β) :=
    (isSymmTensor_quadDualTensor_iff_isSelfAdjointEnd hB β).mpr hβ_sa
  have hsymmPart :
      tensorSymmPart (quadDualTensor hB T + quadDualTensor hB β) = quadDualTensor hB β := by
    rw [tensorSymmPart_add, tensorSymmPart_eq_zero_of_isSkewSymm hT_sk,
      tensorSymmPart_eq_self_of_isSymm h2 hβ_sy, zero_add]
  have hskewPart :
      tensorSkewPart (quadDualTensor hB T + quadDualTensor hB β) = quadDualTensor hB T := by
    rw [tensorSkewPart_add, tensorSkewPart_eq_self_of_isSkewSymm h2 hT_sk,
      tensorSkewPart_eq_zero_of_isSymm hβ_sy, add_zero]
  have hinv : IsInvariantTensor (tensorSymmPart (quadDualTensor hB T + quadDualTensor hB β)) := by
    rw [hsymmPart]
    exact (isInvariantTensor_quadDualTensor_iff hB hβ_sa).mpr hβ_hom
  rw [isENYBESolution_iff_isBimoduleExtendedOOperator h2 hinv κ, rSymmHom_def, rSkewHom_def,
    hsymmPart, hskewPart, tensorToHom_quadDualTensor, tensorToHom_quadDualTensor,
    ← isExtendedOOperator_iff_quadDualOp hB hβ_hom hβ_sa κ T]

/-- **Proposition 3.13(ii) (`-` sign)**: when `2 ≠ 0`, `β` is a self-adjoint balanced `A`-bimodule
endomorphism, and `T` is skew-adjoint for `B`, `quadDualTensor hB T - quadDualTensor hB β` solves
ENYBE of mass `(κ + 1) / 4` if and only if `T` is an extended $\mathcal{O}$-operator of weight `0`
with extension `β` of mass `(κ, 0)` on `(A, L_A, R_A)`. -/
theorem isENYBESolution_quadDualTensor_sub_iff {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) {β : Module.End K A}
    (hβ_hom : IsBalancedBimoduleHom (mulLeft K (A := A)) (mulRight K (A := A)) β)
    (hβ_sa : IsSelfAdjointEnd B β) (h2 : (2 : K) ≠ 0) {T : Module.End K A}
    (hT_skew : IsSkewAdjointEnd B T) (κ : K) :
    IsENYBESolution ((κ + 1) / 4) (quadDualTensor hB T - quadDualTensor hB β) ↔
      IsExtendedOOperator (mulLeft K (A := A)) (mulRight K (A := A)) (0 : K) κ (0 : K) β T := by
  rw [sub_eq_add_neg, ← quadDualTensor_neg,
    isENYBESolution_quadDualTensor_add_iff hB hβ_hom.neg hβ_sa.neg h2 hT_skew κ,
    isExtendedOOperator_neg_extension_zero_iff]

/-- **Proposition 3.13(ii) (first bullet, `κ = -1`, `+` sign)**: `quadDualTensor hB T +
quadDualTensor hB β` solves NYBE if and only if `T` is an extended $\mathcal{O}$-operator of weight
`0` with extension `β` of mass `(-1, 0)`. -/
theorem isNYBESolution_quadDualTensor_add_iff {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) {β : Module.End K A}
    (hβ_hom : IsBalancedBimoduleHom (mulLeft K (A := A)) (mulRight K (A := A)) β)
    (hβ_sa : IsSelfAdjointEnd B β) (h2 : (2 : K) ≠ 0) {T : Module.End K A}
    (hT_skew : IsSkewAdjointEnd B T) :
    IsNYBESolution (quadDualTensor hB T + quadDualTensor hB β) ↔
      IsExtendedOOperator (mulLeft K (A := A)) (mulRight K (A := A)) (0 : K) (-1 : K) (0 : K)
        β T := by
  have h := isENYBESolution_quadDualTensor_add_iff hB hβ_hom hβ_sa h2 hT_skew (-1 : K)
  rwa [show ((-1 : K) + 1) / 4 = 0 by norm_num, isENYBESolution_zero_mass_iff_isNYBESolution] at h

/-- **Proposition 3.13(ii) (first bullet, `κ = -1`, `-` sign)**: `quadDualTensor hB T -
quadDualTensor hB β` solves NYBE if and only if `T` is an extended $\mathcal{O}$-operator of weight
`0` with extension `β` of mass `(-1, 0)`. -/
theorem isNYBESolution_quadDualTensor_sub_iff {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) {β : Module.End K A}
    (hβ_hom : IsBalancedBimoduleHom (mulLeft K (A := A)) (mulRight K (A := A)) β)
    (hβ_sa : IsSelfAdjointEnd B β) (h2 : (2 : K) ≠ 0) {T : Module.End K A}
    (hT_skew : IsSkewAdjointEnd B T) :
    IsNYBESolution (quadDualTensor hB T - quadDualTensor hB β) ↔
      IsExtendedOOperator (mulLeft K (A := A)) (mulRight K (A := A)) (0 : K) (-1 : K) (0 : K)
        β T := by
  have h := isENYBESolution_quadDualTensor_sub_iff hB hβ_hom hβ_sa h2 hT_skew (-1 : K)
  rwa [show ((-1 : K) + 1) / 4 = 0 by norm_num, isENYBESolution_zero_mass_iff_isNYBESolution] at h

/-- **Proposition 3.13(ii) (second bullet, `κ = 0`, repaired, `+` sign)**: specializing Part (ii)
at `κ = 0` yields mass `(0 + 1) / 4 = 4⁻¹`, so `quadDualTensor hB T + quadDualTensor hB β` solves
ENYBE of mass `4⁻¹` if and only if `T` is a Rota–Baxter operator of weight `0`. -/
theorem isENYBESolution_quarter_quadDualTensor_add_iff {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) {β : Module.End K A}
    (hβ_hom : IsBalancedBimoduleHom (mulLeft K (A := A)) (mulRight K (A := A)) β)
    (hβ_sa : IsSelfAdjointEnd B β) (h2 : (2 : K) ≠ 0) {T : Module.End K A}
    (hT_skew : IsSkewAdjointEnd B T) :
    IsENYBESolution (4⁻¹ : K) (quadDualTensor hB T + quadDualTensor hB β) ↔
      IsRotaBaxterOperator K (0 : K) T := by
  have h := isENYBESolution_quadDualTensor_add_iff hB hβ_hom hβ_sa h2 hT_skew (0 : K)
  rw [zero_add, one_div, isExtendedOOperator_self_zero_iff_isRotaBaxter hβ_hom] at h
  exact h

/-- **Proposition 3.13(ii) (second bullet, `κ = 0`, repaired, `-` sign)**: specializing Part (ii)
at `κ = 0` yields mass `4⁻¹`, so `quadDualTensor hB T - quadDualTensor hB β` solves ENYBE of mass
`4⁻¹` if and only if `T` is a Rota–Baxter operator of weight `0`. -/
theorem isENYBESolution_quarter_quadDualTensor_sub_iff {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) {β : Module.End K A}
    (hβ_hom : IsBalancedBimoduleHom (mulLeft K (A := A)) (mulRight K (A := A)) β)
    (hβ_sa : IsSelfAdjointEnd B β) (h2 : (2 : K) ≠ 0) {T : Module.End K A}
    (hT_skew : IsSkewAdjointEnd B T) :
    IsENYBESolution (4⁻¹ : K) (quadDualTensor hB T - quadDualTensor hB β) ↔
      IsRotaBaxterOperator K (0 : K) T := by
  have h := isENYBESolution_quadDualTensor_sub_iff hB hβ_hom hβ_sa h2 hT_skew (0 : K)
  rw [zero_add, one_div, isExtendedOOperator_self_zero_iff_isRotaBaxter hβ_hom] at h
  exact h

/-- **Proposition 3.13(ii) (`β = 0` specialization, arbitrary characteristic)**: for skew-adjoint
`T : Module.End K A`, `quadDualTensor hB T` solves NYBE if and only if `T` is a Rota–Baxter
operator of weight `0`. -/
theorem isNYBESolution_quadDualTensor_iff_isRotaBaxter_zero {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) {T : Module.End K A} (hT_skew : IsSkewAdjointEnd B T) :
    IsNYBESolution (quadDualTensor hB T) ↔ IsRotaBaxterOperator K (0 : K) T := by
  have hsk : IsSkewSymmTensor (quadDualTensor hB T) :=
    (isSkewSymmTensor_quadDualTensor_iff_isSkewAdjointEnd hB T).mpr hT_skew
  have h0_hom : IsBalancedBimoduleHom (mulLeft K (A := A)) (mulRight K (A := A))
      (0 : Module.End K A) := ⟨isBalanced_zero _ _, isBimoduleHom_zero _ _ _ _⟩
  rw [isNYBESolution_iff_isBimoduleOOperator hsk, tensorToHom_quadDualTensor,
    ← isBimoduleExtendedOOperator_zero_iff_isBimoduleOOperator _ _ (0 : K),
    ← quadDualOp_zero hB, ← isExtendedOOperator_iff_quadDualOp hB h0_hom (isSelfAdjointEnd_zero B),
    isExtendedOOperator_zero_iff_isOOperator, isOOperator_self_iff_isRotaBaxterOperator]
end Prop313

/-- **Counterexample to the `κ = 0` NYBE bullet of Proposition 3.13(ii)**: on the genuine
$3$-dimensional non-associative, non-commutative quadratic Novikov `ℚ`-algebra
`(QuadNovikov3 ℚ, *, QuadNovikov3.quadForm3)`, take `T = 0` and `β = LinearMap.id`. All standing
hypotheses of Proposition 3.13(ii) hold and `T` is a Rota–Baxter operator of weight `0`; both
`quadDualTensor hB T ± quadDualTensor hB β` solve ENYBE of mass `4⁻¹`, yet neither solves NYBE. -/
theorem counterexample_prop_dual_exo_kappa_zero_nybe :
    let B := QuadNovikov3.quadForm3 (R := ℚ)
    let hB := QuadNovikov3.isQuadraticBilinForm_quadForm3
    let T : Module.End ℚ (QuadNovikov3 ℚ) := 0
    let β : Module.End ℚ (QuadNovikov3 ℚ) := LinearMap.id
    IsBalancedBimoduleHom (mulLeft ℚ (A := QuadNovikov3 ℚ)) (mulRight ℚ (A := QuadNovikov3 ℚ)) β ∧
      IsSelfAdjointEnd B β ∧ IsSkewAdjointEnd B T ∧ IsRotaBaxterOperator ℚ (0 : ℚ) T ∧
      IsENYBESolution (4⁻¹ : ℚ) (quadDualTensor hB T + quadDualTensor hB β) ∧
      IsENYBESolution (4⁻¹ : ℚ) (quadDualTensor hB T - quadDualTensor hB β) ∧
      ¬ IsNYBESolution (quadDualTensor hB T + quadDualTensor hB β) ∧
      ¬ IsNYBESolution (quadDualTensor hB T - quadDualTensor hB β) := by
  let B := QuadNovikov3.quadForm3 (R := ℚ)
  let hB := QuadNovikov3.isQuadraticBilinForm_quadForm3
  let T : Module.End ℚ (QuadNovikov3 ℚ) := 0
  let β : Module.End ℚ (QuadNovikov3 ℚ) := LinearMap.id
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hβ_hom : IsBalancedBimoduleHom (mulLeft ℚ (A := QuadNovikov3 ℚ))
      (mulRight ℚ (A := QuadNovikov3 ℚ)) β := isBalancedBimoduleHom_id
  have hβ_sa : IsSelfAdjointEnd B β := isSelfAdjointEnd_id B
  have hT_sk : IsSkewAdjointEnd B T := isSkewAdjointEnd_zero B
  have hT_rb : IsRotaBaxterOperator ℚ (0 : ℚ) T := isRotaBaxterOperator_zero ℚ 0
  have hnotExt :
      ¬ IsExtendedOOperator (mulLeft ℚ (A := QuadNovikov3 ℚ)) (mulRight ℚ (A := QuadNovikov3 ℚ))
          (0 : ℚ) (-1 : ℚ) (0 : ℚ) β T := by
    intro h
    have h11 := h.2.2.2 QuadNovikov3.e₁ QuadNovikov3.e₁
    have hx2 := congrArg QuadNovikov3.x₂ h11
    simp [T, β] at hx2
  refine ⟨hβ_hom, hβ_sa, hT_sk, hT_rb,
    (isENYBESolution_quarter_quadDualTensor_add_iff hB hβ_hom hβ_sa h2 hT_sk).mpr hT_rb,
    (isENYBESolution_quarter_quadDualTensor_sub_iff hB hβ_hom hβ_sa h2 hT_sk).mpr hT_rb,
    fun h ↦ hnotExt ((isNYBESolution_quadDualTensor_add_iff hB hβ_hom hβ_sa h2 hT_sk).mp h),
    fun h ↦ hnotExt ((isNYBESolution_quadDualTensor_sub_iff hB hβ_hom hβ_sa h2 hT_sk).mp h)⟩

/-! ### 4. Corollary 3.14: ENYBE and NYBE solutions via `αBar` and `βBar` -/

section Cor314
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] [Module.Finite K A]

/-- For any $2$-tensor `r : A ⊗[K] A`, `αBar = (rSkewHom r) ∘ φ` is skew-adjoint for `B`. -/
theorem isSkewAdjointEnd_rSkewHom_comp {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (r : A ⊗[K] A) :
    IsSkewAdjointEnd B ((rSkewHom r).comp hB.toDualEquiv.toLinearMap) :=
  (isSkewAdjointEnd_tensorToHom_comp_iff hB (tensorSkewPart r)).mpr
    (isSkewSymmTensor_tensorSkewPart r)

/-- For any $2$-tensor `r : A ⊗[K] A`, `βBar = (rSymmHom r) ∘ φ` is self-adjoint for `B`. -/
theorem isSelfAdjointEnd_rSymmHom_comp {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (r : A ⊗[K] A) :
    IsSelfAdjointEnd B ((rSymmHom r).comp hB.toDualEquiv.toLinearMap) :=
  (isSelfAdjointEnd_tensorToHom_comp_iff hB (tensorSymmPart r)).mpr (isSymmTensor_tensorSymmPart r)

variable [SMulCommClass K A A] [IsScalarTower K A A]

/-- If `tensorSymmPart r` is invariant, then `βBar = (rSymmHom r) ∘ φ` is a balanced `A`-bimodule
endomorphism of `(A, L_A, R_A)`. -/
theorem isBalancedBimoduleHom_rSymmHom_comp {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) {r : A ⊗[K] A} (hinv : IsInvariantTensor (tensorSymmPart r)) :
    IsBalancedBimoduleHom (mulLeft K (A := A)) (mulRight K (A := A))
      ((rSymmHom r).comp hB.toDualEquiv.toLinearMap) := by
  rw [isBalancedBimoduleHom_quadDualOp_iff hB (isSelfAdjointEnd_rSymmHom_comp hB r),
    quadDualOp_comp_toDualEquiv_left]
  exact isBalancedBimoduleHom_rSymmHom hinv

/-- **Corollary 3.14(i)**: when `2 ≠ 0` and `tensorSymmPart r` is invariant,
`r` solves ENYBE of mass `(κ + 1) / 4` if and only if `(rSkewHom r) ∘ φ` is an extended
$\mathcal{O}$-operator of weight `0` with extension `(rSymmHom r) ∘ φ` of mass `(κ, 0)` on
`(A, L_A, R_A)`. -/
theorem isENYBESolution_iff_isExtendedOOperator_comp_toDualEquiv {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) (κ : K) :
    IsENYBESolution ((κ + 1) / 4) r ↔
      IsExtendedOOperator (mulLeft K (A := A)) (mulRight K (A := A)) (0 : K) κ (0 : K)
        ((rSymmHom r).comp hB.toDualEquiv.toLinearMap)
        ((rSkewHom r).comp hB.toDualEquiv.toLinearMap) := by
  have h := isENYBESolution_quadDualTensor_add_iff hB
    (isBalancedBimoduleHom_rSymmHom_comp hB hinv)
    (isSelfAdjointEnd_rSymmHom_comp hB r) h2 (isSkewAdjointEnd_rSkewHom_comp hB r) κ
  rwa [rSkewHom_def, rSymmHom_def, quadDualTensor_tensorToHom_comp,
    quadDualTensor_tensorToHom_comp, tensorSkewPart_add_tensorSymmPart h2] at h

/-- **Corollary 3.14(ii) (general case)**: when `2 ≠ 0` and `tensorSymmPart r` is invariant, `r`
solves NYBE if and only if `(rSkewHom r) ∘ φ` is an extended $\mathcal{O}$-operator of weight `0`
with extension `(rSymmHom r) ∘ φ` of mass `(-1, 0)` on `(A, L_A, R_A)`. -/
theorem isNYBESolution_iff_isExtendedOOperator_neg_one_comp_toDualEquiv
    {B : LinearMap.BilinForm K A} (hB : IsQuadraticBilinForm B) (h2 : (2 : K) ≠ 0)
    {r : A ⊗[K] A} (hinv : IsInvariantTensor (tensorSymmPart r)) :
    IsNYBESolution r ↔
      IsExtendedOOperator (mulLeft K (A := A)) (mulRight K (A := A)) (0 : K) (-1 : K) (0 : K)
        ((rSymmHom r).comp hB.toDualEquiv.toLinearMap)
        ((rSkewHom r).comp hB.toDualEquiv.toLinearMap) := by
  have h := isENYBESolution_iff_isExtendedOOperator_comp_toDualEquiv hB h2 hinv (-1 : K)
  rwa [show ((-1 : K) + 1) / 4 = 0 by norm_num, isENYBESolution_zero_mass_iff_isNYBESolution] at h

/-- **Corollary 3.14(ii) (skew-symmetric case, arbitrary characteristic)**: if `r : A ⊗[K] A` is
skew-symmetric, then `r` solves NYBE if and only if `(tensorToHom r) ∘ φ` is a Rota–Baxter operator
of weight `0` on `A`. -/
theorem isNYBESolution_iff_isRotaBaxter_zero_of_isSkewSymm {B : LinearMap.BilinForm K A}
    (hB : IsQuadraticBilinForm B) {r : A ⊗[K] A} (hskew : IsSkewSymmTensor r) :
    IsNYBESolution r ↔
      IsRotaBaxterOperator K (0 : K) ((tensorToHom r).comp hB.toDualEquiv.toLinearMap) := by
  have hsk : IsSkewAdjointEnd B ((tensorToHom r).comp hB.toDualEquiv.toLinearMap) :=
    (isSkewAdjointEnd_tensorToHom_comp_iff hB r).mpr hskew
  have h := isNYBESolution_quadDualTensor_iff_isRotaBaxter_zero hB hsk
  rwa [quadDualTensor_tensorToHom_comp] at h
end Cor314

/-! ### 5. Non-vacuity witness on `QuadNovikov3 ℚ` -/

section NonVacuity

private def quadNovikov3SkewRB : Module.End ℚ (QuadNovikov3 ℚ) where
  toFun a := ⟨0, -a.x₁, a.x₂⟩
  map_add' _ _ := QuadNovikov3.ext (by simp) (by simp; ring) rfl
  map_smul' _ _ := QuadNovikov3.ext (by simp) (by simp) rfl

private def quadNovikov3SymmEnd : Module.End ℚ (QuadNovikov3 ℚ) where
  toFun a := ⟨0, 0, a.x₁⟩
  map_add' _ _ := QuadNovikov3.ext (by simp) (by simp) rfl
  map_smul' _ _ := QuadNovikov3.ext (by simp) (by simp) rfl

/-- **Non-vacuity witness for Section 3.2**: on the $3$-dimensional non-associative,
non-commutative quadratic Novikov `ℚ`-algebra `(QuadNovikov3 ℚ, *, quadForm3)`, there exist a
nonzero skew-adjoint endomorphism `T` and a nonzero self-adjoint balanced `A`-bimodule endomorphism
`β` such that `r = quadDualTensor hB T + quadDualTensor hB β` is a non-symmetric, non-skew-symmetric
$2$-tensor with invariant symmetric part solving NYBE and ENYBE of every mass `ε`. -/
theorem exists_nonSkew_quadratic_nybeSolution :
    let B := QuadNovikov3.quadForm3 (R := ℚ)
    let hB := QuadNovikov3.isQuadraticBilinForm_quadForm3
    ∃ (T β : Module.End ℚ (QuadNovikov3 ℚ)),
      T ≠ 0 ∧ β ≠ 0 ∧ IsSkewAdjointEnd B T ∧ IsSelfAdjointEnd B β ∧
      IsBalancedBimoduleHom (mulLeft ℚ (A := QuadNovikov3 ℚ)) (mulRight ℚ (A := QuadNovikov3 ℚ)) β ∧
      tensorSkewPart (quadDualTensor hB T + quadDualTensor hB β) ≠ 0 ∧
      tensorSymmPart (quadDualTensor hB T + quadDualTensor hB β) ≠ 0 ∧
      IsInvariantTensor (tensorSymmPart (quadDualTensor hB T + quadDualTensor hB β)) ∧
      IsNYBESolution (quadDualTensor hB T + quadDualTensor hB β) ∧
      ∀ ε : ℚ, IsENYBESolution ε (quadDualTensor hB T + quadDualTensor hB β) := by
  let B := QuadNovikov3.quadForm3 (R := ℚ)
  let hB := QuadNovikov3.isQuadraticBilinForm_quadForm3
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hT_ne : quadNovikov3SkewRB ≠ 0 := fun h ↦ by
    have hx := congrArg (fun f : Module.End ℚ (QuadNovikov3 ℚ) ↦ (f QuadNovikov3.e₁).x₂) h
    simp [quadNovikov3SkewRB] at hx
  have hβ_ne : quadNovikov3SymmEnd ≠ 0 := fun h ↦ by
    have hx := congrArg (fun f : Module.End ℚ (QuadNovikov3 ℚ) ↦ (f QuadNovikov3.e₁).x₃) h
    simp [quadNovikov3SymmEnd] at hx
  have hT_sk : IsSkewAdjointEnd B quadNovikov3SkewRB := fun a b ↦ by
    simp [B, quadNovikov3SkewRB]; ring
  have hβ_sa : IsSelfAdjointEnd B quadNovikov3SymmEnd := fun a b ↦ by
    simp [B, quadNovikov3SymmEnd]
  have hβ_hom : IsBalancedBimoduleHom (mulLeft ℚ (A := QuadNovikov3 ℚ))
      (mulRight ℚ (A := QuadNovikov3 ℚ)) quadNovikov3SymmEnd := by
    rw [isBalancedBimoduleHom_self_iff_isBimoduleHom]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext <;> simp [quadNovikov3SymmEnd]
  have hExt : ∀ κ : ℚ,
      IsExtendedOOperator (mulLeft ℚ (A := QuadNovikov3 ℚ)) (mulRight ℚ (A := QuadNovikov3 ℚ))
        (0 : ℚ) κ (0 : ℚ) quadNovikov3SymmEnd quadNovikov3SkewRB := fun κ ↦
    ⟨hβ_hom.1, hβ_hom.isAInvariant κ, isEquivalentMass_zero_mass _ _ _, fun x y ↦
      QuadNovikov3.ext (by simp [quadNovikov3SkewRB, quadNovikov3SymmEnd])
        (by simp [quadNovikov3SkewRB, quadNovikov3SymmEnd])
        (by simp [quadNovikov3SkewRB, quadNovikov3SymmEnd])⟩
  have hskewPart :
      tensorSkewPart (quadDualTensor hB quadNovikov3SkewRB +
        quadDualTensor hB quadNovikov3SymmEnd) = quadDualTensor hB quadNovikov3SkewRB := by
    rw [tensorSkewPart_add,
      tensorSkewPart_eq_self_of_isSkewSymm h2
        ((isSkewSymmTensor_quadDualTensor_iff_isSkewAdjointEnd hB _).mpr hT_sk),
      tensorSkewPart_eq_zero_of_isSymm
        ((isSymmTensor_quadDualTensor_iff_isSelfAdjointEnd hB _).mpr hβ_sa), add_zero]
  have hsymmPart :
      tensorSymmPart (quadDualTensor hB quadNovikov3SkewRB +
        quadDualTensor hB quadNovikov3SymmEnd) = quadDualTensor hB quadNovikov3SymmEnd := by
    rw [tensorSymmPart_add,
      tensorSymmPart_eq_zero_of_isSkewSymm
        ((isSkewSymmTensor_quadDualTensor_iff_isSkewAdjointEnd hB _).mpr hT_sk),
      tensorSymmPart_eq_self_of_isSymm h2
        ((isSymmTensor_quadDualTensor_iff_isSelfAdjointEnd hB _).mpr hβ_sa), zero_add]
  refine ⟨quadNovikov3SkewRB, quadNovikov3SymmEnd, hT_ne, hβ_ne, hT_sk, hβ_sa, hβ_hom,
    fun h ↦ hT_ne ?_, fun h ↦ hβ_ne ?_, ?_,
    (isNYBESolution_quadDualTensor_add_iff hB hβ_hom hβ_sa h2 hT_sk).mpr (hExt (-1 : ℚ)),
    fun ε ↦ ?_⟩
  · rw [hskewPart] at h
    have h0 := congrArg (fun t ↦ (tensorToHom t).comp hB.toDualEquiv.toLinearMap) h
    simpa only [tensorToHom_quadDualTensor, quadDualOp_comp_toDualEquiv, map_zero,
      LinearMap.zero_comp] using h0
  · rw [hsymmPart] at h
    have h0 := congrArg (fun t ↦ (tensorToHom t).comp hB.toDualEquiv.toLinearMap) h
    simpa only [tensorToHom_quadDualTensor, quadDualOp_comp_toDualEquiv, map_zero,
      LinearMap.zero_comp] using h0
  · rw [hsymmPart]
    exact (isInvariantTensor_quadDualTensor_iff hB hβ_sa).mpr hβ_hom
  · have hE := (isENYBESolution_quadDualTensor_add_iff hB hβ_hom hβ_sa h2 hT_sk
      (4 * ε - 1)).mpr (hExt (4 * ε - 1))
    rwa [show (4 * ε - 1 + 1) / 4 = ε by ring] at hE
end NonVacuity

end Papers.arxiv_2505_20735
