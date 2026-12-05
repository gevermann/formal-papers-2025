module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Anitchéou, Sylvain Attan,
   "Representations of weighted Rota-Baxter Jacobi-Jordan algebras", arXiv:2508.09394,
   https://arxiv.org/abs/2508.09394. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Algebra.NonAssociative.JacobiJordan.Basic
public import PaperLib.Algebra.NonAssociative.RotaBaxter.NonAssoc

/-!
# Representations of Weighted Rota–Baxter Jacobi–Jordan Algebras

This module formalizes Section 2 of Jules Anitchéou and Sylvain Attan,
*Representations of weighted Rota-Baxter Jacobi-Jordan algebras* (`arXiv:2508.09394v1`):

1. **Weighted Rota–Baxter Jacobi–Jordan algebras and symmetries**: Definition 2.1,
   Definition 2.3, and Example 2.4 covering the identity operator of
   weight `-1`, scalar scaling `μ • I`, automorphism conjugation `ψ⁻¹ ∘ I ∘ ψ`, and affine
   conjugation `-w • id - I`.
2. **Representations and constructions**: Definition 2.8, Definition 2.9, Example 2.10 (adjoint,
identity, and scalar-scaled representations),
   Proposition 2.11 (conjugate representation `(V, -w • id - T)`), Proposition 2.12 (direct sum of
   representations), Proposition 2.13 (endomorphism representation `(End_R(V), \hat{T})`),
   Proposition 2.14 and Theorem 2.15 (semidirect product characterization).
3. **Twisted algebra representations and idempotent/dual constructions**: Proposition 2.16,
Theorem 2.17 and Remark 2.18 (`\bar{ρ}`), Theorem 2.19
   (`\label{Ta}`, `\tilde{ρ}`), Proposition 2.20 (quasi-idempotent and idempotent operators on
   `LinearMap.range I`), and Proposition 2.21 (dual representation `(V*, ρ*, T*)` at weight `0`).

## Main declarations

- `Papers.arxiv_2508_09394.IsWeightedRotaBaxterOp`,
  `Papers.arxiv_2508_09394.IsWeightedRotaBaxterHom`,
  `Papers.arxiv_2508_09394.IsWeightedRotaBaxterIso`
- `Papers.arxiv_2508_09394.example_id_isWeightedRotaBaxterOp`,
  `Papers.arxiv_2508_09394.example_smul_isWeightedRotaBaxterOp`,
  `Papers.arxiv_2508_09394.example_conjEquiv_isWeightedRotaBaxterOp`,
  `Papers.arxiv_2508_09394.example_conjOp_isWeightedRotaBaxterOp`
- `Papers.arxiv_2508_09394.IsRBJacobiJordanRep`,
  `Papers.arxiv_2508_09394.prop_conjOp_isRBJacobiJordanRep`,
  `Papers.arxiv_2508_09394.prop_directSum_isRBJacobiJordanRep`,
  `Papers.arxiv_2508_09394.prop_end_isRBJacobiJordanRep`
- `Papers.arxiv_2508_09394.prop_semidirect_isRBJacobiJordan`,
  `Papers.arxiv_2508_09394.thm_semidirect_iff`
- `Papers.arxiv_2508_09394.prop_twisted_isRBJacobiJordan`,
  `Papers.arxiv_2508_09394.thm_barRep_intertwine`,
  `Papers.arxiv_2508_09394.thm_barRep_isRBJacobiJordanRep`,
  `Papers.arxiv_2508_09394.thm_tildeRep_isRBJacobiJordanRep`
- `Papers.arxiv_2508_09394.prop_quasiIdempotent_range_mul`,
  `Papers.arxiv_2508_09394.range_isJacobiJordanSubalgebra`,
  `Papers.arxiv_2508_09394.prop_idempotent_neg_one_range_mul`,
  `Papers.arxiv_2508_09394.prop_idempotent_neg_one_range_hom`,
  `Papers.arxiv_2508_09394.prop_dual_isRBJacobiJordanRep`

## Source correspondence

- Source file: `Art3_Corrig__.tex` (`arXiv:2508.09394v1`,
  Section 2 `\label{s2}`).
- Definition 2.1, Definition 2.3, Example 2.4:
  `IsWeightedRotaBaxterOp`, `IsWeightedRotaBaxterHom`, `IsWeightedRotaBaxterIso`, and
  `example_*_isWeightedRotaBaxterOp`.
- Definition 2.8, Definition 2.9, Example 2.10:
  `JacobiJordan.IsRep`, `IsRBJacobiJordanRep`, and `example_*_isRBJacobiJordanRep`.
- Propositions 2.11–2.14, Theorem 2.15, Proposition 2.16,
  Theorem 2.17, Remark 2.18, Theorem 2.19, Propositions
  2.20–2.21: corresponding `prop_*`, `thm_*`, and `remark_*` declarations below.

## Formalization notes

- Proposition 2.13 (`Art3_Corrig__.tex:286`): the source writes `(\hat{ρ}(x)f)u = -f(ρ(x)u)`
  rather than `+f(ρ(x)u)`; `prop_end_isRBJacobiJordanRep` uses the corrected sign `+f(ρ(x)u)` from
  `JacobiJordan.endRep` (see `Papers/arxiv_2508_09394/README.md`, `## Formalization Notes`).
- Proposition 2.20 (`Art3_Corrig__.tex:499`): `Im T` denotes `Im \mathcal{I}` (`LinearMap.range I`).
-/

public section

namespace Papers.arxiv_2508_09394

/-! ### 1. Definitions 2.1, 2.3 and Example 2.4 -/

/-- Definition 2.1: a `w`-weighted Rota–Baxter operator on a nonassociative
`R`-algebra `A`. -/
abbrev IsWeightedRotaBaxterOp {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (w : R) (I : A →ₗ[R] A) : Prop :=
  NonAssocRotaBaxter.IsOperator w I

/-- Definition 2.3(iii): a morphism `(A, I) → (B, J)` of `w`-weighted Rota–Baxter Jacobi–Jordan
algebras. -/
abbrev IsWeightedRotaBaxterHom {R A B : Type*} [CommRing R] [NonUnitalNonAssocCommRing A]
    [Module R A] [NonUnitalNonAssocCommRing B] [Module R B]
    (I : A →ₗ[R] A) (J : B →ₗ[R] B) (φ : A →ₗ[R] B) : Prop :=
  NonAssocRotaBaxter.IsHom I J φ

/-- Definition 2.3(iii): an isomorphism `(A, I) ≃ (B, J)` of `w`-weighted Rota–Baxter
Jacobi–Jordan algebras is an algebra isomorphism intertwining `I` and `J`. -/
@[expose] def IsWeightedRotaBaxterIso {R A B : Type*} [CommRing R] [NonUnitalNonAssocCommRing A]
    [Module R A] [NonUnitalNonAssocCommRing B] [Module R B]
    (I : A →ₗ[R] A) (J : B →ₗ[R] B) (φ : JacobiJordanEquiv R A B) : Prop :=
  ∀ x : A, φ (I x) = J (φ x)

section Example24

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]

/-- Example 2.4(i): `(A, id_A)` is a `(-1)`-weighted Rota–Baxter operator on `A`. -/
theorem example_id_isWeightedRotaBaxterOp :
    IsWeightedRotaBaxterOp (-1 : R) (LinearMap.id : A →ₗ[R] A) :=
  NonAssocRotaBaxter.isOperator_id

/-- Example 2.4(ii): if `(A, I)` has weight `w`, then `(A, μ • I)` has weight `μ * w`. -/
theorem example_smul_isWeightedRotaBaxterOp [SMulCommClass R A A] [IsScalarTower R A A]
    {w : R} {I : A →ₗ[R] A} (hI : IsWeightedRotaBaxterOp w I) (μ : R) :
    IsWeightedRotaBaxterOp (μ * w) (μ • I) :=
  hI.smul μ

/-- Example 2.4(iii): if `(A, I)` has weight `w` and `ψ ∈ Aut(A)`, then `(A, ψ⁻¹ ∘ I ∘ ψ)` has
weight `w`. -/
theorem example_conjEquiv_isWeightedRotaBaxterOp {w : R} {I : A →ₗ[R] A}
    (hI : IsWeightedRotaBaxterOp w I) (ψ : JacobiJordanEquiv R A A) :
    IsWeightedRotaBaxterOp w (ψ.symm.toLinearEquiv.toLinearMap.comp
      (I.comp ψ.toLinearEquiv.toLinearMap)) :=
  hI.conjEquiv ψ

/-- Example 2.4(iv): if `(A, I)` has weight `w`, then `(A, -w • id_A - I)` has weight `w`. -/
theorem example_conjOp_isWeightedRotaBaxterOp [SMulCommClass R A A] [IsScalarTower R A A]
    {w : R} {I : A →ₗ[R] A} (hI : IsWeightedRotaBaxterOp w I) :
    IsWeightedRotaBaxterOp w (NonAssocRotaBaxter.conjOp w I) :=
  NonAssocRotaBaxter.isOperator_conjOp hI

end Example24

/-! ### 2. Representations of weighted Rota–Baxter Jacobi–Jordan algebras (Def. 2.9–Thm. 2.15) -/

section Representations

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Definition 2.9: `(V, ρ, T)` is a representation of the `w`-weighted
Rota–Baxter Jacobi–Jordan algebra `(A, I)` if `(V, ρ)` is a representation of `A` and
`ρ (I x) (T u) = T (ρ (I x) u + ρ x (T u) + w • ρ x u)` for all `x ∈ A, u ∈ V`. -/
@[expose] def IsRBJacobiJordanRep (w : R) (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) : Prop :=
  JacobiJordan.IsRep ρ ∧
    ∀ (x : A) (u : V), ρ (I x) (T u) = T (ρ (I x) u + ρ x (T u) + w • ρ x u)

/-- Definitional unfolding of `IsRBJacobiJordanRep`. -/
theorem isRBJacobiJordanRep_def (w : R) (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) :
    IsRBJacobiJordanRep w I ρ T ↔
      JacobiJordan.IsRep ρ ∧
        ∀ (x : A) (u : V), ρ (I x) (T u) = T (ρ (I x) u + ρ x (T u) + w • ρ x u) :=
  Iff.rfl

/-- Simplification characterization of `IsRBJacobiJordanRep`. -/
@[simp, grind =]
theorem isRBJacobiJordanRep_iff (w : R) (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) :
    IsRBJacobiJordanRep w I ρ T ↔
      JacobiJordan.IsRep ρ ∧
        ∀ (x : A) (u : V), ρ (I x) (T u) = T (ρ (I x) u + ρ x (T u) + w • ρ x u) :=
  Iff.rfl

theorem IsRBJacobiJordanRep.isRep {w : R} {I : A →ₗ[R] A}
    {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] V} (h : IsRBJacobiJordanRep w I ρ T) :
    JacobiJordan.IsRep ρ :=
  h.1

theorem IsRBJacobiJordanRep.map_op_apply {w : R} {I : A →ₗ[R] A}
    {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] V} (h : IsRBJacobiJordanRep w I ρ T)
    (x : A) (u : V) :
    ρ (I x) (T u) = T (ρ (I x) u + ρ x (T u) + w • ρ x u) :=
  h.2 x u

/-- Example 2.10(i): any `w`-weighted Rota–Baxter Jacobi–Jordan algebra `(A, I)` is a
representation of itself under the adjoint representation. -/
theorem example_adjoint_isRBJacobiJordanRep [IsJacobiJordan A]
    [SMulCommClass R A A] [IsScalarTower R A A]
    {w : R} {I : A →ₗ[R] A} (hI : IsWeightedRotaBaxterOp w I) :
    IsRBJacobiJordanRep w I (JacobiJordan.adjointRep R A) I :=
  ⟨JacobiJordan.isRep_adjointRep, fun x y ↦ hI x y⟩

/-- Example 2.10(ii): if `(V, ρ)` is a representation of `A`, then `(V, id_V)` is a representation
of `(A, id_A)` of weight `-1`. -/
theorem example_id_isRBJacobiJordanRep {ρ : A →ₗ[R] Module.End R V} (hρ : JacobiJordan.IsRep ρ) :
    IsRBJacobiJordanRep (-1 : R) (LinearMap.id : A →ₗ[R] A) ρ (LinearMap.id : V →ₗ[R] V) := by
  refine ⟨hρ, fun x u ↦ ?_⟩
  simp only [LinearMap.id_coe, id_eq, neg_smul, one_smul, add_neg_cancel_right]

/-- Example 2.10(iii): if `(V, T)` is a representation of `(A, I)` of weight `w`, then
`(V, μ • T)` is a representation of `(A, μ • I)` of weight `μ * w`. -/
theorem example_smul_isRBJacobiJordanRep {w : R} {I : A →ₗ[R] A}
    {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] V}
    (h : IsRBJacobiJordanRep w I ρ T) (μ : R) :
    IsRBJacobiJordanRep (μ * w) (μ • I) ρ (μ • T) := by
  refine ⟨h.1, fun x u ↦ ?_⟩
  simp only [LinearMap.smul_apply, map_smul]
  rw [h.2 x u]
  simp only [map_add, map_smul, smul_add, smul_smul]

/-- The affine conjugate module operator `-w • id_V - T` on `V`. -/
@[expose] def repConjOp (w : R) (T : V →ₗ[R] V) : V →ₗ[R] V :=
  -w • (LinearMap.id : V →ₗ[R] V) - T

@[simp, grind =]
theorem repConjOp_apply (w : R) (T : V →ₗ[R] V) (u : V) :
    repConjOp w T u = -w • u - T u :=
  rfl

/-- Proposition 2.11: if `(V, T)` is a representation of `(A, I)` of weight `w`, then
`(V, -w • id_V - T)` is a representation of `(A, -w • id_A - I)` of weight `w`. -/
theorem prop_conjOp_isRBJacobiJordanRep {w : R} {I : A →ₗ[R] A}
    {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] V}
    (h : IsRBJacobiJordanRep w I ρ T) :
    IsRBJacobiJordanRep w (NonAssocRotaBaxter.conjOp w I) ρ (repConjOp w T) := by
  refine ⟨h.1, fun x u ↦ ?_⟩
  simp only [NonAssocRotaBaxter.conjOp_apply, repConjOp_apply, map_sub, map_neg, map_smul,
    LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, neg_smul, smul_sub,
    smul_neg, smul_smul, h.2 x u, map_add]
  abel

/-- Proposition 2.12: the direct sum `⨁ i, W i` with `⨁ i, Tᵢ` is a representation of `(A, I)`
for any family of representations `(Wᵢ, ρᵢ, Tᵢ)` of `(A, I)`. -/
theorem prop_directSum_isRBJacobiJordanRep {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    {w : R} {I : A →ₗ[R] A}
    {ρ : ∀ i, A →ₗ[R] Module.End R (W i)} {T : ∀ i, W i →ₗ[R] W i}
    (h : ∀ i, IsRBJacobiJordanRep w I (ρ i) (T i)) :
    IsRBJacobiJordanRep w I (JacobiJordan.directSumRep ρ) (DirectSum.lmap T) := by
  refine ⟨JacobiJordan.isRep_directSumRep (fun i ↦ (h i).1), fun x u ↦ ?_⟩
  induction u using DirectSum.induction_on with
  | zero => simp only [map_zero, add_zero, smul_zero]
  | of i v =>
    simp only [← DirectSum.lof_eq_of R, DirectSum.lmap_lof, JacobiJordan.directSumRep_lof,
      map_add, map_smul, (h i).2 x v]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂, smul_add]
    abel

/-- Operator `\hat{T}(f) = -w • f - f ∘ T` on `Module.End R V` from Proposition 2.13. -/
@[expose] def endRBMap (w : R) (T : V →ₗ[R] V) : Module.End R V →ₗ[R] Module.End R V where
  toFun f := -w • f - f.comp T
  map_add' f g := by
    ext u
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_add]
    abel
  map_smul' r f := by
    ext u
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_sub,
      RingHom.id_apply]
    rw [smul_comm r (-w) (f u)]

@[simp, grind =]
theorem endRBMap_apply (w : R) (T : V →ₗ[R] V) (f : Module.End R V) (u : V) :
    endRBMap w T f u = -w • f u - f (T u) :=
  rfl

/-- Proposition 2.13 (with repaired sign `(\hat{ρ}(x)f)u = +f(ρ(x)u)`): if `(V, T)` is a
representation of `(A, I)`, then `(End_R(V), endRep ρ, endRBMap w T)` is a representation of
`(A, I)`. -/
theorem prop_end_isRBJacobiJordanRep {w : R} {I : A →ₗ[R] A}
    {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] V}
    (h : IsRBJacobiJordanRep w I ρ T) :
    IsRBJacobiJordanRep w I (JacobiJordan.endRep ρ) (endRBMap w T) := by
  refine ⟨JacobiJordan.isRep_endRep h.1, fun x f ↦ LinearMap.ext fun u ↦ ?_⟩
  simp only [JacobiJordan.endRep_apply, endRBMap_apply, LinearMap.add_apply, LinearMap.smul_apply,
    h.2 x u, map_add, map_smul, smul_sub, smul_neg, neg_smul, neg_neg]
  abel

/-! ### 3. Semidirect product of weighted Rota–Baxter Jacobi–Jordan algebras (Prop. 2.14–2.15) -/

/-- Direct-sum operator `I ⊕ T` on `JacobiJordan.SemidirectProd ρ`. -/
@[expose] def semidirectRBOp {ρ : A →ₗ[R] Module.End R V} (I : A →ₗ[R] A) (T : V →ₗ[R] V) :
    JacobiJordan.SemidirectProd ρ →ₗ[R] JacobiJordan.SemidirectProd ρ where
  toFun p :=
    let a := (JacobiJordan.SemidirectProd.ofProd ρ).symm p
    JacobiJordan.SemidirectProd.ofProd ρ (I a.1, T a.2)
  map_add' p q := by
    apply (JacobiJordan.SemidirectProd.ofProd ρ).symm.injective
    ext <;> simp
  map_smul' r p := by
    apply (JacobiJordan.SemidirectProd.ofProd ρ).symm.injective
    ext <;> simp

@[simp, grind =]
theorem symm_semidirectRBOp {ρ : A →ₗ[R] Module.End R V} (I : A →ₗ[R] A) (T : V →ₗ[R] V)
    (p : JacobiJordan.SemidirectProd ρ) :
    (JacobiJordan.SemidirectProd.ofProd ρ).symm (semidirectRBOp I T p) =
      (I ((JacobiJordan.SemidirectProd.ofProd ρ).symm p).1,
        T ((JacobiJordan.SemidirectProd.ofProd ρ).symm p).2) :=
  rfl

/-- Proposition 2.14: if `(V, T)` is a representation of `(A, I)`, then
`(A ⋉ V, I ⊕ T)` is a `w`-weighted Rota–Baxter Jacobi–Jordan algebra. -/
theorem prop_semidirect_isRBJacobiJordan [IsJacobiJordan A]
    {w : R} {I : A →ₗ[R] A} {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] V}
    (hI : IsWeightedRotaBaxterOp w I) (h : IsRBJacobiJordanRep w I ρ T) :
    IsJacobiJordan (JacobiJordan.SemidirectProd ρ) ∧
      IsWeightedRotaBaxterOp w (semidirectRBOp (ρ := ρ) I T) := by
  refine ⟨JacobiJordan.SemidirectProd.isJacobiJordan_iff.mpr ⟨inferInstance, h.1⟩, fun p q ↦ ?_⟩
  apply (JacobiJordan.SemidirectProd.ofProd ρ).symm.injective
  let a := (JacobiJordan.SemidirectProd.ofProd ρ).symm p
  let b := (JacobiJordan.SemidirectProd.ofProd ρ).symm q
  refine Prod.ext ?_ ?_
  · exact hI a.1 b.1
  · simp only [JacobiJordan.SemidirectProd.symm_mul, symm_semidirectRBOp,
      JacobiJordan.SemidirectProd.symm_add, JacobiJordan.SemidirectProd.symm_smul,
      Prod.snd_add, Prod.smul_snd]
    rw [h.2 a.1 b.2, h.2 b.1 a.2]
    simp only [map_add, map_smul, smul_add]
    abel

/-- Theorem 2.15: `(V, ρ, T)` is a representation of `(A, I)` if and only if
`(A ⋉ V, I ⊕ T)` is a `w`-weighted Rota–Baxter Jacobi–Jordan algebra. -/
theorem thm_semidirect_iff [IsJacobiJordan A]
    {w : R} {I : A →ₗ[R] A} (hI : IsWeightedRotaBaxterOp w I)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) :
    IsRBJacobiJordanRep w I ρ T ↔
      IsJacobiJordan (JacobiJordan.SemidirectProd ρ) ∧
        IsWeightedRotaBaxterOp w (semidirectRBOp (ρ := ρ) I T) := by
  refine ⟨fun h ↦ prop_semidirect_isRBJacobiJordan hI h, fun ⟨hJJ, hRB⟩ ↦ ?_⟩
  refine ⟨(JacobiJordan.SemidirectProd.isJacobiJordan_iff.mp hJJ).2, fun x u ↦ ?_⟩
  have h1 := congrArg (fun s ↦ ((JacobiJordan.SemidirectProd.ofProd ρ).symm s).2)
    (hRB (JacobiJordan.SemidirectProd.ofProd ρ (x, 0))
      (JacobiJordan.SemidirectProd.ofProd ρ (0, u)))
  simp only [JacobiJordan.SemidirectProd.symm_mul, symm_semidirectRBOp,
    JacobiJordan.SemidirectProd.symm_add, JacobiJordan.SemidirectProd.symm_smul,
    Equiv.symm_apply_apply, map_zero, add_zero] at h1
  exact h1

/-! ### 4. Twisted algebra `A_I` and induced representations (Prop. 2.16–Prop. 2.21) -/

/-- Proposition 2.16: `(A_I, I)` is a `w`-weighted Rota–Baxter Jacobi–Jordan
algebra and `I : A_I → A` is a morphism of `w`-weighted Rota–Baxter Jacobi–Jordan algebras. -/
theorem prop_twisted_isRBJacobiJordan [IsJacobiJordan A]
    [IsScalarTower R A A] {w : R} {I : A →ₗ[R] A} (hI : IsWeightedRotaBaxterOp w I) :
    IsJacobiJordan (NonAssocRotaBaxter.TwistedMul w I) ∧
      IsWeightedRotaBaxterOp w (NonAssocRotaBaxter.TwistedMul.twistedEnd (w := w) (P := I)) ∧
      IsWeightedRotaBaxterHom (NonAssocRotaBaxter.TwistedMul.twistedEnd (w := w) (P := I)) I
        (NonAssocRotaBaxter.TwistedMul.toTargetLinearMap (w := w) (P := I)) :=
  ⟨NonAssocRotaBaxter.TwistedMul.isJacobiJordan hI,
    NonAssocRotaBaxter.TwistedMul.isOperator_twistedEnd hI,
    NonAssocRotaBaxter.TwistedMul.isHom_toTarget hI⟩

/-- Action `\bar{ρ}(x)(u) = ρ(I x)(u) + ρ(x)(T u) + w • ρ(x)(u)` of `A_I` on `V` from
Theorem 2.17. -/
@[expose] def barRep (w : R) (I : A →ₗ[R] A) (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) :
    NonAssocRotaBaxter.TwistedMul w I →ₗ[R] Module.End R V where
  toFun x :=
    let a := (NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x
    { toFun := fun u ↦ ρ (I a) u + ρ a (T u) + w • ρ a u
      map_add' := fun u₁ u₂ ↦ by simp only [map_add, smul_add]; abel
      map_smul' := fun r u ↦ by simp only [map_smul, smul_add, smul_comm w r, RingHom.id_apply] }
  map_add' x y := by
    ext u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, NonAssocRotaBaxter.TwistedMul.symm_add, map_add,
      LinearMap.add_apply, smul_add]
    abel
  map_smul' r x := by
    ext u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, NonAssocRotaBaxter.TwistedMul.symm_smul, map_smul,
      LinearMap.smul_apply, smul_add, smul_comm w r, RingHom.id_apply]

@[simp, grind =]
theorem barRep_apply (w : R) (I : A →ₗ[R] A) (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V)
    (x : NonAssocRotaBaxter.TwistedMul w I) (u : V) :
    barRep w I ρ T x u =
      ρ (I ((NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x)) u +
        ρ ((NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x) (T u) +
        w • ρ ((NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x) u :=
  rfl

/-- Theorem 2.17(i): `T (\bar{ρ}(x)u) = ρ(I x)(T u)`. -/
theorem thm_barRep_intertwine {w : R} {I : A →ₗ[R] A}
    {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] V}
    (h : IsRBJacobiJordanRep w I ρ T)
    (x : NonAssocRotaBaxter.TwistedMul w I) (u : V) :
    T (barRep w I ρ T x u) =
      ρ (I ((NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x)) (T u) :=
  (h.2 ((NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x) u).symm

/-- Theorem 2.17(ii): `(\bar{V} = (V, \bar{ρ}), T)` is a representation of
`(A_I, I)`. -/
theorem thm_barRep_isRBJacobiJordanRep {w : R} {I : A →ₗ[R] A}
    {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] V}
    (hI : IsWeightedRotaBaxterOp w I) (h : IsRBJacobiJordanRep w I ρ T) :
    IsRBJacobiJordanRep w (NonAssocRotaBaxter.TwistedMul.twistedEnd (w := w) (P := I))
      (barRep w I ρ T) T := by
  refine ⟨(JacobiJordan.isRep_iff _).mpr fun x y u ↦ ?_, fun x u ↦ ?_⟩
  · let a := (NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x
    let b := (NonAssocRotaBaxter.TwistedMul.ofBase w I).symm y
    have hrep := (JacobiJordan.isRep_iff ρ).mp h.1
    have hrb := (hI a b).symm
    have h1 := hrep (I a) (I b) u
    have h2 := hrep (I a) b (T u)
    have h3 := hrep a (I b) (T u)
    have h4 := hrep (I a) b u
    have h5 := hrep a (I b) u
    have h6 := hrep a b (T u)
    have h7 := hrep a b u
    dsimp only [a, b] at hrb h1 h2 h3 h4 h5 h6 h7
    rw [barRep_apply, barRep_apply, barRep_apply, barRep_apply, barRep_apply,
      NonAssocRotaBaxter.TwistedMul.symm_mul, hrb]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_neg,
      smul_sub, smul_smul, h.2 _ u, h1, h2, h3, h4, h5, h6, h7]
    rw [mul_comm w w]
    abel
  · let a := (NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x
    have hw1 : w • ρ (I a) (T u) = w • T (ρ (I a) u + ρ a (T u) + w • ρ a u) :=
      congrArg (w • ·) (h.2 a u)
    have h2 := h.2 (I a) u
    have h3 := h.2 a (T u)
    dsimp only [a] at hw1 h2 h3
    rw [barRep_apply, barRep_apply, barRep_apply, barRep_apply,
      NonAssocRotaBaxter.TwistedMul.symm_twistedEnd, hw1, h2, h3]
    simp only [map_add, map_smul, smul_add]

/-- Remark 2.18: specializing `barRep` to the adjoint representation `(A, I)` yields the adjoint
representation of `(A_I, I)`. -/
theorem remark_barRep_adjoint [SMulCommClass R A A] [IsScalarTower R A A]
    (w : R) (I : A →ₗ[R] A) :
    barRep w I (JacobiJordan.adjointRep R A) I =
      JacobiJordan.adjointRep R (NonAssocRotaBaxter.TwistedMul w I) :=
  rfl

/-- Action `\tilde{ρ}(x)(u) = ρ(I x)(u) - T(ρ(x)u)` of `A_I` on `V` from Theorem 2.19. -/
@[expose] def tildeRep (w : R) (I : A →ₗ[R] A) (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) :
    NonAssocRotaBaxter.TwistedMul w I →ₗ[R] Module.End R V where
  toFun x :=
    let a := (NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x
    { toFun := fun u ↦ ρ (I a) u - T (ρ a u)
      map_add' := fun u₁ u₂ ↦ by simp only [map_add]; abel
      map_smul' := fun r u ↦ by simp only [map_smul, smul_sub, RingHom.id_apply] }
  map_add' x y := by
    ext u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, NonAssocRotaBaxter.TwistedMul.symm_add, map_add,
      LinearMap.add_apply]
    abel
  map_smul' r x := by
    ext u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, NonAssocRotaBaxter.TwistedMul.symm_smul, map_smul,
      LinearMap.smul_apply, smul_sub, RingHom.id_apply]

@[simp, grind =]
theorem tildeRep_apply (w : R) (I : A →ₗ[R] A) (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V)
    (x : NonAssocRotaBaxter.TwistedMul w I) (u : V) :
    tildeRep w I ρ T x u =
      ρ (I ((NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x)) u -
        T (ρ ((NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x) u) :=
  rfl

/-- Theorem 2.19: `\tilde{ρ}` is a representation of `A_I` on `V`, and
`(\tilde{V} = (V, \tilde{ρ}), T)` is a representation of `(A_I, I)`. -/
theorem thm_tildeRep_isRBJacobiJordanRep {w : R} {I : A →ₗ[R] A}
    {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] V}
    (hI : IsWeightedRotaBaxterOp w I) (h : IsRBJacobiJordanRep w I ρ T) :
    IsRBJacobiJordanRep w (NonAssocRotaBaxter.TwistedMul.twistedEnd (w := w) (P := I))
      (tildeRep w I ρ T) T := by
  refine ⟨(JacobiJordan.isRep_iff _).mpr fun x y u ↦ ?_, fun x u ↦ ?_⟩
  · let a := (NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x
    let b := (NonAssocRotaBaxter.TwistedMul.ofBase w I).symm y
    have hrep := (JacobiJordan.isRep_iff ρ).mp h.1
    have h1 := h.2 a (ρ b u)
    have h2 := h.2 b (ρ a u)
    have hrb := (hI a b).symm
    have h3 : ρ (I a * I b) u = -ρ (I a) (ρ (I b) u) - ρ (I b) (ρ (I a) u) := hrep _ _ u
    have h4 : ρ (I a * b) u = -ρ (I a) (ρ b u) - ρ b (ρ (I a) u) := hrep _ _ u
    have h5 : ρ (a * I b) u = -ρ a (ρ (I b) u) - ρ (I b) (ρ a u) := hrep _ _ u
    have h6 : ρ (a * b) u = -ρ a (ρ b u) - ρ b (ρ a u) := hrep _ _ u
    dsimp only [a, b] at h1 h2 hrb h3 h4 h5 h6
    simp only [tildeRep_apply, NonAssocRotaBaxter.TwistedMul.symm_mul, hrb, map_add, map_sub,
      map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [h1, h2, h3, h4, h5, h6]
    simp only [map_add, map_sub, map_neg, map_smul, smul_sub, smul_neg]
    abel
  · let a := (NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x
    have h1 := h.2 (I a) u
    have h2 := h.2 a u
    dsimp only [a] at h1 h2
    simp only [tildeRep_apply, NonAssocRotaBaxter.TwistedMul.symm_twistedEnd, map_sub,
      map_add, map_smul]
    rw [h1, h2]
    simp only [map_add, map_smul, smul_sub]
    abel

/-- Proposition 2.20 (part 1): if `(A, I)` is a `w`-weighted Rota–Baxter algebra with `I`
quasi-idempotent (`I ∘ I = -I`), then `I x * I y = -I (x * y)` for `x, y ∈ LinearMap.range I`. -/
theorem prop_quasiIdempotent_range_mul
    {w : R} {I : A →ₗ[R] A} (hI : IsWeightedRotaBaxterOp w I) (hq : I.comp I = -I)
    {x y : A} (hx : x ∈ LinearMap.range I) (hy : y ∈ LinearMap.range I) :
    I x * I y = -I (x * y) := by
  rcases hx with ⟨z, rfl⟩
  rcases hy with ⟨t, rfl⟩
  have hq_apply : ∀ a : A, I (I a) = -I a := fun a ↦ by
    have := LinearMap.congr_fun hq a
    simpa using this
  have hstep : I z * I t = (w - 2) • I (I z * I t) := by
    have hrb := hI (I z) (I t)
    rw [hq_apply z, hq_apply t] at hrb
    have hneg : (-I z) * (-I t) = I z * I t := neg_mul_neg _ _
    rw [hneg] at hrb
    have hins : (-I z) * I t + I z * (-I t) + w • (I z * I t) =
        (w - 2) • (I z * I t) := by
      simp only [neg_mul, mul_neg, sub_smul, two_smul]
      abel
    rw [hins, map_smul] at hrb
    exact hrb
  have h1 : (w - 1) • I (I z * I t) = 0 := by
    have hIstep := congrArg I hstep
    rw [map_smul, hq_apply (I z * I t)] at hIstep
    have h2 : I (I z * I t) - (w - 2) • (-I (I z * I t)) = 0 := sub_eq_zero.mpr hIstep
    have h3 : (w - 1) • I (I z * I t) = I (I z * I t) - (w - 2) • (-I (I z * I t)) := by
      simp only [sub_smul, one_smul, two_smul, smul_neg]
      abel
    rw [h3, h2]
  have hmain : (w - 2) • I (I z * I t) = -I (I z * I t) := by
    have hsplit : (w - 2) • I (I z * I t) = (w - 1) • I (I z * I t) - I (I z * I t) := by
      simp only [sub_smul, one_smul, two_smul]
      abel
    rw [hsplit, h1, zero_sub]
  rw [hq_apply z, hq_apply t, neg_mul_neg, hstep, hmain, map_neg, hq_apply (I z * I t), neg_neg]

/-- The image `LinearMap.range I` of any `w`-weighted Rota–Baxter operator `I` on `A` is a
Jacobi–Jordan subalgebra of `A`. -/
theorem range_isJacobiJordanSubalgebra
    {w : R} {I : A →ₗ[R] A} (hI : IsWeightedRotaBaxterOp w I) :
    IsJacobiJordanSubalgebra (LinearMap.range I) := by
  rw [isJacobiJordanSubalgebra_iff]
  rintro _ ⟨z, rfl⟩ _ ⟨t, rfl⟩
  exact ⟨I z * t + z * I t + w • (z * t), (hI z t).symm⟩

/-- Proposition 2.20 (part 2): if `(A, I)` is a `(-1)`-weighted Rota–Baxter algebra with `I`
idempotent (`I ∘ I = I`), then `I (x * y) = I x * I y` for all `x, y ∈ LinearMap.range I`. -/
theorem prop_idempotent_neg_one_range_mul
    {I : A →ₗ[R] A} (hI : IsWeightedRotaBaxterOp (-1 : R) I) (hidem : I.comp I = I)
    {x y : A} (hx : x ∈ LinearMap.range I) (hy : y ∈ LinearMap.range I) :
    I (x * y) = I x * I y := by
  rcases hx with ⟨z, rfl⟩
  rcases hy with ⟨t, rfl⟩
  have hidem_apply : ∀ a : A, I (I a) = I a := fun a ↦ by
    have := LinearMap.congr_fun hidem a
    simpa using this
  have hrb := hI (I z) (I t)
  rw [hidem_apply z, hidem_apply t] at hrb
  have hins : I z * I t + I z * I t + (-1 : R) • (I z * I t) = I z * I t := by
    simp only [neg_smul, one_smul, add_neg_cancel_right]
  rw [hins] at hrb
  rw [hidem_apply z, hidem_apply t, hrb.symm]

/-- If `(A, I)` is a `(-1)`-weighted Rota–Baxter algebra with `I` idempotent (`I ∘ I = I`),
then `LinearMap.range I` is a Jacobi–Jordan subalgebra of `A` and `I` restricts to an algebra
endomorphism of `LinearMap.range I`. -/
theorem prop_idempotent_neg_one_range_hom
    {I : A →ₗ[R] A} (hI : IsWeightedRotaBaxterOp (-1 : R) I) (hidem : I.comp I = I) :
    IsJacobiJordanSubalgebra (LinearMap.range I) ∧
      (∀ x ∈ LinearMap.range I, I x ∈ LinearMap.range I) ∧
      (∀ x ∈ LinearMap.range I, ∀ y ∈ LinearMap.range I, I (x * y) = I x * I y) :=
  ⟨range_isJacobiJordanSubalgebra hI, fun x _ ↦ ⟨x, rfl⟩,
    fun _ hx _ hy ↦ prop_idempotent_neg_one_range_mul hI hidem hx hy⟩

/-- Dual operator `(dualRBMap T θ) u = -θ (T u)` on `Module.Dual R V` from Proposition 2.21. -/
@[expose] def dualRBMap (T : V →ₗ[R] V) : Module.Dual R V →ₗ[R] Module.Dual R V where
  toFun θ := -θ.comp T
  map_add' θ₁ θ₂ := by ext u; simp only [LinearMap.neg_apply, LinearMap.add_apply,
    LinearMap.comp_apply]; abel
  map_smul' r θ := by ext u; simp

@[simp, grind =]
theorem dualRBMap_apply (T : V →ₗ[R] V) (θ : Module.Dual R V) (u : V) :
    dualRBMap T θ u = -θ (T u) :=
  rfl

/-- Proposition 2.21: if `(V, ρ, T)` is a representation of a `0`-weighted Rota–Baxter
Jacobi–Jordan algebra `(A, I)`, then `(V*, ρ*, T*)` is a representation of `(A, I)`. -/
theorem prop_dual_isRBJacobiJordanRep {I : A →ₗ[R] A}
    {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] V}
    (h : IsRBJacobiJordanRep (0 : R) I ρ T) :
    IsRBJacobiJordanRep (0 : R) I (JacobiJordan.dualRep ρ) (dualRBMap T) := by
  refine ⟨JacobiJordan.isRep_dualRep h.1, fun x θ ↦ LinearMap.ext fun u ↦ ?_⟩
  have h0 := h.2 x u
  rw [zero_smul, add_zero] at h0
  simp only [JacobiJordan.dualRep_apply, dualRBMap_apply, LinearMap.add_apply, zero_smul,
    add_zero, h0, map_add]
  abel

end Representations

end Papers.arxiv_2508_09394
