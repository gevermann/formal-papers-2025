module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianwen Zhu, Guilai Liu, Qinxiu Sun,
   "Extending structures for pre-Poisson algebras and pre-Poisson bialgebras", arXiv:2504.15092
   (v1), https://arxiv.org/abs/2504.15092, DOI: https://doi.org/10.1080/00927872.2025.2557367.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15092.UnifiedProducts
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Tactic.Abel

/-!
# Classification of Extending Structures for Pre-Poisson Algebras

This module completes Section 2.2 of Zhu, Liu, and Sun (`arXiv:2504.15092v1`) under standard Lean
axioms, formalizing isomorphisms, subalgebras, and ideals of pre-Poisson algebras, equivalence and
cohomologous equivalence of extensions (`Extd(E, A)` and `Extd'(E, A)`), realization of every
subalgebra extension as a unified product (Theorem `\label{11}`), parameterization of `A`-fixing
homomorphisms between unified products (Lemma `\label{63}`), and the classification bijections
`H^2_p(V, A) ≃ Extd(E, A)` and `H^2(V, A) ≃ Extd'(E, A)` (Theorem `\label{13}`).

## Main declarations

- `PrePoissonIso`, `PrePoissonAlgebra.comapEquiv`, `PrePoissonAlgebra.mapEquiv`,
  `IsPrePoissonSubalgebraOn`, `IsPrePoissonIdeal`: pre-Poisson algebra isomorphisms, linear
  transport, subalgebras, and ideals.
- `StabilizesSubalgebra`, `CostabilizesComplement`, `PrePoissonSubalgExt`,
  `IsEquivPrePoissonExt`, `IsCohomPrePoissonExt`, `Extd`, `Extd'`: Definition `\label{6}` and
  classifying quotients of extensions.
- `extendingDatumOfCompl`, `isPrePoissonExtendingStruct_extendingDatumOfCompl`,
  `realizationIsoOfCompl`, `exists_extendingStruct_iso`: Theorem `\label{11}`.
- `IsExtendingMorphismPair`, `unifiedMorphismOfPair`, `extendingMorphismEquiv`,
  `bijective_unifiedMorphismOfPair_iff`, `costabilizes_unifiedMorphismOfPair_iff`:
  Lemma `\label{63}` (`\label{90}`–`\label{99}`).
- `PrePoissonExtendingStructure`, `IsEquivExtendingStruct`, `IsCohomExtendingStruct`, `H2p`, `H2`,
  `h2pEquivExtd`, `h2EquivExtd'`: Definition `\label{01}` and Theorem `\label{13}`.

## Source correspondence

- `zls.tex`, Section 2.2 (lines 541–572, 682–796):
  - Definition `\label{6}`, diagram `\label{E}`, `Extd(E, A)`, `Extd'(E, A)` (lines 541–572):
    `StabilizesSubalgebra`, `CostabilizesComplement`, `IsEquivPrePoissonExt`,
    `IsCohomPrePoissonExt`, `Extd`, `Extd'`.
  - Theorem `\label{11}` (lines 682–714): `extendingDatumOfCompl`,
    `isPrePoissonExtendingStruct_extendingDatumOfCompl`, `realizationIsoOfCompl`,
    `exists_extendingStruct_iso`.
  - Lemma `\label{63}`, Eqs. `\label{90}`–`\label{99}` (lines 725–759):
    `IsExtendingMorphismPair`, `unifiedMorphismOfPair`, `extendingMorphismEquiv`,
    `bijective_unifiedMorphismOfPair_iff`, `costabilizes_unifiedMorphismOfPair_iff`.
  - Definition `\label{01}` (lines 761–772): `PrePoissonExtendingStructure`,
    `IsEquivExtendingStruct`, `IsCohomExtendingStruct`.
  - Theorem `\label{13}` (lines 776–796): `H2p`, `H2`, `h2pEquivExtd`, `h2EquivExtd'`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15092

open LinearMap Submodule

/-! ### 1. Pre-Poisson Algebra Isomorphisms, Subalgebras, and Ideals -/

section IsoAndSubalgebra

variable {k A B C E : Type*} [Field k]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup E] [Module k E]

/-- An isomorphism of pre-Poisson algebras `P₁ ≃ P₂` is a `k`-linear equivalence preserving both
`*` and `∘`. -/
structure PrePoissonIso (P₁ : PrePoissonAlgebra k A) (P₂ : PrePoissonAlgebra k B)
    extends A ≃ₗ[k] B where
  /-- Preservation of the Zinbiel product. -/
  map_mul' : ∀ x y : A, toFun (P₁.mul x y) = P₂.mul (toFun x) (toFun y)
  /-- Preservation of the pre-Lie product. -/
  map_preLie' : ∀ x y : A, toFun (P₁.preLie x y) = P₂.preLie (toFun x) (toFun y)

namespace PrePoissonIso

instance {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B} :
    FunLike (PrePoissonIso P₁ P₂) A B where
  coe f := f.toLinearEquiv
  coe_injective f g h := by
    rcases f with ⟨fₑ, _, _⟩
    rcases g with ⟨gₑ, _, _⟩
    obtain rfl : fₑ = gₑ := DFunLike.coe_injective h
    rfl

instance {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B} :
    LinearMapClass (PrePoissonIso P₁ P₂) k A B where
  map_add f := f.toLinearEquiv.map_add
  map_smulₛₗ f := f.toLinearEquiv.map_smul

@[ext] theorem ext {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    {f g : PrePoissonIso P₁ P₂} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_toLinearEquiv {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonIso P₁ P₂) (x : A) : f.toLinearEquiv x = f x := rfl

theorem map_mul {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonIso P₁ P₂) (x y : A) :
    f (P₁.mul x y) = P₂.mul (f x) (f y) := f.map_mul' x y

@[simp] theorem map_prec {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonIso P₁ P₂) (x y : A) :
    f (P₁.zinbiel.prec x y) = P₂.zinbiel.prec (f x) (f y) := f.map_mul' y x

@[simp] theorem map_preLie {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonIso P₁ P₂) (x y : A) :
    f (P₁.preLie x y) = P₂.preLie (f x) (f y) := f.map_preLie' x y

/-- Forgetful conversion from `PrePoissonIso` to `PrePoissonHom`. -/
def toPrePoissonHom {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonIso P₁ P₂) : PrePoissonHom P₁ P₂ where
  toLinearMap := f.toLinearEquiv.toLinearMap
  map_mul' := f.map_mul'
  map_preLie' := f.map_preLie'

@[simp] theorem toPrePoissonHom_apply {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonIso P₁ P₂) (x : A) : f.toPrePoissonHom x = f x := rfl

theorem bijective {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonIso P₁ P₂) : Function.Bijective f :=
  f.toLinearEquiv.bijective

/-- Identity isomorphism of a pre-Poisson algebra. -/
def refl (P : PrePoissonAlgebra k A) : PrePoissonIso P P where
  toLinearEquiv := LinearEquiv.refl k A
  map_mul' _ _ := rfl
  map_preLie' _ _ := rfl

@[simp] theorem refl_apply (P : PrePoissonAlgebra k A) (x : A) : refl P x = x := rfl

/-- Inverse of a pre-Poisson algebra isomorphism. -/
def symm {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonIso P₁ P₂) : PrePoissonIso P₂ P₁ where
  toLinearEquiv := f.toLinearEquiv.symm
  map_mul' x y := by
    apply f.toLinearEquiv.injective
    change f (f.toLinearEquiv.symm (P₂.mul x y)) =
      f (P₁.mul (f.toLinearEquiv.symm x) (f.toLinearEquiv.symm y))
    rw [f.map_mul]
    simp only [← coe_toLinearEquiv, LinearEquiv.apply_symm_apply]
  map_preLie' x y := by
    apply f.toLinearEquiv.injective
    change f (f.toLinearEquiv.symm (P₂.preLie x y)) =
      f (P₁.preLie (f.toLinearEquiv.symm x) (f.toLinearEquiv.symm y))
    rw [f.map_preLie]
    simp only [← coe_toLinearEquiv, LinearEquiv.apply_symm_apply]

@[simp] theorem symm_apply_apply {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonIso P₁ P₂) (x : A) : f.symm (f x) = x :=
  f.toLinearEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonIso P₁ P₂) (y : B) : f (f.symm y) = y :=
  f.toLinearEquiv.apply_symm_apply y

/-- Composition of pre-Poisson algebra isomorphisms. -/
def trans {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B} {P₃ : PrePoissonAlgebra k C}
    (f : PrePoissonIso P₁ P₂) (g : PrePoissonIso P₂ P₃) : PrePoissonIso P₁ P₃ where
  toLinearEquiv := f.toLinearEquiv.trans g.toLinearEquiv
  map_mul' x y := by
    change g (f (P₁.mul x y)) = P₃.mul (g (f x)) (g (f y))
    rw [f.map_mul, g.map_mul]
  map_preLie' x y := by
    change g (f (P₁.preLie x y)) = P₃.preLie (g (f x)) (g (f y))
    rw [f.map_preLie, g.map_preLie]

@[simp] theorem trans_apply {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    {P₃ : PrePoissonAlgebra k C} (f : PrePoissonIso P₁ P₂) (g : PrePoissonIso P₂ P₃) (x : A) :
    f.trans g x = g (f x) := rfl

/-- Construct a `PrePoissonIso` from a bijective `PrePoissonHom`. -/
noncomputable def ofBijectiveHom {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonHom P₁ P₂) (hf : Function.Bijective f) : PrePoissonIso P₁ P₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_mul' := f.map_mul
  map_preLie' := f.map_preLie

@[simp] theorem ofBijectiveHom_apply {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonHom P₁ P₂) (hf : Function.Bijective f) (x : A) :
    ofBijectiveHom f hf x = f x := rfl

end PrePoissonIso

/-- Pullback of a pre-Poisson algebra structure on `B` along a `k`-linear equivalence
`A ≃ₗ[k] B`. -/
def PrePoissonAlgebra.comapEquiv (P : PrePoissonAlgebra k B) (e : A ≃ₗ[k] B) :
    PrePoissonAlgebra k A :=
  let zMul : A →ₗ[k] A →ₗ[k] A :=
    LinearMap.mk₂ k (fun x y ↦ e.symm (P.mul (e x) (e y)))
      (fun x₁ x₂ y ↦ by simp)
      (fun c x y ↦ by simp)
      (fun x y₁ y₂ ↦ by simp)
      (fun c x y ↦ by simp)
  let pMul : A →ₗ[k] A →ₗ[k] A :=
    LinearMap.mk₂ k (fun x y ↦ e.symm (P.preLie (e x) (e y)))
      (fun x₁ x₂ y ↦ by simp)
      (fun c x y ↦ by simp)
      (fun x y₁ y₂ ↦ by simp)
      (fun c x y ↦ by simp)
  { zinbiel := zinbielAlgebraOfMul zMul fun x y z ↦ by
      apply e.injective
      simp only [zMul, LinearMap.mk₂_apply, map_add, LinearEquiv.apply_symm_apply]
      exact zinbiel_mul_assoc_law P.zinbiel (e x) (e y) (e z)
    preLie := pMul
    preLie_leftSymm' := fun x y z ↦ by
      apply e.injective
      have hs := P.preLie_leftSymm (e x) (e y) (e z)
      simp only [mulAssociator_apply] at hs ⊢
      simp only [pMul, LinearMap.mk₂_apply, map_sub, LinearEquiv.apply_symm_apply]
      exact hs
    comm_zinbiel' := fun x y z ↦ by
      rw [zinbielMul_zinbielAlgebraOfMul]
      apply e.injective
      simp only [zMul, pMul, commBracket_apply, LinearMap.mk₂_apply, ← map_sub e.symm,
        LinearEquiv.apply_symm_apply]
      exact P.comm_zinbiel (e x) (e y) (e z)
    total_preLie' := fun x y z ↦ by
      rw [zinbielMul_zinbielAlgebraOfMul, zinbiel_totalMul_eq_add_flip,
        zinbielMul_zinbielAlgebraOfMul]
      apply e.injective
      have ht := P.total_preLie (e x) (e y) (e z)
      rw [P.star_apply] at ht
      simp only [zMul, pMul, LinearMap.mk₂_apply, ← map_add e.symm,
        LinearEquiv.apply_symm_apply]
      exact ht }

@[simp] theorem PrePoissonAlgebra.comapEquiv_mul_apply (P : PrePoissonAlgebra k B) (e : A ≃ₗ[k] B)
    (x y : A) : (P.comapEquiv e).zinbiel.prec y x = e.symm (P.zinbiel.prec (e y) (e x)) := rfl

@[simp] theorem PrePoissonAlgebra.comapEquiv_preLie_apply (P : PrePoissonAlgebra k B)
    (e : A ≃ₗ[k] B) (x y : A) : (P.comapEquiv e).preLie x y = e.symm (P.preLie (e x) (e y)) := rfl

/-- Canonical pre-Poisson isomorphism `(P.comapEquiv e) ≃ P` induced by `e : A ≃ₗ[k] B`. -/
def PrePoissonAlgebra.isoComapEquiv (P : PrePoissonAlgebra k B) (e : A ≃ₗ[k] B) :
    PrePoissonIso (P.comapEquiv e) P where
  toLinearEquiv := e
  map_mul' x y := by
    change e (e.symm (P.mul (e x) (e y))) = P.mul (e x) (e y)
    exact e.apply_symm_apply _
  map_preLie' x y := by
    change e (e.symm (P.preLie (e x) (e y))) = P.preLie (e x) (e y)
    exact e.apply_symm_apply _

@[simp] theorem PrePoissonAlgebra.isoComapEquiv_apply (P : PrePoissonAlgebra k B) (e : A ≃ₗ[k] B)
    (x : A) : P.isoComapEquiv e x = e x := rfl

/-- Pushforward of a pre-Poisson algebra structure on `A` along a `k`-linear equivalence
`A ≃ₗ[k] B`. -/
def PrePoissonAlgebra.mapEquiv (P : PrePoissonAlgebra k A) (e : A ≃ₗ[k] B) :
    PrePoissonAlgebra k B :=
  P.comapEquiv e.symm

/-- Canonical pre-Poisson isomorphism `P ≃ (P.mapEquiv e)` induced by `e : A ≃ₗ[k] B`. -/
def PrePoissonAlgebra.isoMapEquiv (P : PrePoissonAlgebra k A) (e : A ≃ₗ[k] B) :
    PrePoissonIso P (P.mapEquiv e) :=
  (P.isoComapEquiv e.symm).symm

@[simp] theorem PrePoissonAlgebra.isoMapEquiv_apply (P : PrePoissonAlgebra k A) (e : A ≃ₗ[k] B)
    (x : A) : P.isoMapEquiv e x = e x := by
  apply e.symm.injective
  change (P.isoComapEquiv e.symm) ((P.isoComapEquiv e.symm).symm x) = e.symm (e x)
  rw [PrePoissonIso.apply_symm_apply, LinearEquiv.symm_apply_apply]

@[simp] theorem PrePoissonAlgebra.comapEquiv_mapEquiv (P : PrePoissonAlgebra k B) (e : A ≃ₗ[k] B) :
    (P.comapEquiv e).mapEquiv e = P := by
  ext x y
  · change e (e.symm (P.zinbiel.prec (e (e.symm x)) (e (e.symm y)))) = P.zinbiel.prec x y
    simp only [LinearEquiv.apply_symm_apply]
  · change e (e.symm (P.preLie (e (e.symm x)) (e (e.symm y)))) = P.preLie x y
    simp only [LinearEquiv.apply_symm_apply]

/-- Predicate asserting that a subspace `A : Submodule k E` equipped with `P_A` is a pre-Poisson
subalgebra of `(E, P_E)`. -/
def IsPrePoissonSubalgebraOn (A : Submodule k E) (P_A : PrePoissonAlgebra k A)
    (P_E : PrePoissonAlgebra k E) : Prop :=
  (∀ a b : A, P_E.mul a b = (P_A.mul a b : E)) ∧
  (∀ a b : A, P_E.preLie a b = (P_A.preLie a b : E))

/-- Predicate asserting that a subspace `I : Submodule k E` is a two-sided pre-Poisson ideal of
`(E, P_E)`. -/
def IsPrePoissonIdeal (I : Submodule k E) (P_E : PrePoissonAlgebra k E) : Prop :=
  ∀ a ∈ I, ∀ x : E,
    P_E.mul a x ∈ I ∧ P_E.mul x a ∈ I ∧ P_E.preLie a x ∈ I ∧ P_E.preLie x a ∈ I

end IsoAndSubalgebra

/-! ### 2. Equivalence and Cohomologous Equivalence of Extensions (`Extd` and `Extd'`) -/

section ExtensionEquivalence

variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]

/-- A `k`-linear endomorphism `φ : E →ₗ[k] E` stabilizes a subspace `A` if `φ ∘ i_A = i_A`
(left square of diagram `\label{E}`). -/
def StabilizesSubalgebra (A : Submodule k E) (φ : E →ₗ[k] E) : Prop :=
  ∀ a : A, φ a = a

@[simp] theorem stabilizesSubalgebra_iff {A : Submodule k E} {φ : E →ₗ[k] E} :
    StabilizesSubalgebra A φ ↔ ∀ a : A, φ a = a := Iff.rfl

/-- Given a complement `V` of `A` in `E` (`hAV : IsCompl A V`), a `k`-linear endomorphism
`φ : E →ₗ[k] E` co-stabilizes `V` if `π_V ∘ φ = π_V` (right square of diagram `\label{E}`). -/
def CostabilizesComplement {A V : Submodule k E} (hAV : IsCompl A V) (φ : E →ₗ[k] E) : Prop :=
  ∀ u : E, V.projectionOnto A hAV.symm (φ u) = V.projectionOnto A hAV.symm u

@[simp] theorem costabilizesComplement_iff {A V : Submodule k E} {hAV : IsCompl A V}
    {φ : E →ₗ[k] E} :
    CostabilizesComplement hAV φ ↔
      ∀ u : E, V.projectionOnto A hAV.symm (φ u) = V.projectionOnto A hAV.symm u := Iff.rfl

/-- Type of all pre-Poisson algebra structures on `E` containing `(A, P_A)` as a pre-Poisson
subalgebra. -/
def PrePoissonSubalgExt (A : Submodule k E) (P_A : PrePoissonAlgebra k A) : Type _ :=
  { P_E : PrePoissonAlgebra k E // IsPrePoissonSubalgebraOn A P_A P_E }

/-- Equivalence `P₁ ≡ P₂` of pre-Poisson structures on `E` extending `(A, P_A)`: there exists a
pre-Poisson isomorphism `φ : P₁ ≃ P₂` stabilizing `A`. -/
def IsEquivPrePoissonExt {A : Submodule k E} {P_A : PrePoissonAlgebra k A}
    (P₁ P₂ : PrePoissonSubalgExt A P_A) : Prop :=
  ∃ φ : PrePoissonIso P₁.1 P₂.1, StabilizesSubalgebra A φ.toLinearEquiv.toLinearMap

/-- Cohomologous equivalence `P₁ ≈ P₂` of pre-Poisson structures on `E` extending `(A, P_A)` with
respect to a complement `V`: there exists `φ : P₁ ≃ P₂` stabilizing `A` and co-stabilizing `V`. -/
def IsCohomPrePoissonExt {A V : Submodule k E} (hAV : IsCompl A V) {P_A : PrePoissonAlgebra k A}
    (P₁ P₂ : PrePoissonSubalgExt A P_A) : Prop :=
  ∃ φ : PrePoissonIso P₁.1 P₂.1,
    StabilizesSubalgebra A φ.toLinearEquiv.toLinearMap ∧
      CostabilizesComplement hAV φ.toLinearEquiv.toLinearMap

/-- `IsEquivPrePoissonExt` is an equivalence relation on `PrePoissonSubalgExt A P_A`. -/
def extdSetoid (A : Submodule k E) (P_A : PrePoissonAlgebra k A) :
    Setoid (PrePoissonSubalgExt A P_A) where
  r := IsEquivPrePoissonExt
  iseqv :=
    { refl := fun P ↦ ⟨PrePoissonIso.refl P.1, fun _ ↦ rfl⟩
      symm := fun ⟨φ, hφ⟩ ↦
        ⟨φ.symm, fun a ↦ by
          change φ.symm a = a
          conv_lhs => rw [← hφ a]
          exact φ.symm_apply_apply a⟩
      trans := fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦
        ⟨φ₁.trans φ₂, fun a ↦ by
          have e₁ : φ₁ a = a := h₁ a
          have e₂ : φ₂ a = a := h₂ a
          change φ₂ (φ₁ a) = a
          rw [e₁, e₂]⟩ }

/-- `IsCohomPrePoissonExt hAV` is an equivalence relation on `PrePoissonSubalgExt A P_A`. -/
def extd'Setoid {A V : Submodule k E} (hAV : IsCompl A V) (P_A : PrePoissonAlgebra k A) :
    Setoid (PrePoissonSubalgExt A P_A) where
  r := IsCohomPrePoissonExt hAV
  iseqv :=
    { refl := fun P ↦ ⟨PrePoissonIso.refl P.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
      symm := fun ⟨φ, hA, hV⟩ ↦
        ⟨φ.symm,
         fun a ↦ by
           have eA : φ a = a := hA a
           change φ.symm a = a
           conv_lhs => rw [← eA]
           exact φ.symm_apply_apply a,
         fun u ↦ by
           have hu : V.projectionOnto A hAV.symm (φ (φ.symm u)) =
               V.projectionOnto A hAV.symm (φ.symm u) := hV (φ.symm u)
           rw [φ.apply_symm_apply] at hu
           exact hu.symm⟩
      trans := fun ⟨φ₁, hA₁, hV₁⟩ ⟨φ₂, hA₂, hV₂⟩ ↦
        ⟨φ₁.trans φ₂,
         fun a ↦ by
           have e₁ : φ₁ a = a := hA₁ a
           have e₂ : φ₂ a = a := hA₂ a
           change φ₂ (φ₁ a) = a; rw [e₁, e₂],
         fun u ↦ by
           have ev₂ : V.projectionOnto A hAV.symm (φ₂ (φ₁ u)) =
               V.projectionOnto A hAV.symm (φ₁ u) := hV₂ (φ₁ u)
           have ev₁ : V.projectionOnto A hAV.symm (φ₁ u) =
               V.projectionOnto A hAV.symm u := hV₁ u
           change V.projectionOnto A hAV.symm (φ₂ (φ₁ u)) = V.projectionOnto A hAV.symm u
           exact ev₂.trans ev₁⟩ }

/-- Classifying set `Extd(E, A)` of equivalence classes of pre-Poisson structures on `E` containing
`(A, P_A)` as a subalgebra. -/
def Extd (A : Submodule k E) (P_A : PrePoissonAlgebra k A) : Type _ :=
  Quotient (extdSetoid A P_A)

/-- Classifying set `Extd'(E, A)` of cohomologous equivalence classes of pre-Poisson structures on
`E` containing `(A, P_A)` as a subalgebra with respect to complement `V`. -/
def Extd' {A V : Submodule k E} (hAV : IsCompl A V) (P_A : PrePoissonAlgebra k A) : Type _ :=
  Quotient (extd'Setoid hAV P_A)

end ExtensionEquivalence

/-! ### 3. Realization via Unified Products (Theorem `\label{11}`) -/

section RealizationTheorem

variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]

theorem projectionOnto_symm_eq_snd {A V : Submodule k E} (hAV : IsCompl A V) (u : E) :
    V.projectionOnto A hAV.symm u = ((prodEquivOfIsCompl A V hAV).symm u).2 := by
  have hdecomp : (((prodEquivOfIsCompl A V hAV).symm u).1 : E) +
      (((prodEquivOfIsCompl A V hAV).symm u).2 : E) = u :=
    (prodEquivOfIsCompl A V hAV).apply_symm_apply u
  conv_lhs => rw [← hdecomp]
  rw [map_add, V.projectionOnto_apply_right hAV.symm, zero_add,
    V.projectionOnto_apply_left hAV.symm]

/-- Complement projection identity `q(u) = u - p(u)` matching lines 701–705 of `zls.tex`. -/
theorem coe_projectionOnto_symm_eq_sub_projection {A V : Submodule k E} (hAV : IsCompl A V)
    (u : E) :
    (V.projectionOnto A hAV.symm u : E) = u - (A.projectionOnto V hAV u : E) := by
  have hsum := A.projection_add_projection_eq_self hAV u
  rw [← A.coe_projectionOnto_apply, ← V.coe_projectionOnto_apply] at hsum
  exact eq_sub_of_add_eq' hsum

/-- Transport of a unified product `hΩ.prePoissonAlgebra` on `A × V` to `PrePoissonSubalgExt A P_A`
on `E` via `prodEquivOfIsCompl A V hAV`. -/
noncomputable def unifiedSubalgExt {A V : Submodule k E} (hAV : IsCompl A V)
    {P_A : PrePoissonAlgebra k A} {Ω : PrePoissonExtendingDatum k A V}
    (hΩ : IsPrePoissonExtendingStruct P_A Ω) : PrePoissonSubalgExt A P_A :=
  ⟨hΩ.prePoissonAlgebra.mapEquiv (prodEquivOfIsCompl A V hAV), by
    let e := prodEquivOfIsCompl A V hAV
    have he_left : ∀ a : A, e.symm a = (a, 0) := fun a ↦ e.injective (by simp [e])
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · change e (hΩ.prePoissonAlgebra.mul (e.symm a) (e.symm b)) = P_A.mul a b
      rw [he_left a, he_left b, hΩ.prePoissonAlgebra_mul]
      simp [e]
    · change e (hΩ.prePoissonAlgebra.preLie (e.symm a) (e.symm b)) = P_A.preLie a b
      rw [he_left a, he_left b, hΩ.prePoissonAlgebra_preLie]
      simp [e]⟩

/-- Canonical extending datum `Ω(A, V)` extracted from a pre-Poisson algebra `(E, P_E)` via the
projections onto `A` and `V` along `hAV : IsCompl A V`. -/
noncomputable def extendingDatumOfCompl {A V : Submodule k E} (hAV : IsCompl A V)
    (P_E : PrePoissonAlgebra k E) : PrePoissonExtendingDatum k A V :=
  let p := A.projectionOnto V hAV
  let q := V.projectionOnto A hAV.symm
  { l₁ := LinearMap.mk₂ k (fun (a : A) (x : V) ↦ q (P_E.mul a x))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    r₁ := LinearMap.mk₂ k (fun (a : A) (x : V) ↦ q (P_E.mul x a))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    l₂ := LinearMap.mk₂ k (fun (x : V) (a : A) ↦ p (P_E.mul x a))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    r₂ := LinearMap.mk₂ k (fun (x : V) (a : A) ↦ p (P_E.mul a x))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    f := LinearMap.mk₂ k (fun (x y : V) ↦ p (P_E.mul x y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    mul₂ := LinearMap.mk₂ k (fun (x y : V) ↦ q (P_E.mul x y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    ρ₁ := LinearMap.mk₂ k (fun (a : A) (x : V) ↦ q (P_E.preLie a x))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    μ₁ := LinearMap.mk₂ k (fun (a : A) (x : V) ↦ q (P_E.preLie x a))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    ρ₂ := LinearMap.mk₂ k (fun (x : V) (a : A) ↦ p (P_E.preLie x a))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    μ₂ := LinearMap.mk₂ k (fun (x : V) (a : A) ↦ p (P_E.preLie a x))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    g := LinearMap.mk₂ k (fun (x y : V) ↦ p (P_E.preLie x y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    preLie₂ := LinearMap.mk₂ k (fun (x y : V) ↦ q (P_E.preLie x y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) }

private theorem unified_mul_eq_comap_of_subalgebra {A V : Submodule k E} (hAV : IsCompl A V)
    {P_A : PrePoissonAlgebra k A} {P_E : PrePoissonAlgebra k E}
    (hsub : IsPrePoissonSubalgebraOn A P_A P_E) :
    zinbielUnifiedMul P_A.zinbiel (extendingDatumOfCompl hAV P_E).toZinbiel =
      (P_E.comapEquiv (prodEquivOfIsCompl A V hAV)).mul ∧
    preLieUnifiedMul P_A.preLie (extendingDatumOfCompl hAV P_E).toPreLie =
      (P_E.comapEquiv (prodEquivOfIsCompl A V hAV)).preLie := by
  let e := prodEquivOfIsCompl A V hAV
  have hp : ∀ u : E, (e.symm u).1 = A.projectionOnto V hAV u := fun _ ↦ rfl
  have hq : ∀ u : E, (e.symm u).2 = V.projectionOnto A hAV.symm u :=
    fun u ↦ (projectionOnto_symm_eq_snd hAV u).symm
  constructor
  · apply LinearMap.ext; rintro ⟨a, x⟩; apply LinearMap.ext; rintro ⟨b, y⟩; apply Prod.ext
    · change (P_A.mul a b + A.projectionOnto V hAV (P_E.mul x b) +
          A.projectionOnto V hAV (P_E.mul a y) + A.projectionOnto V hAV (P_E.mul x y)) =
        (e.symm (P_E.mul ((a : E) + x) ((b : E) + y))).1
      rw [hp]
      simp only [map_add, LinearMap.add_apply, hsub.1 a b, A.projectionOnto_apply_left hAV]
      abel
    · change (V.projectionOnto A hAV.symm (P_E.mul x y) +
          V.projectionOnto A hAV.symm (P_E.mul a y) +
          V.projectionOnto A hAV.symm (P_E.mul x b)) =
        (e.symm (P_E.mul ((a : E) + x) ((b : E) + y))).2
      rw [hq]
      simp only [map_add, LinearMap.add_apply, hsub.1 a b,
        V.projectionOnto_apply_right hAV.symm, zero_add]
      abel
  · apply LinearMap.ext; rintro ⟨a, x⟩; apply LinearMap.ext; rintro ⟨b, y⟩; apply Prod.ext
    · change (P_A.preLie a b + A.projectionOnto V hAV (P_E.preLie x b) +
          A.projectionOnto V hAV (P_E.preLie a y) + A.projectionOnto V hAV (P_E.preLie x y)) =
        (e.symm (P_E.preLie ((a : E) + x) ((b : E) + y))).1
      rw [hp]
      simp only [map_add, LinearMap.add_apply, hsub.2 a b, A.projectionOnto_apply_left hAV]
      abel
    · change (V.projectionOnto A hAV.symm (P_E.preLie x y) +
          V.projectionOnto A hAV.symm (P_E.preLie a y) +
          V.projectionOnto A hAV.symm (P_E.preLie x b)) =
        (e.symm (P_E.preLie ((a : E) + x) ((b : E) + y))).2
      rw [hq]
      simp only [map_add, LinearMap.add_apply, hsub.2 a b,
        V.projectionOnto_apply_right hAV.symm, zero_add]
      abel

/-- If `P_E` contains `(A, P_A)` as a pre-Poisson subalgebra, then `extendingDatumOfCompl hAV P_E`
is a pre-Poisson extending structure of `P_A` through `V`. -/
theorem isPrePoissonExtendingStruct_extendingDatumOfCompl {A V : Submodule k E} (hAV : IsCompl A V)
    {P_A : PrePoissonAlgebra k A} {P_E : PrePoissonAlgebra k E}
    (hsub : IsPrePoissonSubalgebraOn A P_A P_E) :
    IsPrePoissonExtendingStruct P_A (extendingDatumOfCompl hAV P_E) := by
  let Q := P_E.comapEquiv (prodEquivOfIsCompl A V hAV)
  obtain ⟨hmul, hpl⟩ := unified_mul_eq_comap_of_subalgebra hAV hsub
  refine ⟨fun u v w ↦ ?_, ?_, fun u v w ↦ ?_, fun u v w ↦ ?_⟩
  · rw [hmul]
    exact zinbiel_mul_assoc_law Q.zinbiel u v w
  · rw [isPreLieExtendingStruct_iff_leftSymm, hpl]
    exact Q.preLie_leftSymm
  · rw [hmul, hpl]
    exact Q.comm_zinbiel u v w
  · rw [hmul, hpl]
    have ht := Q.total_preLie u v w
    rw [Q.star_apply] at ht
    exact ht

theorem prePoissonAlgebra_extendingDatumOfCompl_eq_comap {A V : Submodule k E} (hAV : IsCompl A V)
    {P_A : PrePoissonAlgebra k A} {P_E : PrePoissonAlgebra k E}
    (hsub : IsPrePoissonSubalgebraOn A P_A P_E) :
    (isPrePoissonExtendingStruct_extendingDatumOfCompl hAV hsub).prePoissonAlgebra =
      P_E.comapEquiv (prodEquivOfIsCompl A V hAV) := by
  obtain ⟨hmul, hpl⟩ := unified_mul_eq_comap_of_subalgebra hAV hsub
  apply PrePoissonAlgebra.ext
  · apply ZinbielAlgebra.ext; intro u v
    exact DFunLike.congr_fun (DFunLike.congr_fun hmul v) u
  · exact hpl

@[simp] theorem unifiedSubalgExt_extendingDatumOfCompl {A V : Submodule k E} (hAV : IsCompl A V)
    {P_A : PrePoissonAlgebra k A} (P : PrePoissonSubalgExt A P_A) :
    unifiedSubalgExt hAV (isPrePoissonExtendingStruct_extendingDatumOfCompl hAV P.2) = P := by
  apply Subtype.ext
  change (isPrePoissonExtendingStruct_extendingDatumOfCompl hAV P.2).prePoissonAlgebra.mapEquiv
      (prodEquivOfIsCompl A V hAV) = P.1
  rw [prePoissonAlgebra_extendingDatumOfCompl_eq_comap hAV P.2,
    PrePoissonAlgebra.comapEquiv_mapEquiv]

/-- Canonical pre-Poisson isomorphism `A ♮ V ≃ (E, P_E)` `(a, x) ↦ a + x` stabilizing `A` and
co-stabilizing `V` (Theorem `\label{11}`). -/
noncomputable def realizationIsoOfCompl {A V : Submodule k E} (hAV : IsCompl A V)
    {P_A : PrePoissonAlgebra k A} {P_E : PrePoissonAlgebra k E}
    (hsub : IsPrePoissonSubalgebraOn A P_A P_E) :
    PrePoissonIso
      (isPrePoissonExtendingStruct_extendingDatumOfCompl hAV hsub).prePoissonAlgebra P_E where
  toLinearEquiv := prodEquivOfIsCompl A V hAV
  map_mul' u v := by
    rw [prePoissonAlgebra_extendingDatumOfCompl_eq_comap hAV hsub]
    exact (P_E.isoComapEquiv (prodEquivOfIsCompl A V hAV)).map_mul u v
  map_preLie' u v := by
    rw [prePoissonAlgebra_extendingDatumOfCompl_eq_comap hAV hsub]
    exact (P_E.isoComapEquiv (prodEquivOfIsCompl A V hAV)).map_preLie u v

@[simp] theorem realizationIsoOfCompl_apply {A V : Submodule k E} (hAV : IsCompl A V)
    {P_A : PrePoissonAlgebra k A} {P_E : PrePoissonAlgebra k E}
    (hsub : IsPrePoissonSubalgebraOn A P_A P_E) (a : A) (x : V) :
    realizationIsoOfCompl hAV hsub (a, x) = (a : E) + (x : E) := rfl

/-- Every pre-Poisson algebra `(E, P_E)` containing `(A, P_A)` as a pre-Poisson subalgebra admits a
complementary subspace `V` (`IsCompl A V`), a pre-Poisson extending structure `Ω(A, V)`, and a
pre-Poisson isomorphism `A ♮ V ≃ (E, P_E)` restricting to the inclusions on `A` and `V`. -/
theorem exists_extendingStruct_iso (A : Submodule k E) (P_A : PrePoissonAlgebra k A)
    (P_E : PrePoissonAlgebra k E) (hsub : IsPrePoissonSubalgebraOn A P_A P_E) :
    ∃ (V : Submodule k E) (hAV : IsCompl A V) (Ω : PrePoissonExtendingDatum k A V)
      (hΩ : IsPrePoissonExtendingStruct P_A Ω) (φ : PrePoissonIso hΩ.prePoissonAlgebra P_E),
      (∀ a : A, φ (a, 0) = (a : E)) ∧
      (∀ x : V, φ (0, x) = (x : E)) ∧
      (∀ (a : A) (x : V), V.projectionOnto A hAV.symm (φ (a, x)) = x) := by
  obtain ⟨V, hAV⟩ := Submodule.exists_isCompl A
  refine ⟨V, hAV, extendingDatumOfCompl hAV P_E,
    isPrePoissonExtendingStruct_extendingDatumOfCompl hAV hsub,
    realizationIsoOfCompl hAV hsub,
    fun a ↦ by simp,
    fun x ↦ by simp,
    fun a x ↦ ?_⟩
  rw [realizationIsoOfCompl_apply, map_add, V.projectionOnto_apply_right hAV.symm, zero_add,
    V.projectionOnto_apply_left hAV.symm]

end RealizationTheorem

/-! ### 4. Morphisms Between Unified Products and Classification (`H^2_p` and `H^2`) -/

section Classification

variable {k A V E : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V] [AddCommGroup E] [Module k E]

/-- Compatibility conditions Eqs. `\label{90}`–`\label{99}` (`zls.tex`, lines 735–745) for a pair
`(ζ, η)` with `ζ : V →ₗ[k] A` and `η : V →ₗ[k] V` between two extending datums `Ω` and `Ω'`. -/
def IsExtendingMorphismPair (P : PrePoissonAlgebra k A)
    (Ω Ω' : PrePoissonExtendingDatum k A V) (ζ : V →ₗ[k] A) (η : V →ₗ[k] V) : Prop :=
  (∀ (a : A) (x : V), η (Ω.l₁ a x) = Ω'.l₁ a (η x) ∧ η (Ω.r₁ a x) = Ω'.r₁ a (η x)) ∧
  (∀ (a : A) (x : V), ζ (Ω.l₁ a x) = P.mul a (ζ x) - Ω.r₂ x a + Ω'.r₂ (η x) a) ∧
  (∀ (a : A) (x : V), ζ (Ω.r₁ a x) = P.mul (ζ x) a - Ω.l₂ x a + Ω'.l₂ (η x) a) ∧
  (∀ x y : V, η (Ω.mul₂ x y) =
    Ω'.mul₂ (η x) (η y) + Ω'.l₁ (ζ x) (η y) + Ω'.r₁ (ζ y) (η x)) ∧
  (∀ x y : V, ζ (Ω.mul₂ x y) =
    P.mul (ζ x) (ζ y) + Ω'.l₂ (η x) (ζ y) + Ω'.r₂ (η y) (ζ x) + Ω'.f (η x) (η y) - Ω.f x y) ∧
  (∀ (a : A) (x : V), η (Ω.ρ₁ a x) = Ω'.ρ₁ a (η x) ∧ η (Ω.μ₁ a x) = Ω'.μ₁ a (η x)) ∧
  (∀ (a : A) (x : V), ζ (Ω.ρ₁ a x) = P.preLie a (ζ x) - Ω.μ₂ x a + Ω'.μ₂ (η x) a) ∧
  (∀ (a : A) (x : V), ζ (Ω.μ₁ a x) = P.preLie (ζ x) a - Ω.ρ₂ x a + Ω'.ρ₂ (η x) a) ∧
  (∀ x y : V, η (Ω.preLie₂ x y) =
    Ω'.preLie₂ (η x) (η y) + Ω'.ρ₁ (ζ x) (η y) + Ω'.μ₁ (ζ y) (η x)) ∧
  (∀ x y : V, ζ (Ω.preLie₂ x y) =
    P.preLie (ζ x) (ζ y) + Ω'.ρ₂ (η x) (ζ y) + Ω'.μ₂ (η y) (ζ x) +
      Ω'.g (η x) (η y) - Ω.g x y)

theorem isExtendingMorphismPair_def (P : PrePoissonAlgebra k A)
    (Ω Ω' : PrePoissonExtendingDatum k A V) (ζ : V →ₗ[k] A) (η : V →ₗ[k] V) :
    IsExtendingMorphismPair P Ω Ω' ζ η ↔
      (∀ (a : A) (x : V), η (Ω.l₁ a x) = Ω'.l₁ a (η x) ∧ η (Ω.r₁ a x) = Ω'.r₁ a (η x)) ∧
      (∀ (a : A) (x : V), ζ (Ω.l₁ a x) = P.mul a (ζ x) - Ω.r₂ x a + Ω'.r₂ (η x) a) ∧
      (∀ (a : A) (x : V), ζ (Ω.r₁ a x) = P.mul (ζ x) a - Ω.l₂ x a + Ω'.l₂ (η x) a) ∧
      (∀ x y : V, η (Ω.mul₂ x y) =
        Ω'.mul₂ (η x) (η y) + Ω'.l₁ (ζ x) (η y) + Ω'.r₁ (ζ y) (η x)) ∧
      (∀ x y : V, ζ (Ω.mul₂ x y) =
        P.mul (ζ x) (ζ y) + Ω'.l₂ (η x) (ζ y) + Ω'.r₂ (η y) (ζ x) + Ω'.f (η x) (η y) -
          Ω.f x y) ∧
      (∀ (a : A) (x : V), η (Ω.ρ₁ a x) = Ω'.ρ₁ a (η x) ∧ η (Ω.μ₁ a x) = Ω'.μ₁ a (η x)) ∧
      (∀ (a : A) (x : V), ζ (Ω.ρ₁ a x) = P.preLie a (ζ x) - Ω.μ₂ x a + Ω'.μ₂ (η x) a) ∧
      (∀ (a : A) (x : V), ζ (Ω.μ₁ a x) = P.preLie (ζ x) a - Ω.ρ₂ x a + Ω'.ρ₂ (η x) a) ∧
      (∀ x y : V, η (Ω.preLie₂ x y) =
        Ω'.preLie₂ (η x) (η y) + Ω'.ρ₁ (ζ x) (η y) + Ω'.μ₁ (ζ y) (η x)) ∧
      (∀ x y : V, ζ (Ω.preLie₂ x y) =
        P.preLie (ζ x) (ζ y) + Ω'.ρ₂ (η x) (ζ y) + Ω'.μ₂ (η y) (ζ x) +
          Ω'.g (η x) (η y) - Ω.g x y) := Iff.rfl

/-- Pre-Poisson algebra homomorphism `ψ_{(ζ, η)} : A ♮ V → A ♮' V` given by
`ψ_{(ζ, η)}(a, x) = (a + ζ(x), η(x))`. -/
def unifiedMorphismOfPair {P : PrePoissonAlgebra k A} {Ω Ω' : PrePoissonExtendingDatum k A V}
    (hΩ : IsPrePoissonExtendingStruct P Ω) (hΩ' : IsPrePoissonExtendingStruct P Ω')
    {ζ : V →ₗ[k] A} {η : V →ₗ[k] V} (hp : IsExtendingMorphismPair P Ω Ω' ζ η) :
    PrePoissonHom hΩ.prePoissonAlgebra hΩ'.prePoissonAlgebra where
  toLinearMap :=
    { toFun := fun p ↦ (p.1 + ζ p.2, η p.2)
      map_add' := fun p q ↦ by ext <;> simp; abel
      map_smul' := fun c p ↦ by ext <;> simp [smul_add] }
  map_mul' p q := by
    rcases hp with ⟨h90, h91, h92, h93, h94, _, _, _, _, _⟩
    change (fun u : A × V ↦ (u.1 + ζ u.2, η u.2)) (hΩ.prePoissonAlgebra.mul p q) =
      hΩ'.prePoissonAlgebra.mul (p.1 + ζ p.2, η p.2) (q.1 + ζ q.2, η q.2)
    rw [hΩ.prePoissonAlgebra_mul, hΩ'.prePoissonAlgebra_mul]
    ext
    · simp only [zinbielUnifiedMul_apply, PrePoissonExtendingDatum.toZinbiel_l₁,
        PrePoissonExtendingDatum.toZinbiel_r₁, PrePoissonExtendingDatum.toZinbiel_l₂,
        PrePoissonExtendingDatum.toZinbiel_r₂, PrePoissonExtendingDatum.toZinbiel_f,
        PrePoissonExtendingDatum.toZinbiel_mul₂, map_add, LinearMap.add_apply, h94 p.2 q.2,
        h91 p.1 q.2, h92 q.1 p.2, ← P.mul_def]
      abel
    · simp only [zinbielUnifiedMul_apply, PrePoissonExtendingDatum.toZinbiel_l₁,
        PrePoissonExtendingDatum.toZinbiel_r₁, PrePoissonExtendingDatum.toZinbiel_l₂,
        PrePoissonExtendingDatum.toZinbiel_r₂, PrePoissonExtendingDatum.toZinbiel_f,
        PrePoissonExtendingDatum.toZinbiel_mul₂, map_add, LinearMap.add_apply, h93 p.2 q.2,
        (h90 p.1 q.2).1, (h90 q.1 p.2).2]
      abel
  map_preLie' p q := by
    rcases hp with ⟨_, _, _, _, _, h95, h96, h97, h98, h99⟩
    change (fun u : A × V ↦ (u.1 + ζ u.2, η u.2)) (hΩ.prePoissonAlgebra.preLie p q) =
      hΩ'.prePoissonAlgebra.preLie (p.1 + ζ p.2, η p.2) (q.1 + ζ q.2, η q.2)
    rw [hΩ.prePoissonAlgebra_preLie, hΩ'.prePoissonAlgebra_preLie]
    ext
    · simp only [preLieUnifiedMul_apply, PrePoissonExtendingDatum.toPreLie_ρ₁,
        PrePoissonExtendingDatum.toPreLie_μ₁, PrePoissonExtendingDatum.toPreLie_ρ₂,
        PrePoissonExtendingDatum.toPreLie_μ₂, PrePoissonExtendingDatum.toPreLie_g,
        PrePoissonExtendingDatum.toPreLie_preLie₂, map_add, LinearMap.add_apply, h99 p.2 q.2,
        h96 p.1 q.2, h97 q.1 p.2]
      abel
    · simp only [preLieUnifiedMul_apply, PrePoissonExtendingDatum.toPreLie_ρ₁,
        PrePoissonExtendingDatum.toPreLie_μ₁, PrePoissonExtendingDatum.toPreLie_ρ₂,
        PrePoissonExtendingDatum.toPreLie_μ₂, PrePoissonExtendingDatum.toPreLie_g,
        PrePoissonExtendingDatum.toPreLie_preLie₂, map_add, LinearMap.add_apply, h98 p.2 q.2,
        (h95 p.1 q.2).1, (h95 q.1 p.2).2]
      abel

@[simp] theorem unifiedMorphismOfPair_apply {P : PrePoissonAlgebra k A}
    {Ω Ω' : PrePoissonExtendingDatum k A V}
    (hΩ : IsPrePoissonExtendingStruct P Ω) (hΩ' : IsPrePoissonExtendingStruct P Ω')
    {ζ : V →ₗ[k] A} {η : V →ₗ[k] V} (hp : IsExtendingMorphismPair P Ω Ω' ζ η) (a : A) (x : V) :
    unifiedMorphismOfPair hΩ hΩ' hp (a, x) = (a + ζ x, η x) := rfl

@[simp] theorem unifiedMorphismOfPair_toLinearMap_apply {P : PrePoissonAlgebra k A}
    {Ω Ω' : PrePoissonExtendingDatum k A V}
    (hΩ : IsPrePoissonExtendingStruct P Ω) (hΩ' : IsPrePoissonExtendingStruct P Ω')
    {ζ : V →ₗ[k] A} {η : V →ₗ[k] V} (hp : IsExtendingMorphismPair P Ω Ω' ζ η) (a : A) (x : V) :
    (unifiedMorphismOfPair hΩ hΩ' hp).toLinearMap (a, x) = (a + ζ x, η x) := rfl

/-- Extract an `IsExtendingMorphismPair` from an `A`-fixing pre-Poisson homomorphism between
unified products (Lemma `\label{63}`). -/
theorem isExtendingMorphismPair_of_hom {P : PrePoissonAlgebra k A}
    {Ω Ω' : PrePoissonExtendingDatum k A V}
    (hΩ : IsPrePoissonExtendingStruct P Ω) (hΩ' : IsPrePoissonExtendingStruct P Ω')
    (ψ : PrePoissonHom hΩ.prePoissonAlgebra hΩ'.prePoissonAlgebra)
    (hψ : ∀ a : A, ψ (a, 0) = (a, 0)) :
    IsExtendingMorphismPair P Ω Ω'
      ((LinearMap.fst k A V).comp (ψ.toLinearMap.comp (LinearMap.inr k A V)))
      ((LinearMap.snd k A V).comp (ψ.toLinearMap.comp (LinearMap.inr k A V))) := by
  let ζ : V →ₗ[k] A := (LinearMap.fst k A V).comp (ψ.toLinearMap.comp (LinearMap.inr k A V))
  let η : V →ₗ[k] V := (LinearMap.snd k A V).comp (ψ.toLinearMap.comp (LinearMap.inr k A V))
  change IsExtendingMorphismPair P Ω Ω' ζ η
  have hcoe : ∀ p : A × V, ψ.toLinearMap p = ψ p := fun _ ↦ rfl
  have hform : ∀ (a : A) (x : V), ψ (a, x) = (a + ζ x, η x) := fun a x ↦ by
    have hsplit : ((a, x) : A × V) = (a, 0) + (0, x) := by ext <;> simp
    rw [hsplit, map_add, hψ a]
    apply Prod.ext <;> simp [ζ, η, hcoe]
  have hmul : ∀ u v : A × V,
      ψ (zinbielUnifiedMul P.zinbiel Ω.toZinbiel u v) =
        zinbielUnifiedMul P.zinbiel Ω'.toZinbiel (ψ u) (ψ v) := fun u v ↦ by
    rw [← hΩ.prePoissonAlgebra_mul, ← hΩ'.prePoissonAlgebra_mul]
    exact ψ.map_mul u v
  have hpl : ∀ u v : A × V,
      ψ (preLieUnifiedMul P.preLie Ω.toPreLie u v) =
        preLieUnifiedMul P.preLie Ω'.toPreLie (ψ u) (ψ v) := fun u v ↦ by
    rw [← hΩ.prePoissonAlgebra_preLie, ← hΩ'.prePoissonAlgebra_preLie]
    exact ψ.map_preLie u v
  refine ⟨fun a x ↦ ⟨?_, ?_⟩, fun a x ↦ ?_, fun a x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
    fun a x ↦ ⟨?_, ?_⟩, fun a x ↦ ?_, fun a x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have e := congrArg Prod.snd (hmul (a, 0) (0, x))
    rw [zinbielUnifiedMul_apply, hform, hform, hform] at e
    simpa using e
  · have e := congrArg Prod.snd (hmul (0, x) (a, 0))
    rw [zinbielUnifiedMul_apply, hform, hform, hform] at e
    simpa using e
  · have e := congrArg Prod.fst (hmul (a, 0) (0, x))
    rw [zinbielUnifiedMul_apply, hform, hform, hform] at e
    simp only [PrePoissonExtendingDatum.toZinbiel_l₁, PrePoissonExtendingDatum.toZinbiel_r₁,
      PrePoissonExtendingDatum.toZinbiel_l₂, PrePoissonExtendingDatum.toZinbiel_r₂,
      PrePoissonExtendingDatum.toZinbiel_f, PrePoissonExtendingDatum.toZinbiel_mul₂,
      zinbielUnifiedMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      ← P.mul_def] at e
    exact sub_eq_zero.mp (by rw [eq_sub_of_add_eq' e]; abel)
  · have e := congrArg Prod.fst (hmul (0, x) (a, 0))
    rw [zinbielUnifiedMul_apply, hform, hform, hform] at e
    simp only [PrePoissonExtendingDatum.toZinbiel_l₁, PrePoissonExtendingDatum.toZinbiel_r₁,
      PrePoissonExtendingDatum.toZinbiel_l₂, PrePoissonExtendingDatum.toZinbiel_r₂,
      PrePoissonExtendingDatum.toZinbiel_f, PrePoissonExtendingDatum.toZinbiel_mul₂,
      zinbielUnifiedMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      ← P.mul_def] at e
    exact sub_eq_zero.mp (by rw [eq_sub_of_add_eq' e]; abel)
  · have e := congrArg Prod.snd (hmul (0, x) (0, y))
    rw [zinbielUnifiedMul_apply, hform, hform, hform] at e
    simpa using e
  · have e := congrArg Prod.fst (hmul (0, x) (0, y))
    rw [zinbielUnifiedMul_apply, hform, hform, hform] at e
    simp only [PrePoissonExtendingDatum.toZinbiel_l₁, PrePoissonExtendingDatum.toZinbiel_r₁,
      PrePoissonExtendingDatum.toZinbiel_l₂, PrePoissonExtendingDatum.toZinbiel_r₂,
      PrePoissonExtendingDatum.toZinbiel_f, PrePoissonExtendingDatum.toZinbiel_mul₂,
      zinbielUnifiedMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      ← P.mul_def] at e
    exact sub_eq_zero.mp (by rw [← e]; abel)
  · have e := congrArg Prod.snd (hpl (a, 0) (0, x))
    rw [preLieUnifiedMul_apply, hform, hform, hform] at e
    simpa using e
  · have e := congrArg Prod.snd (hpl (0, x) (a, 0))
    rw [preLieUnifiedMul_apply, hform, hform, hform] at e
    simpa using e
  · have e := congrArg Prod.fst (hpl (a, 0) (0, x))
    rw [preLieUnifiedMul_apply, hform, hform, hform] at e
    simp only [PrePoissonExtendingDatum.toPreLie_ρ₁, PrePoissonExtendingDatum.toPreLie_μ₁,
      PrePoissonExtendingDatum.toPreLie_ρ₂, PrePoissonExtendingDatum.toPreLie_μ₂,
      PrePoissonExtendingDatum.toPreLie_g, PrePoissonExtendingDatum.toPreLie_preLie₂,
      preLieUnifiedMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add] at e
    exact sub_eq_zero.mp (by rw [eq_sub_of_add_eq' e]; abel)
  · have e := congrArg Prod.fst (hpl (0, x) (a, 0))
    rw [preLieUnifiedMul_apply, hform, hform, hform] at e
    simp only [PrePoissonExtendingDatum.toPreLie_ρ₁, PrePoissonExtendingDatum.toPreLie_μ₁,
      PrePoissonExtendingDatum.toPreLie_ρ₂, PrePoissonExtendingDatum.toPreLie_μ₂,
      PrePoissonExtendingDatum.toPreLie_g, PrePoissonExtendingDatum.toPreLie_preLie₂,
      preLieUnifiedMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add] at e
    exact sub_eq_zero.mp (by rw [eq_sub_of_add_eq' e]; abel)
  · have e := congrArg Prod.snd (hpl (0, x) (0, y))
    rw [preLieUnifiedMul_apply, hform, hform, hform] at e
    simpa using e
  · have e := congrArg Prod.fst (hpl (0, x) (0, y))
    rw [preLieUnifiedMul_apply, hform, hform, hform] at e
    simp only [PrePoissonExtendingDatum.toPreLie_ρ₁, PrePoissonExtendingDatum.toPreLie_μ₁,
      PrePoissonExtendingDatum.toPreLie_ρ₂, PrePoissonExtendingDatum.toPreLie_μ₂,
      PrePoissonExtendingDatum.toPreLie_g, PrePoissonExtendingDatum.toPreLie_preLie₂,
      preLieUnifiedMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add] at e
    exact sub_eq_zero.mp (by rw [← e]; abel)

/-- Bijection between `A`-fixing pre-Poisson homomorphisms `A ♮ V → A ♮' V` and pairs `(ζ, η)`
satisfying Eqs. `\label{90}`–`\label{99}` (Lemma `\label{63}`). -/
def extendingMorphismEquiv {P : PrePoissonAlgebra k A} {Ω Ω' : PrePoissonExtendingDatum k A V}
    (hΩ : IsPrePoissonExtendingStruct P Ω) (hΩ' : IsPrePoissonExtendingStruct P Ω') :
    { ψ : PrePoissonHom hΩ.prePoissonAlgebra hΩ'.prePoissonAlgebra //
        ∀ a : A, ψ (a, 0) = (a, 0) } ≃
      { p : (V →ₗ[k] A) × (V →ₗ[k] V) // IsExtendingMorphismPair P Ω Ω' p.1 p.2 } where
  toFun ψ :=
    ⟨((LinearMap.fst k A V).comp (ψ.1.toLinearMap.comp (LinearMap.inr k A V)),
      (LinearMap.snd k A V).comp (ψ.1.toLinearMap.comp (LinearMap.inr k A V))),
     isExtendingMorphismPair_of_hom hΩ hΩ' ψ.1 ψ.2⟩
  invFun p := ⟨unifiedMorphismOfPair hΩ hΩ' p.2, fun a ↦ by simp⟩
  left_inv ψ := by
    apply Subtype.ext; apply DFunLike.ext; rintro ⟨a, x⟩
    have hcoe : ∀ p : A × V, ψ.1.toLinearMap p = ψ.1 p := fun _ ↦ rfl
    have hsplit : ((a, x) : A × V) = (a, 0) + (0, x) := by ext <;> simp
    conv_rhs => rw [hsplit, map_add, ψ.2 a]
    apply Prod.ext <;> simp [hcoe]
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · ext x; simp
    · ext x; simp

/-- `ψ_{(ζ, η)}` is bijective (an isomorphism of pre-Poisson algebras) if and only if `η` is
bijective (Lemma `\label{63}`). -/
theorem bijective_unifiedMorphismOfPair_iff {P : PrePoissonAlgebra k A}
    {Ω Ω' : PrePoissonExtendingDatum k A V}
    (hΩ : IsPrePoissonExtendingStruct P Ω) (hΩ' : IsPrePoissonExtendingStruct P Ω')
    {ζ : V →ₗ[k] A} {η : V →ₗ[k] V} (hp : IsExtendingMorphismPair P Ω Ω' ζ η) :
    Function.Bijective (unifiedMorphismOfPair hΩ hΩ' hp) ↔ Function.Bijective η := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · have heq : unifiedMorphismOfPair hΩ hΩ' hp (-ζ x, x) =
          unifiedMorphismOfPair hΩ hΩ' hp (-ζ y, y) := by
        simp [hxy]
      exact congrArg Prod.snd (hinj heq)
    · obtain ⟨⟨a, x⟩, hx⟩ := hsurj (0, y)
      exact ⟨x, congrArg Prod.snd hx⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h ↦ ?_, fun ⟨b, y⟩ ↦ ?_⟩
    · have hx : x₁ = x₂ := hinj (congrArg Prod.snd h)
      subst hx
      have ha : a₁ + ζ x₁ = a₂ + ζ x₁ := congrArg Prod.fst h
      exact Prod.ext (add_right_cancel ha) rfl
    · obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨(b - ζ x, x), by simp⟩

/-- `ψ_{(ζ, η)}` co-stabilizes `V` (`π_V ∘ ψ = π_V`) if and only if `η = id_V`
(Lemma `\label{63}`). -/
theorem costabilizes_unifiedMorphismOfPair_iff {P : PrePoissonAlgebra k A}
    {Ω Ω' : PrePoissonExtendingDatum k A V}
    (hΩ : IsPrePoissonExtendingStruct P Ω) (hΩ' : IsPrePoissonExtendingStruct P Ω')
    {ζ : V →ₗ[k] A} {η : V →ₗ[k] V} (hp : IsExtendingMorphismPair P Ω Ω' ζ η) :
    (∀ (a : A) (x : V), (unifiedMorphismOfPair hΩ hΩ' hp (a, x)).2 = x) ↔ η = LinearMap.id := by
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ h 0 x, fun h a x ↦ by simp [h]⟩

variable (V) in
/-- Set `𝒜(A, V)` of all pre-Poisson extending structures of `P` through `V`. -/
def PrePoissonExtendingStructure (P : PrePoissonAlgebra k A) : Type _ :=
  { Ω : PrePoissonExtendingDatum k A V // IsPrePoissonExtendingStruct P Ω }

/-- Equivalence `Ω ≡ Ω'` of pre-Poisson extending structures (Definition `\label{01}`). -/
def IsEquivExtendingStruct {P : PrePoissonAlgebra k A}
    (Ω Ω' : PrePoissonExtendingStructure V P) : Prop :=
  ∃ (ζ : V →ₗ[k] A) (η : V →ₗ[k] V),
    Function.Bijective η ∧ IsExtendingMorphismPair P Ω.1 Ω'.1 ζ η

theorem isEquivExtendingStruct_def {P : PrePoissonAlgebra k A}
    (Ω Ω' : PrePoissonExtendingStructure V P) :
    IsEquivExtendingStruct Ω Ω' ↔
      ∃ (ζ : V →ₗ[k] A) (η : V →ₗ[k] V),
        Function.Bijective η ∧ IsExtendingMorphismPair P Ω.1 Ω'.1 ζ η := Iff.rfl

/-- Cohomologous equivalence `Ω ≈ Ω'` of pre-Poisson extending structures (`η = id_V`,
Definition `\label{01}`). -/
def IsCohomExtendingStruct {P : PrePoissonAlgebra k A}
    (Ω Ω' : PrePoissonExtendingStructure V P) : Prop :=
  ∃ ζ : V →ₗ[k] A, IsExtendingMorphismPair P Ω.1 Ω'.1 ζ LinearMap.id

theorem isCohomExtendingStruct_def {P : PrePoissonAlgebra k A}
    (Ω Ω' : PrePoissonExtendingStructure V P) :
    IsCohomExtendingStruct Ω Ω' ↔
      ∃ ζ : V →ₗ[k] A, IsExtendingMorphismPair P Ω.1 Ω'.1 ζ LinearMap.id := Iff.rfl

variable (V) in
/-- `IsEquivExtendingStruct` is an equivalence relation on `PrePoissonExtendingStructure V P`. -/
def h2pSetoid (P : PrePoissonAlgebra k A) :
    Setoid (PrePoissonExtendingStructure V P) where
  r := IsEquivExtendingStruct
  iseqv :=
    { refl := fun Ω ↦
        ⟨0, LinearMap.id, Function.bijective_id,
          isExtendingMorphismPair_of_hom Ω.2 Ω.2 (PrePoissonHom.id Ω.2.prePoissonAlgebra)
            fun _ ↦ rfl⟩
      symm := fun {Ω₁ Ω₂} ⟨ζ, η, hη, hp⟩ ↦ by
        let φ := PrePoissonIso.ofBijectiveHom (unifiedMorphismOfPair Ω₁.2 Ω₂.2 hp)
          ((bijective_unifiedMorphismOfPair_iff Ω₁.2 Ω₂.2 hp).mpr hη)
        have hfix : ∀ a : A, φ.symm (a, 0) = (a, 0) := fun a ↦ by
          apply φ.bijective.1
          rw [φ.apply_symm_apply]
          simp [φ]
        have hpair := isExtendingMorphismPair_of_hom Ω₂.2 Ω₁.2 φ.symm.toPrePoissonHom hfix
        let ζ' := (LinearMap.fst k A V).comp (φ.symm.toPrePoissonHom.toLinearMap.comp
          (LinearMap.inr k A V))
        let η' := (LinearMap.snd k A V).comp (φ.symm.toPrePoissonHom.toLinearMap.comp
          (LinearMap.inr k A V))
        have hφeq : unifiedMorphismOfPair Ω₂.2 Ω₁.2 hpair = φ.symm.toPrePoissonHom :=
          congrArg Subtype.val ((extendingMorphismEquiv Ω₂.2 Ω₁.2).left_inv
            ⟨φ.symm.toPrePoissonHom, hfix⟩)
        have hbij' : Function.Bijective η' :=
          (bijective_unifiedMorphismOfPair_iff Ω₂.2 Ω₁.2 hpair).mp (by
            rw [hφeq]; exact φ.symm.bijective)
        exact ⟨ζ', η', hbij', hpair⟩
      trans := fun {Ω₁ Ω₂ Ω₃} ⟨ζ₁, η₁, hη₁, hp₁⟩ ⟨ζ₂, η₂, hη₂, hp₂⟩ ↦ by
        let ψ := (unifiedMorphismOfPair Ω₂.2 Ω₃.2 hp₂).comp (unifiedMorphismOfPair Ω₁.2 Ω₂.2 hp₁)
        have hfix : ∀ a : A, ψ (a, 0) = (a, 0) := fun a ↦ by simp [ψ]
        have hpair := isExtendingMorphismPair_of_hom Ω₁.2 Ω₃.2 ψ hfix
        have hψeq : unifiedMorphismOfPair Ω₁.2 Ω₃.2 hpair = ψ :=
          congrArg Subtype.val ((extendingMorphismEquiv Ω₁.2 Ω₃.2).left_inv ⟨ψ, hfix⟩)
        have hbij : Function.Bijective ψ := by
          change Function.Bijective
            (⇑(unifiedMorphismOfPair Ω₂.2 Ω₃.2 hp₂) ∘ ⇑(unifiedMorphismOfPair Ω₁.2 Ω₂.2 hp₁))
          exact Function.Bijective.comp
            ((bijective_unifiedMorphismOfPair_iff Ω₂.2 Ω₃.2 hp₂).mpr hη₂)
            ((bijective_unifiedMorphismOfPair_iff Ω₁.2 Ω₂.2 hp₁).mpr hη₁)
        exact ⟨_, _, (bijective_unifiedMorphismOfPair_iff Ω₁.2 Ω₃.2 hpair).mp
          (by rw [hψeq]; exact hbij), hpair⟩ }

variable (V) in
/-- `IsCohomExtendingStruct` is an equivalence relation on `PrePoissonExtendingStructure V P`. -/
def h2Setoid (P : PrePoissonAlgebra k A) :
    Setoid (PrePoissonExtendingStructure V P) where
  r := IsCohomExtendingStruct
  iseqv :=
    { refl := fun Ω ↦ ⟨0,
        isExtendingMorphismPair_of_hom Ω.2 Ω.2 (PrePoissonHom.id Ω.2.prePoissonAlgebra)
          fun _ ↦ rfl⟩
      symm := fun {Ω₁ Ω₂} ⟨ζ, hp⟩ ↦ ⟨-ζ, by
        let φ := PrePoissonIso.ofBijectiveHom (unifiedMorphismOfPair Ω₁.2 Ω₂.2 hp)
          ((bijective_unifiedMorphismOfPair_iff Ω₁.2 Ω₂.2 hp).mpr Function.bijective_id)
        have hinv : ∀ (a : A) (x : V), φ.symm (a, x) = (a - ζ x, x) := fun a x ↦ by
          apply φ.bijective.1
          rw [φ.apply_symm_apply]
          simp [φ, sub_add_cancel]
        have hfix : ∀ a : A, φ.symm (a, 0) = (a, 0) := fun a ↦ by simp [hinv]
        have hpair := isExtendingMorphismPair_of_hom Ω₂.2 Ω₁.2 φ.symm.toPrePoissonHom hfix
        have hζ : (LinearMap.fst k A V).comp (φ.symm.toPrePoissonHom.toLinearMap.comp
            (LinearMap.inr k A V)) = -ζ := by
          ext x
          change (φ.symm (0, x)).1 = -ζ x
          simp [hinv]
        have hη : (LinearMap.snd k A V).comp (φ.symm.toPrePoissonHom.toLinearMap.comp
            (LinearMap.inr k A V)) = LinearMap.id := by
          ext x
          change (φ.symm (0, x)).2 = x
          simp [hinv]
        rwa [hζ, hη] at hpair⟩
      trans := fun {Ω₁ Ω₂ Ω₃} ⟨ζ₁, hp₁⟩ ⟨ζ₂, hp₂⟩ ↦ ⟨ζ₁ + ζ₂, by
        let ψ := (unifiedMorphismOfPair Ω₂.2 Ω₃.2 hp₂).comp (unifiedMorphismOfPair Ω₁.2 Ω₂.2 hp₁)
        have hfix : ∀ a : A, ψ (a, 0) = (a, 0) := fun a ↦ by simp [ψ]
        have hpair := isExtendingMorphismPair_of_hom Ω₁.2 Ω₃.2 ψ hfix
        have hζ : (LinearMap.fst k A V).comp (ψ.toLinearMap.comp (LinearMap.inr k A V)) =
            ζ₁ + ζ₂ := by
          ext x
          change (ψ (0, x)).1 = ζ₁ x + ζ₂ x
          simp [ψ]
        have hη : (LinearMap.snd k A V).comp (ψ.toLinearMap.comp (LinearMap.inr k A V)) =
            LinearMap.id := by
          ext x
          change (ψ (0, x)).2 = x
          simp [ψ]
        rwa [hζ, hη] at hpair⟩ }

variable (V) in
/-- Non-abelian classifying object `H^2_p(V, A) = 𝒜(A, V) / ≡`. -/
def H2p (P : PrePoissonAlgebra k A) : Type _ :=
  Quotient (h2pSetoid V P)

variable (V) in
/-- Cohomologous classifying object `H^2(V, A) = 𝒜(A, V) / ≈`. -/
def H2 (P : PrePoissonAlgebra k A) : Type _ :=
  Quotient (h2Setoid V P)

/-- Theorem `\label{13}`(a): The map `Φ : H^2_p(V, A) → Extd(E, A)` sending `Ω(A, V)` to `A ♮ V`
is a bijection for any complement `V` of `A` in `E`. -/
noncomputable def h2pEquivExtd {A V : Submodule k E} (hAV : IsCompl A V)
    (P_A : PrePoissonAlgebra k A) :
    H2p V P_A ≃ Extd A P_A := by
  let e := prodEquivOfIsCompl A V hAV
  have he_left : ∀ a : A, e.symm a = (a, 0) := fun a ↦ e.injective (by simp [e])
  refine Equiv.ofBijective
    (Quotient.lift (fun Ω : PrePoissonExtendingStructure V P_A ↦
        Quotient.mk (extdSetoid A P_A) (unifiedSubalgExt hAV Ω.2))
      fun Ω₁ Ω₂ ⟨ζ, η, hη, hp⟩ ↦ Quotient.sound <| by
        let ψ := PrePoissonIso.ofBijectiveHom (unifiedMorphismOfPair Ω₁.2 Ω₂.2 hp)
          ((bijective_unifiedMorphismOfPair_iff Ω₁.2 Ω₂.2 hp).mpr hη)
        let φ := (Ω₁.2.prePoissonAlgebra.isoMapEquiv e).symm.trans
          (ψ.trans (Ω₂.2.prePoissonAlgebra.isoMapEquiv e))
        refine ⟨φ, fun a ↦ ?_⟩
        change e (ψ (e.symm a)) = a
        rw [he_left a]
        simp [ψ, e])
    ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun Ω₁ Ω₂ h ↦ ?_) hq
    obtain ⟨φ, hφ⟩ := Quotient.exact (s := extdSetoid A P_A) h
    apply Quotient.sound
    let ψ := (Ω₁.2.prePoissonAlgebra.isoMapEquiv e).trans
      (φ.trans (Ω₂.2.prePoissonAlgebra.isoMapEquiv e).symm)
    have hfix : ∀ a : A, ψ (a, 0) = (a, 0) := fun a ↦ by
      have hφ' : φ a = a := hφ a
      change e.symm (φ (e (a, 0))) = (a, 0)
      have hea : e (a, 0) = (a : E) := by simp [e]
      rw [hea, hφ', he_left a]
    have hpair := isExtendingMorphismPair_of_hom Ω₁.2 Ω₂.2 ψ.toPrePoissonHom hfix
    have hψeq : unifiedMorphismOfPair Ω₁.2 Ω₂.2 hpair = ψ.toPrePoissonHom :=
      congrArg Subtype.val ((extendingMorphismEquiv Ω₁.2 Ω₂.2).left_inv ⟨ψ.toPrePoissonHom, hfix⟩)
    exact ⟨_, _, (bijective_unifiedMorphismOfPair_iff Ω₁.2 Ω₂.2 hpair).mp
      (by rw [hψeq]; exact ψ.bijective), hpair⟩
  · intro q
    refine Quotient.inductionOn q fun P_E ↦ ?_
    refine ⟨Quotient.mk (h2pSetoid V P_A)
      ⟨extendingDatumOfCompl hAV P_E.1,
        isPrePoissonExtendingStruct_extendingDatumOfCompl hAV P_E.2⟩, ?_⟩
    change Quotient.mk (extdSetoid A P_A)
        (unifiedSubalgExt hAV (isPrePoissonExtendingStruct_extendingDatumOfCompl hAV P_E.2)) =
      Quotient.mk (extdSetoid A P_A) P_E
    rw [unifiedSubalgExt_extendingDatumOfCompl]

/-- Theorem `\label{13}`(b): The map `Ψ : H^2(V, A) → Extd'(E, A)` sending `Ω(A, V)` to `A ♮ V`
is a bijection for any complement `V` of `A` in `E`. -/
noncomputable def h2EquivExtd' {A V : Submodule k E} (hAV : IsCompl A V)
    (P_A : PrePoissonAlgebra k A) :
    H2 V P_A ≃ Extd' hAV P_A := by
  let e := prodEquivOfIsCompl A V hAV
  have he_left : ∀ a : A, e.symm a = (a, 0) := fun a ↦ e.injective (by simp [e])
  refine Equiv.ofBijective
    (Quotient.lift (fun Ω : PrePoissonExtendingStructure V P_A ↦
        Quotient.mk (extd'Setoid hAV P_A) (unifiedSubalgExt hAV Ω.2))
      fun Ω₁ Ω₂ ⟨ζ, hp⟩ ↦ Quotient.sound <| by
        let ψ := PrePoissonIso.ofBijectiveHom (unifiedMorphismOfPair Ω₁.2 Ω₂.2 hp)
          ((bijective_unifiedMorphismOfPair_iff Ω₁.2 Ω₂.2 hp).mpr Function.bijective_id)
        let φ := (Ω₁.2.prePoissonAlgebra.isoMapEquiv e).symm.trans
          (ψ.trans (Ω₂.2.prePoissonAlgebra.isoMapEquiv e))
        refine ⟨φ, fun a ↦ ?_, fun u ↦ ?_⟩
        · change e (ψ (e.symm a)) = a
          rw [he_left a]
          simp [ψ, e]
        · change V.projectionOnto A hAV.symm (e (ψ (e.symm u))) = V.projectionOnto A hAV.symm u
          rw [projectionOnto_symm_eq_snd hAV, e.symm_apply_apply, projectionOnto_symm_eq_snd hAV]
          rfl)
    ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun Ω₁ Ω₂ h ↦ ?_) hq
    obtain ⟨φ, hA, hV⟩ := Quotient.exact (s := extd'Setoid hAV P_A) h
    apply Quotient.sound
    let ψ := (Ω₁.2.prePoissonAlgebra.isoMapEquiv e).trans
      (φ.trans (Ω₂.2.prePoissonAlgebra.isoMapEquiv e).symm)
    have hfix : ∀ a : A, ψ (a, 0) = (a, 0) := fun a ↦ by
      have hA' : φ a = a := hA a
      change e.symm (φ (e (a, 0))) = (a, 0)
      have hea : e (a, 0) = (a : E) := by simp [e]
      rw [hea, hA', he_left a]
    have hpair := isExtendingMorphismPair_of_hom Ω₁.2 Ω₂.2 ψ.toPrePoissonHom hfix
    have hη : (LinearMap.snd k A V).comp (ψ.toPrePoissonHom.toLinearMap.comp
        (LinearMap.inr k A V)) = LinearMap.id := by
      apply LinearMap.ext; intro x
      have hv' : V.projectionOnto A hAV.symm (φ (e (0, x))) =
          V.projectionOnto A hAV.symm (e (0, x)) := hV (e (0, x))
      change (e.symm (φ (e (0, x)))).2 = x
      rw [← projectionOnto_symm_eq_snd hAV, hv', projectionOnto_symm_eq_snd hAV]
      simp [e]
    rw [hη] at hpair
    exact ⟨_, hpair⟩
  · intro q
    refine Quotient.inductionOn q fun P_E ↦ ?_
    refine ⟨Quotient.mk (h2Setoid V P_A)
      ⟨extendingDatumOfCompl hAV P_E.1,
        isPrePoissonExtendingStruct_extendingDatumOfCompl hAV P_E.2⟩, ?_⟩
    change Quotient.mk (extd'Setoid hAV P_A)
        (unifiedSubalgExt hAV (isPrePoissonExtendingStruct_extendingDatumOfCompl hAV P_E.2)) =
      Quotient.mk (extd'Setoid hAV P_A) P_E
    rw [unifiedSubalgExt_extendingDatumOfCompl]

end Classification

end Papers.arxiv_2504_15092
