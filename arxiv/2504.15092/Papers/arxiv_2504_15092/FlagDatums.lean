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

public import Papers.arxiv_2504_15092.CrossedProducts

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bicrossed Factorization and Zinbiel / Pre-Lie Flag Datums

This module formalizes Section 3.2 (the factorization problem and Corollary 3.9) and the first half
of Section 3.3 (flag datums for Zinbiel algebras and pre-Lie algebras, Definitions 3.10 and 3.12,
and Propositions `\label{71}` and `\label{70}`) of Zhu, Liu, and Sun (`arXiv:2504.15092v1`) under
standard Lean axioms.

## Main declarations

- `IsPrePoissonMatchedPair.bicrossedProduct`, `FactorizesThrough`,
  `factorizesThrough_iff_exists_matchedPair_iso`: factorization problem and Corollary 3.9.
- `ZinbielFlagDatum`, `ZinbielFlagDatum.omega_eq_zero`, `zinbielExtendingStructEquivFlagDatum`:
  Definition 3.10 and Proposition `\label{71}`.
- `PreLieFlagDatum`, `preLieExtendingStructEquivFlagDatum`: Definition 3.12 and
  Proposition `\label{70}`.

## Source correspondence

- `zls.tex`, Section 3.2 (lines 1132–1138):
  - Factorization problem & Corollary 3.9: `FactorizesThrough`,
    `factorizesThrough_iff_exists_matchedPair_iso`.
- `zls.tex`, Section 3.3 (lines 1140–1210):
  - Definition 3.10 & Proposition `\label{71}` (lines 1143–1177): `ZinbielFlagDatum`,
    `zinbielExtendingStructEquivFlagDatum`.
  - Definition 3.12 & Proposition `\label{70}` (lines 1180–1210): `PreLieFlagDatum`,
    `preLieExtendingStructEquivFlagDatum`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15092

open LinearMap Submodule

/-! ### 1. Factorization Problem and Bicrossed Products (Corollary 3.9) -/

section Factorization

variable {k A B C : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]

/-- Bicrossed product `A ⋈ B` associated to a matched pair of pre-Poisson algebras
(`zls.tex`, lines 1058–1061). -/
def IsPrePoissonMatchedPair.bicrossedProduct {P₁ : PrePoissonAlgebra k A}
    {P₂ : PrePoissonAlgebra k B} {l₁ r₁ ρ₁ μ₁ : A →ₗ[k] Module.End k B}
    {l₂ r₂ ρ₂ μ₂ : B →ₗ[k] Module.End k A}
    (hmp : IsPrePoissonMatchedPair P₁ P₂ l₁ r₁ ρ₁ μ₁ l₂ r₂ ρ₂ μ₂) :
    PrePoissonAlgebra k (A × B) :=
  ((isPrePoissonMatchedPair_iff_extendingStruct P₁ P₂ l₁ r₁ ρ₁ μ₁ l₂ r₂ ρ₂ μ₂).mp
    hmp).prePoissonAlgebra

/-- A pre-Poisson algebra `(C, P_C)` factorizes through `(A, P_A)` and `(B, P_B)` if `C` contains
injective homomorphic copies of `P_A` and `P_B` whose underlying subspaces are complementary in `C`
(`zls.tex`, lines 1132–1135). -/
def FactorizesThrough (P_C : PrePoissonAlgebra k C) (P_A : PrePoissonAlgebra k A)
    (P_B : PrePoissonAlgebra k B) : Prop :=
  ∃ (i_A : PrePoissonHom P_A P_C) (i_B : PrePoissonHom P_B P_C),
    Function.Injective i_A ∧ Function.Injective i_B ∧
    IsCompl (LinearMap.range i_A.toLinearMap) (LinearMap.range i_B.toLinearMap)

/-- Corollary 3.9 (`zls.tex`, lines 1137–1138): A pre-Poisson algebra `P_C` factorizes through
`P_A` and `P_B` if and only if there exists a matched pair
`(P_A, P_B, l₁, r₁, ρ₁, μ₁, l₂, r₂, ρ₂, μ₂)` and an isomorphism `P_A ⋈ P_B ≃ P_C`. -/
theorem factorizesThrough_iff_exists_matchedPair_iso (P_C : PrePoissonAlgebra k C)
    (P_A : PrePoissonAlgebra k A) (P_B : PrePoissonAlgebra k B) :
    FactorizesThrough P_C P_A P_B ↔
      ∃ (l₁ r₁ ρ₁ μ₁ : A →ₗ[k] Module.End k B) (l₂ r₂ ρ₂ μ₂ : B →ₗ[k] Module.End k A)
        (hmp : IsPrePoissonMatchedPair P_A P_B l₁ r₁ ρ₁ μ₁ l₂ r₂ ρ₂ μ₂),
        Nonempty (PrePoissonIso hmp.bicrossedProduct P_C) := by
  constructor
  · rintro ⟨i_A, i_B, hi_A, hi_B, hAB⟩
    let A' := LinearMap.range i_A.toLinearMap
    let B' := LinearMap.range i_B.toLinearMap
    let e_A : A ≃ₗ[k] A' := LinearEquiv.ofInjective i_A.toLinearMap hi_A
    let e_B : B ≃ₗ[k] B' := LinearEquiv.ofInjective i_B.toLinearMap hi_B
    let e : (A × B) ≃ₗ[k] C := (e_A.prodCongr e_B).trans (prodEquivOfIsCompl A' B' hAB)
    have he : ∀ (a : A) (b : B), e (a, b) = i_A a + i_B b := fun a b ↦ rfl
    let Q := P_C.comapEquiv e
    have hQ_aa : ∀ a₁ a₂ : A,
        Q.mul (a₁, 0) (a₂, 0) = (P_A.mul a₁ a₂, 0) ∧
        Q.preLie (a₁, 0) (a₂, 0) = (P_A.preLie a₁ a₂, 0) := fun a₁ a₂ ↦ by
      constructor
      · apply e.injective
        change e (e.symm (P_C.mul (e (a₁, 0)) (e (a₂, 0)))) = e (P_A.mul a₁ a₂, 0)
        rw [e.apply_symm_apply, he, he, he, map_zero, add_zero, add_zero, add_zero, ← i_A.map_mul]
      · apply e.injective
        change e (e.symm (P_C.preLie (e (a₁, 0)) (e (a₂, 0)))) = e (P_A.preLie a₁ a₂, 0)
        rw [e.apply_symm_apply, he, he, he, map_zero, add_zero, add_zero, add_zero,
          ← i_A.map_preLie]
    have hQ_bb : ∀ b₁ b₂ : B,
        Q.mul (0, b₁) (0, b₂) = (0, P_B.mul b₁ b₂) ∧
        Q.preLie (0, b₁) (0, b₂) = (0, P_B.preLie b₁ b₂) := fun b₁ b₂ ↦ by
      constructor
      · apply e.injective
        change e (e.symm (P_C.mul (e (0, b₁)) (e (0, b₂)))) = e (0, P_B.mul b₁ b₂)
        rw [e.apply_symm_apply, he, he, he, map_zero, zero_add, zero_add, zero_add, ← i_B.map_mul]
      · apply e.injective
        change e (e.symm (P_C.preLie (e (0, b₁)) (e (0, b₂)))) = e (0, P_B.preLie b₁ b₂)
        rw [e.apply_symm_apply, he, he, he, map_zero, zero_add, zero_add, zero_add,
          ← i_B.map_preLie]
    let l₁ : A →ₗ[k] Module.End k B :=
      (Q.mul.compl₁₂ (.inl k A B) (.inr k A B)).compr₂ (.snd k A B)
    let r₁ : A →ₗ[k] Module.End k B :=
      (Q.mul.flip.compl₁₂ (.inl k A B) (.inr k A B)).compr₂ (.snd k A B)
    let l₂ : B →ₗ[k] Module.End k A :=
      (Q.mul.compl₁₂ (.inr k A B) (.inl k A B)).compr₂ (.fst k A B)
    let r₂ : B →ₗ[k] Module.End k A :=
      (Q.mul.flip.compl₁₂ (.inr k A B) (.inl k A B)).compr₂ (.fst k A B)
    let ρ₁ : A →ₗ[k] Module.End k B :=
      (Q.preLie.compl₁₂ (.inl k A B) (.inr k A B)).compr₂ (.snd k A B)
    let μ₁ : A →ₗ[k] Module.End k B :=
      (Q.preLie.flip.compl₁₂ (.inl k A B) (.inr k A B)).compr₂ (.snd k A B)
    let ρ₂ : B →ₗ[k] Module.End k A :=
      (Q.preLie.compl₁₂ (.inr k A B) (.inl k A B)).compr₂ (.fst k A B)
    let μ₂ : B →ₗ[k] Module.End k A :=
      (Q.preLie.flip.compl₁₂ (.inr k A B) (.inl k A B)).compr₂ (.fst k A B)
    let Ω₀ : PrePoissonExtendingDatum k A B :=
      { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := P_B.mul,
        ρ₁ := ρ₁, μ₁ := μ₁, ρ₂ := ρ₂, μ₂ := μ₂, g := 0, preLie₂ := P_B.preLie }
    have hmul_eq : zinbielUnifiedMul P_A.zinbiel Ω₀.toZinbiel = Q.mul := by
      apply LinearMap.ext; rintro ⟨a₁, b₁⟩; apply LinearMap.ext; rintro ⟨a₂, b₂⟩
      have h1 : ((a₁, b₁) : A × B) = (a₁, 0) + (0, b₁) := by apply Prod.ext <;> simp
      have h2 : ((a₂, b₂) : A × B) = (a₂, 0) + (0, b₂) := by apply Prod.ext <;> simp
      conv_rhs => rw [h1, h2]
      simp only [map_add, LinearMap.add_apply, (hQ_aa a₁ a₂).1, (hQ_bb b₁ b₂).1]
      apply Prod.ext <;> simp [Ω₀, l₁, r₁, l₂, r₂, ← P_A.mul_def]; abel
    have hpl_eq : preLieUnifiedMul P_A.preLie Ω₀.toPreLie = Q.preLie := by
      apply LinearMap.ext; rintro ⟨a₁, b₁⟩; apply LinearMap.ext; rintro ⟨a₂, b₂⟩
      have h1 : ((a₁, b₁) : A × B) = (a₁, 0) + (0, b₁) := by apply Prod.ext <;> simp
      have h2 : ((a₂, b₂) : A × B) = (a₂, 0) + (0, b₂) := by apply Prod.ext <;> simp
      conv_rhs => rw [h1, h2]
      simp only [map_add, LinearMap.add_apply, (hQ_aa a₁ a₂).2, (hQ_bb b₁ b₂).2]
      apply Prod.ext <;> simp [Ω₀, ρ₁, μ₁, ρ₂, μ₂]; abel
    have hExt : IsPrePoissonExtendingStruct P_A Ω₀ := by
      refine ⟨fun u v w ↦ ?_, ?_, fun u v w ↦ ?_, fun u v w ↦ ?_⟩
      · rw [hmul_eq]; exact zinbiel_mul_assoc_law Q.zinbiel u v w
      · rw [isPreLieExtendingStruct_iff_leftSymm, hpl_eq]; exact Q.preLie_leftSymm
      · rw [hmul_eq, hpl_eq]; exact Q.comm_zinbiel u v w
      · rw [hmul_eq, hpl_eq]; have ht := Q.total_preLie u v w; rw [Q.star_apply] at ht; exact ht
    have hmp : IsPrePoissonMatchedPair P_A P_B l₁ r₁ ρ₁ μ₁ l₂ r₂ ρ₂ μ₂ :=
      (isPrePoissonMatchedPair_iff_extendingStruct P_A P_B l₁ r₁ ρ₁ μ₁ l₂ r₂ ρ₂ μ₂).mpr hExt
    have hbic : hmp.bicrossedProduct = Q := by
      apply PrePoissonAlgebra.ext
      · apply ZinbielAlgebra.ext; intro u v
        exact DFunLike.congr_fun (DFunLike.congr_fun hmul_eq v) u
      · exact hpl_eq
    let φ₀ := P_C.isoComapEquiv e
    exact ⟨l₁, r₁, ρ₁, μ₁, l₂, r₂, ρ₂, μ₂, hmp,
      ⟨{ toLinearEquiv := e
         map_mul' := fun x y ↦ by rw [hbic]; exact φ₀.map_mul x y
         map_preLie' := fun x y ↦ by rw [hbic]; exact φ₀.map_preLie x y }⟩⟩
  · rintro ⟨l₁, r₁, ρ₁, μ₁, l₂, r₂, ρ₂, μ₂, hmp, ⟨φ⟩⟩
    let hExt := (isPrePoissonMatchedPair_iff_extendingStruct P_A P_B l₁ r₁ ρ₁ μ₁ l₂ r₂ ρ₂ μ₂).mp
      hmp
    let inlHom : PrePoissonHom P_A hmp.bicrossedProduct :=
      { toLinearMap := LinearMap.inl k A B
        map_mul' := fun a₁ a₂ ↦ by
          change (P_A.mul a₁ a₂, (0 : B)) = hExt.prePoissonAlgebra.mul (a₁, 0) (a₂, 0)
          rw [hExt.prePoissonAlgebra_mul]
          apply Prod.ext <;> simp [PrePoissonAlgebra.mul_def]
        map_preLie' := fun a₁ a₂ ↦ by
          change (P_A.preLie a₁ a₂, (0 : B)) = hExt.prePoissonAlgebra.preLie (a₁, 0) (a₂, 0)
          rw [hExt.prePoissonAlgebra_preLie]
          apply Prod.ext <;> simp }
    let inrHom : PrePoissonHom P_B hmp.bicrossedProduct :=
      { toLinearMap := LinearMap.inr k A B
        map_mul' := fun b₁ b₂ ↦ by
          change ((0 : A), P_B.mul b₁ b₂) = hExt.prePoissonAlgebra.mul (0, b₁) (0, b₂)
          rw [hExt.prePoissonAlgebra_mul]
          apply Prod.ext <;> simp
        map_preLie' := fun b₁ b₂ ↦ by
          change ((0 : A), P_B.preLie b₁ b₂) = hExt.prePoissonAlgebra.preLie (0, b₁) (0, b₂)
          rw [hExt.prePoissonAlgebra_preLie]
          apply Prod.ext <;> simp }
    let i_A := φ.toPrePoissonHom.comp inlHom
    let i_B := φ.toPrePoissonHom.comp inrHom
    refine ⟨i_A, i_B,
      φ.bijective.1.comp fun _ _ h ↦ congrArg Prod.fst h,
      φ.bijective.1.comp fun _ _ h ↦ congrArg Prod.snd h,
      ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have heq : (a, (0 : B)) = (0, b) := φ.bijective.1 hb.symm
      have ha : a = 0 := congrArg Prod.fst heq
      subst ha
      exact map_zero _
    · ext c
      simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
      obtain ⟨⟨a, b⟩, rfl⟩ := φ.bijective.2 c
      refine ⟨i_A a, ⟨a, rfl⟩, i_B b, ⟨b, rfl⟩, ?_⟩
      change φ (a, 0) + φ (0, b) = φ (a, b)
      rw [← map_add]
      congr 1
      apply Prod.ext <;> simp

end Factorization

/-! ### 2. Flag Datums for Zinbiel and Pre-Lie Algebras (Propositions `\label{71}`, `\label{70}`) -/

section ZinbielAndPreLieFlags

variable {k A V : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- Coordinate functional `v ↦ bV.repr v ()` for a `Unit`-indexed basis `bV`. -/
noncomputable def unitCoord (bV : Module.Basis Unit k V) : V →ₗ[k] k where
  toFun v := bV.repr v ()
  map_add' u v := by simp
  map_smul' c v := by simp

theorem unitCoord_def (bV : Module.Basis Unit k V) (v : V) :
    unitCoord bV v = bV.repr v () := rfl

@[simp] theorem unitCoord_self (bV : Module.Basis Unit k V) :
    unitCoord bV (bV ()) = 1 := by simp [unitCoord_def]

/-- Every vector `v` in a 1-dimensional space `V` with `Unit`-indexed basis `bV` equals
`(unitCoord bV v) • bV ()`. -/
theorem basis_unit_repr_smul (bV : Module.Basis Unit k V) (v : V) :
    unitCoord bV v • bV () = v := by
  apply bV.repr.injective
  apply Finsupp.ext
  rintro ⟨⟩
  simp [unitCoord_def]

private theorem linearMap_ext_of_basis_unit {M : Type*} [AddCommGroup M] [Module k M]
    (bV : Module.Basis Unit k V) {f g : V →ₗ[k] M} (h : f (bV ()) = g (bV ())) : f = g := by
  apply LinearMap.ext; intro v
  rw [← basis_unit_repr_smul bV v, f.map_smul, g.map_smul, h]

/-- Scalar endomorphism action `a ↦ (v ↦ α a • v)` on a 1-dimensional space `V`. -/
def endOnUnitBasis (_bV : Module.Basis Unit k V) (α : A →ₗ[k] k) :
    A →ₗ[k] Module.End k V :=
  LinearMap.mk₂ k (fun a v ↦ α a • v)
    (fun a₁ a₂ v ↦ by rw [map_add, add_smul])
    (fun c a v ↦ by simp [mul_smul])
    (fun a v₁ v₂ ↦ smul_add (α a) v₁ v₂)
    (fun c a v ↦ smul_comm (α a) c v)

/-- Operator action `v ↦ (unitCoord bV v) • F` induced by `F : End_k(A)` and basis `bV`. -/
noncomputable def actFromUnitBasis (bV : Module.Basis Unit k V) (F : Module.End k A) :
    V →ₗ[k] Module.End k A :=
  (unitCoord bV).smulRight F

/-- Bilinear map `(x, y) ↦ (unitCoord bV x * unitCoord bV y) • m` on a 1-dimensional space `V`. -/
noncomputable def bilinFromUnitBasis {M : Type*} [AddCommGroup M] [Module k M]
    (bV : Module.Basis Unit k V) (m : M) : V →ₗ[k] V →ₗ[k] M :=
  (unitCoord bV).smulRight ((unitCoord bV).smulRight m)

@[simp] theorem endOnUnitBasis_apply (bV : Module.Basis Unit k V) (α : A →ₗ[k] k)
    (a : A) (v : V) : endOnUnitBasis bV α a v = α a • v := rfl

@[simp] theorem actFromUnitBasis_apply (bV : Module.Basis Unit k V) (F : Module.End k A)
    (v : V) (a : A) : actFromUnitBasis bV F v a = unitCoord bV v • F a := rfl

@[simp] theorem bilinFromUnitBasis_apply {M : Type*} [AddCommGroup M] [Module k M]
    (bV : Module.Basis Unit k V) (m : M) (x y : V) :
    bilinFromUnitBasis bV m x y = (unitCoord bV x * unitCoord bV y) • m := by
  simp [bilinFromUnitBasis, smul_smul]

/-- Definition 3.10 (`zls.tex`, lines 1143–1158): A flag datum `(a₁, k₁, τ, ω, P, Q)` of a Zinbiel
algebra `(A, *_1)`. Over a field `k`, `ω(a) ω(b) = 0` implies `ω = 0`. -/
structure ZinbielFlagDatum (Z : ZinbielAlgebra k A) where
  /-- Cocycle element `a₁ = f(x, x) ∈ A`. -/
  a₁ : A
  /-- Structure constant `k₁ ∈ k` with `x *_2 x = k₁ x`. -/
  k₁ : k
  /-- Left scalar character `τ : A →ₗ[k] k`. -/
  τ : A →ₗ[k] k
  /-- Right scalar character `ω : A →ₗ[k] k`. -/
  ω : A →ₗ[k] k
  /-- Left operator `P = l₂(x) : A →ₗ[k] A`. -/
  P : Module.End k A
  /-- Right operator `Q = r₂(x) : A →ₗ[k] A`. -/
  Q : Module.End k A
  /-- Compatibility `τ(a *_1 b) = τ(a) τ(b) - τ(b *_1 a)`. -/
  tau_mul : ∀ a b : A, τ (zinbielMul Z a b) = τ a * τ b - τ (zinbielMul Z b a)
  /-- Compatibility `ω(a *_1 b) = τ(a) ω(b)`. -/
  omega_mul : ∀ a b : A, ω (zinbielMul Z a b) = τ a * ω b
  /-- Compatibility `ω(a) ω(b) = 0`. -/
  omega_mul_omega : ∀ a b : A, ω a * ω b = 0
  /-- Compatibility `ω(Q(a)) = 0`. -/
  omega_Q : ∀ a : A, ω (Q a) = 0
  /-- Compatibility `k₁ ω(a) = 0`. -/
  k1_omega : ∀ a : A, k₁ * ω a = 0
  /-- Compatibility `τ(P(a) + Q(a)) = 0`. -/
  tau_P_add_Q : ∀ a : A, τ (P a + Q a) = 0
  /-- Compatibility `P(a *_1 b) = a *_1 P(b) + ω(b) Q(a)`. -/
  P_mul_right : ∀ a b : A, P (zinbielMul Z a b) = zinbielMul Z a (P b) + ω b • Q a
  /-- Compatibility `P(a *_1 b) = (P(a) + Q(a)) *_1 b + (τ(a) + ω(a)) P(b)`. -/
  P_mul_left : ∀ a b : A,
    P (zinbielMul Z a b) = zinbielMul Z (P a + Q a) b + (τ a + ω a) • P b
  /-- Compatibility `Q(a *_1 b) = a *_1 Q(b) + τ(b) Q(a) - Q(b *_1 a)`. -/
  Q_mul : ∀ a b : A,
    Q (zinbielMul Z a b) = zinbielMul Z a (Q b) + τ b • Q a - Q (zinbielMul Z b a)
  /-- Compatibility `P^2(a) = 2 a₁ *_1 a + 2 k₁ P(a) - ω(a) a₁`. -/
  P_sq : ∀ a : A, P (P a) = (2 : k) • zinbielMul Z a₁ a + (2 * k₁) • P a - ω a • a₁
  /-- Compatibility `Q^2(a) = P(Q(a)) - Q(P(a)) - ω(a) a₁`. -/
  Q_sq : ∀ a : A, Q (Q a) = P (Q a) - Q (P a) - ω a • a₁
  /-- Compatibility `P(Q(a)) = a *_1 a₁ + k₁ Q(a) - τ(a) a₁`. -/
  P_Q : ∀ a : A, P (Q a) = zinbielMul Z a a₁ + k₁ • Q a - τ a • a₁
  /-- Compatibility `P(a₁) = 2 Q(a₁) + k₁ a₁`. -/
  P_a1 : P a₁ = (2 : k) • Q a₁ + k₁ • a₁
  /-- Compatibility `ω(a₁) = 2 τ(a₁) + k₁^2`. -/
  omega_a1 : ω a₁ = 2 * τ a₁ + k₁ ^ 2

@[ext] theorem ZinbielFlagDatum.ext {Z : ZinbielAlgebra k A} {F₁ F₂ : ZinbielFlagDatum Z}
    (ha₁ : F₁.a₁ = F₂.a₁) (hk₁ : F₁.k₁ = F₂.k₁) (hτ : F₁.τ = F₂.τ) (hω : F₁.ω = F₂.ω)
    (hP : F₁.P = F₂.P) (hQ : F₁.Q = F₂.Q) : F₁ = F₂ := by
  rcases F₁ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases F₂ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  subst ha₁; subst hk₁; subst hτ; subst hω; subst hP; subst hQ; rfl

/-- Over any field `k`, `ω(a) ω(b) = 0` forces `ω = 0` in every `ZinbielFlagDatum`. -/
theorem ZinbielFlagDatum.omega_eq_zero {Z : ZinbielAlgebra k A} (F : ZinbielFlagDatum Z) :
    F.ω = 0 := by
  ext a
  exact mul_self_eq_zero.mp (F.omega_mul_omega a a)

/-- Zinbiel extending datum associated to a `ZinbielFlagDatum` and basis `bV` of `V`. -/
noncomputable def ZinbielFlagDatum.toExtendingDatum {Z : ZinbielAlgebra k A}
    (bV : Module.Basis Unit k V) (F : ZinbielFlagDatum Z) : ZinbielExtendingDatum k A V where
  l₁ := endOnUnitBasis bV F.τ
  r₁ := endOnUnitBasis bV F.ω
  l₂ := actFromUnitBasis bV F.P
  r₂ := actFromUnitBasis bV F.Q
  f := bilinFromUnitBasis bV F.a₁
  mul₂ := bilinFromUnitBasis bV (F.k₁ • bV ())

theorem ZinbielFlagDatum.isExtendingStruct {Z : ZinbielAlgebra k A} (bV : Module.Basis Unit k V)
    (F : ZinbielFlagDatum Z) : IsZinbielExtendingStruct Z (F.toExtendingDatum bV) := by
  rw [isZinbielExtendingStruct_iff]
  have hω : ∀ a : A, F.ω a = 0 := fun a ↦ LinearMap.congr_fun F.omega_eq_zero a
  have hbx : ∀ x : V, unitCoord bV x • bV () = x := basis_unit_repr_smul bV
  refine ⟨⟨fun a b ↦ ⟨?_, ?_⟩, fun a b ↦ ⟨?_, ?_⟩⟩,
    fun a x y ↦ ?_, fun a x y ↦ ?_, fun a x y ↦ ?_, fun a b x ↦ ?_,
    fun a b x ↦ ?_, fun a b x ↦ ?_, fun a x y ↦ ?_, fun a x y ↦ ?_,
    fun a x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · apply LinearMap.ext; intro v
    simp only [ZinbielFlagDatum.toExtendingDatum, endOnUnitBasis_apply, mul_apply_eq_comp,
      LinearMap.add_apply, smul_smul, ← add_smul]
    congr 1
    linear_combination -(F.tau_mul a b)
  · apply LinearMap.ext; intro v
    simp only [ZinbielFlagDatum.toExtendingDatum, endOnUnitBasis_apply, mul_apply_eq_comp,
      LinearMap.add_apply, smul_smul, ← add_smul]
    congr 1
    linear_combination F.tau_mul a b
  · apply LinearMap.ext; intro v
    simp [ZinbielFlagDatum.toExtendingDatum, hω]
  · apply LinearMap.ext; intro v
    simp [ZinbielFlagDatum.toExtendingDatum, hω]
  · rw [← hbx y]
    simp only [ZinbielFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply,
      bilinFromUnitBasis_apply]
    simp only [hω, zero_smul, map_zero, zero_mul, add_zero, map_smul, unitCoord_self,
      smul_eq_mul, mul_one, smul_smul, ← add_smul]
    have ht : F.τ (F.P a) + F.τ (F.Q a) = 0 := by rw [← map_add, F.tau_P_add_Q]
    congr 1
    linear_combination -(unitCoord bV x) * (unitCoord bV y) * ht
  · rw [← hbx y]
    simp only [ZinbielFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply,
      bilinFromUnitBasis_apply]
    simp only [hω, zero_smul, map_zero, zero_mul, add_zero, map_smul, unitCoord_self,
      smul_eq_mul, mul_one, smul_smul, ← add_smul]
    have ht : F.τ (F.P a) + F.τ (F.Q a) = 0 := by rw [← map_add, F.tau_P_add_Q]
    congr 1
    linear_combination -(unitCoord bV x) * (unitCoord bV y) * ht
  · simp [ZinbielFlagDatum.toExtendingDatum, hω]
  · simp only [ZinbielFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply]
    rw [(zinbielMul Z a).map_smul, (unitCoord bV).map_smul, smul_eq_mul, mul_comm (F.τ b),
      ← smul_smul, ← smul_add, F.Q.map_add, F.Q_mul a b]
    simp only [smul_add, smul_sub]
    abel
  · simp only [ZinbielFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply]
    simp only [hω, zero_smul, map_zero, add_zero, map_smul, smul_eq_mul]
    have hp1 := F.P_mul_right a b
    have hp2 := F.P_mul_left a b
    rw [hω b, zero_smul, add_zero] at hp1
    rw [hω a, add_zero] at hp2
    rw [← hp1, hp2, map_add (zinbielMul Z), LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_add, smul_add, smul_smul, mul_comm (unitCoord bV x)]
  · simp only [ZinbielFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply]
    simp only [hω, zero_smul, map_zero, add_zero, map_smul, smul_eq_mul]
    have hp2 := F.P_mul_left a b
    rw [hω a, add_zero] at hp2
    rw [hp2, map_add (zinbielMul Z), LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_add, smul_add, smul_smul, mul_comm (unitCoord bV x)]
  · simp only [ZinbielFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply,
      bilinFromUnitBasis_apply]
    simp only [hω, zero_smul, map_zero, zero_mul, add_zero, map_smul, unitCoord_self,
      smul_eq_mul, mul_one, smul_smul]
    have hq2 := F.Q_sq a
    have hpq := F.P_Q a
    rw [hω a, zero_smul, sub_zero] at hq2
    have hsum : F.Q (F.P a) + F.Q (F.Q a) + F.τ a • F.a₁ =
        zinbielMul Z a F.a₁ + F.k₁ • F.Q a := by
      rw [hq2, hpq]; abel
    calc ((unitCoord bV x) * (unitCoord bV y)) • zinbielMul Z a F.a₁ +
          ((unitCoord bV x) * (unitCoord bV y) * F.k₁) • F.Q a
        = ((unitCoord bV x) * (unitCoord bV y)) • (zinbielMul Z a F.a₁ + F.k₁ • F.Q a) := by
            rw [smul_add, smul_smul]
      _ = ((unitCoord bV x) * (unitCoord bV y)) • (F.Q (F.P a) + F.Q (F.Q a) + F.τ a • F.a₁) := by
            rw [hsum]
      _ = _ := by
          simp only [smul_add, smul_smul]
          have h1 : (unitCoord bV y) * (unitCoord bV x) = (unitCoord bV x) * (unitCoord bV y) :=
            mul_comm _ _
          have h2 : (F.τ a * (unitCoord bV x)) * (unitCoord bV y) =
              (unitCoord bV x) * (unitCoord bV y) * F.τ a := by ring
          rw [h1, h2]
  · simp only [ZinbielFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply,
      bilinFromUnitBasis_apply]
    simp only [hω, zero_smul, map_zero, zero_mul, add_zero, map_smul, smul_eq_mul, smul_smul]
    have hq2 := F.Q_sq a
    rw [hω a, zero_smul, sub_zero] at hq2
    have h1 : (unitCoord bV x) * (F.τ a * (unitCoord bV y)) =
        (F.τ a * (unitCoord bV x)) * (unitCoord bV y) := by ring
    have h2 : (unitCoord bV y) * (unitCoord bV x) = (unitCoord bV x) * (unitCoord bV y) :=
      mul_comm _ _
    rw [h1, h2, ← smul_add (unitCoord bV x * unitCoord bV y), hq2, sub_add_cancel]
  · simp only [ZinbielFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply,
      bilinFromUnitBasis_apply]
    simp only [hω, zero_smul, map_zero, mul_zero, add_zero, map_smul, unitCoord_self,
      smul_eq_mul, mul_one, LinearMap.smul_apply, smul_smul]
    have hp2 := F.P_sq a
    rw [hω a, zero_smul, sub_zero, two_smul, mul_smul, two_smul] at hp2
    have h1 : (unitCoord bV y) * (unitCoord bV x) = (unitCoord bV x) * (unitCoord bV y) :=
      mul_comm _ _
    rw [hp2, h1]
    simp only [smul_add, smul_smul]
    abel
  · simp only [ZinbielFlagDatum.toExtendingDatum, actFromUnitBasis_apply, bilinFromUnitBasis_apply]
    simp only [map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_smul]
    have hpa1 := F.P_a1
    rw [two_smul] at hpa1
    have h1 : (unitCoord bV x) * ((unitCoord bV y) * (unitCoord bV z)) =
        (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) := by ring
    have h2 : (unitCoord bV z) * ((unitCoord bV x) * (unitCoord bV y)) =
        (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) := by ring
    have h3 : (unitCoord bV z) * ((unitCoord bV y) * (unitCoord bV x)) =
        (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) := by ring
    have h4 : (unitCoord bV x) * ((unitCoord bV y) * (unitCoord bV z) * F.k₁) =
        (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) * F.k₁ := by ring
    have h5 : (unitCoord bV y) * (unitCoord bV x) * F.k₁ * (unitCoord bV z) =
        (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) * F.k₁ := by ring
    have h6 : (unitCoord bV x) * (unitCoord bV y) * F.k₁ * (unitCoord bV z) =
        (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) * F.k₁ := by ring
    rw [h1, h2, h3, h4, h5, h6, hpa1]
    simp only [smul_add, smul_smul]
  · rw [← hbx z]
    simp only [ZinbielFlagDatum.toExtendingDatum, endOnUnitBasis_apply, bilinFromUnitBasis_apply]
    simp only [hω, zero_smul, add_zero, map_smul, unitCoord_self, smul_eq_mul, mul_one,
      smul_smul, ← add_smul]
    have hwa1 := F.omega_a1
    rw [hω F.a₁] at hwa1
    congr 1
    linear_combination (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) * hwa1

/-- Proposition `\label{71}` (`zls.tex`, lines 1160–1177): Bijection between Zinbiel extending
structures of `Z` through a 1-dimensional space `V` with basis `bV` and `ZinbielFlagDatum Z`. -/
noncomputable def zinbielExtendingStructEquivFlagDatum (Z : ZinbielAlgebra k A)
    (bV : Module.Basis Unit k V) :
    { Ω : ZinbielExtendingDatum k A V // IsZinbielExtendingStruct Z Ω } ≃ ZinbielFlagDatum Z where
  toFun Ω :=
    let x := bV ()
    let c := unitCoord bV
    let τ : A →ₗ[k] k := c.comp (Ω.1.l₁.flip x)
    let ω : A →ₗ[k] k := c.comp (Ω.1.r₁.flip x)
    have hl₁ : ∀ a : A, Ω.1.l₁ a x = τ a • x := fun a ↦ (basis_unit_repr_smul bV _).symm
    have hr₁ : ∀ a : A, Ω.1.r₁ a x = ω a • x := fun a ↦ (basis_unit_repr_smul bV _).symm
    have hm₂ : Ω.1.mul₂ x x = (c (Ω.1.mul₂ x x)) • x := (basis_unit_repr_smul bV _).symm
    have hc_x : c x = 1 := by simp [c, x]
    have hc_smul : ∀ r : k, c (r • x) = r := fun r ↦ by rw [map_smul, hc_x, smul_eq_mul, mul_one]
    let h := isZinbielExtendingStruct_iff.mp Ω.2
    have hω_mul_ω : ∀ a b : A, ω a * ω b = 0 := fun a b ↦ by
      have e1 := congrArg c (DFunLike.congr_fun (h.1.2 a b).1 x)
      have e2 := congrArg c (DFunLike.congr_fun (h.1.2 a b).2 x)
      simp only [mul_apply_eq_comp, LinearMap.add_apply, hl₁, hr₁, map_smul, map_add, hc_smul,
        smul_eq_mul] at e1 e2
      linear_combination -(e1 + e2)
    have hω0 : ∀ a : A, ω a = 0 := fun a ↦ mul_self_eq_zero.mp (hω_mul_ω a a)
    { a₁ := Ω.1.f x x
      k₁ := c (Ω.1.mul₂ x x)
      τ := τ
      ω := ω
      P := Ω.1.l₂ x
      Q := Ω.1.r₂ x
      tau_mul := fun a b ↦ by
        have e := congrArg c (DFunLike.congr_fun (h.1.1 a b).1 x)
        simp only [mul_apply_eq_comp, LinearMap.add_apply, hl₁, map_smul, map_add, hc_smul,
          smul_eq_mul] at e
        linear_combination -e
      omega_mul := fun a b ↦ by rw [hω0, hω0, mul_zero]
      omega_mul_omega := hω_mul_ω
      omega_Q := fun a ↦ hω0 _
      k1_omega := fun a ↦ by rw [hω0, mul_zero]
      tau_P_add_Q := fun a ↦ by
        obtain ⟨k₁, _, hm₂'⟩ : ∃ k₁ : k, k₁ = c (Ω.1.mul₂ x x) ∧ Ω.1.mul₂ x x = k₁ • x :=
          ⟨_, rfl, hm₂⟩
        have e := congrArg c (h.2.1 a x x)
        simp only [hl₁, hr₁, hω0, zero_smul, map_zero, LinearMap.zero_apply, add_zero, map_smul,
          LinearMap.smul_apply, hm₂', map_add, hc_smul, smul_eq_mul] at e
        rw [map_add]
        linear_combination -e
      P_mul_right := fun a b ↦ by
        have e1 := h.2.2.2.2.2.1 a b x
        have e2 := h.2.2.2.2.2.2.1 a b x
        rw [e2, ← e1, hr₁ b, map_smul, LinearMap.smul_apply]
      P_mul_left := fun a b ↦ by
        have e := h.2.2.2.2.2.2.1 a b x
        rw [hl₁, hr₁] at e
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, add_smul] at e ⊢
        rw [e]; abel
      Q_mul := fun a b ↦ by
        have e := h.2.2.2.2.1 a b x
        rw [hl₁, map_smul, LinearMap.smul_apply, map_add] at e
        calc Ω.1.r₂ x (zinbielMul Z a b)
            = (Ω.1.r₂ x (zinbielMul Z b a) + Ω.1.r₂ x (zinbielMul Z a b)) -
                Ω.1.r₂ x (zinbielMul Z b a) := by abel
          _ = zinbielMul Z a (Ω.1.r₂ x b) + τ b • Ω.1.r₂ x a -
                Ω.1.r₂ x (zinbielMul Z b a) := by rw [← e]
      P_sq := fun a ↦ by
        have e := h.2.2.2.2.2.2.2.2.2.1 a x x
        rw [hr₁, hm₂] at e
        simp only [map_smul, LinearMap.smul_apply, two_smul, mul_smul] at e ⊢
        calc Ω.1.l₂ x (Ω.1.l₂ x a)
            = (Ω.1.l₂ x (Ω.1.l₂ x a) + ω a • Ω.1.f x x) - ω a • Ω.1.f x x := by abel
          _ = _ := by rw [e]; abel
      Q_sq := fun a ↦ by
        have e := h.2.2.2.2.2.2.2.2.1 a x x
        rw [hl₁, hr₁] at e
        simp only [map_smul, LinearMap.smul_apply] at e
        calc Ω.1.r₂ x (Ω.1.r₂ x a)
            = (Ω.1.r₂ x (Ω.1.r₂ x a) + Ω.1.r₂ x (Ω.1.l₂ x a) + τ a • Ω.1.f x x +
                ω a • Ω.1.f x x) - Ω.1.r₂ x (Ω.1.l₂ x a) - τ a • Ω.1.f x x -
                ω a • Ω.1.f x x := by abel
          _ = Ω.1.l₂ x (Ω.1.r₂ x a) - Ω.1.r₂ x (Ω.1.l₂ x a) - ω a • Ω.1.f x x := by rw [← e]; abel
      P_Q := fun a ↦ by
        have e1 := h.2.2.2.2.2.2.2.1 a x x
        have e2 := h.2.2.2.2.2.2.2.2.1 a x x
        rw [hm₂] at e1
        rw [hl₁, hr₁] at e1 e2
        simp only [map_smul, LinearMap.smul_apply] at e1 e2
        calc Ω.1.l₂ x (Ω.1.r₂ x a)
            = (Ω.1.l₂ x (Ω.1.r₂ x a) + τ a • Ω.1.f x x) - τ a • Ω.1.f x x := by abel
          _ = (Ω.1.r₂ x (Ω.1.r₂ x a) + Ω.1.r₂ x (Ω.1.l₂ x a) + τ a • Ω.1.f x x +
                ω a • Ω.1.f x x) - τ a • Ω.1.f x x := by rw [e2]
          _ = _ := by rw [add_comm (Ω.1.r₂ x (Ω.1.r₂ x a)), ← e1]
      P_a1 := by
        have e := h.2.2.2.2.2.2.2.2.2.2.1 x x x
        rw [hm₂] at e
        simp only [map_smul, LinearMap.smul_apply, two_smul] at e ⊢
        calc Ω.1.l₂ x (Ω.1.f x x)
            = (Ω.1.l₂ x (Ω.1.f x x) + c (Ω.1.mul₂ x x) • Ω.1.f x x) -
                c (Ω.1.mul₂ x x) • Ω.1.f x x := by abel
          _ = _ := by rw [e]; abel
      omega_a1 := by
        obtain ⟨k₁, hk₁, hm₂'⟩ : ∃ k₁ : k, k₁ = c (Ω.1.mul₂ x x) ∧ Ω.1.mul₂ x x = k₁ • x :=
          ⟨_, rfl, hm₂⟩
        have e := congrArg c (h.2.2.2.2.2.2.2.2.2.2.2 x x x)
        simp only [hr₁, hl₁, map_smul, LinearMap.smul_apply, hm₂', map_add, hc_smul,
          smul_eq_mul] at e
        rw [← hk₁]
        linear_combination e }
  invFun F := ⟨F.toExtendingDatum bV, F.isExtendingStruct bV⟩
  left_inv Ω := by
    apply Subtype.ext
    apply ZinbielExtendingDatum.ext
    · apply LinearMap.ext; intro a
      exact linearMap_ext_of_basis_unit bV (basis_unit_repr_smul bV (Ω.1.l₁ a (bV ())))
    · apply LinearMap.ext; intro a
      exact linearMap_ext_of_basis_unit bV (basis_unit_repr_smul bV (Ω.1.r₁ a (bV ())))
    · exact linearMap_ext_of_basis_unit bV (by ext a; simp [ZinbielFlagDatum.toExtendingDatum])
    · exact linearMap_ext_of_basis_unit bV (by ext a; simp [ZinbielFlagDatum.toExtendingDatum])
    · exact linearMap_ext_of_basis_unit bV
        (linearMap_ext_of_basis_unit bV (by simp [ZinbielFlagDatum.toExtendingDatum]))
    · exact linearMap_ext_of_basis_unit bV
        (linearMap_ext_of_basis_unit bV
          (by simp [ZinbielFlagDatum.toExtendingDatum, basis_unit_repr_smul]))
  right_inv F := by
    apply ZinbielFlagDatum.ext
    · simp [ZinbielFlagDatum.toExtendingDatum]
    · simp [ZinbielFlagDatum.toExtendingDatum]
    · apply LinearMap.ext; intro a; simp [ZinbielFlagDatum.toExtendingDatum]
    · apply LinearMap.ext; intro a; simp [ZinbielFlagDatum.toExtendingDatum]
    · apply LinearMap.ext; intro a; simp [ZinbielFlagDatum.toExtendingDatum]
    · apply LinearMap.ext; intro a; simp [ZinbielFlagDatum.toExtendingDatum]

@[simp] theorem zinbielExtendingStructEquivFlagDatum_symm_val (Z : ZinbielAlgebra k A)
    (bV : Module.Basis Unit k V) (F : ZinbielFlagDatum Z) :
    ((zinbielExtendingStructEquivFlagDatum Z bV).symm F).1 = F.toExtendingDatum bV := rfl

/-- Definition 3.12 (`zls.tex`, lines 1180–1193): A flag datum `(a₂, k₂, p, q, S, T)` of a pre-Lie
algebra `(A, ∘_1)`. -/
structure PreLieFlagDatum (circ₁ : A →ₗ[k] A →ₗ[k] A) where
  /-- Cocycle element `a₂ = g(x, x) ∈ A`. -/
  a₂ : A
  /-- Structure constant `k₂ ∈ k` with `x ∘_2 x = k₂ x`. -/
  k₂ : k
  /-- Left scalar action `p : A →ₗ[k] k`. -/
  p : A →ₗ[k] k
  /-- Right scalar action `q : A →ₗ[k] k`. -/
  q : A →ₗ[k] k
  /-- Left operator `S = ρ₂(x) : A →ₗ[k] A`. -/
  S : Module.End k A
  /-- Right operator `T = μ₂(x) : A →ₗ[k] A`. -/
  T : Module.End k A
  /-- Compatibility `p(a ∘_1 b) = p(b ∘_1 a)`. -/
  p_comm : ∀ a b : A, p (circ₁ a b) = p (circ₁ b a)
  /-- Compatibility `q(a ∘_1 b) = q(a) q(b)`. -/
  q_mul : ∀ a b : A, q (circ₁ a b) = q a * q b
  /-- Compatibility `S(a ∘_1 b) = S(a) ∘_1 b + a ∘_1 S(b) + (q(a) - p(a)) S(b) + q(b) T(a) -
  T(a) ∘_1 b`. -/
  S_circ : ∀ a b : A, S (circ₁ a b) =
    circ₁ (S a) b + circ₁ a (S b) + (q a - p a) • S b + q b • T a - circ₁ (T a) b
  /-- Compatibility `T(a ∘_1 b) - T(b ∘_1 a) = p(b) T(a) - p(a) T(b) + a ∘_1 T(b) - b ∘_1 T(a)`. -/
  T_comm : ∀ a b : A, T (circ₁ a b) - T (circ₁ b a) =
    p b • T a - p a • T b + circ₁ a (T b) - circ₁ b (T a)
  /-- Compatibility `T^2(a) = T(S(a)) - S(T(a)) + a ∘_1 a₂ + (q(a) - 2 p(a)) a₂ + k₂ T(a)`. -/
  T_sq : ∀ a : A, T (T a) =
    T (S a) - S (T a) + circ₁ a a₂ + (q a - 2 * p a) • a₂ + k₂ • T a
  /-- Compatibility `p(S(a)) - p(T(a)) = q(T(a)) + k₂ (p(a) - q(a))`. -/
  p_S_sub_T : ∀ a : A, p (S a) - p (T a) = q (T a) + k₂ * (p a - q a)

@[ext] theorem PreLieFlagDatum.ext {circ₁ : A →ₗ[k] A →ₗ[k] A} {F₁ F₂ : PreLieFlagDatum circ₁}
    (ha₂ : F₁.a₂ = F₂.a₂) (hk₂ : F₁.k₂ = F₂.k₂) (hp : F₁.p = F₂.p) (hq : F₁.q = F₂.q)
    (hS : F₁.S = F₂.S) (hT : F₁.T = F₂.T) : F₁ = F₂ := by
  rcases F₁ with ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases F₂ with ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  subst ha₂; subst hk₂; subst hp; subst hq; subst hS; subst hT; rfl

/-- Pre-Lie extending datum associated to a `PreLieFlagDatum` and basis `bV` of `V`. -/
noncomputable def PreLieFlagDatum.toExtendingDatum {circ₁ : A →ₗ[k] A →ₗ[k] A}
    (bV : Module.Basis Unit k V) (F : PreLieFlagDatum circ₁) : PreLieExtendingDatum k A V where
  ρ₁ := endOnUnitBasis bV F.p
  μ₁ := endOnUnitBasis bV F.q
  ρ₂ := actFromUnitBasis bV F.S
  μ₂ := actFromUnitBasis bV F.T
  g := bilinFromUnitBasis bV F.a₂
  preLie₂ := bilinFromUnitBasis bV (F.k₂ • bV ())

theorem PreLieFlagDatum.isExtendingStruct {circ₁ : A →ₗ[k] A →ₗ[k] A}
    (hcirc₁ : IsLeftSymmetric circ₁) (bV : Module.Basis Unit k V)
    (F : PreLieFlagDatum circ₁) : IsPreLieExtendingStruct circ₁ (F.toExtendingDatum bV) := by
  rw [isPreLieExtendingStruct_iff hcirc₁]
  have hbx : ∀ x : V, unitCoord bV x • bV () = x := basis_unit_repr_smul bV
  refine ⟨⟨fun a b ↦ ?_, fun a b ↦ ?_⟩,
    fun a x y ↦ ?_, fun a x y ↦ ?_, fun a b x ↦ ?_, fun a b x ↦ ?_,
    fun a x y ↦ ?_, fun a x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · apply LinearMap.ext; intro v
    simp only [PreLieFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      LinearMap.sub_apply, mul_apply_eq_comp, smul_smul, ← sub_smul]
    congr 1
    linear_combination -(F.p_comm a b)
  · apply LinearMap.ext; intro v
    simp only [PreLieFlagDatum.toExtendingDatum, endOnUnitBasis_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, smul_smul, ← sub_smul]
    congr 1
    linear_combination -(F.q_mul a b)
  · rw [← hbx x, ← hbx y]
    simp only [PreLieFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply,
      bilinFromUnitBasis_apply]
    simp only [map_sub, map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_smul, ← add_smul]
    congr 1
    linear_combination (unitCoord bV x) * (unitCoord bV y) * (F.p_S_sub_T a)
  · rw [← hbx x, ← hbx y]
    simp only [PreLieFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply,
      bilinFromUnitBasis_apply]
    simp only [map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_smul, ← add_smul, ← sub_smul]
    congr 1; ring
  · simp only [PreLieFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply]
    simp only [map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [F.S_circ a b]
    simp only [smul_sub, smul_add, smul_smul, sub_smul]
    have h1 : (unitCoord bV x) * F.q a = F.q a * (unitCoord bV x) := mul_comm _ _
    have h2 : (unitCoord bV x) * F.p a = F.p a * (unitCoord bV x) := mul_comm _ _
    have h3 : (unitCoord bV x) * F.q b = F.q b * (unitCoord bV x) := mul_comm _ _
    rw [h1, h2, h3]
    abel
  · simp only [PreLieFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply]
    simp only [map_smul, smul_eq_mul]
    rw [F.T.map_sub, F.T_comm a b]
    simp only [smul_sub, smul_add, smul_smul, mul_comm (unitCoord bV x)]
    abel
  · simp only [PreLieFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply,
      bilinFromUnitBasis_apply]
    have h1 : (unitCoord bV x) * (unitCoord bV y) = (unitCoord bV y) * (unitCoord bV x) :=
      mul_comm _ _
    rw [h1, sub_self, map_zero, zero_smul, sub_self, map_zero, LinearMap.zero_apply, zero_add]
    simp only [map_smul, smul_eq_mul, smul_smul]
    rw [h1, sub_self, zero_add]
    have h2 : (unitCoord bV x) * (F.q a * (unitCoord bV y)) =
        (unitCoord bV y) * (F.q a * (unitCoord bV x)) := by ring
    rw [h2, sub_self]
  · simp only [PreLieFlagDatum.toExtendingDatum, endOnUnitBasis_apply, actFromUnitBasis_apply,
      bilinFromUnitBasis_apply]
    simp only [map_sub, map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_smul]
    have ht2 := F.T_sq a
    calc ((unitCoord bV x) * (unitCoord bV y) * F.k₂) • F.T a +
          ((unitCoord bV x) * (unitCoord bV y)) • circ₁ a F.a₂
        = ((unitCoord bV x) * (unitCoord bV y)) • (F.k₂ • F.T a + circ₁ a F.a₂) := by
            rw [smul_add, smul_smul]
      _ = ((unitCoord bV x) * (unitCoord bV y)) •
            (F.S (F.T a) + (F.T (F.T a) - F.T (F.S a)) - (F.q a - 2 * F.p a) • F.a₂) := by
            congr 1; rw [ht2]; abel
      _ = _ := by
          simp only [smul_sub, smul_add, smul_smul]
          have h1 : (unitCoord bV y) * (unitCoord bV x) = (unitCoord bV x) * (unitCoord bV y) :=
            mul_comm _ _
          have hcoef : -((unitCoord bV x) * (unitCoord bV y) * (F.q a - 2 * F.p a)) =
              (F.p a * (unitCoord bV x) - F.q a * (unitCoord bV x)) * (unitCoord bV y) +
                (unitCoord bV x) * (F.p a * (unitCoord bV y)) := by ring
          rw [h1,
            sub_eq_add_neg _ (((unitCoord bV x) * (unitCoord bV y) * (F.q a - 2 * F.p a)) • F.a₂),
            ← neg_smul, hcoef, add_smul]
          abel
  · simp only [PreLieFlagDatum.toExtendingDatum, actFromUnitBasis_apply, bilinFromUnitBasis_apply]
    simp only [map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_smul]
    have h1 : (unitCoord bV x) * (unitCoord bV y) = (unitCoord bV y) * (unitCoord bV x) :=
      mul_comm _ _
    have h2 : (unitCoord bV x) * ((unitCoord bV y) * (unitCoord bV z) * F.k₂) =
        (unitCoord bV y) * ((unitCoord bV x) * (unitCoord bV z) * F.k₂) := by ring
    have h3 : (unitCoord bV x) * ((unitCoord bV y) * (unitCoord bV z)) =
        (unitCoord bV y) * ((unitCoord bV x) * (unitCoord bV z)) := by ring
    rw [h1, h2, h3]
  · rw [← hbx x, ← hbx y, ← hbx z]
    simp only [PreLieFlagDatum.toExtendingDatum, endOnUnitBasis_apply, bilinFromUnitBasis_apply]
    simp only [map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_smul, ← add_smul, ← sub_smul]
    congr 1; ring

/-- Proposition `\label{70}` (`zls.tex`, lines 1194–1210): Bijection between pre-Lie extending
structures of `(A, circ₁)` through a 1-dimensional space `V` with basis `bV` and
`PreLieFlagDatum circ₁`. -/
noncomputable def preLieExtendingStructEquivFlagDatum {circ₁ : A →ₗ[k] A →ₗ[k] A}
    (hcirc₁ : IsLeftSymmetric circ₁) (bV : Module.Basis Unit k V) :
    { Ω : PreLieExtendingDatum k A V // IsPreLieExtendingStruct circ₁ Ω } ≃
      PreLieFlagDatum circ₁ where
  toFun Ω :=
    let x := bV ()
    let c := unitCoord bV
    let p : A →ₗ[k] k := c.comp (Ω.1.ρ₁.flip x)
    let q : A →ₗ[k] k := c.comp (Ω.1.μ₁.flip x)
    have hρ₁ : ∀ a : A, Ω.1.ρ₁ a x = p a • x := fun a ↦ (basis_unit_repr_smul bV _).symm
    have hμ₁ : ∀ a : A, Ω.1.μ₁ a x = q a • x := fun a ↦ (basis_unit_repr_smul bV _).symm
    have hp₂ : Ω.1.preLie₂ x x = (c (Ω.1.preLie₂ x x)) • x := (basis_unit_repr_smul bV _).symm
    have hc_x : c x = 1 := by simp [c, x]
    have hc_smul : ∀ r : k, c (r • x) = r := fun r ↦ by rw [map_smul, hc_x, smul_eq_mul, mul_one]
    let h := (isPreLieExtendingStruct_iff hcirc₁).mp Ω.2
    { a₂ := Ω.1.g x x
      k₂ := c (Ω.1.preLie₂ x x)
      p := p
      q := q
      S := Ω.1.ρ₂ x
      T := Ω.1.μ₂ x
      p_comm := fun a b ↦ by
        have e := congrArg c (DFunLike.congr_fun (h.1.1 a b) x)
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub, hρ₁, map_smul, hc_smul,
          smul_eq_mul] at e
        linear_combination -e
      q_mul := fun a b ↦ by
        have e := congrArg c (DFunLike.congr_fun (h.1.2 a b) x)
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, hρ₁, hμ₁, map_smul, map_sub,
          hc_smul, smul_eq_mul] at e
        linear_combination -e
      S_circ := fun a b ↦ by
        have e := h.2.2.2.1 a b x
        rw [hρ₁, hμ₁, hμ₁] at e
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_smul] at e ⊢
        rw [e]; abel
      T_comm := fun a b ↦ by
        have e := h.2.2.2.2.1 a b x
        rw [hρ₁, hρ₁] at e
        simp only [map_sub, map_smul, LinearMap.smul_apply] at e
        rw [e]; abel
      T_sq := fun a ↦ by
        have e := h.2.2.2.2.2.2.1 a x x
        rw [hp₂, hρ₁, hμ₁] at e
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e
        rw [sub_smul, mul_smul, two_smul]
        calc Ω.1.μ₂ x (Ω.1.μ₂ x a)
            = (Ω.1.ρ₂ x (Ω.1.μ₂ x a) + (Ω.1.μ₂ x (Ω.1.μ₂ x a) - Ω.1.μ₂ x (Ω.1.ρ₂ x a)) +
                (p a • Ω.1.g x x - q a • Ω.1.g x x) + p a • Ω.1.g x x) +
                Ω.1.μ₂ x (Ω.1.ρ₂ x a) - Ω.1.ρ₂ x (Ω.1.μ₂ x a) +
                (q a • Ω.1.g x x - (p a • Ω.1.g x x + p a • Ω.1.g x x)) := by abel
          _ = _ := by rw [← e]; abel
      p_S_sub_T := fun a ↦ by
        obtain ⟨k₂, hk₂, hp₂'⟩ : ∃ k₂ : k, k₂ = c (Ω.1.preLie₂ x x) ∧ Ω.1.preLie₂ x x = k₂ • x :=
          ⟨_, rfl, hp₂⟩
        have e := congrArg c (h.2.1 a x x)
        simp only [hρ₁, hμ₁, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hp₂',
          map_add, hc_smul, smul_eq_mul] at e
        rw [← hk₂]
        linear_combination e }
  invFun F := ⟨F.toExtendingDatum bV, F.isExtendingStruct hcirc₁ bV⟩
  left_inv Ω := by
    apply Subtype.ext
    apply PreLieExtendingDatum.ext
    · apply LinearMap.ext; intro a
      exact linearMap_ext_of_basis_unit bV (basis_unit_repr_smul bV (Ω.1.ρ₁ a (bV ())))
    · apply LinearMap.ext; intro a
      exact linearMap_ext_of_basis_unit bV (basis_unit_repr_smul bV (Ω.1.μ₁ a (bV ())))
    · exact linearMap_ext_of_basis_unit bV (by ext a; simp [PreLieFlagDatum.toExtendingDatum])
    · exact linearMap_ext_of_basis_unit bV (by ext a; simp [PreLieFlagDatum.toExtendingDatum])
    · exact linearMap_ext_of_basis_unit bV
        (linearMap_ext_of_basis_unit bV (by simp [PreLieFlagDatum.toExtendingDatum]))
    · exact linearMap_ext_of_basis_unit bV
        (linearMap_ext_of_basis_unit bV
          (by simp [PreLieFlagDatum.toExtendingDatum, basis_unit_repr_smul]))
  right_inv F := by
    apply PreLieFlagDatum.ext
    · simp [PreLieFlagDatum.toExtendingDatum]
    · simp [PreLieFlagDatum.toExtendingDatum]
    · apply LinearMap.ext; intro a; simp [PreLieFlagDatum.toExtendingDatum]
    · apply LinearMap.ext; intro a; simp [PreLieFlagDatum.toExtendingDatum]
    · apply LinearMap.ext; intro a; simp [PreLieFlagDatum.toExtendingDatum]
    · apply LinearMap.ext; intro a; simp [PreLieFlagDatum.toExtendingDatum]

@[simp] theorem preLieExtendingStructEquivFlagDatum_symm_val {circ₁ : A →ₗ[k] A →ₗ[k] A}
    (hcirc₁ : IsLeftSymmetric circ₁) (bV : Module.Basis Unit k V) (F : PreLieFlagDatum circ₁) :
    ((preLieExtendingStructEquivFlagDatum hcirc₁ bV).symm F).1 = F.toExtendingDatum bV := rfl

end ZinbielAndPreLieFlags

end Papers.arxiv_2504_15092
