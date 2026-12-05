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

public import Papers.arxiv_2504_15092.PrePoissonBasics

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Unified Products and Extending Structures for Pre-Poisson Algebras

This module formalizes the unified-product and matched-pair foundations from Section 2.2 and
Section 3.2 of Zhu, Liu, and Sun (`arXiv:2504.15092v1`) over a field `k` under standard Lean
axioms, establishing the algebraic characterization of Zinbiel, pre-Lie, and pre-Poisson extending
structures and matched pairs, together with explicit counterexamples for the typographical index
slips in Eqs. `\label{za4}`, `\label{a53}`, `\label{a54}`, `\label{a55}`, and `\label{a64}`.

## Main declarations

- `ZinbielExtendingDatum`, `zinbielUnifiedMul`, `IsZinbielExtendingStruct`,
  `ZinbielExtendingConditions`, `isZinbielExtendingStruct_iff`, `IsZinbielMatchedPair`,
  `isZinbielMatchedPair_iff_extendingStruct`: Zinbiel extending structures, Theorem `\label{22}`,
  and matched pairs of Zinbiel algebras.
- `PreLieExtendingDatum`, `preLieUnifiedMul`, `IsPreLieExtendingStruct`,
  `PreLieExtendingConditions`, `isPreLieExtendingStruct_iff`, `IsPreLieMatchedPair`,
  `isPreLieMatchedPair_iff_extendingStruct`: pre-Lie extending structures, Theorem `\label{21}`,
  and matched pairs of pre-Lie algebras.
- `PrePoissonExtendingDatum`, `IsPrePoissonExtendingStruct`, `PrePoissonExtendingConditions`,
  `isPrePoissonExtendingStruct_iff`, `IsPrePoissonMatchedPair`,
  `isPrePoissonMatchedPair_iff_extendingStruct`: pre-Poisson extending structures,
  Proposition `\label{5}`, and matched pairs of pre-Poisson algebras (Theorem `\label{thm:3.8}`).
- `LiteralZinbielZa4`, `counterexample_literal_zinbiel_za4`,
  `counterexample_literal_prePoisson_a53_a54_a55_a64`: counterexamples to the literal printed
  index slips in Theorem `\label{22}` and Proposition `\label{5}`.

## Source correspondence

- `zls.tex`, Section 2.2 (lines 425–681) & Section 3.2 (1052–1128):
  - Zinbiel extending datum, Eq. `\label{4}`, Theorem `\label{22}`, matched pair (lines 425–469):
    `ZinbielExtendingDatum`, `zinbielUnifiedMul`, `IsZinbielExtendingStruct`,
    `ZinbielExtendingConditions`, `isZinbielExtendingStruct_iff`, `IsZinbielMatchedPair`,
    `isZinbielMatchedPair_iff_extendingStruct`.
  - Pre-Lie extending datum, Eq. `\label{3}`, Theorem `\label{21}`, matched pair (lines 487–537):
    `PreLieExtendingDatum`, `preLieUnifiedMul`, `IsPreLieExtendingStruct`,
    `PreLieExtendingConditions`, `isPreLieExtendingStruct_iff`, `IsPreLieMatchedPair`,
    `isPreLieMatchedPair_iff_extendingStruct`.
  - Pre-Poisson extending datum & Proposition `\label{5}` (lines 574–681):
    `PrePoissonExtendingDatum`, `IsPrePoissonExtendingStruct`, `PrePoissonExtendingConditions`,
    `isPrePoissonExtendingStruct_iff`.
  - Matched pair of pre-Poisson algebras, Theorem `\label{thm:3.8}` (lines 1052–1130):
    `IsPrePoissonMatchedPair`, `isPrePoissonMatchedPair_iff_extendingStruct`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15092

open LinearMap

/-! ### 1. Zinbiel Extending Structures and Unified Products -/

section ZinbielExtending

variable (k A V : Type*) [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- A Zinbiel extending datum `(l₁, r₁, l₂, r₂, f, *_2)` of `(A, *_1)` through `V`
(`zls.tex`, lines 425–430). -/
structure ZinbielExtendingDatum where
  /-- Left action of `A` on `V`. -/
  l₁ : A →ₗ[k] Module.End k V
  /-- Right action of `A` on `V`. -/
  r₁ : A →ₗ[k] Module.End k V
  /-- Left action of `V` on `A`. -/
  l₂ : V →ₗ[k] Module.End k A
  /-- Right action of `V` on `A`. -/
  r₂ : V →ₗ[k] Module.End k A
  /-- Bilinear cocycle `f : V × V → A`. -/
  f : V →ₗ[k] V →ₗ[k] A
  /-- Bilinear multiplication `*_2 : V × V → V`. -/
  mul₂ : V →ₗ[k] V →ₗ[k] V

variable {k A V}

@[ext] theorem ZinbielExtendingDatum.ext {Ω₁ Ω₂ : ZinbielExtendingDatum k A V}
    (hl₁ : Ω₁.l₁ = Ω₂.l₁) (hr₁ : Ω₁.r₁ = Ω₂.r₁) (hl₂ : Ω₁.l₂ = Ω₂.l₂)
    (hr₂ : Ω₁.r₂ = Ω₂.r₂) (hf : Ω₁.f = Ω₂.f) (hm : Ω₁.mul₂ = Ω₂.mul₂) : Ω₁ = Ω₂ := by
  rcases Ω₁ with ⟨_, _, _, _, _, _⟩; rcases Ω₂ with ⟨_, _, _, _, _, _⟩
  subst hl₁; subst hr₁; subst hl₂; subst hr₂; subst hf; subst hm; rfl

/-- The unified Zinbiel bilinear product Eq. `\label{4}` on `A × V`. -/
def zinbielUnifiedMul (Z : ZinbielAlgebra k A) (Ω : ZinbielExtendingDatum k A V) :
    (A × V) →ₗ[k] (A × V) →ₗ[k] (A × V) :=
  LinearMap.mk₂ k
    (fun p q : A × V ↦
      (zinbielMul Z p.1 q.1 + Ω.l₂ p.2 q.1 + Ω.r₂ q.2 p.1 + Ω.f p.2 q.2,
       Ω.mul₂ p.2 q.2 + Ω.l₁ p.1 q.2 + Ω.r₁ q.1 p.2))
    (fun p₁ p₂ q ↦ by ext <;> simp <;> abel)
    (fun c p q ↦ by ext <;> simp [smul_add])
    (fun p q₁ q₂ ↦ by ext <;> simp <;> abel)
    (fun c p q ↦ by ext <;> simp [smul_add])

@[simp] theorem zinbielUnifiedMul_apply (Z : ZinbielAlgebra k A) (Ω : ZinbielExtendingDatum k A V)
    (p q : A × V) :
    zinbielUnifiedMul Z Ω p q =
      (zinbielMul Z p.1 q.1 + Ω.l₂ p.2 q.1 + Ω.r₂ q.2 p.1 + Ω.f p.2 q.2,
       Ω.mul₂ p.2 q.2 + Ω.l₁ p.1 q.2 + Ω.r₁ q.1 p.2) := rfl

/-- Predicate stating that `Ω` is a Zinbiel extending structure of `Z` through `V`. -/
def IsZinbielExtendingStruct (Z : ZinbielAlgebra k A) (Ω : ZinbielExtendingDatum k A V) : Prop :=
  ∀ u v w : A × V,
    zinbielUnifiedMul Z Ω u (zinbielUnifiedMul Z Ω v w) =
      zinbielUnifiedMul Z Ω (zinbielUnifiedMul Z Ω v u) w +
        zinbielUnifiedMul Z Ω (zinbielUnifiedMul Z Ω u v) w

theorem isZinbielExtendingStruct_def {Z : ZinbielAlgebra k A}
    {Ω : ZinbielExtendingDatum k A V} :
    IsZinbielExtendingStruct Z Ω ↔
      ∀ u v w : A × V,
        zinbielUnifiedMul Z Ω u (zinbielUnifiedMul Z Ω v w) =
          zinbielUnifiedMul Z Ω (zinbielUnifiedMul Z Ω v u) w +
            zinbielUnifiedMul Z Ω (zinbielUnifiedMul Z Ω u v) w := Iff.rfl

/-- The unified Zinbiel algebra `A ♮ V` associated to a Zinbiel extending structure. -/
def IsZinbielExtendingStruct.zinbielAlgebra {Z : ZinbielAlgebra k A}
    {Ω : ZinbielExtendingDatum k A V} (h : IsZinbielExtendingStruct Z Ω) :
    ZinbielAlgebra k (A × V) :=
  zinbielAlgebraOfMul (zinbielUnifiedMul Z Ω) h

@[simp] theorem IsZinbielExtendingStruct.zinbielMul_zinbielAlgebra {Z : ZinbielAlgebra k A}
    {Ω : ZinbielExtendingDatum k A V} (h : IsZinbielExtendingStruct Z Ω) :
    zinbielMul h.zinbielAlgebra = zinbielUnifiedMul Z Ω :=
  zinbielMul_zinbielAlgebraOfMul _ _

/-- Compatibility conditions `\label{za1}`–`\label{za12}` for a Zinbiel extending datum. -/
def ZinbielExtendingConditions (Z : ZinbielAlgebra k A) (Ω : ZinbielExtendingDatum k A V) : Prop :=
  IsZinbielRep Z Ω.l₁ Ω.r₁ ∧
  (∀ (a : A) (x y : V), Ω.l₁ a (Ω.mul₂ x y) =
    Ω.mul₂ (Ω.l₁ a x) y + Ω.mul₂ (Ω.r₁ a x) y + Ω.l₁ (Ω.l₂ x a) y + Ω.l₁ (Ω.r₂ x a) y) ∧
  (∀ (a : A) (x y : V), Ω.mul₂ x (Ω.l₁ a y) + Ω.r₁ (Ω.r₂ y a) x =
    Ω.mul₂ (Ω.l₁ a x) y + Ω.mul₂ (Ω.r₁ a x) y + Ω.l₁ (Ω.l₂ x a) y + Ω.l₁ (Ω.r₂ x a) y) ∧
  (∀ (a : A) (x y : V), Ω.mul₂ x (Ω.r₁ a y) + Ω.r₁ (Ω.l₂ y a) x =
    Ω.r₁ a (Ω.mul₂ y x) + Ω.r₁ a (Ω.mul₂ x y)) ∧
  (∀ (a b : A) (x : V), zinbielMul Z a (Ω.r₂ x b) + Ω.r₂ (Ω.l₁ b x) a =
    Ω.r₂ x (zinbielMul Z b a + zinbielMul Z a b)) ∧
  (∀ (a b : A) (x : V), zinbielMul Z a (Ω.l₂ x b) + Ω.r₂ (Ω.r₁ b x) a =
    zinbielMul Z (Ω.l₂ x a) b + zinbielMul Z (Ω.r₂ x a) b +
      Ω.l₂ (Ω.l₁ a x) b + Ω.l₂ (Ω.r₁ a x) b) ∧
  (∀ (a b : A) (x : V), Ω.l₂ x (zinbielMul Z a b) =
    zinbielMul Z (Ω.l₂ x a) b + zinbielMul Z (Ω.r₂ x a) b +
      Ω.l₂ (Ω.l₁ a x) b + Ω.l₂ (Ω.r₁ a x) b) ∧
  (∀ (a : A) (x y : V), zinbielMul Z a (Ω.f x y) + Ω.r₂ (Ω.mul₂ x y) a =
    Ω.r₂ y (Ω.l₂ x a) + Ω.r₂ y (Ω.r₂ x a) + Ω.f (Ω.l₁ a x) y + Ω.f (Ω.r₁ a x) y) ∧
  (∀ (a : A) (x y : V), Ω.l₂ x (Ω.r₂ y a) + Ω.f x (Ω.l₁ a y) =
    Ω.r₂ y (Ω.r₂ x a) + Ω.r₂ y (Ω.l₂ x a) + Ω.f (Ω.l₁ a x) y + Ω.f (Ω.r₁ a x) y) ∧
  (∀ (a : A) (x y : V), Ω.l₂ x (Ω.l₂ y a) + Ω.f x (Ω.r₁ a y) =
    Ω.l₂ (Ω.mul₂ x y) a + Ω.l₂ (Ω.mul₂ y x) a +
      zinbielMul Z (Ω.f x y) a + zinbielMul Z (Ω.f y x) a) ∧
  (∀ x y z : V, Ω.l₂ x (Ω.f y z) + Ω.f x (Ω.mul₂ y z) =
    Ω.r₂ z (Ω.f x y) + Ω.r₂ z (Ω.f y x) + Ω.f (Ω.mul₂ x y) z + Ω.f (Ω.mul₂ y x) z) ∧
  (∀ x y z : V, Ω.mul₂ x (Ω.mul₂ y z) + Ω.r₁ (Ω.f y z) x =
    Ω.mul₂ (Ω.mul₂ x y) z + Ω.mul₂ (Ω.mul₂ y x) z + Ω.l₁ (Ω.f x y) z + Ω.l₁ (Ω.f y x) z)

private def zinbielDefect (Z : ZinbielAlgebra k A) (Ω : ZinbielExtendingDatum k A V)
    (u v w : A × V) : A × V :=
  zinbielUnifiedMul Z Ω u (zinbielUnifiedMul Z Ω v w) -
    (zinbielUnifiedMul Z Ω (zinbielUnifiedMul Z Ω v u) w +
      zinbielUnifiedMul Z Ω (zinbielUnifiedMul Z Ω u v) w)

private theorem zinbielDefect_add_left (Z : ZinbielAlgebra k A) (Ω : ZinbielExtendingDatum k A V)
    (u₁ u₂ v w : A × V) :
    zinbielDefect Z Ω (u₁ + u₂) v w =
      zinbielDefect Z Ω u₁ v w + zinbielDefect Z Ω u₂ v w := by
  simp only [zinbielDefect, map_add, LinearMap.add_apply]; abel

private theorem zinbielDefect_add_mid (Z : ZinbielAlgebra k A) (Ω : ZinbielExtendingDatum k A V)
    (u v₁ v₂ w : A × V) :
    zinbielDefect Z Ω u (v₁ + v₂) w =
      zinbielDefect Z Ω u v₁ w + zinbielDefect Z Ω u v₂ w := by
  simp only [zinbielDefect, map_add, LinearMap.add_apply]; abel

private theorem zinbielDefect_add_right (Z : ZinbielAlgebra k A) (Ω : ZinbielExtendingDatum k A V)
    (u v w₁ w₂ : A × V) :
    zinbielDefect Z Ω u v (w₁ + w₂) =
      zinbielDefect Z Ω u v w₁ + zinbielDefect Z Ω u v w₂ := by
  simp only [zinbielDefect, map_add]; abel

/-- Theorem `\label{22}` (`zls.tex`, lines 442–460): `A ♮ V` is a unified product of `(A, *_1)`
and `V` if and only if Eqs. `\label{za1}`–`\label{za12}` hold. -/
theorem isZinbielExtendingStruct_iff {Z : ZinbielAlgebra k A}
    {Ω : ZinbielExtendingDatum k A V} :
    IsZinbielExtendingStruct Z Ω ↔ ZinbielExtendingConditions Z Ω := by
  have daax : ∀ (a b : A) (x : V), zinbielDefect Z Ω (a, 0) (b, 0) (0, x) =
      (zinbielMul Z a (Ω.r₂ x b) + Ω.r₂ (Ω.l₁ b x) a -
        Ω.r₂ x (zinbielMul Z b a + zinbielMul Z a b),
       Ω.l₁ a (Ω.l₁ b x) - (Ω.l₁ (zinbielMul Z b a) x + Ω.l₁ (zinbielMul Z a b) x)) :=
    fun _ _ _ ↦ by ext <;> simp [zinbielDefect]
  have daxa : ∀ (a b : A) (x : V), zinbielDefect Z Ω (a, 0) (0, x) (b, 0) =
      (zinbielMul Z a (Ω.l₂ x b) + Ω.r₂ (Ω.r₁ b x) a -
        (zinbielMul Z (Ω.l₂ x a) b + zinbielMul Z (Ω.r₂ x a) b +
          Ω.l₂ (Ω.l₁ a x) b + Ω.l₂ (Ω.r₁ a x) b),
       Ω.l₁ a (Ω.r₁ b x) - (Ω.r₁ b (Ω.r₁ a x) + Ω.r₁ b (Ω.l₁ a x))) :=
    fun _ _ _ ↦ by ext <;> simp [zinbielDefect]; abel
  have dxaa : ∀ (a b : A) (x : V), zinbielDefect Z Ω (0, x) (a, 0) (b, 0) =
      (Ω.l₂ x (zinbielMul Z a b) -
        (zinbielMul Z (Ω.l₂ x a) b + zinbielMul Z (Ω.r₂ x a) b +
          Ω.l₂ (Ω.l₁ a x) b + Ω.l₂ (Ω.r₁ a x) b),
       Ω.r₁ (zinbielMul Z a b) x - (Ω.r₁ b (Ω.l₁ a x) + Ω.r₁ b (Ω.r₁ a x))) :=
    fun _ _ _ ↦ by ext <;> simp [zinbielDefect]; abel
  have daxx : ∀ (a : A) (x y : V), zinbielDefect Z Ω (a, 0) (0, x) (0, y) =
      (zinbielMul Z a (Ω.f x y) + Ω.r₂ (Ω.mul₂ x y) a -
        (Ω.r₂ y (Ω.l₂ x a) + Ω.r₂ y (Ω.r₂ x a) + Ω.f (Ω.l₁ a x) y + Ω.f (Ω.r₁ a x) y),
       Ω.l₁ a (Ω.mul₂ x y) -
        (Ω.mul₂ (Ω.l₁ a x) y + Ω.mul₂ (Ω.r₁ a x) y +
          Ω.l₁ (Ω.l₂ x a) y + Ω.l₁ (Ω.r₂ x a) y)) :=
    fun _ _ _ ↦ by ext <;> simp [zinbielDefect] <;> abel
  have dxax : ∀ (a : A) (x y : V), zinbielDefect Z Ω (0, x) (a, 0) (0, y) =
      (Ω.l₂ x (Ω.r₂ y a) + Ω.f x (Ω.l₁ a y) -
        (Ω.r₂ y (Ω.r₂ x a) + Ω.r₂ y (Ω.l₂ x a) + Ω.f (Ω.l₁ a x) y + Ω.f (Ω.r₁ a x) y),
       Ω.mul₂ x (Ω.l₁ a y) + Ω.r₁ (Ω.r₂ y a) x -
        (Ω.mul₂ (Ω.l₁ a x) y + Ω.mul₂ (Ω.r₁ a x) y +
          Ω.l₁ (Ω.l₂ x a) y + Ω.l₁ (Ω.r₂ x a) y)) :=
    fun _ _ _ ↦ by ext <;> simp [zinbielDefect] <;> abel
  have dxxa : ∀ (a : A) (x y : V), zinbielDefect Z Ω (0, x) (0, y) (a, 0) =
      (Ω.l₂ x (Ω.l₂ y a) + Ω.f x (Ω.r₁ a y) -
        (Ω.l₂ (Ω.mul₂ x y) a + Ω.l₂ (Ω.mul₂ y x) a +
          zinbielMul Z (Ω.f x y) a + zinbielMul Z (Ω.f y x) a),
       Ω.mul₂ x (Ω.r₁ a y) + Ω.r₁ (Ω.l₂ y a) x -
        (Ω.r₁ a (Ω.mul₂ y x) + Ω.r₁ a (Ω.mul₂ x y))) :=
    fun _ _ _ ↦ by ext <;> simp [zinbielDefect]; abel
  have dxxx : ∀ x y z : V, zinbielDefect Z Ω (0, x) (0, y) (0, z) =
      (Ω.l₂ x (Ω.f y z) + Ω.f x (Ω.mul₂ y z) -
        (Ω.r₂ z (Ω.f x y) + Ω.r₂ z (Ω.f y x) + Ω.f (Ω.mul₂ x y) z + Ω.f (Ω.mul₂ y x) z),
       Ω.mul₂ x (Ω.mul₂ y z) + Ω.r₁ (Ω.f y z) x -
        (Ω.mul₂ (Ω.mul₂ x y) z + Ω.mul₂ (Ω.mul₂ y x) z +
          Ω.l₁ (Ω.f x y) z + Ω.l₁ (Ω.f y x) z)) :=
    fun _ _ _ ↦ by ext <;> simp [zinbielDefect] <;> abel
  constructor
  · intro h
    have h0 : ∀ u v w, zinbielDefect Z Ω u v w = 0 := fun u v w ↦ sub_eq_zero.mpr (h u v w)
    refine ⟨⟨fun a b ↦ ⟨?_, ?_⟩, fun a b ↦ ⟨?_, ?_⟩⟩,
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.snd (daxx a x y ▸ h0 _ _ _)),
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.snd (dxax a x y ▸ h0 _ _ _)),
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.snd (dxxa a x y ▸ h0 _ _ _)),
      fun a b x ↦ sub_eq_zero.mp (congrArg Prod.fst (daax a b x ▸ h0 _ _ _)),
      fun a b x ↦ sub_eq_zero.mp (congrArg Prod.fst (daxa a b x ▸ h0 _ _ _)),
      fun a b x ↦ sub_eq_zero.mp (congrArg Prod.fst (dxaa a b x ▸ h0 _ _ _)),
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.fst (daxx a x y ▸ h0 _ _ _)),
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.fst (dxax a x y ▸ h0 _ _ _)),
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.fst (dxxa a x y ▸ h0 _ _ _)),
      fun x y z ↦ sub_eq_zero.mp (congrArg Prod.fst (dxxx x y z ▸ h0 _ _ _)),
      fun x y z ↦ sub_eq_zero.mp (congrArg Prod.snd (dxxx x y z ▸ h0 _ _ _))⟩
    · ext x
      have e := sub_eq_zero.mp (congrArg Prod.snd (daax a b x ▸ h0 _ _ _))
      simp only [mul_apply_eq_comp, LinearMap.add_apply]; rw [e, add_comm]
    · ext x
      have e := sub_eq_zero.mp (congrArg Prod.snd (daax b a x ▸ h0 _ _ _))
      simp only [mul_apply_eq_comp, LinearMap.add_apply]; exact e.symm
    · ext x
      have e1 := sub_eq_zero.mp (congrArg Prod.snd (daxa a b x ▸ h0 _ _ _))
      have e2 := sub_eq_zero.mp (congrArg Prod.snd (dxaa a b x ▸ h0 _ _ _))
      simp only [mul_apply_eq_comp]; rw [e1, e2, add_comm]
    · ext x
      have e := sub_eq_zero.mp (congrArg Prod.snd (dxaa a b x ▸ h0 _ _ _))
      simp only [mul_apply_eq_comp, LinearMap.add_apply]; rw [e, add_comm]
  · rintro ⟨hrep, za2, za3, za4, za5, za6, za7, za8, za9, za10, za11, za12⟩ u v w
    apply sub_eq_zero.mp
    change zinbielDefect Z Ω u v w = 0
    have hu : u = (u.1, 0) + (0, u.2) := by ext <;> simp
    have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
    have hw : w = (w.1, 0) + (0, w.2) := by ext <;> simp
    rw [hu, hv, hw]
    simp only [zinbielDefect_add_left, zinbielDefect_add_mid, zinbielDefect_add_right]
    have b0 : ∀ a b c : A, zinbielDefect Z Ω (a, 0) (b, 0) (c, 0) = 0 := fun a b c ↦ by
      ext <;> simp [-zinbielMul_apply, zinbielDefect, zinbiel_mul_assoc_law Z a b c]
    have b1 : ∀ (a b : A) (x : V), zinbielDefect Z Ω (a, 0) (b, 0) (0, x) = 0 := fun a b x ↦ by
      have hr : Ω.l₁ a (Ω.l₁ b x) = Ω.l₁ (zinbielMul Z b a) x + Ω.l₁ (zinbielMul Z a b) x := by
        have h := DFunLike.congr_fun (hrep.1 a b).1 x
        simp only [mul_apply_eq_comp, LinearMap.add_apply] at h; rw [h, add_comm]
      rw [daax, sub_eq_zero.mpr (za5 a b x), sub_eq_zero.mpr hr]; rfl
    have b2 : ∀ (a b : A) (x : V), zinbielDefect Z Ω (a, 0) (0, x) (b, 0) = 0 := fun a b x ↦ by
      have hr : Ω.l₁ a (Ω.r₁ b x) = Ω.r₁ b (Ω.r₁ a x) + Ω.r₁ b (Ω.l₁ a x) := by
        have h := DFunLike.congr_fun ((hrep.2 a b).1.trans (hrep.2 a b).2) x
        simp only [mul_apply_eq_comp, LinearMap.add_apply] at h; exact h
      rw [daxa, sub_eq_zero.mpr (za6 a b x), sub_eq_zero.mpr hr]; rfl
    have b3 : ∀ (a b : A) (x : V), zinbielDefect Z Ω (0, x) (a, 0) (b, 0) = 0 := fun a b x ↦ by
      have hr : Ω.r₁ (zinbielMul Z a b) x = Ω.r₁ b (Ω.l₁ a x) + Ω.r₁ b (Ω.r₁ a x) := by
        have h := DFunLike.congr_fun (hrep.2 a b).2 x
        simp only [mul_apply_eq_comp, LinearMap.add_apply] at h; rw [h, add_comm]
      rw [dxaa, sub_eq_zero.mpr (za7 a b x), sub_eq_zero.mpr hr]; rfl
    have b4 : ∀ (a : A) (x y : V), zinbielDefect Z Ω (a, 0) (0, x) (0, y) = 0 := fun a x y ↦ by
      rw [daxx, sub_eq_zero.mpr (za8 a x y), sub_eq_zero.mpr (za2 a x y)]; rfl
    have b5 : ∀ (a : A) (x y : V), zinbielDefect Z Ω (0, x) (a, 0) (0, y) = 0 := fun a x y ↦ by
      rw [dxax, sub_eq_zero.mpr (za9 a x y), sub_eq_zero.mpr (za3 a x y)]; rfl
    have b6 : ∀ (a : A) (x y : V), zinbielDefect Z Ω (0, x) (0, y) (a, 0) = 0 := fun a x y ↦ by
      rw [dxxa, sub_eq_zero.mpr (za10 a x y), sub_eq_zero.mpr (za4 a x y)]; rfl
    have b7 : ∀ x y z : V, zinbielDefect Z Ω (0, x) (0, y) (0, z) = 0 := fun x y z ↦ by
      rw [dxxx, sub_eq_zero.mpr (za11 x y z), sub_eq_zero.mpr (za12 x y z)]; rfl
    rw [b0, b1, b2, b3, b4, b5, b6, b7]; abel

/-- A matched pair of Zinbiel algebras `(Z₁, Z₂, l₁, r₁, l₂, r₂)` (`zls.tex`, lines 462–469). -/
def IsZinbielMatchedPair (Z₁ : ZinbielAlgebra k A) (Z₂ : ZinbielAlgebra k V)
    (l₁ r₁ : A →ₗ[k] Module.End k V) (l₂ r₂ : V →ₗ[k] Module.End k A) : Prop :=
  IsZinbielRep Z₁ l₁ r₁ ∧
  IsZinbielRep Z₂ l₂ r₂ ∧
  (∀ (a : A) (x y : V), l₁ a (zinbielMul Z₂ x y) =
    zinbielMul Z₂ (l₁ a x) y + zinbielMul Z₂ (r₁ a x) y + l₁ (l₂ x a) y + l₁ (r₂ x a) y) ∧
  (∀ (a : A) (x y : V), zinbielMul Z₂ x (l₁ a y) + r₁ (r₂ y a) x =
    zinbielMul Z₂ (l₁ a x) y + zinbielMul Z₂ (r₁ a x) y + l₁ (l₂ x a) y + l₁ (r₂ x a) y) ∧
  (∀ (a : A) (x y : V), zinbielMul Z₂ x (r₁ a y) + r₁ (l₂ y a) x =
    r₁ a (zinbielMul Z₂ y x) + r₁ a (zinbielMul Z₂ x y)) ∧
  (∀ (a b : A) (x : V), zinbielMul Z₁ a (r₂ x b) + r₂ (l₁ b x) a =
    r₂ x (zinbielMul Z₁ b a + zinbielMul Z₁ a b)) ∧
  (∀ (a b : A) (x : V), zinbielMul Z₁ a (l₂ x b) + r₂ (r₁ b x) a =
    zinbielMul Z₁ (l₂ x a) b + zinbielMul Z₁ (r₂ x a) b +
      l₂ (l₁ a x) b + l₂ (r₁ a x) b) ∧
  (∀ (a b : A) (x : V), l₂ x (zinbielMul Z₁ a b) =
    zinbielMul Z₁ (l₂ x a) b + zinbielMul Z₁ (r₂ x a) b +
      l₂ (l₁ a x) b + l₂ (r₁ a x) b)

/-- Specialization of Theorem `\label{22}` to `f = 0` (`zls.tex`, lines 462–469). -/
theorem isZinbielMatchedPair_iff_extendingStruct (Z₁ : ZinbielAlgebra k A) (Z₂ : ZinbielAlgebra k V)
    (l₁ r₁ : A →ₗ[k] Module.End k V) (l₂ r₂ : V →ₗ[k] Module.End k A) :
    IsZinbielMatchedPair Z₁ Z₂ l₁ r₁ l₂ r₂ ↔
      IsZinbielExtendingStruct Z₁
        { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := zinbielMul Z₂ } := by
  rw [isZinbielExtendingStruct_iff]
  unfold IsZinbielMatchedPair ZinbielExtendingConditions
  simp only [LinearMap.zero_apply, map_zero, add_zero, zero_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2, za2, za3, za4, za5, za6, za7⟩
    refine ⟨h1, za2, za3, za4, za5, za6, za7, fun a x y ↦ ?_, fun a x y ↦ ?_,
      fun a x y ↦ ?_, fun _ _ _ ↦ trivial,
      fun x y z ↦ by rw [zinbiel_mul_assoc_law Z₂ x y z, add_comm]⟩
    · have hr := DFunLike.congr_fun (h2.2 x y).2 a
      simp only [mul_apply_eq_comp, LinearMap.add_apply] at hr; rw [hr, add_comm]
    · have hr := DFunLike.congr_fun ((h2.2 x y).1.trans (h2.2 x y).2) a
      simp only [mul_apply_eq_comp, LinearMap.add_apply] at hr; rw [hr, add_comm]
    · exact DFunLike.congr_fun (h2.1 x y).1 a
  · rintro ⟨h1, za2, za3, za4, za5, za6, za7, za8, za9, za10, _, _⟩
    refine ⟨h1, ⟨fun x y ↦ ⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩⟩, za2, za3, za4, za5, za6, za7⟩
    · ext a; simp only [mul_apply_eq_comp, LinearMap.add_apply]; exact za10 a x y
    · ext a; simp only [mul_apply_eq_comp, LinearMap.add_apply]; rw [za10 a y x, add_comm]
    · ext a; simp only [mul_apply_eq_comp]; rw [za9 a x y, add_comm (r₂ y (r₂ x a)), ← za8 a x y]
    · ext a; simp only [mul_apply_eq_comp, LinearMap.add_apply]; rw [za8 a x y, add_comm]

end ZinbielExtending

/-! ### 2. Pre-Lie Extending Structures and Unified Products -/

section PreLieExtending

variable (k A V : Type*) [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- A pre-Lie extending datum `(ρ₁, μ₁, ρ₂, μ₂, g, ∘_2)` of `(A, ∘_1)` through `V`
(`zls.tex`, lines 487–493). -/
structure PreLieExtendingDatum where
  /-- Left action of `A` on `V`. -/
  ρ₁ : A →ₗ[k] Module.End k V
  /-- Right action of `A` on `V`. -/
  μ₁ : A →ₗ[k] Module.End k V
  /-- Left action of `V` on `A`. -/
  ρ₂ : V →ₗ[k] Module.End k A
  /-- Right action of `V` on `A`. -/
  μ₂ : V →ₗ[k] Module.End k A
  /-- Bilinear cocycle `g : V × V → A`. -/
  g : V →ₗ[k] V →ₗ[k] A
  /-- Bilinear multiplication `∘_2 : V × V → V`. -/
  preLie₂ : V →ₗ[k] V →ₗ[k] V

variable {k A V}

@[ext] theorem PreLieExtendingDatum.ext {Ω₁ Ω₂ : PreLieExtendingDatum k A V}
    (hρ₁ : Ω₁.ρ₁ = Ω₂.ρ₁) (hμ₁ : Ω₁.μ₁ = Ω₂.μ₁) (hρ₂ : Ω₁.ρ₂ = Ω₂.ρ₂)
    (hμ₂ : Ω₁.μ₂ = Ω₂.μ₂) (hg : Ω₁.g = Ω₂.g) (hp : Ω₁.preLie₂ = Ω₂.preLie₂) : Ω₁ = Ω₂ := by
  rcases Ω₁ with ⟨_, _, _, _, _, _⟩; rcases Ω₂ with ⟨_, _, _, _, _, _⟩
  subst hρ₁; subst hμ₁; subst hρ₂; subst hμ₂; subst hg; subst hp; rfl

/-- The unified pre-Lie bilinear product Eq. `\label{3}` on `A × V`. -/
def preLieUnifiedMul (circ₁ : A →ₗ[k] A →ₗ[k] A) (Ω : PreLieExtendingDatum k A V) :
    (A × V) →ₗ[k] (A × V) →ₗ[k] (A × V) :=
  LinearMap.mk₂ k
    (fun p q : A × V ↦
      (circ₁ p.1 q.1 + Ω.ρ₂ p.2 q.1 + Ω.μ₂ q.2 p.1 + Ω.g p.2 q.2,
       Ω.preLie₂ p.2 q.2 + Ω.ρ₁ p.1 q.2 + Ω.μ₁ q.1 p.2))
    (fun p₁ p₂ q ↦ by ext <;> simp <;> abel)
    (fun c p q ↦ by ext <;> simp [smul_add])
    (fun p q₁ q₂ ↦ by ext <;> simp <;> abel)
    (fun c p q ↦ by ext <;> simp [smul_add])

@[simp] theorem preLieUnifiedMul_apply (circ₁ : A →ₗ[k] A →ₗ[k] A)
    (Ω : PreLieExtendingDatum k A V) (p q : A × V) :
    preLieUnifiedMul circ₁ Ω p q =
      (circ₁ p.1 q.1 + Ω.ρ₂ p.2 q.1 + Ω.μ₂ q.2 p.1 + Ω.g p.2 q.2,
       Ω.preLie₂ p.2 q.2 + Ω.ρ₁ p.1 q.2 + Ω.μ₁ q.1 p.2) := rfl

/-- Predicate stating that `Ω` is a pre-Lie extending structure of `circ₁` through `V`. -/
def IsPreLieExtendingStruct (circ₁ : A →ₗ[k] A →ₗ[k] A)
    (Ω : PreLieExtendingDatum k A V) : Prop :=
  IsLeftSymmetric (preLieUnifiedMul circ₁ Ω)

@[simp] theorem isPreLieExtendingStruct_iff_leftSymm {circ₁ : A →ₗ[k] A →ₗ[k] A}
    {Ω : PreLieExtendingDatum k A V} :
    IsPreLieExtendingStruct circ₁ Ω ↔ IsLeftSymmetric (preLieUnifiedMul circ₁ Ω) := Iff.rfl

/-- Compatibility conditions `\label{pra1}`–`\label{pra9}` for a pre-Lie extending datum. -/
def PreLieExtendingConditions (circ₁ : A →ₗ[k] A →ₗ[k] A)
    (Ω : PreLieExtendingDatum k A V) : Prop :=
  IsPreLieRep circ₁ Ω.ρ₁ Ω.μ₁ ∧
  (∀ (a : A) (x y : V), Ω.ρ₁ a (Ω.preLie₂ x y) =
    Ω.preLie₂ (Ω.ρ₁ a x - Ω.μ₁ a x) y +
      Ω.ρ₁ (Ω.μ₂ x a - Ω.ρ₂ x a) y + Ω.μ₁ (Ω.μ₂ y a) x + Ω.preLie₂ x (Ω.ρ₁ a y)) ∧
  (∀ (a : A) (x y : V), Ω.μ₁ a (Ω.preLie₂ x y - Ω.preLie₂ y x) =
    Ω.μ₁ (Ω.ρ₂ y a) x - Ω.μ₁ (Ω.ρ₂ x a) y + Ω.preLie₂ x (Ω.μ₁ a y) - Ω.preLie₂ y (Ω.μ₁ a x)) ∧
  (∀ (a b : A) (x : V), Ω.ρ₂ x (circ₁ a b) =
    circ₁ (Ω.ρ₂ x a - Ω.μ₂ x a) b + Ω.ρ₂ (Ω.μ₁ a x - Ω.ρ₁ a x) b +
      circ₁ a (Ω.ρ₂ x b) + Ω.μ₂ (Ω.μ₁ b x) a) ∧
  (∀ (a b : A) (x : V), Ω.μ₂ x (circ₁ a b - circ₁ b a) =
    circ₁ a (Ω.μ₂ x b) + Ω.μ₂ (Ω.ρ₁ b x) a - circ₁ b (Ω.μ₂ x a) - Ω.μ₂ (Ω.ρ₁ a x) b) ∧
  (∀ (a : A) (x y : V), Ω.ρ₂ (Ω.preLie₂ x y - Ω.preLie₂ y x) a + circ₁ (Ω.g x y - Ω.g y x) a =
    Ω.ρ₂ x (Ω.ρ₂ y a) - Ω.ρ₂ y (Ω.ρ₂ x a) + Ω.g x (Ω.μ₁ a y) - Ω.g y (Ω.μ₁ a x)) ∧
  (∀ (a : A) (x y : V), Ω.μ₂ (Ω.preLie₂ x y) a + circ₁ a (Ω.g x y) =
    Ω.ρ₂ x (Ω.μ₂ y a) + Ω.μ₂ y (Ω.μ₂ x a - Ω.ρ₂ x a) +
      Ω.g (Ω.ρ₁ a x - Ω.μ₁ a x) y + Ω.g x (Ω.ρ₁ a y)) ∧
  (∀ x y z : V,
    Ω.g (Ω.preLie₂ x y) z - Ω.g x (Ω.preLie₂ y z) + Ω.μ₂ z (Ω.g x y) - Ω.ρ₂ x (Ω.g y z) =
      Ω.g (Ω.preLie₂ y x) z - Ω.g y (Ω.preLie₂ x z) + Ω.μ₂ z (Ω.g y x) - Ω.ρ₂ y (Ω.g x z)) ∧
  (∀ x y z : V,
    Ω.preLie₂ (Ω.preLie₂ x y) z - Ω.preLie₂ x (Ω.preLie₂ y z) +
        Ω.ρ₁ (Ω.g x y) z - Ω.μ₁ (Ω.g y z) x =
      Ω.preLie₂ (Ω.preLie₂ y x) z - Ω.preLie₂ y (Ω.preLie₂ x z) +
        Ω.ρ₁ (Ω.g y x) z - Ω.μ₁ (Ω.g x z) y)

private def preLieDefect (circ₁ : A →ₗ[k] A →ₗ[k] A) (Ω : PreLieExtendingDatum k A V)
    (u v w : A × V) : A × V :=
  mulAssociator (preLieUnifiedMul circ₁ Ω) u v w -
    mulAssociator (preLieUnifiedMul circ₁ Ω) v u w

private theorem preLieDefect_swap (circ₁ : A →ₗ[k] A →ₗ[k] A) (Ω : PreLieExtendingDatum k A V)
    (u v w : A × V) :
    preLieDefect circ₁ Ω v u w = -preLieDefect circ₁ Ω u v w := by
  simp only [preLieDefect]; abel

private theorem preLieDefect_add_left (circ₁ : A →ₗ[k] A →ₗ[k] A) (Ω : PreLieExtendingDatum k A V)
    (u₁ u₂ v w : A × V) :
    preLieDefect circ₁ Ω (u₁ + u₂) v w =
      preLieDefect circ₁ Ω u₁ v w + preLieDefect circ₁ Ω u₂ v w := by
  simp only [preLieDefect, mulAssociator_apply, map_add, LinearMap.add_apply]; abel

private theorem preLieDefect_add_mid (circ₁ : A →ₗ[k] A →ₗ[k] A) (Ω : PreLieExtendingDatum k A V)
    (u v₁ v₂ w : A × V) :
    preLieDefect circ₁ Ω u (v₁ + v₂) w =
      preLieDefect circ₁ Ω u v₁ w + preLieDefect circ₁ Ω u v₂ w := by
  simp only [preLieDefect, mulAssociator_apply, map_add, LinearMap.add_apply]; abel

private theorem preLieDefect_add_right (circ₁ : A →ₗ[k] A →ₗ[k] A) (Ω : PreLieExtendingDatum k A V)
    (u v w₁ w₂ : A × V) :
    preLieDefect circ₁ Ω u v (w₁ + w₂) =
      preLieDefect circ₁ Ω u v w₁ + preLieDefect circ₁ Ω u v w₂ := by
  simp only [preLieDefect, mulAssociator_apply, map_add]; abel

private theorem preLieDefect_aax (circ₁ : A →ₗ[k] A →ₗ[k] A) (Ω : PreLieExtendingDatum k A V)
    (a b : A) (x : V) :
    preLieDefect circ₁ Ω (a, 0) (b, 0) (0, x) =
      (Ω.μ₂ x (circ₁ a b - circ₁ b a) -
          (circ₁ a (Ω.μ₂ x b) + Ω.μ₂ (Ω.ρ₁ b x) a - circ₁ b (Ω.μ₂ x a) - Ω.μ₂ (Ω.ρ₁ a x) b),
       -(Ω.ρ₁ a (Ω.ρ₁ b x) - Ω.ρ₁ (circ₁ a b) x -
          (Ω.ρ₁ b (Ω.ρ₁ a x) - Ω.ρ₁ (circ₁ b a) x))) := by
  ext <;> simp [preLieDefect, mulAssociator_apply] <;> abel

private theorem preLieDefect_axa (circ₁ : A →ₗ[k] A →ₗ[k] A) (Ω : PreLieExtendingDatum k A V)
    (a b : A) (x : V) :
    preLieDefect circ₁ Ω (a, 0) (0, x) (b, 0) =
      (Ω.ρ₂ x (circ₁ a b) -
          (circ₁ (Ω.ρ₂ x a - Ω.μ₂ x a) b + Ω.ρ₂ (Ω.μ₁ a x - Ω.ρ₁ a x) b +
            circ₁ a (Ω.ρ₂ x b) + Ω.μ₂ (Ω.μ₁ b x) a),
       -(Ω.ρ₁ a (Ω.μ₁ b x) - Ω.μ₁ b (Ω.ρ₁ a x) -
          (Ω.μ₁ (circ₁ a b) x - Ω.μ₁ b (Ω.μ₁ a x)))) := by
  ext <;> simp [preLieDefect, mulAssociator_apply] <;> abel

private theorem preLieDefect_axx (circ₁ : A →ₗ[k] A →ₗ[k] A) (Ω : PreLieExtendingDatum k A V)
    (a : A) (x y : V) :
    preLieDefect circ₁ Ω (a, 0) (0, x) (0, y) =
      (-(Ω.μ₂ (Ω.preLie₂ x y) a + circ₁ a (Ω.g x y) -
          (Ω.ρ₂ x (Ω.μ₂ y a) + Ω.μ₂ y (Ω.μ₂ x a - Ω.ρ₂ x a) +
            Ω.g (Ω.ρ₁ a x - Ω.μ₁ a x) y + Ω.g x (Ω.ρ₁ a y))),
       -(Ω.ρ₁ a (Ω.preLie₂ x y) -
          (Ω.preLie₂ (Ω.ρ₁ a x - Ω.μ₁ a x) y + Ω.ρ₁ (Ω.μ₂ x a - Ω.ρ₂ x a) y +
            Ω.μ₁ (Ω.μ₂ y a) x + Ω.preLie₂ x (Ω.ρ₁ a y)))) := by
  ext <;> simp [preLieDefect, mulAssociator_apply] <;> abel

private theorem preLieDefect_xxa (circ₁ : A →ₗ[k] A →ₗ[k] A) (Ω : PreLieExtendingDatum k A V)
    (a : A) (x y : V) :
    preLieDefect circ₁ Ω (0, x) (0, y) (a, 0) =
      (Ω.ρ₂ (Ω.preLie₂ x y - Ω.preLie₂ y x) a + circ₁ (Ω.g x y - Ω.g y x) a -
          (Ω.ρ₂ x (Ω.ρ₂ y a) - Ω.ρ₂ y (Ω.ρ₂ x a) + Ω.g x (Ω.μ₁ a y) - Ω.g y (Ω.μ₁ a x)),
       Ω.μ₁ a (Ω.preLie₂ x y - Ω.preLie₂ y x) -
          (Ω.μ₁ (Ω.ρ₂ y a) x - Ω.μ₁ (Ω.ρ₂ x a) y +
            Ω.preLie₂ x (Ω.μ₁ a y) - Ω.preLie₂ y (Ω.μ₁ a x))) := by
  ext <;> simp [preLieDefect, mulAssociator_apply] <;> abel

private theorem preLieDefect_xxx (circ₁ : A →ₗ[k] A →ₗ[k] A) (Ω : PreLieExtendingDatum k A V)
    (x y z : V) :
    preLieDefect circ₁ Ω (0, x) (0, y) (0, z) =
      (Ω.g (Ω.preLie₂ x y) z - Ω.g x (Ω.preLie₂ y z) + Ω.μ₂ z (Ω.g x y) - Ω.ρ₂ x (Ω.g y z) -
          (Ω.g (Ω.preLie₂ y x) z - Ω.g y (Ω.preLie₂ x z) +
            Ω.μ₂ z (Ω.g y x) - Ω.ρ₂ y (Ω.g x z)),
       Ω.preLie₂ (Ω.preLie₂ x y) z - Ω.preLie₂ x (Ω.preLie₂ y z) +
            Ω.ρ₁ (Ω.g x y) z - Ω.μ₁ (Ω.g y z) x -
          (Ω.preLie₂ (Ω.preLie₂ y x) z - Ω.preLie₂ y (Ω.preLie₂ x z) +
            Ω.ρ₁ (Ω.g y x) z - Ω.μ₁ (Ω.g x z) y)) := by
  ext <;> simp [preLieDefect, mulAssociator_apply] <;> abel

/-- Theorem `\label{21}` (`zls.tex`, lines 505–526): `A ♮ V` is a unified product of `(A, ∘_1)`
and `V` if and only if Eqs. `\label{pra1}`–`\label{pra9}` hold. -/
theorem isPreLieExtendingStruct_iff {circ₁ : A →ₗ[k] A →ₗ[k] A}
    (hcirc₁ : IsLeftSymmetric circ₁) {Ω : PreLieExtendingDatum k A V} :
    IsPreLieExtendingStruct circ₁ Ω ↔ PreLieExtendingConditions circ₁ Ω := by
  constructor
  · intro h
    have h0 : ∀ u v w, preLieDefect circ₁ Ω u v w = 0 := fun u v w ↦ sub_eq_zero.mpr (h u v w)
    refine ⟨⟨fun a b ↦ ?_, fun a b ↦ ?_⟩,
      fun a x y ↦ sub_eq_zero.mp (neg_eq_zero.mp
        (congrArg Prod.snd (preLieDefect_axx circ₁ Ω a x y ▸ h0 _ _ _))),
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.snd (preLieDefect_xxa circ₁ Ω a x y ▸ h0 _ _ _)),
      fun a b x ↦ sub_eq_zero.mp (congrArg Prod.fst (preLieDefect_axa circ₁ Ω a b x ▸ h0 _ _ _)),
      fun a b x ↦ sub_eq_zero.mp (congrArg Prod.fst (preLieDefect_aax circ₁ Ω a b x ▸ h0 _ _ _)),
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.fst (preLieDefect_xxa circ₁ Ω a x y ▸ h0 _ _ _)),
      fun a x y ↦ sub_eq_zero.mp (neg_eq_zero.mp
        (congrArg Prod.fst (preLieDefect_axx circ₁ Ω a x y ▸ h0 _ _ _))),
      fun x y z ↦ sub_eq_zero.mp (congrArg Prod.fst (preLieDefect_xxx circ₁ Ω x y z ▸ h0 _ _ _)),
      fun x y z ↦ sub_eq_zero.mp (congrArg Prod.snd (preLieDefect_xxx circ₁ Ω x y z ▸ h0 _ _ _))⟩
    · ext x
      exact sub_eq_zero.mp (neg_eq_zero.mp
        (congrArg Prod.snd (preLieDefect_aax circ₁ Ω a b x ▸ h0 _ _ _)))
    · ext x
      exact sub_eq_zero.mp (neg_eq_zero.mp
        (congrArg Prod.snd (preLieDefect_axa circ₁ Ω a b x ▸ h0 _ _ _)))
  · rintro ⟨hrep, pra2, pra3, pra4, pra5, pra6, pra7, pra8, pra9⟩ u v w
    apply sub_eq_zero.mp
    change preLieDefect circ₁ Ω u v w = 0
    have hu : u = (u.1, 0) + (0, u.2) := by ext <;> simp
    have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
    have hw : w = (w.1, 0) + (0, w.2) := by ext <;> simp
    rw [hu, hv, hw]
    simp only [preLieDefect_add_left, preLieDefect_add_mid, preLieDefect_add_right]
    have b0 : ∀ a b c : A, preLieDefect circ₁ Ω (a, 0) (b, 0) (c, 0) = 0 := fun a b c ↦ by
      ext
      · have hs := hcirc₁ a b c
        simp only [mulAssociator_apply] at hs
        simp only [preLieDefect, mulAssociator_apply, preLieUnifiedMul_apply,
          LinearMap.zero_apply, add_zero, map_zero]
        exact sub_eq_zero.mpr hs
      · simp [preLieDefect, mulAssociator_apply]
    have b1 : ∀ (a b : A) (x : V), preLieDefect circ₁ Ω (a, 0) (b, 0) (0, x) = 0 := fun a b x ↦ by
      have h1 := DFunLike.congr_fun (hrep.1 a b) x
      simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h1
      rw [preLieDefect_aax, sub_eq_zero.mpr (pra5 a b x), sub_eq_zero.mpr h1]; simp
    have b2 : ∀ (a b : A) (x : V), preLieDefect circ₁ Ω (a, 0) (0, x) (b, 0) = 0 := fun a b x ↦ by
      have h2 := DFunLike.congr_fun (hrep.2 a b) x
      simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h2
      rw [preLieDefect_axa, sub_eq_zero.mpr (pra4 a b x), sub_eq_zero.mpr h2]; simp
    have b3 : ∀ (a : A) (x y : V), preLieDefect circ₁ Ω (a, 0) (0, x) (0, y) = 0 := fun a x y ↦ by
      rw [preLieDefect_axx, sub_eq_zero.mpr (pra7 a x y), sub_eq_zero.mpr (pra2 a x y)]; simp
    have b4 : ∀ (a : A) (x y : V), preLieDefect circ₁ Ω (0, x) (0, y) (a, 0) = 0 := fun a x y ↦ by
      rw [preLieDefect_xxa, sub_eq_zero.mpr (pra6 a x y), sub_eq_zero.mpr (pra3 a x y)]; simp
    have b5 : ∀ x y z : V, preLieDefect circ₁ Ω (0, x) (0, y) (0, z) = 0 := fun x y z ↦ by
      rw [preLieDefect_xxx, sub_eq_zero.mpr (pra8 x y z), sub_eq_zero.mpr (pra9 x y z)]; simp
    rw [b0, b1, preLieDefect_swap circ₁ Ω (v.1, 0) (0, u.2) (w.1, 0),
      preLieDefect_swap circ₁ Ω (v.1, 0) (0, u.2) (0, w.2)]
    simp only [b2, b3, b4, b5, neg_zero, add_zero]

/-- A matched pair of pre-Lie algebras `(circ₁, circ₂, ρ₁, μ₁, ρ₂, μ₂)` (`zls.tex`,
lines 528–537). -/
def IsPreLieMatchedPair (circ₁ : A →ₗ[k] A →ₗ[k] A) (circ₂ : V →ₗ[k] V →ₗ[k] V)
    (ρ₁ μ₁ : A →ₗ[k] Module.End k V) (ρ₂ μ₂ : V →ₗ[k] Module.End k A) : Prop :=
  IsLeftSymmetric circ₂ ∧
  IsPreLieRep circ₁ ρ₁ μ₁ ∧
  IsPreLieRep circ₂ ρ₂ μ₂ ∧
  (∀ (a : A) (x y : V), ρ₁ a (circ₂ x y) =
    circ₂ (ρ₁ a x - μ₁ a x) y +
      ρ₁ (μ₂ x a - ρ₂ x a) y + μ₁ (μ₂ y a) x + circ₂ x (ρ₁ a y)) ∧
  (∀ (a : A) (x y : V), μ₁ a (circ₂ x y - circ₂ y x) =
    μ₁ (ρ₂ y a) x - μ₁ (ρ₂ x a) y + circ₂ x (μ₁ a y) - circ₂ y (μ₁ a x)) ∧
  (∀ (a b : A) (x : V), ρ₂ x (circ₁ a b) =
    circ₁ (ρ₂ x a - μ₂ x a) b + ρ₂ (μ₁ a x - ρ₁ a x) b +
      circ₁ a (ρ₂ x b) + μ₂ (μ₁ b x) a) ∧
  (∀ (a b : A) (x : V), μ₂ x (circ₁ a b - circ₁ b a) =
    circ₁ a (μ₂ x b) + μ₂ (ρ₁ b x) a - circ₁ b (μ₂ x a) - μ₂ (ρ₁ a x) b)

/-- Specialization of Theorem `\label{21}` to `g = 0` (`zls.tex`, lines 528–537). -/
theorem isPreLieMatchedPair_iff_extendingStruct (circ₁ : A →ₗ[k] A →ₗ[k] A)
    (hcirc₁ : IsLeftSymmetric circ₁) (circ₂ : V →ₗ[k] V →ₗ[k] V)
    (ρ₁ μ₁ : A →ₗ[k] Module.End k V) (ρ₂ μ₂ : V →ₗ[k] Module.End k A) :
    IsPreLieMatchedPair circ₁ circ₂ ρ₁ μ₁ ρ₂ μ₂ ↔
      IsPreLieExtendingStruct circ₁
        { ρ₁ := ρ₁, μ₁ := μ₁, ρ₂ := ρ₂, μ₂ := μ₂, g := 0, preLie₂ := circ₂ } := by
  rw [isPreLieExtendingStruct_iff hcirc₁]
  unfold IsPreLieMatchedPair PreLieExtendingConditions
  simp only [LinearMap.zero_apply, map_zero, sub_zero, add_zero, sub_self]
  refine ⟨?_, ?_⟩
  · rintro ⟨hcirc₂, h1, h2, pra2, pra3, pra4, pra5⟩
    refine ⟨h1, pra2, pra3, pra4, pra5, fun a x y ↦ ?_, fun a x y ↦ ?_,
      fun _ _ _ ↦ trivial, fun x y z ↦ ?_⟩
    · have hr := DFunLike.congr_fun (h2.1 x y) a
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at hr ⊢
      rw [sub_eq_sub_iff_sub_eq_sub] at hr; exact hr.symm
    · have hr := DFunLike.congr_fun (h2.2 x y) a
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at hr ⊢
      apply sub_eq_zero.mp; have hd := sub_eq_zero.mpr hr
      have hc : μ₂ (circ₂ x y) a - (ρ₂ x (μ₂ y a) + (μ₂ y (μ₂ x a) - μ₂ y (ρ₂ x a))) =
          -(ρ₂ x (μ₂ y a) - μ₂ y (ρ₂ x a) - (μ₂ (circ₂ x y) a - μ₂ y (μ₂ x a))) := by abel
      rw [hc, hd, neg_zero]
    · have hs := hcirc₂ x y z; simp only [mulAssociator_apply] at hs; exact hs
  · rintro ⟨h1, pra2, pra3, pra4, pra5, pra6, pra7, _, pra9⟩
    refine ⟨fun x y z ↦ ?_, h1, ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩, pra2, pra3, pra4, pra5⟩
    · simp only [mulAssociator_apply]; exact pra9 x y z
    · ext a; have hp := pra6 a x y
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at hp ⊢
      rw [sub_eq_sub_iff_sub_eq_sub]; exact hp.symm
    · ext a; have hp := pra7 a x y
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at hp ⊢
      apply sub_eq_zero.mp; have hd := sub_eq_zero.mpr hp
      have hc : ρ₂ x (μ₂ y a) - μ₂ y (ρ₂ x a) - (μ₂ (circ₂ x y) a - μ₂ y (μ₂ x a)) =
          -(μ₂ (circ₂ x y) a - (ρ₂ x (μ₂ y a) + (μ₂ y (μ₂ x a) - μ₂ y (ρ₂ x a)))) := by abel
      rw [hc, hd, neg_zero]

end PreLieExtending

/-! ### 3. Pre-Poisson Extending Structures and Matched Pairs -/

section PrePoissonExtending

variable (k A V : Type*) [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- A pre-Poisson extending datum `(l₁, r₁, l₂, r₂, f, *_2, ρ₁, μ₁, ρ₂, μ₂, g, ∘_2)`
of `(A, *_1, ∘_1)` through `V` (`zls.tex`, lines 574–585). -/
structure PrePoissonExtendingDatum where
  /-- Left Zinbiel action of `A` on `V`. -/
  l₁ : A →ₗ[k] Module.End k V
  /-- Right Zinbiel action of `A` on `V`. -/
  r₁ : A →ₗ[k] Module.End k V
  /-- Left Zinbiel action of `V` on `A`. -/
  l₂ : V →ₗ[k] Module.End k A
  /-- Right Zinbiel action of `V` on `A`. -/
  r₂ : V →ₗ[k] Module.End k A
  /-- Zinbiel bilinear cocycle `f : V × V → A`. -/
  f : V →ₗ[k] V →ₗ[k] A
  /-- Zinbiel bilinear product `*_2 : V × V → V`. -/
  mul₂ : V →ₗ[k] V →ₗ[k] V
  /-- Left pre-Lie action of `A` on `V`. -/
  ρ₁ : A →ₗ[k] Module.End k V
  /-- Right pre-Lie action of `A` on `V`. -/
  μ₁ : A →ₗ[k] Module.End k V
  /-- Left pre-Lie action of `V` on `A`. -/
  ρ₂ : V →ₗ[k] Module.End k A
  /-- Right pre-Lie action of `V` on `A`. -/
  μ₂ : V →ₗ[k] Module.End k A
  /-- Pre-Lie bilinear cocycle `g : V × V → A`. -/
  g : V →ₗ[k] V →ₗ[k] A
  /-- Pre-Lie bilinear product `∘_2 : V × V → V`. -/
  preLie₂ : V →ₗ[k] V →ₗ[k] V

variable {k A V}

@[ext] theorem PrePoissonExtendingDatum.ext {Ω₁ Ω₂ : PrePoissonExtendingDatum k A V}
    (hl₁ : Ω₁.l₁ = Ω₂.l₁) (hr₁ : Ω₁.r₁ = Ω₂.r₁) (hl₂ : Ω₁.l₂ = Ω₂.l₂)
    (hr₂ : Ω₁.r₂ = Ω₂.r₂) (hf : Ω₁.f = Ω₂.f) (hm : Ω₁.mul₂ = Ω₂.mul₂)
    (hρ₁ : Ω₁.ρ₁ = Ω₂.ρ₁) (hμ₁ : Ω₁.μ₁ = Ω₂.μ₁) (hρ₂ : Ω₁.ρ₂ = Ω₂.ρ₂)
    (hμ₂ : Ω₁.μ₂ = Ω₂.μ₂) (hg : Ω₁.g = Ω₂.g) (hp : Ω₁.preLie₂ = Ω₂.preLie₂) : Ω₁ = Ω₂ := by
  rcases Ω₁ with ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases Ω₂ with ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  subst hl₁; subst hr₁; subst hl₂; subst hr₂; subst hf; subst hm
  subst hρ₁; subst hμ₁; subst hρ₂; subst hμ₂; subst hg; subst hp; rfl

/-- Forgetful projection to the underlying Zinbiel extending datum. -/
def PrePoissonExtendingDatum.toZinbiel (Ω : PrePoissonExtendingDatum k A V) :
    ZinbielExtendingDatum k A V where
  l₁ := Ω.l₁
  r₁ := Ω.r₁
  l₂ := Ω.l₂
  r₂ := Ω.r₂
  f := Ω.f
  mul₂ := Ω.mul₂

/-- Forgetful projection to the underlying pre-Lie extending datum. -/
def PrePoissonExtendingDatum.toPreLie (Ω : PrePoissonExtendingDatum k A V) :
    PreLieExtendingDatum k A V where
  ρ₁ := Ω.ρ₁
  μ₁ := Ω.μ₁
  ρ₂ := Ω.ρ₂
  μ₂ := Ω.μ₂
  g := Ω.g
  preLie₂ := Ω.preLie₂

@[simp] theorem PrePoissonExtendingDatum.toZinbiel_l₁ (Ω : PrePoissonExtendingDatum k A V) :
    Ω.toZinbiel.l₁ = Ω.l₁ := rfl
@[simp] theorem PrePoissonExtendingDatum.toZinbiel_r₁ (Ω : PrePoissonExtendingDatum k A V) :
    Ω.toZinbiel.r₁ = Ω.r₁ := rfl
@[simp] theorem PrePoissonExtendingDatum.toZinbiel_l₂ (Ω : PrePoissonExtendingDatum k A V) :
    Ω.toZinbiel.l₂ = Ω.l₂ := rfl
@[simp] theorem PrePoissonExtendingDatum.toZinbiel_r₂ (Ω : PrePoissonExtendingDatum k A V) :
    Ω.toZinbiel.r₂ = Ω.r₂ := rfl
@[simp] theorem PrePoissonExtendingDatum.toZinbiel_f (Ω : PrePoissonExtendingDatum k A V) :
    Ω.toZinbiel.f = Ω.f := rfl
@[simp] theorem PrePoissonExtendingDatum.toZinbiel_mul₂ (Ω : PrePoissonExtendingDatum k A V) :
    Ω.toZinbiel.mul₂ = Ω.mul₂ := rfl

@[simp] theorem PrePoissonExtendingDatum.toPreLie_ρ₁ (Ω : PrePoissonExtendingDatum k A V) :
    Ω.toPreLie.ρ₁ = Ω.ρ₁ := rfl
@[simp] theorem PrePoissonExtendingDatum.toPreLie_μ₁ (Ω : PrePoissonExtendingDatum k A V) :
    Ω.toPreLie.μ₁ = Ω.μ₁ := rfl
@[simp] theorem PrePoissonExtendingDatum.toPreLie_ρ₂ (Ω : PrePoissonExtendingDatum k A V) :
    Ω.toPreLie.ρ₂ = Ω.ρ₂ := rfl
@[simp] theorem PrePoissonExtendingDatum.toPreLie_μ₂ (Ω : PrePoissonExtendingDatum k A V) :
    Ω.toPreLie.μ₂ = Ω.μ₂ := rfl
@[simp] theorem PrePoissonExtendingDatum.toPreLie_g (Ω : PrePoissonExtendingDatum k A V) :
    Ω.toPreLie.g = Ω.g := rfl
@[simp] theorem PrePoissonExtendingDatum.toPreLie_preLie₂ (Ω : PrePoissonExtendingDatum k A V) :
    Ω.toPreLie.preLie₂ = Ω.preLie₂ := rfl

@[simp] theorem PrePoissonExtendingDatum.toZinbiel_mk (l₁ r₁ : A →ₗ[k] Module.End k V)
    (l₂ r₂ : V →ₗ[k] Module.End k A) (f : V →ₗ[k] V →ₗ[k] A) (mul₂ : V →ₗ[k] V →ₗ[k] V)
    (ρ₁ μ₁ : A →ₗ[k] Module.End k V) (ρ₂ μ₂ : V →ₗ[k] Module.End k A)
    (g : V →ₗ[k] V →ₗ[k] A) (preLie₂ : V →ₗ[k] V →ₗ[k] V) :
    (PrePoissonExtendingDatum.mk l₁ r₁ l₂ r₂ f mul₂ ρ₁ μ₁ ρ₂ μ₂ g preLie₂).toZinbiel =
      { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := f, mul₂ := mul₂ } := rfl

@[simp] theorem PrePoissonExtendingDatum.toPreLie_mk (l₁ r₁ : A →ₗ[k] Module.End k V)
    (l₂ r₂ : V →ₗ[k] Module.End k A) (f : V →ₗ[k] V →ₗ[k] A) (mul₂ : V →ₗ[k] V →ₗ[k] V)
    (ρ₁ μ₁ : A →ₗ[k] Module.End k V) (ρ₂ μ₂ : V →ₗ[k] Module.End k A)
    (g : V →ₗ[k] V →ₗ[k] A) (preLie₂ : V →ₗ[k] V →ₗ[k] V) :
    (PrePoissonExtendingDatum.mk l₁ r₁ l₂ r₂ f mul₂ ρ₁ μ₁ ρ₂ μ₂ g preLie₂).toPreLie =
      { ρ₁ := ρ₁, μ₁ := μ₁, ρ₂ := ρ₂, μ₂ := μ₂, g := g, preLie₂ := preLie₂ } := rfl

/-- Predicate stating that `Ω` is a pre-Poisson extending structure of `P` through `V`
(`zls.tex`, lines 586–592). -/
def IsPrePoissonExtendingStruct (P : PrePoissonAlgebra k A)
    (Ω : PrePoissonExtendingDatum k A V) : Prop :=
  IsZinbielExtendingStruct P.zinbiel Ω.toZinbiel ∧
  IsPreLieExtendingStruct P.preLie Ω.toPreLie ∧
  (∀ u v w : A × V,
    zinbielUnifiedMul P.zinbiel Ω.toZinbiel
        (commBracket (preLieUnifiedMul P.preLie Ω.toPreLie) u v) w =
      preLieUnifiedMul P.preLie Ω.toPreLie u
          (zinbielUnifiedMul P.zinbiel Ω.toZinbiel v w) -
        zinbielUnifiedMul P.zinbiel Ω.toZinbiel v
          (preLieUnifiedMul P.preLie Ω.toPreLie u w)) ∧
  (∀ u v w : A × V,
    preLieUnifiedMul P.preLie Ω.toPreLie
        (zinbielUnifiedMul P.zinbiel Ω.toZinbiel u v +
          zinbielUnifiedMul P.zinbiel Ω.toZinbiel v u) w =
      zinbielUnifiedMul P.zinbiel Ω.toZinbiel u
          (preLieUnifiedMul P.preLie Ω.toPreLie v w) +
        zinbielUnifiedMul P.zinbiel Ω.toZinbiel v
          (preLieUnifiedMul P.preLie Ω.toPreLie u w))

/-- The unified pre-Poisson algebra `A ♮ V` associated to a pre-Poisson extending structure. -/
def IsPrePoissonExtendingStruct.prePoissonAlgebra {P : PrePoissonAlgebra k A}
    {Ω : PrePoissonExtendingDatum k A V} (h : IsPrePoissonExtendingStruct P Ω) :
    PrePoissonAlgebra k (A × V) where
  zinbiel := h.1.zinbielAlgebra
  preLie := preLieUnifiedMul P.preLie Ω.toPreLie
  preLie_leftSymm' := h.2.1
  comm_zinbiel' u v w := by
    rw [h.1.zinbielMul_zinbielAlgebra]
    exact h.2.2.1 u v w
  total_preLie' u v w := by
    rw [zinbiel_totalMul_eq_add_flip, h.1.zinbielMul_zinbielAlgebra]
    exact h.2.2.2 u v w

@[simp] theorem IsPrePoissonExtendingStruct.prePoissonAlgebra_mul {P : PrePoissonAlgebra k A}
    {Ω : PrePoissonExtendingDatum k A V} (h : IsPrePoissonExtendingStruct P Ω) :
    h.prePoissonAlgebra.mul = zinbielUnifiedMul P.zinbiel Ω.toZinbiel :=
  h.1.zinbielMul_zinbielAlgebra

@[simp] theorem IsPrePoissonExtendingStruct.prePoissonAlgebra_preLie {P : PrePoissonAlgebra k A}
    {Ω : PrePoissonExtendingDatum k A V} (h : IsPrePoissonExtendingStruct P Ω) :
    h.prePoissonAlgebra.preLie = preLieUnifiedMul P.preLie Ω.toPreLie := rfl

/-- Compatibility equations `\label{a42}`–`\label{a55}` arising from Eq. `\label{60}`. -/
def PrePoissonCrossCommConditions (P : PrePoissonAlgebra k A)
    (Ω : PrePoissonExtendingDatum k A V) : Prop :=
  (∀ (a b : A) (x : V),
    Ω.l₁ (P.preLie a b - P.preLie b a) x = Ω.ρ₁ a (Ω.l₁ b x) - Ω.l₁ b (Ω.ρ₁ a x)) ∧
  (∀ (a b : A) (x : V),
    Ω.r₁ b (Ω.ρ₁ a x - Ω.μ₁ a x) = Ω.ρ₁ a (Ω.r₁ b x) - Ω.r₁ (P.preLie a b) x) ∧
  (∀ (a b : A) (x : V),
    Ω.r₁ b (Ω.μ₁ a x - Ω.ρ₁ a x) = Ω.μ₁ (P.mul a b) x - Ω.l₁ a (Ω.μ₁ b x)) ∧
  (∀ (a : A) (x y : V),
    Ω.mul₂ (Ω.ρ₁ a x - Ω.μ₁ a x) y + Ω.l₁ (Ω.μ₂ x a - Ω.ρ₂ x a) y =
      Ω.ρ₁ a (Ω.mul₂ x y) - Ω.mul₂ x (Ω.ρ₁ a y) - Ω.r₁ (Ω.μ₂ y a) x) ∧
  (∀ (a : A) (x y : V),
    Ω.mul₂ (Ω.μ₁ a x - Ω.ρ₁ a x) y + Ω.l₁ (Ω.ρ₂ x a - Ω.μ₂ x a) y =
      Ω.preLie₂ x (Ω.l₁ a y) + Ω.μ₁ (Ω.r₂ y a) x - Ω.l₁ a (Ω.preLie₂ x y)) ∧
  (∀ (a : A) (x y : V),
    Ω.r₁ a (Ω.preLie₂ x y - Ω.preLie₂ y x) =
      Ω.preLie₂ x (Ω.r₁ a y) + Ω.μ₁ (Ω.l₂ y a) x -
        Ω.mul₂ y (Ω.μ₁ a x) - Ω.r₁ (Ω.ρ₂ x a) y) ∧
  (∀ (a b : A) (x : V),
    Ω.r₂ x (P.preLie a b - P.preLie b a) =
      P.preLie a (Ω.r₂ x b) + Ω.μ₂ (Ω.l₁ b x) a -
        P.mul b (Ω.μ₂ x a) - Ω.r₂ (Ω.ρ₁ a x) b) ∧
  (∀ (a b : A) (x : V),
    P.mul (Ω.μ₂ x a - Ω.ρ₂ x a) b + Ω.l₂ (Ω.ρ₁ a x - Ω.μ₁ a x) b =
      P.preLie a (Ω.l₂ x b) + Ω.μ₂ (Ω.r₁ b x) a - Ω.l₂ x (P.preLie a b)) ∧
  (∀ (a b : A) (x : V),
    P.mul (Ω.ρ₂ x a - Ω.μ₂ x a) b + Ω.l₂ (Ω.μ₁ a x - Ω.ρ₁ a x) b =
      Ω.ρ₂ x (P.mul a b) - P.mul a (Ω.ρ₂ x b) - Ω.r₂ (Ω.μ₁ b x) a) ∧
  (∀ (a : A) (x y : V),
    Ω.r₂ y (Ω.μ₂ x a - Ω.ρ₂ x a) + Ω.f (Ω.ρ₁ a x - Ω.μ₁ a x) y =
      P.preLie a (Ω.f x y) + Ω.μ₂ (Ω.mul₂ x y) a -
        Ω.l₂ x (Ω.μ₂ y a) - Ω.f x (Ω.ρ₁ a y)) ∧
  (∀ (a : A) (x y : V),
    Ω.r₂ y (Ω.ρ₂ x a - Ω.μ₂ x a) + Ω.f (Ω.μ₁ a x - Ω.ρ₁ a x) y =
      Ω.ρ₂ x (Ω.r₂ y a) + Ω.g x (Ω.l₁ a y) -
        P.mul a (Ω.g x y) - Ω.r₂ (Ω.preLie₂ x y) a) ∧
  (∀ (a : A) (x y : V),
    P.mul (Ω.g x y - Ω.g y x) a + Ω.l₂ (Ω.preLie₂ x y - Ω.preLie₂ y x) a =
      Ω.ρ₂ x (Ω.l₂ y a) + Ω.g x (Ω.r₁ a y) -
        Ω.l₂ y (Ω.ρ₂ x a) - Ω.f y (Ω.μ₁ a x)) ∧
  (∀ x y z : V,
    Ω.r₂ z (Ω.g x y - Ω.g y x) + Ω.f (Ω.preLie₂ x y - Ω.preLie₂ y x) z =
      Ω.ρ₂ x (Ω.f y z) + Ω.g x (Ω.mul₂ y z) -
        Ω.l₂ y (Ω.g x z) - Ω.f y (Ω.preLie₂ x z)) ∧
  (∀ x y z : V,
    Ω.mul₂ (Ω.preLie₂ x y - Ω.preLie₂ y x) z + Ω.l₁ (Ω.g x y - Ω.g y x) z =
      Ω.preLie₂ x (Ω.mul₂ y z) - Ω.mul₂ y (Ω.preLie₂ x z) +
        Ω.μ₁ (Ω.f y z) x - Ω.r₁ (Ω.g x z) y)

/-- Compatibility equations `\label{a56}`–`\label{a65}` arising from Eq. `\label{61}`. -/
def PrePoissonCrossTotalConditions (P : PrePoissonAlgebra k A)
    (Ω : PrePoissonExtendingDatum k A V) : Prop :=
  (∀ (a b : A) (x : V),
    Ω.ρ₁ (P.mul a b + P.mul b a) x = Ω.l₁ a (Ω.ρ₁ b x) + Ω.l₁ b (Ω.ρ₁ a x)) ∧
  (∀ (a b : A) (x : V),
    Ω.μ₁ b (Ω.l₁ a x + Ω.r₁ a x) = Ω.l₁ a (Ω.μ₁ b x) + Ω.r₁ (P.preLie a b) x) ∧
  (∀ (a : A) (x y : V),
    Ω.preLie₂ (Ω.l₁ a x + Ω.r₁ a x) y + Ω.ρ₁ (Ω.r₂ x a + Ω.l₂ x a) y =
      Ω.l₁ a (Ω.preLie₂ x y) + Ω.mul₂ x (Ω.ρ₁ a y) + Ω.r₁ (Ω.μ₂ y a) x) ∧
  (∀ (a : A) (x y : V),
    Ω.μ₁ a (Ω.mul₂ x y + Ω.mul₂ y x) =
      Ω.mul₂ x (Ω.μ₁ a y) + Ω.mul₂ y (Ω.μ₁ a x) +
        Ω.r₁ (Ω.ρ₂ y a) x + Ω.r₁ (Ω.ρ₂ x a) y) ∧
  (∀ (a b : A) (x : V),
    Ω.μ₂ x (P.mul a b + P.mul b a) =
      P.mul a (Ω.μ₂ x b) + P.mul b (Ω.μ₂ x a) +
        Ω.r₂ (Ω.ρ₁ b x) a + Ω.r₂ (Ω.ρ₁ a x) b) ∧
  (∀ (a b : A) (x : V),
    P.preLie (Ω.r₂ x a + Ω.l₂ x a) b + Ω.ρ₂ (Ω.l₁ a x + Ω.r₁ a x) b =
      P.mul a (Ω.ρ₂ x b) + Ω.r₂ (Ω.μ₁ b x) a + Ω.l₂ x (P.preLie a b)) ∧
  (∀ (a : A) (x y : V),
    Ω.μ₂ y (Ω.r₂ x a + Ω.l₂ x a) + Ω.g (Ω.l₁ a x + Ω.r₁ a x) y =
      P.mul a (Ω.g x y) + Ω.r₂ (Ω.preLie₂ x y) a +
        Ω.l₂ x (Ω.μ₂ y a) + Ω.f x (Ω.ρ₁ a y)) ∧
  (∀ (a : A) (x y : V),
    P.preLie (Ω.f x y + Ω.f y x) a + Ω.ρ₂ (Ω.mul₂ x y + Ω.mul₂ y x) a =
      Ω.l₂ x (Ω.ρ₂ y a) + Ω.l₂ y (Ω.ρ₂ x a) +
        Ω.f x (Ω.μ₁ a y) + Ω.f y (Ω.μ₁ a x)) ∧
  (∀ x y z : V,
    Ω.μ₂ z (Ω.f x y + Ω.f y x) + Ω.g (Ω.mul₂ x y + Ω.mul₂ y x) z =
      Ω.l₂ x (Ω.g y z) + Ω.l₂ y (Ω.g x z) +
        Ω.f x (Ω.preLie₂ y z) + Ω.f y (Ω.preLie₂ x z)) ∧
  (∀ x y z : V,
    Ω.preLie₂ (Ω.mul₂ x y + Ω.mul₂ y x) z + Ω.ρ₁ (Ω.f x y + Ω.f y x) z =
      Ω.mul₂ x (Ω.preLie₂ y z) + Ω.mul₂ y (Ω.preLie₂ x z) +
        Ω.r₁ (Ω.g y z) x + Ω.r₁ (Ω.g x z) y)

/-- Compatibility conditions `\label{a40}`–`\label{a65}` for a pre-Poisson extending datum
(`zls.tex`, lines 597–635). -/
def PrePoissonExtendingConditions (P : PrePoissonAlgebra k A)
    (Ω : PrePoissonExtendingDatum k A V) : Prop :=
  ZinbielExtendingConditions P.zinbiel Ω.toZinbiel ∧
  PreLieExtendingConditions P.preLie Ω.toPreLie ∧
  PrePoissonCrossCommConditions P Ω ∧
  PrePoissonCrossTotalConditions P Ω

private def ppCommDefect (P : PrePoissonAlgebra k A) (Ω : PrePoissonExtendingDatum k A V)
    (u v w : A × V) : A × V :=
  zinbielUnifiedMul P.zinbiel Ω.toZinbiel
      (commBracket (preLieUnifiedMul P.preLie Ω.toPreLie) u v) w -
    (preLieUnifiedMul P.preLie Ω.toPreLie u
        (zinbielUnifiedMul P.zinbiel Ω.toZinbiel v w) -
      zinbielUnifiedMul P.zinbiel Ω.toZinbiel v
        (preLieUnifiedMul P.preLie Ω.toPreLie u w))

private theorem ppCommDefect_add_left (P : PrePoissonAlgebra k A)
    (Ω : PrePoissonExtendingDatum k A V) (u₁ u₂ v w : A × V) :
    ppCommDefect P Ω (u₁ + u₂) v w =
      ppCommDefect P Ω u₁ v w + ppCommDefect P Ω u₂ v w := by
  simp only [ppCommDefect, commBracket_apply, map_add, LinearMap.add_apply, map_sub,
    LinearMap.sub_apply]; abel

private theorem ppCommDefect_add_mid (P : PrePoissonAlgebra k A)
    (Ω : PrePoissonExtendingDatum k A V) (u v₁ v₂ w : A × V) :
    ppCommDefect P Ω u (v₁ + v₂) w =
      ppCommDefect P Ω u v₁ w + ppCommDefect P Ω u v₂ w := by
  simp only [ppCommDefect, commBracket_apply, map_add, LinearMap.add_apply, map_sub,
    LinearMap.sub_apply]; abel

private theorem ppCommDefect_add_right (P : PrePoissonAlgebra k A)
    (Ω : PrePoissonExtendingDatum k A V) (u v w₁ w₂ : A × V) :
    ppCommDefect P Ω u v (w₁ + w₂) =
      ppCommDefect P Ω u v w₁ + ppCommDefect P Ω u v w₂ := by
  simp only [ppCommDefect, map_add]; abel

private def ppTotalDefect (P : PrePoissonAlgebra k A) (Ω : PrePoissonExtendingDatum k A V)
    (u v w : A × V) : A × V :=
  preLieUnifiedMul P.preLie Ω.toPreLie
      (zinbielUnifiedMul P.zinbiel Ω.toZinbiel u v +
        zinbielUnifiedMul P.zinbiel Ω.toZinbiel v u) w -
    (zinbielUnifiedMul P.zinbiel Ω.toZinbiel u
        (preLieUnifiedMul P.preLie Ω.toPreLie v w) +
      zinbielUnifiedMul P.zinbiel Ω.toZinbiel v
        (preLieUnifiedMul P.preLie Ω.toPreLie u w))

private theorem ppTotalDefect_swap (P : PrePoissonAlgebra k A)
    (Ω : PrePoissonExtendingDatum k A V) (u v w : A × V) :
    ppTotalDefect P Ω v u w = ppTotalDefect P Ω u v w := by
  simp only [ppTotalDefect, add_comm]

private theorem ppTotalDefect_add_left (P : PrePoissonAlgebra k A)
    (Ω : PrePoissonExtendingDatum k A V) (u₁ u₂ v w : A × V) :
    ppTotalDefect P Ω (u₁ + u₂) v w =
      ppTotalDefect P Ω u₁ v w + ppTotalDefect P Ω u₂ v w := by
  simp only [ppTotalDefect, map_add, LinearMap.add_apply]; abel

private theorem ppTotalDefect_add_mid (P : PrePoissonAlgebra k A)
    (Ω : PrePoissonExtendingDatum k A V) (u v₁ v₂ w : A × V) :
    ppTotalDefect P Ω u (v₁ + v₂) w =
      ppTotalDefect P Ω u v₁ w + ppTotalDefect P Ω u v₂ w := by
  simp only [ppTotalDefect, map_add, LinearMap.add_apply]; abel

private theorem ppTotalDefect_add_right (P : PrePoissonAlgebra k A)
    (Ω : PrePoissonExtendingDatum k A V) (u v w₁ w₂ : A × V) :
    ppTotalDefect P Ω u v (w₁ + w₂) =
      ppTotalDefect P Ω u v w₁ + ppTotalDefect P Ω u v w₂ := by
  simp only [ppTotalDefect, map_add]; abel

/-- Proposition `\label{5}` (`zls.tex`, lines 595–681): `A ♮ V` is a unified product of
`(A, *_1, ∘_1)` and `V` if and only if Eqs. `\label{a40}`–`\label{a65}` hold. -/
theorem isPrePoissonExtendingStruct_iff {P : PrePoissonAlgebra k A}
    {Ω : PrePoissonExtendingDatum k A V} :
    IsPrePoissonExtendingStruct P Ω ↔ PrePoissonExtendingConditions P Ω := by
  unfold IsPrePoissonExtendingStruct
  rw [isZinbielExtendingStruct_iff, isPreLieExtendingStruct_iff P.preLie_leftSymm]
  unfold PrePoissonExtendingConditions
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have caax : ∀ (a b : A) (x : V), ppCommDefect P Ω (a, 0) (b, 0) (0, x) =
      (Ω.r₂ x (P.preLie a b - P.preLie b a) -
        (P.preLie a (Ω.r₂ x b) + Ω.μ₂ (Ω.l₁ b x) a - P.mul b (Ω.μ₂ x a) - Ω.r₂ (Ω.ρ₁ a x) b),
       Ω.l₁ (P.preLie a b - P.preLie b a) x - (Ω.ρ₁ a (Ω.l₁ b x) - Ω.l₁ b (Ω.ρ₁ a x))) :=
    fun _ _ _ ↦ by ext <;> simp [ppCommDefect, commBracket_apply]; abel
  have caxa : ∀ (a b : A) (x : V), ppCommDefect P Ω (a, 0) (0, x) (b, 0) =
      (P.mul (Ω.μ₂ x a - Ω.ρ₂ x a) b + Ω.l₂ (Ω.ρ₁ a x - Ω.μ₁ a x) b -
        (P.preLie a (Ω.l₂ x b) + Ω.μ₂ (Ω.r₁ b x) a - Ω.l₂ x (P.preLie a b)),
       Ω.r₁ b (Ω.ρ₁ a x - Ω.μ₁ a x) - (Ω.ρ₁ a (Ω.r₁ b x) - Ω.r₁ (P.preLie a b) x)) :=
    fun _ _ _ ↦ by ext <;> simp [ppCommDefect, commBracket_apply]
  have cxaa : ∀ (a b : A) (x : V), ppCommDefect P Ω (0, x) (a, 0) (b, 0) =
      (P.mul (Ω.ρ₂ x a - Ω.μ₂ x a) b + Ω.l₂ (Ω.μ₁ a x - Ω.ρ₁ a x) b -
        (Ω.ρ₂ x (P.mul a b) - P.mul a (Ω.ρ₂ x b) - Ω.r₂ (Ω.μ₁ b x) a),
       Ω.r₁ b (Ω.μ₁ a x - Ω.ρ₁ a x) - (Ω.μ₁ (P.mul a b) x - Ω.l₁ a (Ω.μ₁ b x))) :=
    fun _ _ _ ↦ by ext <;> simp [ppCommDefect, commBracket_apply]; abel
  have caxx : ∀ (a : A) (x y : V), ppCommDefect P Ω (a, 0) (0, x) (0, y) =
      (Ω.r₂ y (Ω.μ₂ x a - Ω.ρ₂ x a) + Ω.f (Ω.ρ₁ a x - Ω.μ₁ a x) y -
        (P.preLie a (Ω.f x y) + Ω.μ₂ (Ω.mul₂ x y) a - Ω.l₂ x (Ω.μ₂ y a) - Ω.f x (Ω.ρ₁ a y)),
       Ω.mul₂ (Ω.ρ₁ a x - Ω.μ₁ a x) y + Ω.l₁ (Ω.μ₂ x a - Ω.ρ₂ x a) y -
        (Ω.ρ₁ a (Ω.mul₂ x y) - Ω.mul₂ x (Ω.ρ₁ a y) - Ω.r₁ (Ω.μ₂ y a) x)) :=
    fun _ _ _ ↦ by ext <;> simp [ppCommDefect, commBracket_apply] <;> abel
  have cxax : ∀ (a : A) (x y : V), ppCommDefect P Ω (0, x) (a, 0) (0, y) =
      (Ω.r₂ y (Ω.ρ₂ x a - Ω.μ₂ x a) + Ω.f (Ω.μ₁ a x - Ω.ρ₁ a x) y -
        (Ω.ρ₂ x (Ω.r₂ y a) + Ω.g x (Ω.l₁ a y) - P.mul a (Ω.g x y) - Ω.r₂ (Ω.preLie₂ x y) a),
       Ω.mul₂ (Ω.μ₁ a x - Ω.ρ₁ a x) y + Ω.l₁ (Ω.ρ₂ x a - Ω.μ₂ x a) y -
        (Ω.preLie₂ x (Ω.l₁ a y) + Ω.μ₁ (Ω.r₂ y a) x - Ω.l₁ a (Ω.preLie₂ x y))) :=
    fun _ _ _ ↦ by ext <;> simp [ppCommDefect, commBracket_apply]; abel
  have cxxa : ∀ (a : A) (x y : V), ppCommDefect P Ω (0, x) (0, y) (a, 0) =
      (P.mul (Ω.g x y - Ω.g y x) a + Ω.l₂ (Ω.preLie₂ x y - Ω.preLie₂ y x) a -
        (Ω.ρ₂ x (Ω.l₂ y a) + Ω.g x (Ω.r₁ a y) - Ω.l₂ y (Ω.ρ₂ x a) - Ω.f y (Ω.μ₁ a x)),
       Ω.r₁ a (Ω.preLie₂ x y - Ω.preLie₂ y x) -
        (Ω.preLie₂ x (Ω.r₁ a y) + Ω.μ₁ (Ω.l₂ y a) x - Ω.mul₂ y (Ω.μ₁ a x) - Ω.r₁ (Ω.ρ₂ x a) y)) :=
    fun _ _ _ ↦ by ext <;> simp [ppCommDefect, commBracket_apply] <;> abel
  have cxxx : ∀ x y z : V, ppCommDefect P Ω (0, x) (0, y) (0, z) =
      (Ω.r₂ z (Ω.g x y - Ω.g y x) + Ω.f (Ω.preLie₂ x y - Ω.preLie₂ y x) z -
        (Ω.ρ₂ x (Ω.f y z) + Ω.g x (Ω.mul₂ y z) - Ω.l₂ y (Ω.g x z) - Ω.f y (Ω.preLie₂ x z)),
       Ω.mul₂ (Ω.preLie₂ x y - Ω.preLie₂ y x) z + Ω.l₁ (Ω.g x y - Ω.g y x) z -
        (Ω.preLie₂ x (Ω.mul₂ y z) - Ω.mul₂ y (Ω.preLie₂ x z) +
          Ω.μ₁ (Ω.f y z) x - Ω.r₁ (Ω.g x z) y)) :=
    fun _ _ _ ↦ by ext <;> simp [ppCommDefect, commBracket_apply] <;> abel
  have taax : ∀ (a b : A) (x : V), ppTotalDefect P Ω (a, 0) (b, 0) (0, x) =
      (Ω.μ₂ x (P.mul a b + P.mul b a) -
        (P.mul a (Ω.μ₂ x b) + P.mul b (Ω.μ₂ x a) + Ω.r₂ (Ω.ρ₁ b x) a + Ω.r₂ (Ω.ρ₁ a x) b),
       Ω.ρ₁ (P.mul a b + P.mul b a) x - (Ω.l₁ a (Ω.ρ₁ b x) + Ω.l₁ b (Ω.ρ₁ a x))) :=
    fun _ _ _ ↦ by ext <;> simp [ppTotalDefect]; abel
  have taxa : ∀ (a b : A) (x : V), ppTotalDefect P Ω (a, 0) (0, x) (b, 0) =
      (P.preLie (Ω.r₂ x a + Ω.l₂ x a) b + Ω.ρ₂ (Ω.l₁ a x + Ω.r₁ a x) b -
        (P.mul a (Ω.ρ₂ x b) + Ω.r₂ (Ω.μ₁ b x) a + Ω.l₂ x (P.preLie a b)),
       Ω.μ₁ b (Ω.l₁ a x + Ω.r₁ a x) - (Ω.l₁ a (Ω.μ₁ b x) + Ω.r₁ (P.preLie a b) x)) :=
    fun _ _ _ ↦ by ext <;> simp [ppTotalDefect]
  have taxx : ∀ (a : A) (x y : V), ppTotalDefect P Ω (a, 0) (0, x) (0, y) =
      (Ω.μ₂ y (Ω.r₂ x a + Ω.l₂ x a) + Ω.g (Ω.l₁ a x + Ω.r₁ a x) y -
        (P.mul a (Ω.g x y) + Ω.r₂ (Ω.preLie₂ x y) a + Ω.l₂ x (Ω.μ₂ y a) + Ω.f x (Ω.ρ₁ a y)),
       Ω.preLie₂ (Ω.l₁ a x + Ω.r₁ a x) y + Ω.ρ₁ (Ω.r₂ x a + Ω.l₂ x a) y -
        (Ω.l₁ a (Ω.preLie₂ x y) + Ω.mul₂ x (Ω.ρ₁ a y) + Ω.r₁ (Ω.μ₂ y a) x)) :=
    fun _ _ _ ↦ by ext <;> simp [ppTotalDefect] <;> abel
  have txxa : ∀ (a : A) (x y : V), ppTotalDefect P Ω (0, x) (0, y) (a, 0) =
      (P.preLie (Ω.f x y + Ω.f y x) a + Ω.ρ₂ (Ω.mul₂ x y + Ω.mul₂ y x) a -
        (Ω.l₂ x (Ω.ρ₂ y a) + Ω.l₂ y (Ω.ρ₂ x a) + Ω.f x (Ω.μ₁ a y) + Ω.f y (Ω.μ₁ a x)),
       Ω.μ₁ a (Ω.mul₂ x y + Ω.mul₂ y x) -
        (Ω.mul₂ x (Ω.μ₁ a y) + Ω.mul₂ y (Ω.μ₁ a x) + Ω.r₁ (Ω.ρ₂ y a) x + Ω.r₁ (Ω.ρ₂ x a) y)) :=
    fun _ _ _ ↦ by ext <;> simp [ppTotalDefect] <;> abel
  have txxx : ∀ x y z : V, ppTotalDefect P Ω (0, x) (0, y) (0, z) =
      (Ω.μ₂ z (Ω.f x y + Ω.f y x) + Ω.g (Ω.mul₂ x y + Ω.mul₂ y x) z -
        (Ω.l₂ x (Ω.g y z) + Ω.l₂ y (Ω.g x z) + Ω.f x (Ω.preLie₂ y z) + Ω.f y (Ω.preLie₂ x z)),
       Ω.preLie₂ (Ω.mul₂ x y + Ω.mul₂ y x) z + Ω.ρ₁ (Ω.f x y + Ω.f y x) z -
        (Ω.mul₂ x (Ω.preLie₂ y z) + Ω.mul₂ y (Ω.preLie₂ x z) +
          Ω.r₁ (Ω.g y z) x + Ω.r₁ (Ω.g x z) y)) :=
    fun _ _ _ ↦ by ext <;> simp [ppTotalDefect] <;> abel
  constructor
  · rintro ⟨hc1, hc2⟩
    have hc0 : ∀ u v w, ppCommDefect P Ω u v w = 0 := fun u v w ↦ sub_eq_zero.mpr (hc1 u v w)
    have ht0 : ∀ u v w, ppTotalDefect P Ω u v w = 0 := fun u v w ↦ sub_eq_zero.mpr (hc2 u v w)
    refine ⟨⟨fun a b x ↦ sub_eq_zero.mp (congrArg Prod.snd (caax a b x ▸ hc0 _ _ _)),
      fun a b x ↦ sub_eq_zero.mp (congrArg Prod.snd (caxa a b x ▸ hc0 _ _ _)),
      fun a b x ↦ sub_eq_zero.mp (congrArg Prod.snd (cxaa a b x ▸ hc0 _ _ _)),
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.snd (caxx a x y ▸ hc0 _ _ _)),
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.snd (cxax a x y ▸ hc0 _ _ _)),
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.snd (cxxa a x y ▸ hc0 _ _ _)),
      fun a b x ↦ sub_eq_zero.mp (congrArg Prod.fst (caax a b x ▸ hc0 _ _ _)),
      fun a b x ↦ sub_eq_zero.mp (congrArg Prod.fst (caxa a b x ▸ hc0 _ _ _)),
      fun a b x ↦ sub_eq_zero.mp (congrArg Prod.fst (cxaa a b x ▸ hc0 _ _ _)),
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.fst (caxx a x y ▸ hc0 _ _ _)),
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.fst (cxax a x y ▸ hc0 _ _ _)),
      fun a x y ↦ sub_eq_zero.mp (congrArg Prod.fst (cxxa a x y ▸ hc0 _ _ _)),
      fun x y z ↦ sub_eq_zero.mp (congrArg Prod.fst (cxxx x y z ▸ hc0 _ _ _)),
      fun x y z ↦ sub_eq_zero.mp (congrArg Prod.snd (cxxx x y z ▸ hc0 _ _ _))⟩,
      ⟨fun a b x ↦ sub_eq_zero.mp (congrArg Prod.snd (taax a b x ▸ ht0 _ _ _)),
       fun a b x ↦ sub_eq_zero.mp (congrArg Prod.snd (taxa a b x ▸ ht0 _ _ _)),
       fun a x y ↦ sub_eq_zero.mp (congrArg Prod.snd (taxx a x y ▸ ht0 _ _ _)),
       fun a x y ↦ sub_eq_zero.mp (congrArg Prod.snd (txxa a x y ▸ ht0 _ _ _)),
       fun a b x ↦ sub_eq_zero.mp (congrArg Prod.fst (taax a b x ▸ ht0 _ _ _)),
       fun a b x ↦ sub_eq_zero.mp (congrArg Prod.fst (taxa a b x ▸ ht0 _ _ _)),
       fun a x y ↦ sub_eq_zero.mp (congrArg Prod.fst (taxx a x y ▸ ht0 _ _ _)),
       fun a x y ↦ sub_eq_zero.mp (congrArg Prod.fst (txxa a x y ▸ ht0 _ _ _)),
       fun x y z ↦ sub_eq_zero.mp (congrArg Prod.fst (txxx x y z ▸ ht0 _ _ _)),
       fun x y z ↦ sub_eq_zero.mp (congrArg Prod.snd (txxx x y z ▸ ht0 _ _ _))⟩⟩
  · rintro ⟨⟨a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55⟩,
      ⟨a56, a57, a58, a59, a60, a61, a62, a63, a64, a65⟩⟩
    refine ⟨fun u v w ↦ ?_, fun u v w ↦ ?_⟩
    · apply sub_eq_zero.mp; change ppCommDefect P Ω u v w = 0
      have hz0 : ∀ p q : A, zinbielUnifiedMul P.zinbiel Ω.toZinbiel (p, 0) (q, 0) =
          (P.mul p q, 0) := fun p q ↦ by ext <;> simp
      have hp0 : ∀ p q : A, preLieUnifiedMul P.preLie Ω.toPreLie (p, 0) (q, 0) =
          (P.preLie p q, 0) := fun p q ↦ by ext <;> simp
      have hsub0 : ∀ p q : A, ((p, (0 : V)) - (q, 0)) = (p - q, 0) := fun p q ↦ by ext <;> simp
      have hu : u = (u.1, 0) + (0, u.2) := by ext <;> simp
      have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
      have hw : w = (w.1, 0) + (0, w.2) := by ext <;> simp
      rw [hu, hv, hw]
      simp only [ppCommDefect_add_left, ppCommDefect_add_mid, ppCommDefect_add_right]
      have c0 : ∀ a b c : A, ppCommDefect P Ω (a, 0) (b, 0) (c, 0) = 0 := fun a b c ↦ by
        simp only [ppCommDefect, commBracket_apply, hp0, hz0, hsub0, ← P.bracket_apply,
          P.comm_zinbiel]
        ext <;> simp
      have c1 : ∀ (a b : A) (x : V), ppCommDefect P Ω (a, 0) (b, 0) (0, x) = 0 := fun a b x ↦ by
        rw [caax, sub_eq_zero.mpr (a48 a b x), sub_eq_zero.mpr (a42 a b x)]; rfl
      have c2 : ∀ (a b : A) (x : V), ppCommDefect P Ω (a, 0) (0, x) (b, 0) = 0 := fun a b x ↦ by
        rw [caxa, sub_eq_zero.mpr (a49 a b x), sub_eq_zero.mpr (a43 a b x)]; rfl
      have c3 : ∀ (a b : A) (x : V), ppCommDefect P Ω (0, x) (a, 0) (b, 0) = 0 := fun a b x ↦ by
        rw [cxaa, sub_eq_zero.mpr (a50 a b x), sub_eq_zero.mpr (a44 a b x)]; rfl
      have c4 : ∀ (a : A) (x y : V), ppCommDefect P Ω (a, 0) (0, x) (0, y) = 0 := fun a x y ↦ by
        rw [caxx, sub_eq_zero.mpr (a51 a x y), sub_eq_zero.mpr (a45 a x y)]; rfl
      have c5 : ∀ (a : A) (x y : V), ppCommDefect P Ω (0, x) (a, 0) (0, y) = 0 := fun a x y ↦ by
        rw [cxax, sub_eq_zero.mpr (a52 a x y), sub_eq_zero.mpr (a46 a x y)]; rfl
      have c6 : ∀ (a : A) (x y : V), ppCommDefect P Ω (0, x) (0, y) (a, 0) = 0 := fun a x y ↦ by
        rw [cxxa, sub_eq_zero.mpr (a53 a x y), sub_eq_zero.mpr (a47 a x y)]; rfl
      have c7 : ∀ x y z : V, ppCommDefect P Ω (0, x) (0, y) (0, z) = 0 := fun x y z ↦ by
        rw [cxxx, sub_eq_zero.mpr (a54 x y z), sub_eq_zero.mpr (a55 x y z)]; rfl
      rw [c0, c1, c2, c3, c4, c5, c6, c7]; abel
    · apply sub_eq_zero.mp; change ppTotalDefect P Ω u v w = 0
      have hz0 : ∀ p q : A, zinbielUnifiedMul P.zinbiel Ω.toZinbiel (p, 0) (q, 0) =
          (P.mul p q, 0) := fun p q ↦ by ext <;> simp
      have hp0 : ∀ p q : A, preLieUnifiedMul P.preLie Ω.toPreLie (p, 0) (q, 0) =
          (P.preLie p q, 0) := fun p q ↦ by ext <;> simp
      have hadd0 : ∀ p q : A, ((p, (0 : V)) + (q, 0)) = (p + q, 0) := fun p q ↦ by ext <;> simp
      have hu : u = (u.1, 0) + (0, u.2) := by ext <;> simp
      have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
      have hw : w = (w.1, 0) + (0, w.2) := by ext <;> simp
      rw [hu, hv, hw]
      simp only [ppTotalDefect_add_left, ppTotalDefect_add_mid, ppTotalDefect_add_right]
      have d0 : ∀ a b c : A, ppTotalDefect P Ω (a, 0) (b, 0) (c, 0) = 0 := fun a b c ↦ by
        simp only [ppTotalDefect, hz0, hp0, hadd0, ← P.star_apply, P.total_preLie]
        ext <;> simp
      have d1 : ∀ (a b : A) (x : V), ppTotalDefect P Ω (a, 0) (b, 0) (0, x) = 0 := fun a b x ↦ by
        rw [taax, sub_eq_zero.mpr (a60 a b x), sub_eq_zero.mpr (a56 a b x)]; rfl
      have d2 : ∀ (a b : A) (x : V), ppTotalDefect P Ω (a, 0) (0, x) (b, 0) = 0 := fun a b x ↦ by
        rw [taxa, sub_eq_zero.mpr (a61 a b x), sub_eq_zero.mpr (a57 a b x)]; rfl
      have d3 : ∀ (a : A) (x y : V), ppTotalDefect P Ω (a, 0) (0, x) (0, y) = 0 := fun a x y ↦ by
        rw [taxx, sub_eq_zero.mpr (a62 a x y), sub_eq_zero.mpr (a58 a x y)]; rfl
      have d4 : ∀ (a : A) (x y : V), ppTotalDefect P Ω (0, x) (0, y) (a, 0) = 0 := fun a x y ↦ by
        rw [txxa, sub_eq_zero.mpr (a63 a x y), sub_eq_zero.mpr (a59 a x y)]; rfl
      have d5 : ∀ x y z : V, ppTotalDefect P Ω (0, x) (0, y) (0, z) = 0 := fun x y z ↦ by
        rw [txxx, sub_eq_zero.mpr (a64 x y z), sub_eq_zero.mpr (a65 x y z)]; rfl
      rw [d0, d1, d2, ppTotalDefect_swap P Ω (v.1, 0) (0, u.2) (w.1, 0), d2,
        d3, ppTotalDefect_swap P Ω (v.1, 0) (0, u.2) (0, w.2), d3, d4, d5]; abel

/-- A matched pair of pre-Poisson algebras `(P₁, P₂, l₁, r₁, ρ₁, μ₁, l₂, r₂, ρ₂, μ₂)`
(`zls.tex`, lines 1052–1128, Theorem `\label{thm:3.8}`). -/
def IsPrePoissonMatchedPair (P₁ : PrePoissonAlgebra k A) (P₂ : PrePoissonAlgebra k V)
    (l₁ r₁ ρ₁ μ₁ : A →ₗ[k] Module.End k V) (l₂ r₂ ρ₂ μ₂ : V →ₗ[k] Module.End k A) : Prop :=
  IsPrePoissonRep P₁ l₁ r₁ ρ₁ μ₁ ∧
  IsPrePoissonRep P₂ l₂ r₂ ρ₂ μ₂ ∧
  IsZinbielMatchedPair P₁.zinbiel P₂.zinbiel l₁ r₁ l₂ r₂ ∧
  IsPreLieMatchedPair P₁.preLie P₂.preLie ρ₁ μ₁ ρ₂ μ₂ ∧
  (∀ (a b : A) (x : V), r₂ x (P₁.preLie a b - P₁.preLie b a) =
    P₁.preLie a (r₂ x b) - P₁.mul b (μ₂ x a) + μ₂ (l₁ b x) a - r₂ (ρ₁ a x) b) ∧
  (∀ (a b : A) (x : V), P₁.mul (μ₂ x a - ρ₂ x a) b + l₂ (ρ₁ a x - μ₁ a x) b =
    P₁.preLie a (l₂ x b) + μ₂ (r₁ b x) a - l₂ x (P₁.preLie a b)) ∧
  (∀ (a b : A) (x : V), P₁.mul (ρ₂ x a - μ₂ x a) b + l₂ (μ₁ a x - ρ₁ a x) b =
    ρ₂ x (P₁.mul a b) - P₁.mul a (ρ₂ x b) - r₂ (μ₁ b x) a) ∧
  (∀ (a b : A) (x : V), μ₂ x (P₁.mul a b + P₁.mul b a) =
    P₁.mul a (μ₂ x b) + P₁.mul b (μ₂ x a) + r₂ (ρ₁ b x) a + r₂ (ρ₁ a x) b) ∧
  (∀ (a b : A) (x : V), P₁.preLie (r₂ x a + l₂ x a) b + ρ₂ (l₁ a x + r₁ a x) b =
    P₁.mul a (ρ₂ x b) + r₂ (μ₁ b x) a + l₂ x (P₁.preLie a b)) ∧
  (∀ (a : A) (x y : V), r₁ a (P₂.preLie x y - P₂.preLie y x) =
    P₂.preLie x (r₁ a y) - P₂.mul y (μ₁ a x) + μ₁ (l₂ y a) x - r₁ (ρ₂ x a) y) ∧
  (∀ (a : A) (x y : V), P₂.mul (μ₁ a x - ρ₁ a x) y + l₁ (ρ₂ x a - μ₂ x a) y =
    P₂.preLie x (l₁ a y) + μ₁ (r₂ y a) x - l₁ a (P₂.preLie x y)) ∧
  (∀ (a : A) (x y : V), P₂.mul (ρ₁ a x - μ₁ a x) y + l₁ (μ₂ x a - ρ₂ x a) y =
    ρ₁ a (P₂.mul x y) - P₂.mul x (ρ₁ a y) - r₁ (μ₂ y a) x) ∧
  (∀ (a : A) (x y : V), μ₁ a (P₂.mul x y + P₂.mul y x) =
    P₂.mul x (μ₁ a y) + P₂.mul y (μ₁ a x) + r₁ (ρ₂ y a) x + r₁ (ρ₂ x a) y) ∧
  (∀ (a : A) (x y : V), P₂.preLie (r₁ a x + l₁ a x) y + ρ₁ (l₂ x a + r₂ x a) y =
    P₂.mul x (ρ₁ a y) + r₁ (μ₂ y a) x + l₁ a (P₂.preLie x y))

/-- Theorem `\label{thm:3.8}` (`zls.tex`, lines 1062–1130): `A₁ ⋈ A₂` is a pre-Poisson algebra
if and only if `(A₁, A₂, l₁, r₁, ρ₁, μ₁, l₂, r₂, ρ₂, μ₂)` is a matched pair of pre-Poisson
algebras. -/
theorem isPrePoissonMatchedPair_iff_extendingStruct (P₁ : PrePoissonAlgebra k A)
    (P₂ : PrePoissonAlgebra k V) (l₁ r₁ ρ₁ μ₁ : A →ₗ[k] Module.End k V)
    (l₂ r₂ ρ₂ μ₂ : V →ₗ[k] Module.End k A) :
    IsPrePoissonMatchedPair P₁ P₂ l₁ r₁ ρ₁ μ₁ l₂ r₂ ρ₂ μ₂ ↔
      IsPrePoissonExtendingStruct P₁
        { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := P₂.mul,
          ρ₁ := ρ₁, μ₁ := μ₁, ρ₂ := ρ₂, μ₂ := μ₂, g := 0, preLie₂ := P₂.preLie } := by
  let Ω₀ : PrePoissonExtendingDatum k A V :=
    { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := P₂.mul,
      ρ₁ := ρ₁, μ₁ := μ₁, ρ₂ := ρ₂, μ₂ := μ₂, g := 0, preLie₂ := P₂.preLie }
  change IsPrePoissonMatchedPair P₁ P₂ l₁ r₁ ρ₁ μ₁ l₂ r₂ ρ₂ μ₂ ↔
    IsPrePoissonExtendingStruct P₁ Ω₀
  rw [isPrePoissonExtendingStruct_iff]
  unfold PrePoissonExtendingConditions
  simp only [Ω₀, PrePoissonAlgebra.mul_def, PrePoissonExtendingDatum.toZinbiel_mk,
    PrePoissonExtendingDatum.toPreLie_mk]
  rw [← isZinbielExtendingStruct_iff, ← isPreLieExtendingStruct_iff P₁.preLie_leftSymm,
    ← isZinbielMatchedPair_iff_extendingStruct P₁.zinbiel P₂.zinbiel,
    ← isPreLieMatchedPair_iff_extendingStruct P₁.preLie P₁.preLie_leftSymm P₂.preLie]
  unfold IsPrePoissonMatchedPair PrePoissonCrossCommConditions PrePoissonCrossTotalConditions
    IsPrePoissonRep
  dsimp only [Ω₀]
  simp only [LinearMap.zero_apply, map_zero, add_zero, zero_add, sub_zero, sub_self,
    PrePoissonAlgebra.bracket_apply, PrePoissonAlgebra.star_apply, PrePoissonAlgebra.mul_def]
  constructor
  · rintro ⟨⟨_, _, h11, h12, h13, h14, h15⟩, ⟨_, _, h21, h22, h23, h24, h25⟩,
      hz, hpl, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩
    refine ⟨hz, hpl,
      ⟨fun a b x ↦ DFunLike.congr_fun (h11 a b) x, fun a b x ↦ ?_, fun a b x ↦ ?_,
       p10, p9, fun a x y ↦ by rw [p8 a x y]; abel, fun a b x ↦ by rw [p3 a b x]; abel, p4, p5,
       fun a x y ↦ ?_, fun a x y ↦ ?_, fun a x y ↦ ?_, fun _ _ _ ↦ trivial,
       fun x y z ↦ by simpa [commBracket_apply] using P₂.comm_zinbiel' x y z⟩,
      ⟨fun a b x ↦ DFunLike.congr_fun (h12 a b) x, fun a b x ↦ ?_,
       fun a x y ↦ by rw [add_comm (l₁ a x), add_comm (r₂ x a), p12 a x y]; abel,
       p11, p6, p7, fun a x y ↦ ?_, fun a x y ↦ ?_, fun _ _ _ ↦ trivial,
       fun x y z ↦ by
         have ht := P₂.total_preLie' x y z
         rwa [zinbiel_totalMul_eq_add_flip] at ht⟩⟩
    · have hr := sub_eq_zero.mpr (DFunLike.congr_fun (h15 b a) x)
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)
    · have hr := neg_eq_zero.mpr (sub_eq_zero.mpr (DFunLike.congr_fun (h13 b a) x))
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)
    · have hr := neg_eq_zero.mpr (sub_eq_zero.mpr (DFunLike.congr_fun (h23 y x) a))
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)
    · have hr := sub_eq_zero.mpr (DFunLike.congr_fun (h25 y x) a)
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)
    · have hr := sub_eq_zero.mpr (DFunLike.congr_fun (h21 x y) a)
      simp only [LinearMap.sub_apply, mul_apply_eq_comp] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)
    · have hr := sub_eq_zero.mpr (DFunLike.congr_fun (h14 b a) x)
      simp only [LinearMap.add_apply, mul_apply_eq_comp, map_add] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)
    · have hr := sub_eq_zero.mpr (DFunLike.congr_fun (h24 y x) a)
      simp only [LinearMap.add_apply, mul_apply_eq_comp, map_add] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)
    · have hr := sub_eq_zero.mpr (DFunLike.congr_fun (h22 x y) a)
      simp only [LinearMap.add_apply, mul_apply_eq_comp] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)
  · rintro ⟨hz, hpl,
      ⟨a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, _, _⟩,
      ⟨a56, a57, a58, a59, a60, a61, a62, a63, _, _⟩⟩
    refine ⟨⟨hz.1, hpl.2.1, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_,
      fun a b ↦ ?_, fun a b ↦ ?_⟩,
      ⟨hz.2.1, hpl.2.2.1, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
       fun x y ↦ ?_, fun x y ↦ ?_⟩,
      hz, hpl,
      fun a b x ↦ by rw [a48 a b x]; abel, a49, a50, a60, a61,
      fun a x y ↦ by rw [a47 a x y]; abel, a46, a45, a59,
      fun a x y ↦ by rw [add_comm (r₁ a x), add_comm (l₂ x a), a58 a x y]; abel⟩
    · ext x; exact a42 a b x
    · ext x; exact a56 a b x
    · ext x; have hr := neg_eq_zero.mpr (sub_eq_zero.mpr (a44 b a x))
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)
    · ext x; have hr := sub_eq_zero.mpr (a57 b a x)
      simp only [LinearMap.add_apply, mul_apply_eq_comp, map_add] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)
    · ext x; have hr := sub_eq_zero.mpr (a43 b a x)
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)
    · ext a; exact a53 a x y
    · ext a; exact a63 a x y
    · ext a; have hr := neg_eq_zero.mpr (sub_eq_zero.mpr (a51 a y x))
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)
    · ext a; have hr := sub_eq_zero.mpr (a62 a y x)
      simp only [LinearMap.add_apply, mul_apply_eq_comp, map_add] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)
    · ext a; have hr := sub_eq_zero.mpr (a52 a y x)
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at hr ⊢
      exact sub_eq_zero.mp ((by abel : _ = _).trans hr)

end PrePoissonExtending

/-! ### 4. Counterexamples to Literal Printed Index Slips -/

section Counterexamples

variable {k : Type*} [Field k]

/-- The literal printed version of Eq. `\label{za4}` (`x *_2 (r_1(a)y) + r_1(r_2(y)a)x =
r_1(a)(y *_2 x) + r_1(a)(x *_2 y)`) with `r_2(y)a` in place of `l_2(y)a`. -/
def LiteralZinbielZa4 {A V : Type*} [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]
    (Ω : ZinbielExtendingDatum k A V) : Prop :=
  ∀ (a : A) (x y : V), Ω.mul₂ x (Ω.r₁ a y) + Ω.r₁ (Ω.r₂ y a) x =
    Ω.r₁ a (Ω.mul₂ y x) + Ω.r₁ a (Ω.mul₂ x y)

/-- Over every field `k`, there exists a Zinbiel extending datum `Ω` on `(k × k, 0)` through
`k × k` satisfying `IsZinbielRep 0 Ω.l₁ Ω.r₁`, `\label{za2}`–`\label{za3}`, `LiteralZinbielZa4 Ω`,
and `\label{za5}`–`\label{za12}`, while `A ♮ V` fails to be a Zinbiel algebra. -/
theorem counterexample_literal_zinbiel_za4 :
    ∃ Ω : ZinbielExtendingDatum k (k × k) (k × k),
      IsZinbielRep (0 : ZinbielAlgebra k (k × k)) Ω.l₁ Ω.r₁ ∧
      LiteralZinbielZa4 Ω ∧
      (∀ (a : k × k) (x y : k × k), Ω.l₁ a (Ω.mul₂ x y) =
        Ω.mul₂ (Ω.l₁ a x) y + Ω.mul₂ (Ω.r₁ a x) y + Ω.l₁ (Ω.l₂ x a) y + Ω.l₁ (Ω.r₂ x a) y) ∧
      (∀ (a : k × k) (x y : k × k), Ω.mul₂ x (Ω.l₁ a y) + Ω.r₁ (Ω.r₂ y a) x =
        Ω.mul₂ (Ω.l₁ a x) y + Ω.mul₂ (Ω.r₁ a x) y + Ω.l₁ (Ω.l₂ x a) y + Ω.l₁ (Ω.r₂ x a) y) ∧
      (∀ (a b : k × k) (x : k × k), Ω.r₂ (Ω.l₁ b x) a = 0) ∧
      (∀ (a b : k × k) (x : k × k), Ω.r₂ (Ω.r₁ b x) a = Ω.l₂ (Ω.l₁ a x) b + Ω.l₂ (Ω.r₁ a x) b) ∧
      (∀ (a b : k × k) (x : k × k), Ω.l₂ x 0 = Ω.l₂ (Ω.l₁ a x) b + Ω.l₂ (Ω.r₁ a x) b) ∧
      (∀ (a : k × k) (x y : k × k), Ω.l₂ x (Ω.l₂ y a) = 0) ∧
      Ω.r₂ = 0 ∧ Ω.f = 0 ∧ Ω.mul₂ = 0 ∧
      ¬ IsZinbielExtendingStruct (0 : ZinbielAlgebra k (k × k)) Ω := by
  let r₁ : (k × k) →ₗ[k] Module.End k (k × k) :=
    LinearMap.mk₂ k (fun a v : k × k ↦ (a.1 * v.2, 0))
      (fun a₁ a₂ v ↦ by ext <;> simp [add_mul])
      (fun c a v ↦ by ext <;> simp [mul_assoc])
      (fun a v₁ v₂ ↦ by ext <;> simp [mul_add])
      (fun c a v ↦ by ext <;> simp [mul_left_comm])
  let l₂ : (k × k) →ₗ[k] Module.End k (k × k) :=
    LinearMap.mk₂ k (fun v a : k × k ↦ (v.2 * a.2, 0))
      (fun v₁ v₂ a ↦ by ext <;> simp [add_mul])
      (fun c v a ↦ by ext <;> simp [mul_assoc])
      (fun v a₁ a₂ ↦ by ext <;> simp [mul_add])
      (fun c v a ↦ by ext <;> simp [mul_left_comm])
  refine ⟨{ l₁ := 0, r₁ := r₁, l₂ := l₂, r₂ := 0, f := 0, mul₂ := 0 },
    ⟨fun _ _ ↦ ⟨by apply LinearMap.ext; intro v; apply Prod.ext <;> simp [zinbielMul_apply],
       by apply LinearMap.ext; intro v; apply Prod.ext <;> simp [zinbielMul_apply]⟩,
     fun x y ↦ ⟨by apply LinearMap.ext; intro v; apply Prod.ext <;> simp [r₁, zinbielMul_apply],
       by apply LinearMap.ext; intro v; apply Prod.ext <;>
            simp [r₁, mul_apply_eq_comp, zinbielMul_apply]⟩⟩,
    fun _ _ _ ↦ by apply Prod.ext <;> simp,
    fun _ _ _ ↦ by apply Prod.ext <;> simp,
    fun _ _ _ ↦ by apply Prod.ext <;> simp,
    fun _ _ _ ↦ by apply Prod.ext <;> simp,
    fun _ _ _ ↦ by apply Prod.ext <;> simp [r₁, l₂],
    fun _ _ _ ↦ by apply Prod.ext <;> simp [r₁, l₂],
    fun _ _ _ ↦ by apply Prod.ext <;> simp [l₂],
    rfl, rfl, rfl, fun h ↦ ?_⟩
  have hbad := h (0, (0, 1)) (0, (0, 1)) ((0, 1), 0)
  have h1 : (zinbielUnifiedMul (0 : ZinbielAlgebra k (k × k))
      { l₁ := 0, r₁ := r₁, l₂ := l₂, r₂ := 0, f := 0, mul₂ := 0 }
      (0, (0, 1))
      (zinbielUnifiedMul (0 : ZinbielAlgebra k (k × k))
        { l₁ := 0, r₁ := r₁, l₂ := l₂, r₂ := 0, f := 0, mul₂ := 0 }
        (0, (0, 1)) ((0, 1), 0))).2.1 = 1 := by
    simp [r₁, l₂]
  have h2 : (zinbielUnifiedMul (0 : ZinbielAlgebra k (k × k))
      { l₁ := 0, r₁ := r₁, l₂ := l₂, r₂ := 0, f := 0, mul₂ := 0 }
      (zinbielUnifiedMul (0 : ZinbielAlgebra k (k × k))
        { l₁ := 0, r₁ := r₁, l₂ := l₂, r₂ := 0, f := 0, mul₂ := 0 }
        (0, (0, 1)) (0, (0, 1))) ((0, 1), 0) +
      zinbielUnifiedMul (0 : ZinbielAlgebra k (k × k))
        { l₁ := 0, r₁ := r₁, l₂ := l₂, r₂ := 0, f := 0, mul₂ := 0 }
        (zinbielUnifiedMul (0 : ZinbielAlgebra k (k × k))
          { l₁ := 0, r₁ := r₁, l₂ := l₂, r₂ := 0, f := 0, mul₂ := 0 }
          (0, (0, 1)) (0, (0, 1))) ((0, 1), 0)).2.1 = 0 := by
    simp [r₁, l₂]
  exact one_ne_zero (h1.symm.trans ((congrArg (fun p ↦ p.2.1) hbad).trans h2))

/-- Over every field `k`, there exists a genuine pre-Poisson extending structure `Ω` of
`(k × k, 0)` through `k × k` violating the literal printed Eq. `\label{a64}` (where `f(y, z)` was
printed in place of `f(y, x)`). -/
theorem counterexample_literal_prePoisson_a53_a54_a55_a64 :
    ∃ Ω : PrePoissonExtendingDatum k (k × k) (k × k),
      IsPrePoissonExtendingStruct (0 : PrePoissonAlgebra k (k × k)) Ω ∧
      ¬ (∀ x y z : k × k,
        Ω.μ₂ z (Ω.f x y + Ω.f y z) + Ω.g (Ω.mul₂ x y + Ω.mul₂ y x) z =
          Ω.l₂ x (Ω.g y z) + Ω.l₂ y (Ω.g x z) +
            Ω.f x (Ω.preLie₂ y z) + Ω.f y (Ω.preLie₂ x z)) := by
  let f : (k × k) →ₗ[k] (k × k) →ₗ[k] (k × k) :=
    LinearMap.mk₂ k (fun x y : k × k ↦ (0, x.1 * y.2 - x.2 * y.1))
      (fun x₁ x₂ y ↦ by ext <;> simp; ring)
      (fun c x y ↦ by ext <;> simp; ring)
      (fun x y₁ y₂ ↦ by ext <;> simp; ring)
      (fun c x y ↦ by ext <;> simp; ring)
  let μ₂ : (k × k) →ₗ[k] Module.End k (k × k) :=
    LinearMap.mk₂ k (fun z a : k × k ↦ (z.1 * a.2, 0))
      (fun z₁ z₂ a ↦ by ext <;> simp [add_mul])
      (fun c z a ↦ by ext <;> simp [mul_assoc])
      (fun z a₁ a₂ ↦ by ext <;> simp [mul_add])
      (fun c z a ↦ by ext <;> simp [mul_left_comm])
  let Ω : PrePoissonExtendingDatum k (k × k) (k × k) :=
    { l₁ := 0, r₁ := 0, l₂ := 0, r₂ := 0, f := f, mul₂ := 0,
      ρ₁ := 0, μ₁ := 0, ρ₂ := 0, μ₂ := μ₂, g := 0, preLie₂ := 0 }
  refine ⟨Ω, ?_, fun hlit ↦ ?_⟩
  · rw [isPrePoissonExtendingStruct_iff]
    refine ⟨⟨⟨fun _ _ ↦ ⟨by apply LinearMap.ext; intro v; apply Prod.ext <;>
                simp [Ω, zinbielMul_apply],
              by apply LinearMap.ext; intro v; apply Prod.ext <;> simp [Ω, zinbielMul_apply]⟩,
            fun _ _ ↦ ⟨by apply LinearMap.ext; intro v; apply Prod.ext <;>
                simp [Ω, zinbielMul_apply],
              by apply LinearMap.ext; intro v; apply Prod.ext <;> simp [Ω, zinbielMul_apply]⟩⟩,
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω, f],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω, f],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω, f],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω]⟩,
      ⟨⟨fun _ _ ↦ by apply LinearMap.ext; intro v; apply Prod.ext <;> simp [Ω],
        fun _ _ ↦ by apply LinearMap.ext; intro v; apply Prod.ext <;> simp [Ω]⟩,
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun a x y ↦ by apply Prod.ext <;> simp [Ω, μ₂],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω]⟩,
      ⟨fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω, f],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω, f],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω, f],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω]⟩,
      ⟨fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω, f],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω, f],
        fun x y z ↦ by
          have hf0 : f x y + f y x = 0 := by apply Prod.ext <;> simp [f]; ring
          apply Prod.ext <;> simp [Ω, hf0],
        fun _ _ _ ↦ by apply Prod.ext <;> simp [Ω]⟩⟩
  · have hbad := congrArg Prod.fst (hlit (0, 0) (1, 0) (1, 1))
    simp [Ω, f, μ₂] at hbad

end Counterexamples

end Papers.arxiv_2504_15092
