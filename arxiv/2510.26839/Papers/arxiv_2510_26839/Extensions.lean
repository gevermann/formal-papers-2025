module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chan, "Internalizing Extensions in
   Lattices of Type Theories", arXiv:2510.26839, https://arxiv.org/abs/2510.26839. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Basic
public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Cslib.Logics.Propositional.NaturalDeduction.Lemmas
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Heyting.Basic

import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.TFAE

/-!
# Proof Assistant Extensions, Classical Principles, and Type-Theoretic Inconsistencies

This module formalizes the mathematical principles, worked examples, equivalences, and
inconsistency results surveyed in Section 2 (`\label{sec:extensions}`, `main.tex:145-565`) of
Jonathan Chan, *"Internalizing Extensions in Lattices of Type Theories"* (`arXiv:2510.26839`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2510_26839.BoundedNat`: bounded natural numbers (`main.tex:215-221`).
* `Papers.arxiv_2510_26839.GroupoidUIP`, `Papers.arxiv_2510_26839.GroupoidAxiomK`:
  UIP and Axiom K formulated over a `CategoryTheory.Groupoid` semantic model (`main.tex:258-285`).
* `Papers.arxiv_2510_26839.HasExcludedMiddle`, `Papers.arxiv_2510_26839.HasDoubleNegElim`,
  `Papers.arxiv_2510_26839.HasPeirceLaw`: classical axioms over a `HeytingAlgebra`
  (`main.tex:397-405`).
* `Papers.arxiv_2510_26839.ImpredicativePropUniverse`: a non-proof-irrelevant impredicative
  universe of propositions used to formalize Berardi's paradox (`main.tex:444-449`) without
  relying on Lean's built-in `Prop` proof irrelevance.

## Main results

* `Papers.arxiv_2510_26839.doubleNeg_self`, `Papers.arxiv_2510_26839.eqBoundedNat`,
  `Papers.arxiv_2510_26839.true_ne_false_of_strongElim`,
  `Papers.arxiv_2510_26839.logicalRelation_functional`: Section 2.1–2.2 worked examples.
* `Papers.arxiv_2510_26839.groupoidAxiomK_iff_uip`, `Papers.arxiv_2510_26839.hedberg_groupoid`:
  equivalence of Axiom K and UIP, and Hedberg's theorem in a groupoid model (`main.tex:259-284`).
* `Papers.arxiv_2510_26839.propIrrel_of_propext`,
  `Papers.arxiv_2510_26839.core_propext_of_subsingleton`: extensionality implications
  (`main.tex:347, 356-358`).
* `Papers.arxiv_2510_26839.classical_principles_tfae`,
  `Papers.arxiv_2510_26839.nd_classical_systems_equiv`: equivalence of excluded middle, double
  negation elimination, and Peirce's law both algebraically (in any `HeytingAlgebra`) and
  proof-theoretically (via `Cslib.Logic.PL.NaturalDeduction`) (`main.tex:401-405`).
* `Papers.arxiv_2510_26839.coquand_strong_pair_inconsistent`,
  `Papers.arxiv_2510_26839.coquand_tree_inconsistent`,
  `Papers.arxiv_2510_26839.proofIrrel_bool_strongElim_inconsistent`,
  `Papers.arxiv_2510_26839.berardi_proof_irrelevance`,
  `Papers.arxiv_2510_26839.berardi_strongElim_inconsistent`,
  `Papers.arxiv_2510_26839.coreType_not_uip`: all four Section 2.3 inconsistencies
  (`main.tex:431-460`).
-/

public section

namespace Papers.arxiv_2510_26839

open CategoryTheory

/-! ### Section 2.1: Built-in features (`main.tex:153-317`) -/

/-- Double-negation introduction over impredicative `Prop` (`main.tex:176`). -/
theorem doubleNeg : ∀ (P : Prop), P → ¬ ¬ P :=
  fun _ hp hnp ↦ hnp hp

/-- Self-application of `doubleNeg` using impredicativity of `Prop` (`main.tex:178`). -/
theorem doubleNeg_self : ¬ ¬ (∀ (P : Prop), P → ¬ ¬ P) :=
  doubleNeg (∀ (P : Prop), P → ¬ ¬ P) doubleNeg

/-- Predicative universal quantification over `Type u` lives in `Type (u + 1)` (`main.tex:182`). -/
def predicativeDoubleNeg.{u} : Type (u + 1) :=
  ∀ (A : Type u), A → (A → PEmpty.{u + 1}) → PEmpty.{u + 1}

/-- Surjectivity predicate on `ℕ → ℕ` using a large inductive existential in `Prop`
(`main.tex:194-196`). -/
def isSurjNat (f : ℕ → ℕ) : Prop :=
  ∀ y : ℕ, ∃ x : ℕ, f x = y

/-- `isSurjNat` agrees with `Function.Surjective` (`main.tex:194-196`). -/
theorem isSurjNat_iff_surjective (f : ℕ → ℕ) :
    isSurjNat f ↔ Function.Surjective f := by
  rfl

/-- Bounded natural numbers `BNat m` storing a natural number `val ≤ m` (`main.tex:217-220`). -/
@[ext]
structure BoundedNat (m : ℕ) where
  /-- The underlying natural number (`getNat` in `main.tex:219`). -/
  val : ℕ
  /-- The proof that `val ≤ m`. -/
  le_bound : val ≤ m

/-- Constructor `bNat` for `BoundedNat` (`main.tex:218`). -/
def bNat (n m : ℕ) (p : n ≤ m) : BoundedNat m :=
  ⟨n, p⟩

/-- Projection `getNat` of `BoundedNat` (`main.tex:219-220`). -/
def getNat (m : ℕ) (b : BoundedNat m) : ℕ :=
  b.val

@[simp]
theorem getNat_bNat (n m : ℕ) (p : n ≤ m) : getNat m (bNat n m p) = n := by
  rfl

/-- Two bounded naturals are equal whenever their underlying naturals are equal, using
definitional proof irrelevance of `n ≤ m` (`main.tex:227-256`). -/
theorem eqBoundedNat (m : ℕ) (b₁ b₂ : BoundedNat m)
    (h : getNat m b₁ = getNat m b₂) : b₁ = b₂ :=
  BoundedNat.ext h

/-- Uniqueness of identity proofs (UIP) in a `Groupoid` semantic model (`main.tex:258-261`):
every hom-type `a ⟶ b` is a subsingleton. -/
def GroupoidUIP (C : Type*) [Groupoid C] : Prop :=
  ∀ {a b : C} (p q : a ⟶ b), p = q

/-- Characterization of `GroupoidUIP` for downstream callers. -/
theorem groupoidUIP_iff (C : Type*) [Groupoid C] :
    GroupoidUIP C ↔ ∀ {a b : C} (p q : a ⟶ b), p = q := by
  rfl

/-- Axiom K in a `Groupoid` semantic model (`main.tex:262-269`): any predicate on endomorphisms
`a ⟶ a` holding at `𝟙 a` holds for all `p : a ⟶ a`. -/
def GroupoidAxiomK (C : Type*) [Groupoid C] : Prop :=
  ∀ (a : C) (P : (a ⟶ a) → Prop), P (𝟙 a) → ∀ (p : a ⟶ a), P p

/-- In any groupoid model, Axiom K is equivalent to UIP (`main.tex:259-273`). -/
theorem groupoidAxiomK_iff_uip (C : Type*) [Groupoid C] :
    GroupoidAxiomK C ↔ GroupoidUIP C := by
  constructor
  · intro hK a b p q
    have hloop : p ≫ Groupoid.inv q = 𝟙 a :=
      hK a (fun r ↦ r = 𝟙 a) rfl (p ≫ Groupoid.inv q)
    calc
      p = p ≫ (Groupoid.inv q ≫ q) := by simp
      _ = (p ≫ Groupoid.inv q) ≫ q := by rw [Category.assoc]
      _ = 𝟙 a ≫ q := by rw [hloop]
      _ = q := Category.id_comp q
  · intro hUIP a P hrefl p
    have hp : p = 𝟙 a := hUIP p (𝟙 a)
    exact hp ▸ hrefl

/-- Hedberg's theorem in a groupoid model (`main.tex:281-284`): if every hom-set admits a
transport-compatible constant endofunction `f` (such as the canonical selector built from
decidable equality in MLTT), then the groupoid satisfies UIP. -/
theorem hedberg_groupoid (C : Type*) [Groupoid C]
    (f : ∀ {a b : C}, (a ⟶ b) → (a ⟶ b))
    (hconst : ∀ {a b : C} (p q : a ⟶ b), f p = f q)
    (hnat : ∀ {a b : C} (p : a ⟶ b), f p = f (𝟙 a) ≫ p) :
    GroupoidUIP C := by
  intro a b p q
  have h1 : f (𝟙 a) ≫ p = f (𝟙 a) ≫ q := by
    rw [← hnat p, ← hnat q, hconst p q]
  calc
    p = (Groupoid.inv (f (𝟙 a)) ≫ f (𝟙 a)) ≫ p := by simp
    _ = Groupoid.inv (f (𝟙 a)) ≫ (f (𝟙 a) ≫ p) := Category.assoc _ _ _
    _ = Groupoid.inv (f (𝟙 a)) ≫ (f (𝟙 a) ≫ q) := by rw [h1]
    _ = (Groupoid.inv (f (𝟙 a)) ≫ f (𝟙 a)) ≫ q := (Category.assoc _ _ _).symm
    _ = q := by simp

/-- Strong-elimination lift of `Bool` into `Prop` (`main.tex:302-303`). -/
def liftBool (b : Bool) : Prop :=
  if b then True else False

@[simp]
theorem liftBool_true : liftBool true = True := by
  rfl

@[simp]
theorem liftBool_false : liftBool false = False := by
  rfl

/-- Discriminating `true` and `false` by rewriting `True.intro` along `congrArg liftBool`
(`main.tex:315-316`). -/
theorem true_ne_false_of_strongElim (e : true = false) : False :=
  Eq.mp (congrArg liftBool e) True.intro

/-! ### Section 2.2: Extensionality and classical principles (`main.tex:319-423`) -/

/-- Propositional extensionality implies propositional proof irrelevance in any universe
`(U, El)` containing a subsingleton truth object `top` (`main.tex:347`). -/
theorem propIrrel_of_propext {U : Type*} (El : U → Type*) (top : U)
    (htop_ne : Nonempty (El top)) (htop_sub : Subsingleton (El top))
    (hpropext : ∀ A B : U, (El A → El B) → (El B → El A) → A = B) :
    ∀ A : U, Subsingleton (El A) := by
  intro A
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨t⟩ := htop_ne
  have hEq : A = top := hpropext A top (fun _ ↦ t) (fun _ ↦ p)
  subst hEq
  exact htop_sub.elim p q

/-- Sharpness witness for `propIrrel_of_propext`: dropping `hpropext` allows non-subsingleton
types in `Type` (`U = Type`, `El = id`, `top = PUnit`). -/
theorem propIrrel_sharpness_witness :
    Nonempty PUnit ∧ Subsingleton PUnit ∧ ¬ Subsingleton Bool :=
  ⟨⟨PUnit.unit⟩, inferInstance, fun h ↦ true_ne_false_of_strongElim (h.elim true false)⟩

/-- Univalence together with proof irrelevance implies propositional extensionality in
`Core (Type u)` (`main.tex:356-358`): bi-implicating subsingletons are isomorphic in
`Core (Type u)`. -/
def core_propext_of_subsingleton.{u} {A B : Core (Type u)}
    (hA : Subsingleton A.of) (hB : Subsingleton B.of)
    (hAB : A.of → B.of) (hBA : B.of → A.of) : A ⟶ B :=
  ⟨Equiv.toIso
    { toFun := hAB
      invFun := hBA
      left_inv := fun x ↦ hA.elim _ x
      right_inv := fun y ↦ hB.elim _ y }⟩

/-- Logical relation functionality via `propext` and `funext` (`main.tex:367-386`): if a
relation `R : Ty → (Tm → Prop) → Prop` associates only pointwise-equivalent predicates to the
same type, then `R` is functional. -/
theorem logicalRelation_functional {Ty Tm : Type*} (R : Ty → (Tm → Prop) → Prop)
    (hequiv : ∀ (A : Ty) (P Q : Tm → Prop), R A P → R A Q → ∀ a : Tm, P a ↔ Q a)
    (A : Ty) (P Q : Tm → Prop) (hP : R A P) (hQ : R A Q) : P = Q :=
  funext fun a ↦ propext (hequiv A P Q hP hQ a)

/-- Law of Excluded Middle in a `HeytingAlgebra` (`main.tex:399-400`). -/
def HasExcludedMiddle (α : Type*) [HeytingAlgebra α] : Prop :=
  ∀ a : α, a ⊔ aᶜ = ⊤

/-- Double Negation Elimination in a `HeytingAlgebra` (`main.tex:402-403`). -/
def HasDoubleNegElim (α : Type*) [HeytingAlgebra α] : Prop :=
  ∀ a : α, aᶜᶜ ≤ a

/-- Peirce's Law in a `HeytingAlgebra` (`main.tex:404-405`). -/
def HasPeirceLaw (α : Type*) [HeytingAlgebra α] : Prop :=
  ∀ a b : α, ((a ⇨ b) ⇨ a) ≤ a

/-- In any `HeytingAlgebra`, Excluded Middle, Double Negation Elimination, and Peirce's Law
are pairwise equivalent (`main.tex:401-405`). -/
theorem classical_principles_tfae (α : Type*) [HeytingAlgebra α] :
    List.TFAE [HasExcludedMiddle α, HasDoubleNegElim α, HasPeirceLaw α] := by
  tfae_have 1 → 3 := by
    intro hEM a b
    have htop : (a ⊔ aᶜ) ⊓ ((a ⇨ b) ⇨ a) ≤ a := by
      rw [inf_sup_right]
      refine sup_le inf_le_left ?_
      calc
        aᶜ ⊓ ((a ⇨ b) ⇨ a) ≤ (a ⇨ b) ⊓ ((a ⇨ b) ⇨ a) :=
          inf_le_inf_right _ compl_le_himp
        _ ≤ a := inf_himp_le
    simpa [hEM a] using htop
  tfae_have 3 → 2 := by
    intro hPeirce a
    calc
      aᶜᶜ = (a ⇨ ⊥) ⇨ ⊥ := by rw [himp_bot, himp_bot]
      _ ≤ (a ⇨ ⊥) ⇨ a := himp_le_himp_left bot_le
      _ ≤ a := hPeirce a ⊥
  tfae_have 2 → 1 := by
    intro hDNE a
    refine top_le_iff.mp ?_
    have hbot : (a ⊔ aᶜ)ᶜ = ⊥ := by
      rw [compl_sup, inf_compl_self]
    calc
      ⊤ = (⊥ : α)ᶜ := compl_bot.symm
      _ = (a ⊔ aᶜ)ᶜᶜ := by rw [hbot]
      _ ≤ a ⊔ aᶜ := hDNE (a ⊔ aᶜ)
  tfae_finish

/-- Non-degenerate witnesses for `classical_principles_tfae`: `Bool` satisfies all three
classical principles, while the 3-element Heyting chain `Fin 3` satisfies none of them. -/
theorem classical_principles_witnesses :
    HasExcludedMiddle Bool ∧
    ¬ @HasExcludedMiddle (Fin 3)
      (LinearOrder.toBiheytingAlgebra (α := Fin 3)).toHeytingAlgebra := by
  refine ⟨fun b ↦ by cases b <;> rfl, ?_⟩
  let instH : HeytingAlgebra (Fin 3) :=
    (LinearOrder.toBiheytingAlgebra (α := Fin 3)).toHeytingAlgebra
  intro hEM
  have h1 : (1 : Fin 3) ⊔ (1 : Fin 3)ᶜ = ⊤ := hEM 1
  have hc : (1 : Fin 3)ᶜ = (0 : Fin 3) := by
    rw [← himp_bot]
    have hle : (1 : Fin 3) ⇨ (0 : Fin 3) ≤ (0 : Fin 3) := by
      by_contra hlt
      have hpos : (1 : Fin 3) ≤ (1 : Fin 3) ⇨ (0 : Fin 3) := by omega
      have hinf : (1 : Fin 3) ⊓ (1 : Fin 3) ≤ (0 : Fin 3) := le_himp_iff.mp hpos
      simp at hinf
    exact le_antisymm hle bot_le
  have htop : (⊤ : Fin 3) = (2 : Fin 3) := rfl
  rw [hc, htop] at h1
  have hsup : (1 : Fin 3) ⊔ (0 : Fin 3) = (1 : Fin 3) := by decide
  rw [hsup] at h1
  exact (by decide : (1 : Fin 3) ≠ (2 : Fin 3)) h1

/-- Proof-theoretic equivalence of `LEM`, `CPL` (DNE), and `Peirce` in propositional natural
deduction using `Cslib.Logic.PL.NaturalDeduction` (`main.tex:401-405`). -/
theorem nd_classical_systems_equiv {Atom : Type*} [DecidableEq Atom]
    (A : Cslib.Logic.PL.Proposition Atom) :
    (Cslib.Logic.InferenceSystem.DerivableIn
        (Cslib.Logic.PL.NaturalDeduction.ND₁ (Cslib.Logic.PL.LEM Atom)) A ↔
      Cslib.Logic.InferenceSystem.DerivableIn
        (Cslib.Logic.PL.NaturalDeduction.ND₁ (Cslib.Logic.PL.CPL Atom)) A) ∧
    (Cslib.Logic.InferenceSystem.DerivableIn
        (Cslib.Logic.PL.NaturalDeduction.ND₁ (Cslib.Logic.PL.CPL Atom)) A ↔
      Cslib.Logic.InferenceSystem.DerivableIn
        (Cslib.Logic.PL.NaturalDeduction.ND₁ (Cslib.Logic.PL.Peirce Atom)) A) := by
  open Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction in
  have hder : ∀ {T₁ T₂ : Set (Proposition Atom)},
      (∀ B ∈ T₁, DerivableIn (ND₁ T₂) B) →
      DerivableIn (ND₁ T₁) A → DerivableIn (ND₁ T₂) A := by
    intro T₁ T₂ hsub hA
    rw [derivableIn_nd₁_iff_exists] at hA
    obtain ⟨Γ, hΓ, hΓsub⟩ := hA
    rw [derivableIn_nd₁_iff_derivableIn_nd_empty]
    have hΓ' : DerivableIn (ND T₂) ((∅ ∪ Γ) ⊢ A) := by
      simpa using derivableIn_weaken_ax hΓ (T' := T₂) (fun _ h ↦ False.elim h)
    refine derivableIn_cut_away (Γ := ∅) (Γ' := Γ) ?_ hΓ'
    intro B hB
    rw [← derivableIn_nd₁_iff_derivableIn_nd_empty]
    exact hsub B (hΓsub hB)
  have hLEM_in_CPL : ∀ B ∈ LEM Atom, DerivableIn (ND₁ (CPL Atom)) B := by
    rintro B ⟨C, rfl⟩
    exact DerivableIn.fromDerivation (lem C)
  have hCPL_in_LEM : ∀ B ∈ CPL Atom, DerivableIn (ND₁ (LEM Atom)) B := by
    rintro B ⟨C, rfl⟩
    exact derivableIn_dne C
  have hCPL_in_Peirce : ∀ B ∈ CPL Atom, DerivableIn (ND₁ (Peirce Atom)) B := by
    rintro B ⟨C, rfl⟩
    exact derivableIn_dne C
  have hPeirce_in_CPL : ∀ B ∈ Peirce Atom, DerivableIn (ND₁ (CPL Atom)) B := by
    rintro B ⟨C, D, rfl⟩
    exact DerivableIn.fromDerivation (Cslib.Logic.PL.NaturalDeduction.peirce C D)
  exact ⟨⟨hder hLEM_in_CPL, hder hCPL_in_LEM⟩, ⟨hder hCPL_in_Peirce, hder hPeirce_in_CPL⟩⟩

/-! ### Section 2.3: Extensions and inconsistencies (`main.tex:424-460`) -/

/-- Coquand's impredicative strong dependent pair paradox (`main.tex:433-434`): no type
`U : Type u` can simultaneously package a large pair `(X : Type u, f : X → U)` with strong
first and second projections. -/
theorem coquand_strong_pair_inconsistent.{u} (U : Type u)
    (mk : (X : Type u) → (X → U) → U)
    (fst : U → Type u)
    (snd : (u : U) → fst u → U)
    (hfst : ∀ (X : Type u) (f : X → U), fst (mk X f) = X)
    (hsnd : ∀ (X : Type u) (f : X → U) (x : X),
      snd (mk X f) (cast (hfst X f).symm x) = f x) : False := by
  let sub : U → U → Prop := fun y x ↦ ∃ a : fst y, snd y a = x
  have hsub_mk : ∀ (X : Type u) (f : X → U) (x : U),
      sub (mk X f) x ↔ ∃ a : X, f a = x := by
    intro X f x
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨cast (hfst X f) a, ?_⟩
      have hcast : cast (hfst X f).symm (cast (hfst X f) a) = a := by
        simp [cast_cast]
      rw [← hsnd X f (cast (hfst X f) a), hcast, ha]
    · rintro ⟨a, ha⟩
      exact ⟨cast (hfst X f).symm a, by rw [hsnd, ha]⟩
  let T : Type u := { u : U // ¬ sub u u }
  let r : U := mk T Subtype.val
  have hrr : sub r r ↔ ¬ sub r r := by
    refine (hsub_mk T Subtype.val r).trans ?_
    constructor
    · rintro ⟨⟨u, hu⟩, hEq⟩
      exact hEq ▸ hu
    · intro hnr
      exact ⟨⟨r, hnr⟩, rfl⟩
  exact (fun h ↦ hrr.mp h h) (hrr.mpr fun h ↦ hrr.mp h h)

/-- Coquand's tree paradox (`main.tex:435-437`): no type `U : Type u` admits both a large
constructor `mk : (X : Type u) → (X → U) → U` and a strong eliminator into `Type u` (here
instantiated at `C = U → Prop`, with no assumption of proof irrelevance on `U`). -/
theorem coquand_tree_inconsistent.{u} (U : Type u)
    (mk : (X : Type u) → (X → U) → U)
    (elim : (C : Type u) → ((X : Type u) → (X → U) → C) → U → C)
    (helim : ∀ (C : Type u) (step : (X : Type u) → (X → U) → C)
      (X : Type u) (f : X → U), elim C step (mk X f) = step X f) : False := by
  let sub : U → U → Prop :=
    elim (U → Prop) (fun X f x ↦ ∃ a : X, f a = x)
  have hsub_mk : ∀ (X : Type u) (f : X → U) (x : U),
      sub (mk X f) x ↔ ∃ a : X, f a = x := by
    intro X f x
    have h := congrFun (helim (U → Prop) (fun X f x ↦ ∃ a : X, f a = x) X f) x
    exact iff_of_eq h
  let T : Type u := { u : U // ¬ sub u u }
  let r : U := mk T Subtype.val
  have hrr : sub r r ↔ ¬ sub r r := by
    refine (hsub_mk T Subtype.val r).trans ?_
    constructor
    · rintro ⟨⟨u, hu⟩, hEq⟩
      exact hEq ▸ hu
    · intro hnr
      exact ⟨⟨r, hnr⟩, rfl⟩
  exact (fun h ↦ hrr.mp h h) (hrr.mpr fun h ↦ hrr.mp h h)

/-- Sharpness witness for `coquand_tree_inconsistent`: dropping the strong eliminator leaves
a consistent inhabitant (`U = PUnit`). -/
theorem coquand_tree_without_elim_consistent :
    ∃ (U : Type) (_ : (X : Type) → (X → U) → U), Nonempty U :=
  ⟨PUnit, fun _ _ ↦ PUnit.unit, ⟨PUnit.unit⟩⟩

/-- Strong elimination of a proof-irrelevant boolean type is inconsistent (`main.tex:438-443`). -/
theorem proofIrrel_bool_strongElim_inconsistent.{u} (B : Type u) (t f : B)
    (hirrel : ∀ x y : B, x = y)
    (elim : (C : Type) → C → C → B → C)
    (helim_t : ∀ (C : Type) (a b : C), elim C a b t = a)
    (helim_f : ∀ (C : Type) (a b : C), elim C a b f = b) : False := by
  have htf : t = f := hirrel t f
  have hP : True = False := by
    calc
      True = elim Prop True False t := (helim_t Prop True False).symm
      _ = elim Prop True False f := congrArg (elim Prop True False) htf
      _ = False := helim_f Prop True False
  exact Eq.mp hP True.intro

/-- A retract of `A` into `B` (used in Berardi's construction, `main.tex:444-449`). -/
@[ext]
structure TypeRetract (A B : Type*) where
  /-- Inclusion map from `A` into `B`. -/
  toFun : A → B
  /-- Retraction map from `B` back to `A`. -/
  invFun : B → A
  /-- Left-inverse law `invFun (toFun x) = x`. -/
  left_inv : ∀ x : A, invFun (toFun x) = x

/-- A universe of propositions `(P, El)` in `Type u` (with no built-in proof irrelevance)
closed under impredicative quantification, function spaces, small retracts, internal equality,
and internal excluded middle (`main.tex:444-449`). -/
structure ImpredicativePropUniverse.{u} where
  /-- Codes for propositions in the impredicative universe. -/
  P : Type u
  /-- Decoding of each proposition code to its type of proofs (not assumed subsingleton). -/
  El : P → Type u
  /-- Impredicative universal quantification over `P`. -/
  pi : (P → P) → P
  /-- Decoding equivalence for `pi`. -/
  elPi : ∀ F : P → P, El (pi F) ≃ (∀ X : P, El (F X))
  /-- Internal implication / function space in `P`. -/
  arr : P → P → P
  /-- Decoding equivalence for `arr`. -/
  elArr : ∀ A B : P, El (arr A B) ≃ (El A → El B)
  /-- Internal retract code in `P`. -/
  ret : P → P → P
  /-- Decoding equivalence for `ret`. -/
  elRet : ∀ A B : P, El (ret A B) ≃ TypeRetract (El A) (El B)
  /-- Internal propositional equality code in `P`. -/
  eqP : ∀ {A : P}, El A → El A → P
  /-- Decoding equivalence for `eqP`. -/
  elEq : ∀ {A : P} (x y : El A), El (eqP x y) ≃ PLift (x = y)
  /-- Excluded middle eliminating into any proposition `R` in `P` (small elimination only). -/
  emElim : ∀ (Q R : P), (El Q → El R) → ((El Q → Empty) → El R) → El R
  /-- Consistency of `emElim` when `Q` is inhabited: it chooses a witness in `El Q`. -/
  emElim_of_inhabited : ∀ (Q R : P) (f : El Q → El R) (g : (El Q → Empty) → El R),
    Nonempty (El Q) → ∃ q : El Q, emElim Q R f g = f q
  /-- Consistency of `emElim` when `Q` is empty: it takes the negation branch. -/
  emElim_of_empty : ∀ (Q R : P) (f : El Q → El R) (g : (El Q → Empty) → El R)
    (hn : El Q → Empty), emElim Q R f g = g hn
  /-- Uniform witness selection for a proposition `Q` when eliminating into two targets:
  the underlying classical choice `Q ∨ ¬ Q` is independent of the branch continuations. -/
  emElim_coherent : ∀ (Q R₁ R₂ : P)
    (f₁ : El Q → El R₁) (g₁ : (El Q → Empty) → El R₁)
    (f₂ : El Q → El R₂) (g₂ : (El Q → Empty) → El R₂),
    Nonempty (El Q) → ∃ q : El Q, emElim Q R₁ f₁ g₁ = f₁ q ∧ emElim Q R₂ f₂ g₂ = f₂ q

/-- Non-degenerate inhabitant of `ImpredicativePropUniverse`: classical `Prop` (via `PLift`)
satisfies all axioms of `ImpredicativePropUniverse` (and is proof-irrelevant). -/
noncomputable def classicalPropUniverse : ImpredicativePropUniverse.{0} where
  P := Prop
  El := PLift
  pi F := ∀ X : Prop, F X
  elPi F :=
    { toFun := fun h X ↦ ⟨h.down X⟩
      invFun := fun h ↦ ⟨fun X ↦ (h X).down⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  arr A B := A → B
  elArr A B :=
    { toFun := fun h a ↦ ⟨h.down a.down⟩
      invFun := fun h ↦ ⟨fun a ↦ (h ⟨a⟩).down⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  ret A B := Nonempty (TypeRetract (PLift A) (PLift B))
  elRet A B :=
    { toFun := fun h ↦
        { toFun := fun a ↦ (Classical.choice h.down).toFun a
          invFun := fun b ↦ (Classical.choice h.down).invFun b
          left_inv := fun a ↦ Subsingleton.elim _ _ }
      invFun := fun r ↦ ⟨⟨r⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun r ↦ by
        ext a <;> exact Subsingleton.elim _ _ }
  eqP x y := x = y
  elEq _ _ := Equiv.refl _
  emElim Q R f g := by
    classical
    exact if h : Q then f ⟨h⟩ else g fun q ↦ False.elim (h q.down)
  emElim_of_inhabited Q R f g hne := by
    classical
    obtain ⟨⟨hq⟩⟩ := hne
    exact ⟨⟨hq⟩, by simp [hq]⟩
  emElim_of_empty Q R f g hn := by
    classical
    have hq : ¬ Q := fun h ↦ (hn ⟨h⟩).elim
    simp only [hq, ↓reduceDIte]
    exact congrArg g (funext fun q ↦ (hn q).elim)
  emElim_coherent Q R₁ R₂ f₁ g₁ f₂ g₂ hne := by
    classical
    obtain ⟨⟨hq⟩⟩ := hne
    exact ⟨⟨hq⟩, by simp [hq], by simp [hq]⟩

/-- Berardi's paradox (`main.tex:444-449`): in any impredicative proposition universe with
excluded middle, every proposition is proof-irrelevant (`∀ x y : El B, x = y`). -/
theorem berardi_proof_irrelevance.{u} (M : ImpredicativePropUniverse.{u})
    (B : M.P) (x y : M.El B) : x = y := by
  by_contra hxy
  -- Build Pow X := X → B and U := ∀ X : P, Pow X inside M.P
  let Pow : M.P → M.P := fun X ↦ M.arr X B
  let U : M.P := M.pi Pow
  -- Conditional retract map i : El (Pow U) → El U
  let iFun : M.El (Pow U) → M.El U := fun F ↦
    (M.elPi Pow).symm fun X ↦
      M.emElim (M.ret (Pow U) (Pow X)) (Pow X)
        (fun r ↦ (M.elRet (Pow U) (Pow X) r).toFun F)
        (fun _ ↦ (M.elArr X B).symm fun _ ↦ y)
  -- Matching projection j : El U → El (Pow U) using the coherent EM choice on ret (Pow U) (Pow U)
  let jFun : M.El U → M.El (Pow U) := fun u ↦
    M.emElim (M.ret (Pow U) (Pow U)) (Pow U)
      (fun r ↦ (M.elRet (Pow U) (Pow U) r).invFun ((M.elPi Pow u) U))
      (fun _ ↦ (M.elArr U B).symm fun _ ↦ y)
  -- Verify jFun (iFun F) = F using identity retract witness and emElim_coherent
  have hidRet : Nonempty (M.El (M.ret (Pow U) (Pow U))) :=
    ⟨(M.elRet (Pow U) (Pow U)).symm ⟨id, id, fun _ ↦ rfl⟩⟩
  have hji : ∀ F : M.El (Pow U), jFun (iFun F) = F := by
    intro F
    obtain ⟨r, hr₁, hr₂⟩ :=
      M.emElim_coherent (M.ret (Pow U) (Pow U)) (Pow U) (Pow U)
        (fun r ↦ (M.elRet (Pow U) (Pow U) r).toFun F)
        (fun _ ↦ (M.elArr U B).symm fun _ ↦ y)
        (fun r ↦ (M.elRet (Pow U) (Pow U) r).invFun ((M.elPi Pow (iFun F)) U))
        (fun _ ↦ (M.elArr U B).symm fun _ ↦ y)
        hidRet
    have hiU : (M.elPi Pow (iFun F)) U = (M.elRet (Pow U) (Pow U) r).toFun F := by
      simp only [iFun, Equiv.apply_symm_apply]
      exact hr₁
    change M.emElim (M.ret (Pow U) (Pow U)) (Pow U)
      (fun r ↦ (M.elRet (Pow U) (Pow U) r).invFun ((M.elPi Pow (iFun F)) U))
      (fun _ ↦ (M.elArr U B).symm fun _ ↦ y) = F
    rw [hr₂, hiU, (M.elRet (Pow U) (Pow U) r).left_inv F]
  -- Cantor diagonal on B using x ≠ y and emElim on eqP
  let diagFn : M.El U → M.El B := fun u ↦
    M.emElim (M.eqP (M.elArr U B (jFun u) u) x) B
      (fun _ ↦ y) (fun _ ↦ x)
  let D : M.El (Pow U) := (M.elArr U B).symm diagFn
  let d : M.El U := iFun D
  have hd : M.elArr U B (jFun d) d = diagFn d := by
    rw [show jFun d = D from hji D, Equiv.apply_symm_apply]
  by_cases hEq : M.elArr U B (jFun d) d = x
  · have hne : Nonempty (M.El (M.eqP (M.elArr U B (jFun d) d) x)) :=
      ⟨(M.elEq _ _).symm ⟨hEq⟩⟩
    obtain ⟨_, hbranch⟩ :=
      M.emElim_of_inhabited (M.eqP (M.elArr U B (jFun d) d) x) B
        (fun _ ↦ y) (fun _ ↦ x) hne
    have hdx : diagFn d = y := hbranch
    exact hxy (hEq.symm.trans (hd.trans hdx))
  · have hemp : M.El (M.eqP (M.elArr U B (jFun d) d) x) → Empty :=
      fun h ↦ False.elim (hEq (M.elEq _ _ h).down)
    have hbranch :=
      M.emElim_of_empty (M.eqP (M.elArr U B (jFun d) d) x) B
        (fun _ ↦ y) (fun _ ↦ x) hemp
    exact hEq (hd.trans hbranch)

/-- Corollary of Berardi's paradox (`main.tex:444-449`): in an impredicative universe with
excluded middle, adding a proposition `B` with strong elimination distinguishing `t` and `f`
is inconsistent. -/
theorem berardi_strongElim_inconsistent.{u} (M : ImpredicativePropUniverse.{u})
    (B : M.P) (t f : M.El B)
    (elim : (C : Type) → C → C → M.El B → C)
    (helim_t : ∀ (C : Type) (a b : C), elim C a b t = a)
    (helim_f : ∀ (C : Type) (a b : C), elim C a b f = b) : False :=
  proofIrrel_bool_strongElim_inconsistent (M.El B) t f
    (berardi_proof_irrelevance M B) elim helim_t helim_f

/-- In `Core (Type u)`, every hom-type `A ⟶ B` is canonically equivalent to `A.of ≃ B.of`
(groupoid univalence witness, `main.tex:349-355, 450-459`). -/
def coreType_univalence.{u} (A B : Core (Type u)) : (A ⟶ B) ≃ (A.of ≃ B.of) where
  toFun f := equivEquivIso.symm f.iso
  invFun e := ⟨equivEquivIso e⟩
  left_inv f := by
    apply Core.hom_ext
    exact congrArg Iso.hom (equivEquivIso.apply_symm_apply f.iso)
  right_inv e := equivEquivIso.symm_apply_apply e

/-- General UIP–Univalence incompatibility (`main.tex:450-459`): any groupoid `C` containing an
object `b` whose endomorphism type `b ⟶ b` is equivalent to `Bool ≃ Bool` cannot satisfy UIP
or Axiom K. -/
theorem univalence_incompatible_with_uip (C : Type*) [Groupoid C]
    (b : C) (huniv : (b ⟶ b) ≃ (Bool ≃ Bool)) :
    ¬ GroupoidUIP C ∧ ¬ GroupoidAxiomK C := by
  let eNot : Bool ≃ Bool :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  have hneEquiv : Equiv.refl Bool ≠ eNot := by
    intro h
    have htrue : true = false := congrArg (fun e ↦ e true) h
    exact true_ne_false_of_strongElim htrue
  have hne : huniv.symm (Equiv.refl Bool) ≠ huniv.symm eNot :=
    fun h ↦ hneEquiv (huniv.symm.injective h)
  have hnotUIP : ¬ GroupoidUIP C := fun hUIP ↦ hne (hUIP _ _)
  exact ⟨hnotUIP, fun hK ↦ hnotUIP ((groupoidAxiomK_iff_uip C).mp hK)⟩

/-- Univalence is incompatible with UIP and Axiom K in the Hofmann–Streicher groupoid model
`Core (Type)` (`main.tex:450-459`, HoTT Example 3.1.9): `Bool` has two distinct automorphisms
(`id` and `Bool.not`), falsifying both `GroupoidUIP` and `GroupoidAxiomK`. -/
theorem coreType_not_uip :
    ¬ GroupoidUIP (Core Type) ∧ ¬ GroupoidAxiomK (Core Type) :=
  univalence_incompatible_with_uip (Core Type) ⟨Bool⟩ (coreType_univalence ⟨Bool⟩ ⟨Bool⟩)

/-- Non-degenerate joint-hypothesis witness for `univalence_incompatible_with_uip` instantiated
on `Core Type` at `⟨Bool⟩`. -/
theorem univalence_uip_nonvacuity :
    ∃ (b : Core Type), Nonempty ((b ⟶ b) ≃ (Bool ≃ Bool)) :=
  ⟨⟨Bool⟩, ⟨coreType_univalence ⟨Bool⟩ ⟨Bool⟩⟩⟩

end Papers.arxiv_2510_26839
