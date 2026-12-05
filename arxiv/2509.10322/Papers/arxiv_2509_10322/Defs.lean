module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, German Mejia,
   "Effects of the Strict-Tolerant Approach on Intuitionistic and Minimal Logic",
   arXiv:2509.10322, https://arxiv.org/abs/2509.10322. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import Mathlib.Data.Set.Basic

/-!
# Basic Definitions for Strict-Tolerant Intuitionistic and Minimal Logic

This module formalizes Section 3 ("Basic definitions") of Victor Barroso-Nascimento and
German Mejia, *Effects of the Strict-Tolerant Approach on Intuitionistic and Minimal Logic*
(`arXiv:2509.10322`).

We reuse the canonical propositional formula carrier `Cslib.Logic.PL.Proposition` (with negation
`Cslib.Logic.PL.Proposition.neg`, i.e., `A → ⊥`) and define Kripke interpretations, minimal,
intuitionistic, and classical interpretations, truth and falsity in an interpretation, standard
consequence relations (`⊨_m`, `⊨_i`, `⊨_c`), single- and multi-succedent strict-tolerant
consequence relations (`⊨_{ST}^m`, `⊨_{ST}^i`, `⊨_{ST}^c`), and strict-tolerant metaconsequence
relations (`⊨_{STM}^m`, `⊨_{STM}^i`, `⊨_{STM}^c`).

## Main definitions

- `Formula`, `neg`: propositional language `L` over an arbitrary atom type (Definition 3.1,
  Convention 3.2).
- `Interpretation`: Kripke frame `(W, R)` with nonempty world set, reflexive-transitive relation,
  and atomic/falsum valuations (Definition 3.3, Convention 3.4).
- `Interpretation.forces`: recursive evaluation of formulas at worlds (Definition 3.8).
- `Interpretation.IsMinimal`, `Interpretation.IsIntuitionistic`, `Interpretation.IsClassical`:
  minimal, intuitionistic, and classical interpretations (Definitions 3.5–3.7).
- `Interpretation.IsTrue`, `Interpretation.IsFalse`: truth and strong constructive falsity in an
  interpretation (Definition 3.9).
- `minimalEntails`, `intuitionisticEntails`, `classicalEntails`: standard consequence relations
  (Definitions 3.10–3.12).
- `stMultiEntails`, `STInference`, `stIntuitionisticEntails`, `stMinimalEntails`,
  `stClassicalEntails`: strict-tolerant consequence relations (Definitions 3.13, 3.16–3.17).
- `Interpretation.SatisfiesMetaST`, `metaMinimalEntails`, `metaIntuitionisticEntails`,
  `metaClassicalEntails`: strict-tolerant metainferences and metaconsequence relations
  (Definitions 3.18–3.21).
- `bigOr`: finite non-empty disjunction `A₁ ∨ ... ∨ Aₙ` for Corollary 3.14 and Theorem 3.15.
-/

public section

namespace Papers.arxiv_2509_10322

open Cslib.Logic.PL

universe u

/-- The propositional language `L` of minimal and intuitionistic logic (Definition 3.1),
reusing `Cslib.Logic.PL.Proposition` with atomic formulas, `⊥`, `∧`, `∨`, and `→`. -/
abbrev Formula (Atom : Type u) : Type u :=
  Proposition Atom

/-- Negation `¬A` abbreviated as `A → ⊥` (Convention 3.2), reusing
`Cslib.Logic.PL.Proposition.neg`. -/
abbrev neg {Atom : Type u} (A : Formula Atom) : Formula Atom :=
  Proposition.neg A

/-- A Kripke interpretation `(W, R, v)` with a nonempty set of worlds `W`, a reflexive and
transitive accessibility relation `R`, and a truth valuation on atomic formulas and `⊥`
(Definitions 3.3 and 3.8, Convention 3.4). Molecular formulas are evaluated recursively by
`Interpretation.forces`. -/
structure Interpretation (Atom : Type u) : Type (u + 1) where
  /-- The nonempty set of worlds `W`. -/
  World : Type u
  /-- Witness that `W` is nonempty. -/
  nonempty : Nonempty World
  /-- The accessibility relation `R` on `W`. -/
  rel : World → World → Prop
  /-- Reflexivity of `R`. -/
  refl : ∀ w, rel w w
  /-- Transitivity of `R`. -/
  trans : ∀ {w₁ w₂ w₃}, rel w₁ w₂ → rel w₂ w₃ → rel w₁ w₃
  /-- Valuation of atomic formulas at worlds (`v_w(p) = 1`). -/
  atomVal : World → Atom → Prop
  /-- Valuation of falsum at worlds (`v_w(⊥) = 1`). -/
  botVal : World → Prop

namespace Interpretation

variable {Atom : Type u}

/-- Evaluation `v_w(A) = 1` of a formula `A` at a world `w` in an interpretation `I` according
to the semantic clauses of Definition 3.8. -/
@[expose] def forces (I : Interpretation Atom) : I.World → Formula Atom → Prop
  | w, .atom p => I.atomVal w p
  | w, .falsum => I.botVal w
  | w, .and A B => I.forces w A ∧ I.forces w B
  | w, .or A B => I.forces w A ∨ I.forces w B
  | w, .imp A B => ∀ w', I.rel w w' → I.forces w' A → I.forces w' B

@[simp] theorem forces_atom (I : Interpretation Atom) (w : I.World) (p : Atom) :
    I.forces w (.atom p) ↔ I.atomVal w p :=
  Iff.rfl

@[simp] theorem forces_falsum (I : Interpretation Atom) (w : I.World) :
    I.forces w .falsum ↔ I.botVal w :=
  Iff.rfl

/-- Forcing clause for conjunction (Definition 3.8(1)). -/
theorem forces_and (I : Interpretation Atom) (w : I.World) (A B : Formula Atom) :
    I.forces w (.and A B) ↔ I.forces w A ∧ I.forces w B :=
  Iff.rfl

/-- Forcing clause for disjunction (Definition 3.8(2)). -/
theorem forces_or (I : Interpretation Atom) (w : I.World) (A B : Formula Atom) :
    I.forces w (.or A B) ↔ I.forces w A ∨ I.forces w B :=
  Iff.rfl

/-- Forcing clause for implication (Definition 3.8(3)). -/
theorem forces_imp (I : Interpretation Atom) (w : I.World) (A B : Formula Atom) :
    I.forces w (.imp A B) ↔ ∀ w', I.rel w w' → I.forces w' A → I.forces w' B :=
  Iff.rfl

/-- Equivalence of the implication forcing clause with the disjunctive phrasing
"`v_{w'}(A) = 0` or `v_{w'}(B) = 1`" of Definition 3.8(3). -/
theorem forces_imp_iff_not_or (I : Interpretation Atom) (w : I.World) (A B : Formula Atom) :
    I.forces w (.imp A B) ↔ ∀ w', I.rel w w' → ¬I.forces w' A ∨ I.forces w' B := by
  classical
  constructor
  · intro h w' hR
    by_cases hA : I.forces w' A
    · exact Or.inr (h w' hR hA)
    · exact Or.inl hA
  · intro h w' hR hA
    rcases h w' hR with hnA | hB
    · exact absurd hA hnA
    · exact hB

/-- Evaluation of negation `¬A := A → ⊥` at a world `w`. -/
theorem forces_neg (I : Interpretation Atom) (w : I.World) (A : Formula Atom) :
    I.forces w (neg A) ↔ ∀ w', I.rel w w' → I.forces w' A → I.botVal w' :=
  Iff.rfl

/-- An interpretation is *minimal* if truth of every formula is hereditary along `R`
(Definition 3.5). -/
def IsMinimal (I : Interpretation Atom) : Prop :=
  ∀ A w w', I.rel w w' → I.forces w A → I.forces w' A

/-- Characterization of `IsMinimal`. -/
theorem isMinimal_iff (I : Interpretation Atom) :
    I.IsMinimal ↔ ∀ A w w', I.rel w w' → I.forces w A → I.forces w' A :=
  Iff.rfl

/-- Heredity of forcing in a minimal interpretation. -/
theorem IsMinimal.forces_of_rel {I : Interpretation Atom} (hI : I.IsMinimal) {A : Formula Atom}
    {w w' : I.World} (hR : I.rel w w') (hF : I.forces w A) : I.forces w' A :=
  hI A w w' hR hF

/-- Heredity on all formulas is equivalent to heredity on atomic formulas and `⊥`. -/
theorem isMinimal_iff_atomic (I : Interpretation Atom) :
    I.IsMinimal ↔
      (∀ p w w', I.rel w w' → I.atomVal w p → I.atomVal w' p) ∧
      (∀ w w', I.rel w w' → I.botVal w → I.botVal w') := by
  constructor
  · intro h
    exact ⟨fun p w w' hR hp ↦ h (.atom p) w w' hR hp,
      fun w w' hR hb ↦ h .falsum w w' hR hb⟩
  · rintro ⟨hAtom, hBot⟩ A
    induction A with
    | atom p => exact fun w w' hR hp ↦ hAtom p w w' hR hp
    | falsum => exact fun w w' hR hb ↦ hBot w w' hR hb
    | and A B ihA ihB =>
      intro w w' hR ⟨hA, hB⟩
      exact ⟨ihA w w' hR hA, ihB w w' hR hB⟩
    | or A B ihA ihB =>
      intro w w' hR hAB
      rcases hAB with hA | hB
      · exact Or.inl (ihA w w' hR hA)
      · exact Or.inr (ihB w w' hR hB)
    | imp A B _ _ =>
      intro w w' hR hImp w'' hR' hA
      exact hImp w'' (I.trans hR hR') hA

/-- An interpretation is *intuitionistic* if it is minimal and `v_w(⊥) = 0` for all `w`
(Definition 3.6). -/
def IsIntuitionistic (I : Interpretation Atom) : Prop :=
  I.IsMinimal ∧ ∀ w, ¬I.forces w .falsum

/-- Every intuitionistic interpretation is minimal. -/
theorem IsIntuitionistic.isMinimal {I : Interpretation Atom} (h : I.IsIntuitionistic) :
    I.IsMinimal :=
  h.1

/-- Falsum never holds at any world of an intuitionistic interpretation. -/
theorem IsIntuitionistic.not_botVal {I : Interpretation Atom} (h : I.IsIntuitionistic)
    (w : I.World) : ¬I.botVal w :=
  h.2 w

/-- Characterization of intuitionistic interpretations via atomic heredity and `∀ w, ¬botVal w`. -/
theorem isIntuitionistic_iff_atomic (I : Interpretation Atom) :
    I.IsIntuitionistic ↔
      (∀ p w w', I.rel w w' → I.atomVal w p → I.atomVal w' p) ∧
      (∀ w, ¬I.botVal w) := by
  rw [IsIntuitionistic, isMinimal_iff_atomic]
  constructor
  · rintro ⟨⟨hAtom, _⟩, hBot⟩
    exact ⟨hAtom, hBot⟩
  · rintro ⟨hAtom, hBot⟩
    exact ⟨⟨hAtom, fun w _ _ hb ↦ absurd hb (hBot w)⟩, hBot⟩

/-- An interpretation is *classical* if it is intuitionistic and every formula takes the same
value at all worlds (Definition 3.7). -/
def IsClassical (I : Interpretation Atom) : Prop :=
  I.IsIntuitionistic ∧ ∀ A w w', I.forces w A ↔ I.forces w' A

/-- Every classical interpretation is intuitionistic. -/
theorem IsClassical.isIntuitionistic {I : Interpretation Atom} (h : I.IsClassical) :
    I.IsIntuitionistic :=
  h.1

/-- Every classical interpretation is minimal. -/
theorem IsClassical.isMinimal {I : Interpretation Atom} (h : I.IsClassical) :
    I.IsMinimal :=
  h.1.1

/-- In an intuitionistic interpretation, constancy across worlds on all formulas is equivalent to
constancy on atomic formulas. -/
theorem isClassical_iff_atomic (I : Interpretation Atom) :
    I.IsClassical ↔
      (∀ p w w', I.atomVal w p ↔ I.atomVal w' p) ∧
      (∀ w, ¬I.botVal w) := by
  constructor
  · intro h
    exact ⟨fun p w w' ↦ h.2 (.atom p) w w', h.1.2⟩
  · rintro ⟨hAtom, hBot⟩
    have hInt : I.IsIntuitionistic := by
      rw [isIntuitionistic_iff_atomic]
      exact ⟨fun p w w' _ hp ↦ (hAtom p w w').mp hp, hBot⟩
    refine ⟨hInt, fun A ↦ ?_⟩
    induction A with
    | atom p => exact fun w w' ↦ hAtom p w w'
    | falsum => exact fun w w' ↦ ⟨fun h ↦ absurd h (hBot w), fun h ↦ absurd h (hBot w')⟩
    | and A B ihA ihB =>
      intro w w'
      exact and_congr (ihA w w') (ihB w w')
    | or A B ihA ihB =>
      intro w w'
      exact or_congr (ihA w w') (ihB w w')
    | imp A B ihA ihB =>
      intro w w'
      constructor
      · intro h u _ hAu
        exact (ihB w u).mp (h w (I.refl w) ((ihA u w).mp hAu))
      · intro h u _ hAu
        exact (ihB w' u).mp (h w' (I.refl w') ((ihA u w').mp hAu))

/-- Formula `A` is *true* in `I` iff `v_w(A) = 1` for all `w ∈ W` (Definition 3.9(1)). -/
def IsTrue (I : Interpretation Atom) (A : Formula Atom) : Prop :=
  ∀ w, I.forces w A

/-- Characterization of truth in an interpretation (Definition 3.9(1)). -/
theorem isTrue_iff (I : Interpretation Atom) (A : Formula Atom) :
    I.IsTrue A ↔ ∀ w, I.forces w A :=
  Iff.rfl

/-- Formula `A` is *false* in `I` iff `v_w(¬A) = 1` for all `w ∈ W` (Definition 3.9(2)). -/
def IsFalse (I : Interpretation Atom) (A : Formula Atom) : Prop :=
  ∀ w, I.forces w (neg A)

/-- Characterization of falsity in an interpretation (Definition 3.9(2)). -/
theorem isFalse_iff (I : Interpretation Atom) (A : Formula Atom) :
    I.IsFalse A ↔ ∀ w, I.forces w (neg A) :=
  Iff.rfl

/-- A set of formulas `Γ` is satisfied by `I` iff every formula in `Γ` is true in `I`. -/
def SatisfiesSet (I : Interpretation Atom) (Γ : Set (Formula Atom)) : Prop :=
  ∀ A ∈ Γ, I.IsTrue A

/-- Characterization of set satisfaction in an interpretation. -/
theorem satisfiesSet_iff (I : Interpretation Atom) (Γ : Set (Formula Atom)) :
    I.SatisfiesSet Γ ↔ ∀ A ∈ Γ, I.IsTrue A :=
  Iff.rfl

/-- Every interpretation vacuously satisfies the empty set of premises. -/
@[simp] theorem satisfiesSet_empty (I : Interpretation Atom) : I.SatisfiesSet ∅ :=
  fun _ h ↦ False.elim h

/-- Remark (III) of Section 3: in an intuitionistic interpretation, falsity of `A` is equivalent
to `v_w(A) = 0` for all worlds `w`. -/
theorem IsIntuitionistic.isFalse_iff_forall_not_forces {I : Interpretation Atom}
    (hI : I.IsIntuitionistic) (A : Formula Atom) :
    I.IsFalse A ↔ ∀ w, ¬I.forces w A := by
  constructor
  · intro hF w hA
    exact hI.not_botVal w (hF w w (I.refl w) hA)
  · intro hNot w w' _ hA
    exact absurd hA (hNot w')

/-- Remark (III) of Section 3: no formula can be both true and false in an intuitionistic
interpretation. -/
theorem IsIntuitionistic.not_isTrue_and_isFalse {I : Interpretation Atom}
    (hI : I.IsIntuitionistic) (A : Formula Atom) :
    ¬(I.IsTrue A ∧ I.IsFalse A) := by
  rintro ⟨hT, hF⟩
  obtain ⟨w⟩ := I.nonempty
  exact (hI.isFalse_iff_forall_not_forces A).mp hF w (hT w)

/-- Standard two-valued Boolean evaluation of a propositional formula under an atomic truth
assignment `val : Atom → Prop`. -/
@[expose] def boolEval (val : Atom → Prop) : Formula Atom → Prop
  | .atom p => val p
  | .falsum => False
  | .and A B => boolEval val A ∧ boolEval val B
  | .or A B => boolEval val A ∨ boolEval val B
  | .imp A B => boolEval val A → boolEval val B

@[simp] theorem boolEval_atom (val : Atom → Prop) (p : Atom) :
    boolEval val (.atom p) ↔ val p :=
  Iff.rfl

@[simp] theorem boolEval_falsum (val : Atom → Prop) :
    boolEval val .falsum ↔ False :=
  Iff.rfl

/-- Boolean evaluation of conjunction. -/
theorem boolEval_and (val : Atom → Prop) (A B : Formula Atom) :
    boolEval val (.and A B) ↔ boolEval val A ∧ boolEval val B :=
  Iff.rfl

/-- Boolean evaluation of disjunction. -/
theorem boolEval_or (val : Atom → Prop) (A B : Formula Atom) :
    boolEval val (.or A B) ↔ boolEval val A ∨ boolEval val B :=
  Iff.rfl

/-- Boolean evaluation of implication. -/
theorem boolEval_imp (val : Atom → Prop) (A B : Formula Atom) :
    boolEval val (.imp A B) ↔ (boolEval val A → boolEval val B) :=
  Iff.rfl

/-- One-world classical interpretation induced by a Boolean valuation `val : Atom → Prop`. -/
def ofBoolVal (val : Atom → Prop) : Interpretation Atom where
  World := PUnit.{u + 1}
  nonempty := ⟨PUnit.unit⟩
  rel _ _ := True
  refl _ := trivial
  trans _ _ := trivial
  atomVal _ p := val p
  botVal _ := False

/-- `ofBoolVal val` is a classical interpretation. -/
theorem isClassical_ofBoolVal (val : Atom → Prop) : (ofBoolVal val).IsClassical := by
  rw [isClassical_iff_atomic]
  exact ⟨fun _ _ _ ↦ Iff.rfl, fun _ h ↦ h⟩

/-- Forcing at the unique world of `ofBoolVal val` agrees with `boolEval val`. -/
theorem forces_ofBoolVal_iff (val : Atom → Prop) (w : (ofBoolVal val).World) (A : Formula Atom) :
    (ofBoolVal val).forces w A ↔ boolEval val A := by
  induction A with
  | atom p => rfl
  | falsum => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB =>
    constructor
    · intro h hA
      exact ihB.mp (h PUnit.unit trivial (ihA.mpr hA))
    · intro h _ _ hA
      exact ihB.mpr (h (ihA.mp hA))

/-- Truth in `ofBoolVal val` agrees with `boolEval val`. -/
theorem isTrue_ofBoolVal_iff (val : Atom → Prop) (A : Formula Atom) :
    (ofBoolVal val).IsTrue A ↔ boolEval val A := by
  constructor
  · intro h
    exact (forces_ofBoolVal_iff val PUnit.unit A).mp (h PUnit.unit)
  · intro h w
    exact (forces_ofBoolVal_iff val w A).mpr h

/-- Collapse of classical Kripke interpretations to two-valued Boolean truth functions
(commentary after Definition 3.8). -/
theorem IsClassical.forces_iff_boolEval {I : Interpretation Atom} (hI : I.IsClassical)
    (w : I.World) (A : Formula Atom) :
    I.forces w A ↔ boolEval (I.atomVal w) A := by
  induction A with
  | atom p => rfl
  | falsum => exact ⟨fun h ↦ hI.1.not_botVal w h, False.elim⟩
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB =>
    constructor
    · intro h hA
      exact ihB.mp (h w (I.refl w) (ihA.mpr hA))
    · intro h w' _ hA
      have hAw : I.forces w A := (hI.2 A w' w).mp hA
      exact (hI.2 B w w').mp (ihB.mpr (h (ihA.mp hAw)))

/-- Truth in a classical interpretation agrees with `boolEval` at any world. -/
theorem IsClassical.isTrue_iff_boolEval {I : Interpretation Atom} (hI : I.IsClassical)
    (w : I.World) (A : Formula Atom) :
    I.IsTrue A ↔ boolEval (I.atomVal w) A := by
  constructor
  · intro h
    exact (hI.forces_iff_boolEval w A).mp (h w)
  · intro h w'
    exact (hI.2 A w w').mp ((hI.forces_iff_boolEval w A).mpr h)

/-- Bivalence in a classical interpretation: `A` is false iff `A` is not true. -/
theorem IsClassical.isFalse_iff_not_isTrue {I : Interpretation Atom} (hI : I.IsClassical)
    (A : Formula Atom) :
    I.IsFalse A ↔ ¬I.IsTrue A := by
  rw [hI.isIntuitionistic.isFalse_iff_forall_not_forces]
  constructor
  · intro hNot hT
    obtain ⟨w⟩ := I.nonempty
    exact hNot w (hT w)
  · intro hNotT w hAw
    apply hNotT
    intro w'
    exact (hI.2 A w w').mp hAw

/-- Double negation of `⊥` holds at every world of every interpretation, so `⊥` is always false
in every interpretation (used in Section 4, p. 11). -/
theorem isFalse_falsum (I : Interpretation Atom) : I.IsFalse .falsum :=
  fun _ _ _ h ↦ h

end Interpretation

section Consequence

variable {Atom : Type u}

/-- Minimal logical consequence `Γ ⊨_m A` (Definition 3.10). -/
def minimalEntails (Γ : Set (Formula Atom)) (A : Formula Atom) : Prop :=
  ∀ I : Interpretation Atom, I.IsMinimal → I.SatisfiesSet Γ → I.IsTrue A

/-- Characterization of minimal consequence `Γ ⊨_m A`. -/
theorem minimalEntails_iff (Γ : Set (Formula Atom)) (A : Formula Atom) :
    minimalEntails Γ A ↔
      ∀ I : Interpretation Atom, I.IsMinimal → I.SatisfiesSet Γ → I.IsTrue A :=
  Iff.rfl

/-- Intuitionistic logical consequence `Γ ⊨_i A` (Definition 3.11). -/
def intuitionisticEntails (Γ : Set (Formula Atom)) (A : Formula Atom) : Prop :=
  ∀ I : Interpretation Atom, I.IsIntuitionistic → I.SatisfiesSet Γ → I.IsTrue A

/-- Characterization of intuitionistic consequence `Γ ⊨_i A`. -/
theorem intuitionisticEntails_iff (Γ : Set (Formula Atom)) (A : Formula Atom) :
    intuitionisticEntails Γ A ↔
      ∀ I : Interpretation Atom, I.IsIntuitionistic → I.SatisfiesSet Γ → I.IsTrue A :=
  Iff.rfl

/-- Classical logical consequence `Γ ⊨_c A` (Definition 3.12). -/
def classicalEntails (Γ : Set (Formula Atom)) (A : Formula Atom) : Prop :=
  ∀ I : Interpretation Atom, I.IsClassical → I.SatisfiesSet Γ → I.IsTrue A

/-- Characterization of classical consequence `Γ ⊨_c A`. -/
theorem classicalEntails_iff (Γ : Set (Formula Atom)) (A : Formula Atom) :
    classicalEntails Γ A ↔
      ∀ I : Interpretation Atom, I.IsClassical → I.SatisfiesSet Γ → I.IsTrue A :=
  Iff.rfl

/-- Classical consequence coincides with truth preservation over Boolean assignments. -/
theorem classicalEntails_iff_boolEval (Γ : Set (Formula Atom)) (A : Formula Atom) :
    classicalEntails Γ A ↔
      ∀ val : Atom → Prop, (∀ B ∈ Γ, Interpretation.boolEval val B) →
        Interpretation.boolEval val A := by
  constructor
  · intro h val hΓ
    have hSat : (Interpretation.ofBoolVal val).SatisfiesSet Γ :=
      fun B hB ↦ (Interpretation.isTrue_ofBoolVal_iff val B).mpr (hΓ B hB)
    exact (Interpretation.isTrue_ofBoolVal_iff val A).mp
      (h _ (Interpretation.isClassical_ofBoolVal val) hSat)
  · intro h I hI hΓ
    obtain ⟨w⟩ := I.nonempty
    rw [hI.isTrue_iff_boolEval w]
    exact h (I.atomVal w) fun B hB ↦ (hI.isTrue_iff_boolEval w B).mp (hΓ B hB)

/-- Monotonicity: minimal consequence implies intuitionistic consequence. -/
theorem intuitionisticEntails_of_minimalEntails {Γ : Set (Formula Atom)} {A : Formula Atom}
    (h : minimalEntails Γ A) : intuitionisticEntails Γ A :=
  fun I hI ↦ h I hI.isMinimal

/-- Monotonicity: intuitionistic consequence implies classical consequence. -/
theorem classicalEntails_of_intuitionisticEntails {Γ : Set (Formula Atom)} {A : Formula Atom}
    (h : intuitionisticEntails Γ A) : classicalEntails Γ A :=
  fun I hI ↦ h I hI.isIntuitionistic

/-- Strict-tolerant satisfaction of a multi-succedent inference `Γ ⇒ Δ` in an interpretation `I`
(Definition 3.13): if `I` makes all formulas in `Γ` true, it does not make all formulas in `Δ`
false. -/
def Interpretation.SatisfiesMultiST (I : Interpretation Atom)
    (Γ Δ : Set (Formula Atom)) : Prop :=
  I.SatisfiesSet Γ → ¬∀ B ∈ Δ, I.IsFalse B

/-- Characterization of multi-succedent strict-tolerant satisfaction. -/
theorem Interpretation.satisfiesMultiST_iff (I : Interpretation Atom)
    (Γ Δ : Set (Formula Atom)) :
    I.SatisfiesMultiST Γ Δ ↔ (I.SatisfiesSet Γ → ¬∀ B ∈ Δ, I.IsFalse B) :=
  Iff.rfl

/-- Multi-succedent strict-tolerant validity of `Γ ⇒ Δ` across a class `P` of interpretations
(Definition 3.13). -/
def stMultiEntails (P : Interpretation Atom → Prop)
    (Γ Δ : Set (Formula Atom)) : Prop :=
  ∀ I : Interpretation Atom, P I → I.SatisfiesMultiST Γ Δ

/-- Characterization of multi-succedent strict-tolerant validity. -/
theorem stMultiEntails_iff (P : Interpretation Atom → Prop)
    (Γ Δ : Set (Formula Atom)) :
    stMultiEntails P Γ Δ ↔ ∀ I : Interpretation Atom, P I → I.SatisfiesMultiST Γ Δ :=
  Iff.rfl

/-- A single-succedent strict-tolerant inference `Γ ⇒ A`. -/
@[ext] structure STInference (Atom : Type u) : Type u where
  /-- The set of premises `Γ`. -/
  premises : Set (Formula Atom)
  /-- The single conclusion formula `A`. -/
  conclusion : Formula Atom

/-- Strict-tolerant satisfaction of a single-succedent inference `Γ ⇒ A` in an interpretation `I`
(Definition 3.13 specialized to a singleton succedent). -/
def Interpretation.SatisfiesST (I : Interpretation Atom) (S : STInference Atom) : Prop :=
  I.SatisfiesSet S.premises → ¬I.IsFalse S.conclusion

/-- Characterization of single-succedent strict-tolerant satisfaction. -/
theorem Interpretation.satisfiesST_iff (I : Interpretation Atom) (S : STInference Atom) :
    I.SatisfiesST S ↔ (I.SatisfiesSet S.premises → ¬I.IsFalse S.conclusion) :=
  Iff.rfl

/-- Single-succedent strict-tolerant satisfaction agrees with singleton multi-succedent
satisfaction. -/
theorem Interpretation.satisfiesMultiST_singleton_iff (I : Interpretation Atom)
    (Γ : Set (Formula Atom)) (A : Formula Atom) :
    I.SatisfiesMultiST Γ {A} ↔ I.SatisfiesST ⟨Γ, A⟩ := by
  simp only [SatisfiesMultiST, SatisfiesST, Set.mem_singleton_iff, forall_eq]

/-- Strict-tolerant intuitionistic consequence `Γ ⊨_{ST}^i A` (Definition 3.16). -/
def stIntuitionisticEntails (Γ : Set (Formula Atom)) (A : Formula Atom) : Prop :=
  ∀ I : Interpretation Atom, I.IsIntuitionistic → I.SatisfiesST ⟨Γ, A⟩

/-- Characterization of `Γ ⊨_{ST}^i A`. -/
theorem stIntuitionisticEntails_iff (Γ : Set (Formula Atom)) (A : Formula Atom) :
    stIntuitionisticEntails Γ A ↔
      ∀ I : Interpretation Atom, I.IsIntuitionistic → I.SatisfiesST ⟨Γ, A⟩ :=
  Iff.rfl

/-- Strict-tolerant minimal consequence `Γ ⊨_{ST}^m A` (Definition 3.17). -/
def stMinimalEntails (Γ : Set (Formula Atom)) (A : Formula Atom) : Prop :=
  ∀ I : Interpretation Atom, I.IsMinimal → I.SatisfiesST ⟨Γ, A⟩

/-- Characterization of `Γ ⊨_{ST}^m A`. -/
theorem stMinimalEntails_iff (Γ : Set (Formula Atom)) (A : Formula Atom) :
    stMinimalEntails Γ A ↔
      ∀ I : Interpretation Atom, I.IsMinimal → I.SatisfiesST ⟨Γ, A⟩ :=
  Iff.rfl

/-- Strict-tolerant classical consequence `Γ ⊨_{ST}^c A`. -/
def stClassicalEntails (Γ : Set (Formula Atom)) (A : Formula Atom) : Prop :=
  ∀ I : Interpretation Atom, I.IsClassical → I.SatisfiesST ⟨Γ, A⟩

/-- Characterization of `Γ ⊨_{ST}^c A`. -/
theorem stClassicalEntails_iff (Γ : Set (Formula Atom)) (A : Formula Atom) :
    stClassicalEntails Γ A ↔
      ∀ I : Interpretation Atom, I.IsClassical → I.SatisfiesST ⟨Γ, A⟩ :=
  Iff.rfl

/-- Satisfaction of a strict-tolerant metainference `Θ ⇒* S` in an interpretation `I`
(Definition 3.18): either (i) `I` makes some premise inference's antecedent true and conclusion
false, (ii) `I` does not make `S.premises` true, or (iii) `I` makes `S.conclusion` not false. -/
def Interpretation.SatisfiesMetaST (I : Interpretation Atom)
    (Θ : List (STInference Atom)) (S : STInference Atom) : Prop :=
  (∃ S' ∈ Θ, I.SatisfiesSet S'.premises ∧ I.IsFalse S'.conclusion) ∨
    ¬I.SatisfiesSet S.premises ∨ ¬I.IsFalse S.conclusion

/-- Equivalent conditional formulation of Definition 3.18: if `I` satisfies every premise
inference in `Θ`, then `I` satisfies the conclusion inference `S`. -/
theorem Interpretation.satisfiesMetaST_iff (I : Interpretation Atom)
    (Θ : List (STInference Atom)) (S : STInference Atom) :
    I.SatisfiesMetaST Θ S ↔ (∀ S' ∈ Θ, I.SatisfiesST S') → I.SatisfiesST S := by
  classical
  constructor
  · intro h hPrem hS
    rcases h with ⟨S', hMem, hPrem', hFalse'⟩ | hNotPrem | hNotFalse
    · exact absurd hFalse' (hPrem S' hMem hPrem')
    · exact absurd hS hNotPrem
    · exact hNotFalse
  · intro h
    by_cases hPrem : ∀ S' ∈ Θ, I.SatisfiesST S'
    · by_cases hS : I.SatisfiesSet S.premises
      · exact Or.inr (Or.inr (h hPrem hS))
      · exact Or.inr (Or.inl hS)
    · push Not at hPrem
      rcases hPrem with ⟨S', hMem, hNotSat⟩
      simp only [SatisfiesST, Classical.not_imp, not_not] at hNotSat
      exact Or.inl ⟨S', hMem, hNotSat⟩

/-- Strict-tolerant minimal metaconsequence `Θ ⊨_{STM}^m S` (Definition 3.19). -/
def metaMinimalEntails (Θ : List (STInference Atom)) (S : STInference Atom) : Prop :=
  ∀ I : Interpretation Atom, I.IsMinimal → I.SatisfiesMetaST Θ S

/-- Characterization of `Θ ⊨_{STM}^m S`. -/
theorem metaMinimalEntails_iff (Θ : List (STInference Atom)) (S : STInference Atom) :
    metaMinimalEntails Θ S ↔
      ∀ I : Interpretation Atom, I.IsMinimal → I.SatisfiesMetaST Θ S :=
  Iff.rfl

/-- Strict-tolerant intuitionistic metaconsequence `Θ ⊨_{STM}^i S` (Definition 3.20). -/
def metaIntuitionisticEntails (Θ : List (STInference Atom)) (S : STInference Atom) : Prop :=
  ∀ I : Interpretation Atom, I.IsIntuitionistic → I.SatisfiesMetaST Θ S

/-- Characterization of `Θ ⊨_{STM}^i S`. -/
theorem metaIntuitionisticEntails_iff (Θ : List (STInference Atom)) (S : STInference Atom) :
    metaIntuitionisticEntails Θ S ↔
      ∀ I : Interpretation Atom, I.IsIntuitionistic → I.SatisfiesMetaST Θ S :=
  Iff.rfl

/-- Strict-tolerant classical metaconsequence `Θ ⊨_{STM}^c S` (Definition 3.21). -/
def metaClassicalEntails (Θ : List (STInference Atom)) (S : STInference Atom) : Prop :=
  ∀ I : Interpretation Atom, I.IsClassical → I.SatisfiesMetaST Θ S

/-- Characterization of `Θ ⊨_{STM}^c S`. -/
theorem metaClassicalEntails_iff (Θ : List (STInference Atom)) (S : STInference Atom) :
    metaClassicalEntails Θ S ↔
      ∀ I : Interpretation Atom, I.IsClassical → I.SatisfiesMetaST Θ S :=
  Iff.rfl

/-- Commentary after Definition 3.18: with an empty list of premise inferences, minimal
metaconsequence reduces to minimal strict-tolerant consequence. -/
theorem metaMinimalEntails_nil_iff (Γ : Set (Formula Atom)) (A : Formula Atom) :
    metaMinimalEntails [] ⟨Γ, A⟩ ↔ stMinimalEntails Γ A := by
  constructor
  · intro h I hI
    exact (I.satisfiesMetaST_iff [] ⟨Γ, A⟩).mp (h I hI) (fun _ hMem ↦ nomatch hMem)
  · intro h I hI
    exact (I.satisfiesMetaST_iff [] ⟨Γ, A⟩).mpr fun _ ↦ h I hI

/-- Commentary after Definition 3.18: with an empty list of premise inferences, intuitionistic
metaconsequence reduces to intuitionistic strict-tolerant consequence. -/
theorem metaIntuitionisticEntails_nil_iff (Γ : Set (Formula Atom)) (A : Formula Atom) :
    metaIntuitionisticEntails [] ⟨Γ, A⟩ ↔ stIntuitionisticEntails Γ A := by
  constructor
  · intro h I hI
    exact (I.satisfiesMetaST_iff [] ⟨Γ, A⟩).mp (h I hI) (fun _ hMem ↦ nomatch hMem)
  · intro h I hI
    exact (I.satisfiesMetaST_iff [] ⟨Γ, A⟩).mpr fun _ ↦ h I hI

/-- Commentary after Definition 3.18: with an empty list of premise inferences, classical
metaconsequence reduces to classical strict-tolerant consequence. -/
theorem metaClassicalEntails_nil_iff (Γ : Set (Formula Atom)) (A : Formula Atom) :
    metaClassicalEntails [] ⟨Γ, A⟩ ↔ stClassicalEntails Γ A := by
  constructor
  · intro h I hI
    exact (I.satisfiesMetaST_iff [] ⟨Γ, A⟩).mp (h I hI) (fun _ hMem ↦ nomatch hMem)
  · intro h I hI
    exact (I.satisfiesMetaST_iff [] ⟨Γ, A⟩).mpr fun _ ↦ h I hI

/-- Disjunction `A₁ ∨ ... ∨ Aₙ` of a non-empty list of formulas `Δ`, with no trailing `⊥`
disjunct (matching Corollary 3.14 and Theorem 3.15). -/
@[expose] def bigOr : (Δ : List (Formula Atom)) → Δ ≠ [] → Formula Atom
  | [A], _ => A
  | A :: B :: rest, _ => .or A (bigOr (B :: rest) (List.cons_ne_nil _ _))

/-- Evaluation of `bigOr Δ hΔ` at a world `w`: it holds iff some formula in `Δ` holds at `w`. -/
theorem Interpretation.forces_bigOr_iff (I : Interpretation Atom) (w : I.World)
    (Δ : List (Formula Atom)) (hΔ : Δ ≠ []) :
    I.forces w (bigOr Δ hΔ) ↔ ∃ C ∈ Δ, I.forces w C := by
  match Δ with
  | [A] =>
    simp only [bigOr, List.mem_singleton, exists_eq_left]
  | A :: B :: rest =>
    rw [bigOr, forces_or, forces_bigOr_iff I w (B :: rest) (List.cons_ne_nil _ _)]
    constructor
    · rintro (hA | ⟨C, hC, hFC⟩)
      · exact ⟨A, List.mem_cons_self, hA⟩
      · exact ⟨C, List.mem_cons_of_mem A hC, hFC⟩
    · rintro ⟨C, hC, hFC⟩
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact Or.inl hFC
      · exact Or.inr ⟨C, hC', hFC⟩

end Consequence

end Papers.arxiv_2509_10322
