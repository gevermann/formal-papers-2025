module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bártek, Ahmed Bhayat, Robin
   Coutelier, Márton Hajdu, Matthias Hetzenberger, Petra Hozzová, Laura Kovács, Jakob Rath,
   Michael Rawson, Giles Reger, Martin Suda, Johannes Schoisswohl, Andrei Voronkov, "The Vampire
   Diary", arXiv:2506.03030, https://arxiv.org/abs/2506.03030. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.Simplification
public import CslibFrontier.Logics.Propositional.Resolution
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Refutation Semantics, SZS Statuses, AVATAR Splitting, Redundancy, and Preprocessing

This module formalizes the semantic properties underlying Vampire's proof-search architecture
described in Section 2 (`main.tex:303-337`) and Section 5 (`main.tex:559-577`) of *The Vampire
Diary* (`arXiv:2506.03030`), stated on canonical `Mathlib.ModelTheory` and `CslibFrontier`
propositional CNF/resolution carriers.

## Main definitions

* `szsSatisfiable`, `szsUnsatisfiable`, `szsCounterSatisfiable`, `szsTheorem`: First-order
  semantic characterizations of the SZS statuses reported by Vampire (`main.tex:330-337`).
* `IsRedundant`: First-order semantic redundancy of a sentence relative to strictly smaller
  sentences in a theory (`main.tex:571`).
* `IsTautology` and `IsBlockedOn`: Tautological clauses and blocked clauses on a literal in
  propositional CNF (`main.tex:560`).

## Main results

* `szsTheorem_iff_models`, `szsCounterSatisfiable_iff_not_models`,
  `szsTheorem_of_unsatisfiable`, `szs_model_satisfiable`, and `szs_countermodel_not_models`:
  Refutation soundness/completeness and SZS ontology relations (`main.tex:303-337, 568`).
* `avatar_split_satisfiable_iff` and `avatar_split_unsatisfiable_iff`: Soundness and completeness
  of AVATAR clause splitting on closed components (`main.tex:566`).
* `isSatisfiable_diff_singleton_of_isRedundant`, `isSatisfiable_diff_of_wellFounded_redundant`,
  `models_diff_of_wellFounded_redundant`, and `not_isSatisfiable_diff_without_wellFounded`:
  Preservation of satisfiability and entailment under well-founded semantic redundancy elimination
  and sharpness of well-foundedness (`main.tex:571, 574`).
* `propositional_dedup_satisfiable_iff`, `propositional_reduce_satisfiable_iff`,
  `propositional_subsumption_sound`, and `blocked_clause_elim_satisfiable_iff`: Propositional
  CNF simplification, subsumption, and blocked clause elimination (`main.tex:560, 573, 575`).
-/

public section

namespace Papers.arxiv_2506_03030

open FirstOrder Language Cslib.Logic.PL

universe u v

section SZSAndRefutation

variable {L : Language.{u, v}}

/-- SZS `Satisfiable` status (`main.tex:332`): an axiom theory without conjecture is
satisfiable. -/
@[expose] def szsSatisfiable (T : L.Theory) : Prop :=
  T.IsSatisfiable

/-- SZS `Unsatisfiable` / `ContradictoryAxioms` status (`main.tex:333, 336`): the axiom theory
alone is unsatisfiable. -/
@[expose] def szsUnsatisfiable (T : L.Theory) : Prop :=
  ¬ T.IsSatisfiable

/-- SZS `CounterSatisfiable` status (`main.tex:334`): after negating the conjecture `φ`, the
combined theory `T ∪ {φ.not}` is satisfiable. -/
@[expose] def szsCounterSatisfiable (T : L.Theory) (φ : L.Sentence) : Prop :=
  (T ∪ {φ.not}).IsSatisfiable

/-- SZS `Theorem` status (`main.tex:303, 335`): after negating the conjecture `φ`, the combined
theory `T ∪ {φ.not}` is unsatisfiable. -/
@[expose] def szsTheorem (T : L.Theory) (φ : L.Sentence) : Prop :=
  ¬ (T ∪ {φ.not}).IsSatisfiable

/-- Refutation completeness for SZS `Theorem` (`main.tex:303, 335`): `T ∪ {φ.not}` is unsatisfiable
if and only if `T` semantically entails `φ`. -/
theorem szsTheorem_iff_models (T : L.Theory) (φ : L.Sentence) :
    szsTheorem T φ ↔ T ⊨ᵇ φ :=
  (Theory.models_iff_not_satisfiable φ).symm

/-- Semantic characterization of SZS `CounterSatisfiable` (`main.tex:334`): `T ∪ {φ.not}` is
satisfiable if and only if `T` does not entail `φ`. -/
theorem szsCounterSatisfiable_iff_not_models (T : L.Theory) (φ : L.Sentence) :
    szsCounterSatisfiable T φ ↔ ¬ T ⊨ᵇ φ := by
  rw [szsCounterSatisfiable, Theory.models_iff_not_satisfiable, not_not]

/-- Relationship between `ContradictoryAxioms` and `Theorem` (`main.tex:335-336`): if the axiom
theory `T` alone is unsatisfiable, then every conjecture `φ` satisfies SZS `Theorem` (and
`T ⊨ᵇ φ`). -/
theorem szsTheorem_of_unsatisfiable {T : L.Theory} (hUnsat : szsUnsatisfiable T)
    (φ : L.Sentence) : szsTheorem T φ := by
  intro hSat
  exact hUnsat (hSat.mono Set.subset_union_left)

/-- Exhaustiveness of `Theorem` and `CounterSatisfiable` (`main.tex:334-335`). -/
theorem szsTheorem_or_counterSatisfiable (T : L.Theory) (φ : L.Sentence) :
    szsTheorem T φ ∨ szsCounterSatisfiable T φ :=
  em' (szsCounterSatisfiable T φ)

/-- Mutual exclusivity of `Theorem` and `CounterSatisfiable` (`main.tex:334-335`). -/
theorem not_szsTheorem_and_counterSatisfiable (T : L.Theory) (φ : L.Sentence) :
    ¬ (szsTheorem T φ ∧ szsCounterSatisfiable T φ) :=
  fun ⟨hThm, hCS⟩ ↦ hThm hCS

/-- Model-building soundness (`main.tex:305, 568`): any nonempty `L`-structure `M` modeling `T`
witnesses `szsSatisfiable T`. -/
theorem szs_model_satisfiable {T : L.Theory} (M : Type*) [Nonempty M] [L.Structure M]
    [M ⊨ T] : szsSatisfiable T :=
  Theory.Model.isSatisfiable M

/-- Counter-model soundness (`main.tex:305, 334, 568`): any nonempty `L`-structure `M` modeling
`T` and falsifying `φ` witnesses `szsCounterSatisfiable T φ` and refutes `T ⊨ᵇ φ`. -/
theorem szs_countermodel_not_models {T : L.Theory} {φ : L.Sentence} (M : Type*)
    [Nonempty M] [L.Structure M] [M ⊨ T] (hNot : ¬ (M ⊨ φ)) :
    szsCounterSatisfiable T φ ∧ ¬ (T ⊨ᵇ φ) := by
  have hModUnion : M ⊨ (T ∪ {φ.not}) := by
    rw [Theory.model_union_iff, Theory.model_singleton_iff, Sentence.realize_not]
    exact ⟨inferInstance, hNot⟩
  have hCS : szsCounterSatisfiable T φ := Theory.Model.isSatisfiable M
  exact ⟨hCS, (szsCounterSatisfiable_iff_not_models T φ).mp hCS⟩

end SZSAndRefutation

section AvatarSplitting

variable {L : Language.{u, v}}

/-- Soundness and completeness of AVATAR clause splitting on closed components (`main.tex:566`):
`T ∪ {φ₁ ⊔ φ₂}` is satisfiable if and only if at least one branch `T ∪ {φ₁}` or `T ∪ {φ₂}` is
satisfiable. -/
theorem avatar_split_satisfiable_iff (T : L.Theory) (φ₁ φ₂ : L.Sentence) :
    (T ∪ {φ₁ ⊔ φ₂}).IsSatisfiable ↔
      (T ∪ {φ₁}).IsSatisfiable ∨ (T ∪ {φ₂}).IsSatisfiable := by
  constructor
  · rintro ⟨M⟩
    have hUnion : M ⊨ (T ∪ {φ₁ ⊔ φ₂}) := inferInstance
    rw [Theory.model_union_iff, Theory.model_singleton_iff, Sentence.realize_sup] at hUnion
    rcases hUnion with ⟨hT, h1 | h2⟩
    · left
      have hM1 : M ⊨ (T ∪ {φ₁}) := by
        rw [Theory.model_union_iff, Theory.model_singleton_iff]
        exact ⟨hT, h1⟩
      exact Theory.Model.isSatisfiable M
    · right
      have hM2 : M ⊨ (T ∪ {φ₂}) := by
        rw [Theory.model_union_iff, Theory.model_singleton_iff]
        exact ⟨hT, h2⟩
      exact Theory.Model.isSatisfiable M
  · rintro (h | h)
    · obtain ⟨M⟩ := h
      have hUnion : M ⊨ (T ∪ {φ₁}) := inferInstance
      rw [Theory.model_union_iff, Theory.model_singleton_iff] at hUnion
      have hSup : M ⊨ (T ∪ {φ₁ ⊔ φ₂}) := by
        rw [Theory.model_union_iff, Theory.model_singleton_iff, Sentence.realize_sup]
        exact ⟨hUnion.1, Or.inl hUnion.2⟩
      exact Theory.Model.isSatisfiable M
    · obtain ⟨M⟩ := h
      have hUnion : M ⊨ (T ∪ {φ₂}) := inferInstance
      rw [Theory.model_union_iff, Theory.model_singleton_iff] at hUnion
      have hSup : M ⊨ (T ∪ {φ₁ ⊔ φ₂}) := by
        rw [Theory.model_union_iff, Theory.model_singleton_iff, Sentence.realize_sup]
        exact ⟨hUnion.1, Or.inr hUnion.2⟩
      exact Theory.Model.isSatisfiable M

/-- Refutation form of AVATAR clause splitting (`main.tex:566`): `T ∪ {φ₁ ⊔ φ₂}` is unsatisfiable
if and only if both split branches `T ∪ {φ₁}` and `T ∪ {φ₂}` are unsatisfiable. -/
theorem avatar_split_unsatisfiable_iff (T : L.Theory) (φ₁ φ₂ : L.Sentence) :
    ¬ (T ∪ {φ₁ ⊔ φ₂}).IsSatisfiable ↔
      ¬ (T ∪ {φ₁}).IsSatisfiable ∧ ¬ (T ∪ {φ₂}).IsSatisfiable := by
  rw [avatar_split_satisfiable_iff, not_or]

end AvatarSplitting

section SemanticRedundancy

variable {L : Language.{u, v}}

/-- First-order semantic redundancy (`main.tex:571`): a sentence `φ` is redundant in `T` with
respect to a strict ordering `lt` if `φ` is a logical consequence of the strictly smaller
sentences in `T`. -/
@[expose] def IsRedundant (lt : L.Sentence → L.Sentence → Prop) (T : L.Theory)
    (φ : L.Sentence) : Prop :=
  ({ψ ∈ T | lt ψ φ} : L.Theory) ⊨ᵇ φ

/-- Eliminating a single redundant sentence under an irreflexive ordering preserves
satisfiability (`main.tex:571`). -/
theorem isSatisfiable_diff_singleton_of_isRedundant {lt : L.Sentence → L.Sentence → Prop}
    {T : L.Theory} {φ : L.Sentence} (hIrrefl : ¬ lt φ φ) (hRed : IsRedundant lt T φ) :
    (T \ {φ}).IsSatisfiable ↔ T.IsSatisfiable := by
  constructor
  · rintro ⟨M⟩
    have hSmall : M ⊨ ({ψ ∈ T | lt ψ φ} : L.Theory) := by
      refine ⟨fun ψ hψ ↦ ?_⟩
      have hNe : ψ ≠ φ := fun hEq ↦ hIrrefl (hEq ▸ hψ.2)
      exact Theory.realize_sentence_of_mem (T \ {φ}) ⟨hψ.1, hNe⟩
    have hPhi : M ⊨ φ := hRed.realize_sentence M
    have hAll : M ⊨ T := by
      refine ⟨fun ψ hψ ↦ ?_⟩
      classical
      by_cases hEq : ψ = φ
      · exact hEq ▸ hPhi
      · exact Theory.realize_sentence_of_mem (T \ {φ}) ⟨hψ, hEq⟩
    exact Theory.Model.isSatisfiable M
  · exact fun hSat ↦ hSat.mono Set.sdiff_subset

/-- Model lifting for well-founded semantic redundancy elimination (`main.tex:571, 574`): if `lt`
is well-founded and every sentence in `R` is redundant in `T`, then any nonempty model of `T \ R`
automatically models all of `T`. -/
theorem model_of_model_diff_of_wellFounded_redundant {lt : L.Sentence → L.Sentence → Prop}
    (hwf : WellFounded lt) {T R : L.Theory} (hRed : ∀ φ ∈ R, IsRedundant lt T φ)
    (M : Type*) [Nonempty M] [L.Structure M] [M ⊨ (T \ R)] : M ⊨ T := by
  have hPoint : ∀ φ : L.Sentence, φ ∈ T → M ⊨ φ := by
    intro φ
    refine hwf.induction (C := fun ψ ↦ ψ ∈ T → M ⊨ ψ) φ (fun ψ ih hψT ↦ ?_)
    classical
    by_cases hψR : ψ ∈ R
    · have hSmall : M ⊨ ({χ ∈ T | lt χ ψ} : L.Theory) :=
        ⟨fun χ hχ ↦ ih χ hχ.2 hχ.1⟩
      exact (hRed ψ hψR).realize_sentence M
    · exact Theory.realize_sentence_of_mem (T \ R) ⟨hψT, hψR⟩
  exact ⟨hPoint⟩

/-- Well-founded semantic redundancy elimination preserves satisfiability (`main.tex:571, 574`):
removing any (possibly infinite) set `R` of sentences that are each entailed by strictly smaller
sentences in `T` preserves satisfiability. -/
theorem isSatisfiable_diff_of_wellFounded_redundant {lt : L.Sentence → L.Sentence → Prop}
    (hwf : WellFounded lt) {T R : L.Theory} (hRed : ∀ φ ∈ R, IsRedundant lt T φ) :
    (T \ R).IsSatisfiable ↔ T.IsSatisfiable := by
  constructor
  · rintro ⟨M⟩
    have hM : M ⊨ T := model_of_model_diff_of_wellFounded_redundant hwf hRed M
    exact Theory.Model.isSatisfiable M
  · exact fun hSat ↦ hSat.mono Set.sdiff_subset

/-- Well-founded semantic redundancy elimination preserves all logical consequences
(`main.tex:571, 574`). -/
theorem models_diff_of_wellFounded_redundant {lt : L.Sentence → L.Sentence → Prop}
    (hwf : WellFounded lt) {T R : L.Theory} (hRed : ∀ φ ∈ R, IsRedundant lt T φ)
    (χ : L.Sentence) : (T \ R) ⊨ᵇ χ ↔ T ⊨ᵇ χ := by
  constructor
  · intro hMod
    rw [Theory.models_sentence_iff]
    intro M
    have hDiff : M ⊨ (T \ R) := Theory.Model.mono (Theory.ModelType.is_model M) Set.sdiff_subset
    exact hMod.realize_sentence M
  · intro hMod
    rw [Theory.models_sentence_iff]
    intro M
    have hFull : M ⊨ T := model_of_model_diff_of_wellFounded_redundant hwf hRed M
    exact hMod.realize_sentence M

/-- Sharpness of well-foundedness in `isSatisfiable_diff_of_wellFounded_redundant`: without
well-foundedness (or irreflexivity) of `lt`, removing a self-redundant unsatisfiable sentence
turns an unsatisfiable theory into a satisfiable one. -/
theorem not_isSatisfiable_diff_without_wellFounded :
    ∃ (lt : Language.empty.Sentence → Language.empty.Sentence → Prop)
      (T R : Language.empty.Theory),
      (∀ φ ∈ R, IsRedundant lt T φ) ∧ (T \ R).IsSatisfiable ∧ ¬ T.IsSatisfiable := by
  let bot : Language.empty.Sentence := ⊥
  refine ⟨fun _ _ ↦ True, {bot}, {bot}, ?_, ?_, ?_⟩
  · intro φ hφ
    rw [Set.mem_singleton_iff] at hφ
    subst hφ
    apply Theory.models_sentence_of_mem
    exact ⟨Set.mem_singleton bot, trivial⟩
  · simpa using Theory.isSatisfiable_empty Language.empty
  · rintro ⟨M⟩
    have hBot : M ⊨ bot := Theory.realize_sentence_of_mem {bot} (Set.mem_singleton bot)
    exact hBot

/-- Concrete non-degenerate joint witness for `szsTheorem`, `szsCounterSatisfiable`, and
`IsRedundant` over `Language.empty` using the two-element structure `Fin 2`. -/
theorem semantics_nonvacuity_fin2 :
    WellFounded (fun ψ₁ ψ₂ : Language.empty.Sentence ↦
      ψ₁ = Sentence.cardGe Language.empty 3 ∧ ψ₂ = Sentence.cardGe Language.empty 2) ∧
    IsRedundant (fun ψ₁ ψ₂ : Language.empty.Sentence ↦
      ψ₁ = Sentence.cardGe Language.empty 3 ∧ ψ₂ = Sentence.cardGe Language.empty 2)
      {Sentence.cardGe Language.empty 2, Sentence.cardGe Language.empty 3}
      (Sentence.cardGe Language.empty 2) ∧
    szsCounterSatisfiable {Sentence.cardGe Language.empty 2} (Sentence.cardGe Language.empty 3) ∧
    szsTheorem {Sentence.cardGe Language.empty 3} (Sentence.cardGe Language.empty 2) := by
  set φ2 : Language.empty.Sentence := Sentence.cardGe Language.empty 2
  set φ3 : Language.empty.Sentence := Sentence.cardGe Language.empty 3
  set T : Language.empty.Theory := {φ2, φ3}
  set lt : Language.empty.Sentence → Language.empty.Sentence → Prop :=
    fun ψ₁ ψ₂ ↦ ψ₁ = φ3 ∧ ψ₂ = φ2
  let _ : Language.empty.Structure (Fin 2) := ⟨fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
  have hCard2 : (Fin 2) ⊨ φ2 := by
    rw [Sentence.realize_cardGe]
    simp
  have hNotCard3 : ¬ ((Fin 2) ⊨ φ3) := by
    rw [Sentence.realize_cardGe]
    simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_ofNat, not_le]
    norm_num
  have hNe : φ3 ≠ φ2 := fun hEq ↦ hNotCard3 (hEq ▸ hCard2)
  have hWf : WellFounded lt := by
    refine ⟨fun x ↦ Acc.intro x (fun y hy ↦ Acc.intro y (fun z hz ↦ ?_))⟩
    exact absurd (hy.1.symm.trans hz.2) hNe
  have hEntails : ({φ3} : Language.empty.Theory) ⊨ᵇ φ2 := by
    rw [Theory.models_sentence_iff]
    intro M
    have h3 : M ⊨ φ3 := Theory.realize_sentence_of_mem {φ3} (Set.mem_singleton φ3)
    rw [Sentence.realize_cardGe] at h3 ⊢
    exact le_trans (by norm_num) h3
  have hRed : IsRedundant lt T φ2 := by
    have hSub : ({φ3} : Language.empty.Theory) ⊆ {ψ ∈ T | lt ψ φ2} := by
      intro ψ hψ
      rw [Set.mem_singleton_iff] at hψ
      subst hψ
      exact ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl, rfl⟩
    rw [IsRedundant, Theory.models_sentence_iff]
    intro M
    have h3 : M ⊨ ({φ3} : Language.empty.Theory) :=
      Theory.Model.mono (Theory.ModelType.is_model M) hSub
    exact hEntails.realize_sentence M
  have hM2 : (Fin 2) ⊨ ({φ2} : Language.empty.Theory) := by
    rw [Theory.model_singleton_iff]
    exact hCard2
  refine ⟨hWf, hRed, (szs_countermodel_not_models (Fin 2) hNotCard3).1, ?_⟩
  exact (szsTheorem_iff_models {φ3} φ2).mpr hEntails

end SemanticRedundancy

section PropositionalPreprocessing

/-- Duplicate clause elimination preserves propositional satisfiability (`main.tex:573`),
directly recalling `Cslib.Logic.PL.CNF.Sparsification.satisfiable_dedupClauses_iff`. -/
theorem propositional_dedup_satisfiable_iff {V : Type*} [DecidableEq V] (φ : CNF V) :
    (CNF.Sparsification.dedupClauses φ).Satisfiable ↔ φ.Satisfiable :=
  CNF.Sparsification.satisfiable_dedupClauses_iff φ

/-- Propositional CNF simplification/reduction preserves satisfiability (`main.tex:560, 573`),
directly recalling `Cslib.Logic.PL.CNF.Sparsification.satisfiable_reduce_iff`. -/
theorem propositional_reduce_satisfiable_iff {V : Type*} [DecidableEq V] (φ : CNF V) :
    (CNF.Sparsification.reduce φ).Satisfiable ↔ φ.Satisfiable :=
  CNF.Sparsification.satisfiable_reduce_iff φ

/-- Propositional clause subsumption soundness (`main.tex:575`), directly recalling
`Cslib.Logic.PL.Clause.eval_eq_true_of_subclause`. -/
theorem propositional_subsumption_sound {V : Type*} [DecidableEq V] {c d : Clause V}
    (hsub : CNF.Sparsification.subclause c d = true) {σ : V → Bool}
    (hc : c.eval σ = true) : d.eval σ = true :=
  Clause.eval_eq_true_of_subclause hsub hc

/-- A propositional clause is a tautology if it contains both polarities of some variable. -/
@[expose] def IsTautology {V : Type*} (c : Clause V) : Prop :=
  ∃ v : V, (v, true) ∈ c ∧ (v, false) ∈ c

/-- Every tautological clause evaluates to `true` under every truth assignment. -/
theorem eval_eq_true_of_isTautology {V : Type*} {c : Clause V} (ht : IsTautology c)
    (σ : V → Bool) : c.eval σ = true := by
  obtain ⟨v, htMem, hfMem⟩ := ht
  rw [Clause.eval_eq_true_iff]
  cases hσ : σ v
  · exact ⟨(v, false), hfMem, hσ⟩
  · exact ⟨(v, true), htMem, hσ⟩

/-- Blocked clause predicate for SAT preprocessing (`main.tex:560`): clause `c` is blocked on
literal `l ∈ c` with respect to CNF `φ` if every resolution of `c` on `l` against a clause
`d ∈ φ` containing the complementary literal `(l.1, !l.2)` produces a tautology. -/
@[expose] def IsBlockedOn {V : Type*} [DecidableEq V] (c : Clause V) (l : Literal V)
    (φ : CNF V) : Prop :=
  l ∈ c ∧ ∀ d ∈ φ, (l.1, !l.2) ∈ d →
    IsTautology (if l.2 then c.resolvent d l.1 else d.resolvent c l.1)

/-- Soundness and completeness of Blocked Clause Elimination (BCE, `main.tex:560`): eliminating a
blocked clause `c` from `c :: φ` preserves satisfiability. -/
theorem blocked_clause_elim_satisfiable_iff {V : Type*} [DecidableEq V] {c : Clause V}
    {l : Literal V} {φ : CNF V} (hBlk : IsBlockedOn c l φ) :
    CNF.Satisfiable (c :: φ) ↔ φ.Satisfiable := by
  rcases l with ⟨u, b₀⟩
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_cons, Bool.and_eq_true] at hσ
    exact ⟨σ, hσ.2⟩
  · rintro ⟨σ, hσ⟩
    by_cases hc : c.eval σ = true
    · refine ⟨σ, ?_⟩
      rw [CNF.eval_cons, Bool.and_eq_true]
      exact ⟨hc, hσ⟩
    · have hcFalse : ∀ x ∈ c, σ x.1 ≠ x.2 := by
        intro x hx hEq
        exact hc ((Clause.eval_eq_true_iff σ c).mpr ⟨x, hx, hEq⟩)
      let σ' : V → Bool := Function.update σ u b₀
      refine ⟨σ', ?_⟩
      rw [CNF.eval_cons, Bool.and_eq_true]
      constructor
      · rw [Clause.eval_eq_true_iff]
        exact ⟨(u, b₀), hBlk.1, Function.update_self u b₀ σ⟩
      · rw [CNF.eval_eq_true_iff]
        intro d hd
        by_cases hComp : (u, !b₀) ∈ d
        · obtain ⟨v, hvT, hvF⟩ := hBlk.2 d hd hComp
          have hMem : ∀ b : Bool, (v, b) ∈
              (if b₀ then c.resolvent d u else d.resolvent c u) →
              ((v, b) ∈ c ∧ (v, b) ≠ (u, b₀)) ∨ ((v, b) ∈ d ∧ (v, b) ≠ (u, !b₀)) := by
            intro b hIn
            cases b₀
            · simp only [Bool.false_eq_true, ↓reduceIte, Clause.mem_resolvent, Bool.not_false]
                at hIn ⊢
              exact hIn.symm
            · simp only [↓reduceIte, Clause.mem_resolvent, Bool.not_true] at hIn ⊢
              exact hIn
          rcases hMem true hvT with ⟨hcT, hNeT⟩ | ⟨hdT, _⟩ <;>
            rcases hMem false hvF with ⟨hcF, hNeF⟩ | ⟨hdF, _⟩
          · exact absurd (eval_eq_true_of_isTautology ⟨v, hcT, hcF⟩ σ) hc
          · have hvNe : v ≠ u := by
              intro hEq
              subst hEq
              cases b₀
              · exact absurd (eval_eq_true_of_isTautology ⟨v, hcT, hBlk.1⟩ σ) hc
              · exact hNeT rfl
            have hσv : σ v = false := by
              have hNe : σ v ≠ true := hcFalse (v, true) hcT
              cases h : σ v <;> simp_all
            rw [Clause.eval_eq_true_iff]
            exact ⟨(v, false), hdF, by simp [σ', Function.update_of_ne hvNe, hσv]⟩
          · have hvNe : v ≠ u := by
              intro hEq
              subst hEq
              cases b₀
              · exact hNeF rfl
              · exact absurd (eval_eq_true_of_isTautology ⟨v, hBlk.1, hcF⟩ σ) hc
            have hσv : σ v = true := by
              have hNe : σ v ≠ false := hcFalse (v, false) hcF
              cases h : σ v <;> simp_all
            rw [Clause.eval_eq_true_iff]
            exact ⟨(v, true), hdT, by simp [σ', Function.update_of_ne hvNe, hσv]⟩
          · exact eval_eq_true_of_isTautology ⟨v, hdT, hdF⟩ σ'
        · have hdSat : d.eval σ = true := (CNF.eval_eq_true_iff σ φ).mp hσ d hd
          obtain ⟨⟨w, bw⟩, hmD, hmEq⟩ := (Clause.eval_eq_true_iff σ d).mp hdSat
          rw [Clause.eval_eq_true_iff]
          refine ⟨(w, bw), hmD, ?_⟩
          by_cases hwu : w = u
          · subst hwu
            have hbw : bw = b₀ := by
              cases bw <;> cases b₀
              · rfl
              · exact absurd hmD hComp
              · exact absurd hmD hComp
              · rfl
            simp [σ', hbw]
          · simpa [σ', Function.update_of_ne hwu] using hmEq

/-- Concrete non-degenerate joint non-vacuity witness for Blocked Clause Elimination
(`main.tex:560`): on `Fin 2`, the non-tautological clause `[(0, true), (1, false)]` is blocked on
`(0, true)` with respect to `[ [(0, false), (1, true)] ]` and both CNFs are satisfiable. -/
theorem blocked_clause_elim_nonvacuity :
    ¬ IsTautology ([(0, true), (1, false)] : Clause (Fin 2)) ∧
    IsBlockedOn ([(0, true), (1, false)] : Clause (Fin 2)) (0, true)
      ([ [(0, false), (1, true)] ] : CNF (Fin 2)) ∧
    CNF.Satisfiable ([(0, true), (1, false)] :: ([ [(0, false), (1, true)] ] : CNF (Fin 2))) ∧
    CNF.Satisfiable ([ [(0, false), (1, true)] ] : CNF (Fin 2)) := by
  set c : Clause (Fin 2) := [(0, true), (1, false)]
  set φ : CNF (Fin 2) := [ [(0, false), (1, true)] ]
  have hNotTaut : ¬ IsTautology c := by
    rintro ⟨v, hT, hF⟩
    match v with
    | ⟨0, _⟩ => simp [c] at hF
    | ⟨1, _⟩ => simp [c] at hT
  have hBlk : IsBlockedOn c (0, true) φ := by
    refine ⟨by simp [c], ?_⟩
    intro d hd _
    simp only [φ, List.mem_singleton] at hd
    subst hd
    refine ⟨1, ?_, ?_⟩ <;> decide
  have hSatPhi : φ.Satisfiable := ⟨fun _ ↦ true, by decide⟩
  exact ⟨hNotTaut, hBlk, (blocked_clause_elim_satisfiable_iff hBlk).mpr hSatPhi, hSatPhi⟩

end PropositionalPreprocessing

end Papers.arxiv_2506_03030

end
