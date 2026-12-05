module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Kappé, "On Propositional Program
   Equivalence (extended abstract)", arXiv:2507.07480, https://arxiv.org/abs/2507.07480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PFun
public import Papers.arxiv_2507_07480.Defs

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.Basic

/-!
# Relational, Guarded-Language, and Partial-Function Semantics of KAT and GKAT

Formalizes the semantic theorems in Sections 2.2 and 3 of Tobias Kappé,
*On Propositional Program Equivalence (extended abstract)* (`arXiv:2507.07480`).

## Main results

- `relSem_test_subset_id`, `relSem_test_mul`: Boolean test relations are sub-identity and compose
  by intersection (`main.tex:220`).
- `relSem_mul_ne_inter_counterexample`: Concrete counterexample to the literal `b, c ∈ Exp`
  statement at `main.tex:220` (which holds for `BExp` rather than arbitrary `Exp`).
- `relSem_ite_prim`: Relational semantics of `if t then p₁ else p₂` (`main.tex:221-225`).
- `guardLang_eq_iff_forall_relSem_eq`: Kozen–Smith equivalence between guarded-language equality
  and universal relational equality (`main.tex:263`).
- `gkatRelSem_isFunctional`, `pfunSem`, `pfunSem_graph'_eq_gkatRelSem`: GKAT programs preserve
  functionality (`main.tex:376`) and coincide with direct `PFun` partial-function semantics
  (`main.tex:377-379`).
- `gkatGuardLang_eq_iff_forall_functional_relSem_eq`,
  `gkatGuardLang_eq_iff_forall_pfunSem_eq`: Guarded-language equality of GKAT terms coincides
  with universal equality under functional/partial-function interpretations (`main.tex:380`).
- `exampleAutomaton_isDeterministic` and `classicallyDeterministic_not_implies_deterministic`:
  Determinism of Figure 2 (`main.tex:384`) and separation from classical determinism
  (`main.tex:385`).
-/

public section

namespace Papers.arxiv_2507_07480

universe u v w

/-! ## Relational semantics of Boolean tests (`main.tex:220-225`) -/

/-- Exact membership characterization of the relational semantics of a Boolean test expression:
`(s, s') ∈ ⟦b⟧_I` iff `s = s'` and `b` holds at the atom of `s`. -/
theorem mem_relSemBExp {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) (b : BExp T) (s s' : S) :
    (s, s') ∈ relSemBExp I b ↔ s = s' ∧ b.evalAtom (I.stateAtom s) := by
  induction b generalizing s s' with
  | zero => simp
  | one => simp [SetRel.mem_id]
  | prim t => simp
  | or b c ihb ihc =>
    simp only [relSemBExp_or, Set.mem_union, ihb, ihc, BExp.evalAtom_or]
    tauto
  | and b c ihb ihc =>
    simp only [relSemBExp_and, SetRel.mem_comp, ihb, ihc, BExp.evalAtom_and]
    constructor
    · rintro ⟨m, ⟨rfl, hb⟩, ⟨rfl, hc⟩⟩
      exact ⟨rfl, hb, hc⟩
    · rintro ⟨rfl, hb, hc⟩
      exact ⟨s, ⟨rfl, hb⟩, ⟨rfl, hc⟩⟩
  | not b ihb =>
    simp only [relSemBExp_not, Set.mem_sdiff, SetRel.mem_id, ihb, BExp.evalAtom_not]
    constructor
    · rintro ⟨rfl, hnot⟩
      exact ⟨rfl, fun hb ↦ hnot ⟨rfl, hb⟩⟩
    · rintro ⟨rfl, hnot⟩
      exact ⟨rfl, fun ⟨_, hb⟩ ↦ hnot hb⟩

/-- Every Boolean test denotes a sub-identity relation `⟦b⟧_I ⊆ id_S` (`main.tex:220`). -/
theorem relSem_test_subset_id {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) (b : BExp T) :
    relSem I (.test b) ⊆ SetRel.id := by
  rintro ⟨s, s'⟩ h
  rw [relSem_test, mem_relSemBExp] at h
  exact h.1

/-- For Boolean tests `b, c ∈ BExp`, sequential composition coincides with intersection:
`⟦b · c⟧_I = ⟦b⟧_I ∩ ⟦c⟧_I` (`main.tex:220`, restricted to `BExp`). -/
theorem relSem_test_mul {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) (b c : BExp T) :
    relSem I (.mul (.test b) (.test c)) = relSem I (.test b) ∩ relSem I (.test c) := by
  ext ⟨s, s'⟩
  simp only [relSem_mul, relSem_test, SetRel.mem_comp, Set.mem_inter_iff, mem_relSemBExp]
  constructor
  · rintro ⟨m, ⟨rfl, hb⟩, ⟨rfl, hc⟩⟩
    exact ⟨⟨rfl, hb⟩, ⟨rfl, hc⟩⟩
  · rintro ⟨⟨rfl, hb⟩, ⟨_, hc⟩⟩
    exact ⟨s, ⟨rfl, hb⟩, ⟨rfl, hc⟩⟩

/-- Counterexample showing that `⟦e · f⟧_I = ⟦e⟧_I ∩ ⟦f⟧_I` fails for general KAT expressions
`e, f ∈ Exp` (the literal phrasing `b, c ∈ Exp` at `main.tex:220` requires `BExp`). -/
theorem relSem_mul_ne_inter_counterexample :
    ∃ (I : RelInterp PUnit (Fin 2) (Fin 2)) (e f : KATExp PUnit (Fin 2)),
      relSem I (.mul e f) ≠ relSem I e ∩ relSem I f := by
  let I : RelInterp PUnit (Fin 2) (Fin 2) :=
    { actRel := fun p ↦ if p = 0 then {((0 : Fin 2), (1 : Fin 2))} else {((1 : Fin 2), (0 : Fin 2))}
      testPred := fun _ ↦ ∅ }
  refine ⟨I, .act 0, .act 1, ?_⟩
  intro h
  have hmem : ((0 : Fin 2), (0 : Fin 2)) ∈ relSem I (.mul (.act 0) (.act 1)) := by
    rw [relSem_mul, SetRel.mem_comp]
    refine ⟨(1 : Fin 2), ?_, ?_⟩
    · simp [I]
    · simp [I]
  rw [h] at hmem
  have h0 : ((0 : Fin 2), (0 : Fin 2)) ∈ I.actRel 0 := by
    simpa [relSem_act] using hmem.1
  simp [I] at h0

/-- Relational semantics of `if b then e else f` (`main.tex:180, 221-225`). -/
theorem relSem_ite {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) (b : BExp T) (e f : KATExp T A) :
    relSem I (iteKAT b e f) =
      {p | b.evalAtom (I.stateAtom p.1) ∧ p ∈ relSem I e} ∪
      {p | ¬ b.evalAtom (I.stateAtom p.1) ∧ p ∈ relSem I f} := by
  ext ⟨s, s'⟩
  simp only [iteKAT_eq, relSem_add, relSem_mul, relSem_test, Set.mem_union, SetRel.mem_comp,
    mem_relSemBExp, BExp.evalAtom_not, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨m, ⟨rfl, hb⟩, he⟩ | ⟨m, ⟨rfl, hb⟩, hf⟩)
    · exact Or.inl ⟨hb, he⟩
    · exact Or.inr ⟨hb, hf⟩
  · rintro (⟨hb, he⟩ | ⟨hb, hf⟩)
    · exact Or.inl ⟨s, ⟨rfl, hb⟩, he⟩
    · exact Or.inr ⟨s, ⟨rfl, hb⟩, hf⟩

/-- Relational semantics of `t · p₁ + t̄ · p₂` for a primitive test `t` and primitive programs
`p₁, p₂` (`main.tex:221-225`). -/
theorem relSem_ite_prim {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) (t : T) (p₁ p₂ : A) :
    relSem I (iteKAT (.prim t) (.act p₁) (.act p₂)) =
      {p | p.1 ∈ I.testPred t ∧ p ∈ I.actRel p₁} ∪
      {p | p.1 ∉ I.testPred t ∧ p ∈ I.actRel p₂} := by
  simpa using relSem_ite I (.prim t) (.act p₁) (.act p₂)

/-! ## Evaluating guarded strings under relational interpretations (`main.tex:263`) -/

/-- Relational evaluation of a single guarded string `w = α₀ p₀ α₁ ⋯ αₙ` under an
interpretation `I`: `(s, s') ∈ evalGS I w` iff there is a run from `s` to `s'` whose states
match the atoms of `w` and whose steps follow the actions of `w`. -/
def evalGS {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) : GuardedString T A → SetRel S S
  | ⟨α, []⟩ => {p | p.1 = p.2 ∧ I.stateAtom p.1 = α}
  | ⟨α, (p, β) :: tl⟩ =>
      {x | I.stateAtom x.1 = α ∧ ∃ m, (x.1, m) ∈ I.actRel p ∧ (m, x.2) ∈ evalGS I ⟨β, tl⟩}

/-- Membership in `evalGS I (single α)`. -/
theorem mem_evalGS_single {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) (α : Atom T) (s s' : S) :
    (s, s') ∈ evalGS I (GuardedString.single α) ↔ s = s' ∧ I.stateAtom s = α := by
  rw [← GuardedString.mk_nil]
  simp [evalGS]

/-- Membership in `evalGS I (cons α p w)`. -/
theorem mem_evalGS_cons {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) (α : Atom T) (p : A) (w : GuardedString T A) (s s' : S) :
    (s, s') ∈ evalGS I (GuardedString.cons α p w) ↔
      I.stateAtom s = α ∧ ∃ m, (s, m) ∈ I.actRel p ∧ (m, s') ∈ evalGS I w := by
  rcases w with ⟨β, tl⟩
  rw [← GuardedString.mk_cons]
  simp [evalGS]

/-- Every pair `(s, s') ∈ evalGS I w` satisfies `I.stateAtom s = w.head` and
`I.stateAtom s' = w.last`. -/
theorem evalGS_atoms {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) {w : GuardedString T A} {s s' : S} (h : (s, s') ∈ evalGS I w) :
    I.stateAtom s = w.head ∧ I.stateAtom s' = w.last := by
  induction w using GuardedString.ind generalizing s with
  | hsingle α =>
    rw [mem_evalGS_single] at h
    rcases h with ⟨rfl, hα⟩
    simp only [GuardedString.head_single, GuardedString.last_single]
    exact ⟨hα, hα⟩
  | hcons α p w ih =>
    rw [mem_evalGS_cons] at h
    rcases h with ⟨hα, m, _, hrest⟩
    have ⟨_, hlast⟩ := ih hrest
    simp only [GuardedString.head_cons, GuardedString.last_cons]
    exact ⟨hα, hlast⟩

/-- Concatenating two compatible guarded strings corresponds to relational composition. -/
theorem evalGS_concat {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) {w₁ w₂ : GuardedString T A} (h : w₁.last = w₂.head) :
    evalGS I (w₁.concat w₂) = SetRel.comp (evalGS I w₁) (evalGS I w₂) := by
  induction w₁ using GuardedString.ind with
  | hsingle α =>
    rw [GuardedString.last_single] at h
    rw [GuardedString.single_concat h]
    ext ⟨s, s'⟩
    rw [SetRel.mem_comp]
    constructor
    · intro hs
      exact ⟨s, (mem_evalGS_single I α s s).mpr ⟨rfl, (evalGS_atoms I hs).1.trans h.symm⟩, hs⟩
    · rintro ⟨m, hm₁, hm₂⟩
      rw [mem_evalGS_single] at hm₁
      exact hm₁.1 ▸ hm₂
  | hcons α p w ih =>
    rw [GuardedString.last_cons] at h
    ext ⟨s, s'⟩
    rw [GuardedString.cons_concat, mem_evalGS_cons, ih h]
    simp only [SetRel.mem_comp, mem_evalGS_cons]
    constructor
    · rintro ⟨hα, m, hpm, m', hm₁, hm₂⟩
      exact ⟨m', ⟨hα, m, hpm, hm₁⟩, hm₂⟩
    · rintro ⟨m', ⟨hα, m, hpm, hm₁⟩, hm₂⟩
      exact ⟨hα, m, hpm, m', hm₁, hm₂⟩

private theorem evalGS_biUnion_fusion {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) (L₁ L₂ : GuardedLang T A) :
    (⋃ w ∈ fusion L₁ L₂, evalGS I w) =
      SetRel.comp (⋃ w ∈ L₁, evalGS I w) (⋃ w ∈ L₂, evalGS I w) := by
  ext ⟨s, s'⟩
  simp only [Set.mem_iUnion, SetRel.mem_comp, mem_fusion]
  constructor
  · rintro ⟨w, ⟨w₁, hw₁, w₂, hw₂, hlast, rfl⟩, h⟩
    rw [evalGS_concat I hlast, SetRel.mem_comp] at h
    rcases h with ⟨m, h₁, h₂⟩
    exact ⟨m, ⟨w₁, hw₁, h₁⟩, ⟨w₂, hw₂, h₂⟩⟩
  · rintro ⟨m, ⟨w₁, hw₁, h₁⟩, ⟨w₂, hw₂, h₂⟩⟩
    have hlast : w₁.last = w₂.head :=
      (evalGS_atoms I h₁).2.symm.trans (evalGS_atoms I h₂).1
    refine ⟨w₁.concat w₂, ⟨w₁, hw₁, w₂, hw₂, hlast, rfl⟩, ?_⟩
    rw [evalGS_concat I hlast, SetRel.mem_comp]
    exact ⟨m, h₁, h₂⟩

private theorem evalGS_biUnion_fusionPow {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) (L : GuardedLang T A) (n : ℕ) :
    ∀ s s', (s, s') ∈ (⋃ w ∈ fusionPow L n, evalGS I w) →
      (s, s') ∈ relStar (⋃ w ∈ L, evalGS I w) := by
  induction n with
  | zero =>
    intro s s' h
    simp only [fusionPow_zero, Set.mem_iUnion] at h
    rcases h with ⟨w, hw, h⟩
    rw [mem_guardLangOne] at hw
    rcases hw with ⟨α, rfl⟩
    rw [mem_evalGS_single] at h
    rcases h with ⟨rfl, _⟩
    exact mem_relStar.mpr Relation.ReflTransGen.refl
  | succ n ih =>
    intro s s' h
    rw [fusionPow_succ, evalGS_biUnion_fusion, SetRel.mem_comp] at h
    rcases h with ⟨m, hm₁, hm₂⟩
    exact mem_relStar.mpr (Relation.ReflTransGen.tail (mem_relStar.mp (ih s m hm₁)) hm₂)

private theorem relStar_subset_evalGS_biUnion_fusionStar {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) (L : GuardedLang T A) :
    relStar (⋃ w ∈ L, evalGS I w) ⊆ ⋃ w ∈ fusionStar L, evalGS I w := by
  rintro ⟨s, s'⟩ h
  rw [mem_relStar] at h
  induction h with
  | refl =>
    simp only [Set.mem_iUnion, mem_fusionStar]
    refine ⟨GuardedString.single (I.stateAtom s),
      ⟨0, by rw [fusionPow_zero]; exact single_mem_guardLangOne _⟩, ?_⟩
    exact (mem_evalGS_single I (I.stateAtom s) s s).mpr ⟨rfl, rfl⟩
  | @tail b c _ hbc ih =>
    simp only [Set.mem_iUnion, mem_fusionStar] at ih ⊢
    rcases ih with ⟨w₁, ⟨n, hn⟩, hw₁⟩
    simp only [Set.mem_iUnion] at hbc
    rcases hbc with ⟨w₂, hw₂, hw₂_eval⟩
    have hlast : w₁.last = w₂.head :=
      (evalGS_atoms I hw₁).2.symm.trans (evalGS_atoms I hw₂_eval).1
    refine ⟨w₁.concat w₂,
      ⟨n + 1, by rw [fusionPow_succ, mem_fusion]; exact ⟨w₁, hn, w₂, hw₂, hlast, rfl⟩⟩, ?_⟩
    rw [evalGS_concat I hlast, SetRel.mem_comp]
    exact ⟨b, hw₁, hw₂_eval⟩

/-- Adequacy relating relational semantics to guarded language semantics: for every
interpretation `I` and KAT expression `e`, `⟦e⟧_I = ⋃_{w ∈ ⟦e⟧} evalGS I w`. -/
theorem relSem_eq_biUnion_evalGS {T : Type u} {A : Type v} {S : Type w}
    (I : RelInterp T A S) (e : KATExp T A) :
    relSem I e = ⋃ w ∈ guardLang e, evalGS I w := by
  induction e with
  | test b =>
    ext ⟨s, s'⟩
    simp only [relSem_test, guardLang_test, mem_relSemBExp, Set.mem_iUnion, mem_guardLangBExp]
    constructor
    · rintro ⟨rfl, hb⟩
      exact ⟨GuardedString.single (I.stateAtom s), ⟨I.stateAtom s, hb, rfl⟩,
        (mem_evalGS_single I _ s s).mpr ⟨rfl, rfl⟩⟩
    · rintro ⟨w, ⟨α, hα, rfl⟩, h⟩
      rw [mem_evalGS_single] at h
      rcases h with ⟨rfl, hst⟩
      exact ⟨rfl, hst.symm ▸ hα⟩
  | act p =>
    ext ⟨s, s'⟩
    simp only [relSem_act, guardLang_act, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨GuardedString.step (I.stateAtom s) p (I.stateAtom s'),
        ⟨I.stateAtom s, I.stateAtom s', rfl⟩, ?_⟩
      have hstep : GuardedString.step (I.stateAtom s) p (I.stateAtom s') =
          GuardedString.cons (I.stateAtom s) p (GuardedString.single (I.stateAtom s')) := by
        rw [GuardedString.cons_eq_concat_step, GuardedString.head_single,
          GuardedString.concat_single]
      rw [hstep, mem_evalGS_cons]
      exact ⟨rfl, s', h, (mem_evalGS_single I _ s' s').mpr ⟨rfl, rfl⟩⟩
    · rintro ⟨w, ⟨α, β, rfl⟩, h⟩
      have hstep : GuardedString.step α p β =
          GuardedString.cons α p (GuardedString.single β) := by
        rw [GuardedString.cons_eq_concat_step, GuardedString.head_single,
          GuardedString.concat_single]
      rw [hstep, mem_evalGS_cons] at h
      rcases h with ⟨_, m, hsm, hm⟩
      rw [mem_evalGS_single] at hm
      exact hm.1 ▸ hsm
  | add e f ihe ihf =>
    ext p
    simp only [relSem_add, guardLang_add, Set.mem_union, ihe, ihf, Set.mem_iUnion]
    constructor
    · rintro (⟨w, hw, hp⟩ | ⟨w, hw, hp⟩)
      · exact ⟨w, Or.inl hw, hp⟩
      · exact ⟨w, Or.inr hw, hp⟩
    · rintro ⟨w, hw | hw, hp⟩
      · exact Or.inl ⟨w, hw, hp⟩
      · exact Or.inr ⟨w, hw, hp⟩
  | mul e f ihe ihf =>
    rw [relSem_mul, guardLang_mul, ihe, ihf, evalGS_biUnion_fusion]
  | star e ihe =>
    rw [relSem_star, guardLang_star, ihe]
    apply Set.Subset.antisymm
    · exact relStar_subset_evalGS_biUnion_fusionStar I (guardLang e)
    · rintro ⟨s, s'⟩ h
      simp only [Set.mem_iUnion, mem_fusionStar] at h
      rcases h with ⟨w, ⟨n, hn⟩, hw⟩
      exact evalGS_biUnion_fusionPow I (guardLang e) n s s'
        (Set.mem_iUnion₂.2 ⟨w, hn, hw⟩)

/-! ## Canonical functional path interpretation for a guarded string -/

private def gsAtomAt {T : Type u} {A : Type v} (u : GuardedString T A) :
    Fin (u.length + 1) → Atom T
  | ⟨0, _⟩ => u.head
  | ⟨i + 1, hi⟩ =>
      let hlt : i < u.tail.length := by
        rw [← GuardedString.length_eq_tail_length]
        exact Nat.lt_of_succ_lt_succ hi
      (u.tail.get ⟨i, hlt⟩).2

private def gsActAt {T : Type u} {A : Type v} (u : GuardedString T A)
    (i : Fin u.length) : A :=
  (u.tail.get ⟨i.val, by rw [← GuardedString.length_eq_tail_length]; exact i.isLt⟩).1

private def gsSuffix {T : Type u} {A : Type v} (u : GuardedString T A)
    (i : Fin (u.length + 1)) : GuardedString T A :=
  ⟨gsAtomAt u i, u.tail.drop i.val⟩

private theorem gsSuffix_zero {T : Type u} {A : Type v} (u : GuardedString T A) :
    gsSuffix u ⟨0, Nat.zero_lt_succ _⟩ = u := by
  ext
  · rfl
  · simp [gsSuffix]

private theorem gsSuffix_last {T : Type u} {A : Type v} (u : GuardedString T A) :
    gsSuffix u ⟨u.length, Nat.lt_succ_self _⟩ =
      GuardedString.single (gsAtomAt u ⟨u.length, Nat.lt_succ_self _⟩) := by
  ext
  · simp [gsSuffix]
  · simp only [gsSuffix, GuardedString.tail_single, GuardedString.length_eq_tail_length,
      List.drop_length]

private theorem gsSuffix_eq_cons {T : Type u} {A : Type v} (u : GuardedString T A)
    (i : ℕ) (hi : i < u.length) :
    gsSuffix u ⟨i, Nat.lt_succ_of_lt hi⟩ =
      GuardedString.cons (gsAtomAt u ⟨i, Nat.lt_succ_of_lt hi⟩)
        (gsActAt u ⟨i, hi⟩)
        (gsSuffix u ⟨i + 1, Nat.succ_lt_succ hi⟩) := by
  ext
  · simp [gsSuffix]
  · simp only [gsSuffix, GuardedString.tail_cons, gsAtomAt, gsActAt]
    have hi' : i < u.tail.length := by rwa [← GuardedString.length_eq_tail_length]
    have hdrop : u.tail.drop i = u.tail.get ⟨i, hi'⟩ :: u.tail.drop (i + 1) := by
      simp only [List.get_eq_getElem]
      exact List.drop_eq_getElem_cons hi'
    rw [hdrop]

/-- The canonical functional interpretation `pathInterp u` on `ULift (Fin (u.length + 1))`
whose unique path from state `0` to state `u.length` traces out the guarded string `u`. -/
def pathInterp {T : Type u} {A : Type v} (u : GuardedString T A) :
    RelInterp T A (ULift.{w} (Fin (u.length + 1))) where
  actRel p :=
    {x | ∃ (hi : x.1.down.val < u.length),
      x.2.down.val = x.1.down.val + 1 ∧ gsActAt u ⟨x.1.down.val, hi⟩ = p}
  testPred t := {s | t ∈ gsAtomAt u s.down}

/-- `pathInterp u` is a functional interpretation (`main.tex:376, 380`). -/
theorem pathInterp_isFunctional {T : Type u} {A : Type v} (u : GuardedString T A) :
    (pathInterp.{u, v, w} u).IsFunctional := by
  rw [RelInterp.isFunctional_iff]
  intro p
  rw [isFunctional_iff]
  intro s s₁ s₂ h₁ h₂
  rcases h₁ with ⟨_, hval₁, _⟩
  rcases h₂ with ⟨_, hval₂, _⟩
  cases s₁ with | up f₁ =>
  cases s₂ with | up f₂ =>
  congr 1
  exact Fin.ext (hval₁.trans hval₂.symm)

private theorem pathInterp_stateAtom {T : Type u} {A : Type v} (u : GuardedString T A)
    (s : ULift.{w} (Fin (u.length + 1))) :
    (pathInterp.{u, v, w} u).stateAtom s = gsAtomAt u s.down := by
  ext t
  simp [pathInterp]

private theorem mem_evalGS_pathInterp {T : Type u} {A : Type v} (u : GuardedString T A)
    (w : GuardedString T A) (i : Fin (u.length + 1)) :
    (ULift.up.{w} i, ULift.up.{w} ⟨u.length, Nat.lt_succ_self _⟩) ∈
      evalGS (pathInterp.{u, v, w} u) w ↔ w = gsSuffix u i := by
  induction w using GuardedString.ind generalizing i with
  | hsingle α =>
    rw [mem_evalGS_single, pathInterp_stateAtom]
    constructor
    · rintro ⟨heq, hα⟩
      have hi : i = ⟨u.length, Nat.lt_succ_self _⟩ := congrArg ULift.down heq
      subst hi
      rw [gsSuffix_last, hα]
    · intro h
      have hlen : u.tail.drop i.val = [] := by
        simpa [gsSuffix, GuardedString.tail_single] using congrArg GuardedString.tail h.symm
      have hge_tail : u.tail.length ≤ i.val := List.drop_eq_nil_iff.mp hlen
      have hge : u.length ≤ i.val := by
        have := u.length_eq_tail_length
        omega
      have hi : i = ⟨u.length, Nat.lt_succ_self _⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) hge)
      have hhead : α = gsAtomAt u i := by
        simpa [gsSuffix] using congrArg GuardedString.head h
      exact ⟨congrArg ULift.up hi, hhead.symm⟩
  | hcons α p w ih =>
    rw [mem_evalGS_cons, pathInterp_stateAtom]
    constructor
    · rintro ⟨hα, m, ⟨hi, hmval, hp⟩, hmrest⟩
      have hm : m = ULift.up ⟨i.val + 1, Nat.succ_lt_succ hi⟩ := by
        cases m with | up mf =>
        congr 1
        exact Fin.ext hmval
      rw [hm] at hmrest
      have hrest := (ih ⟨i.val + 1, Nat.succ_lt_succ hi⟩).mp hmrest
      have hsuf := gsSuffix_eq_cons u i.val hi
      have hi_eq : (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (u.length + 1)) = i := Fin.ext rfl
      rw [hi_eq] at hsuf
      rw [hsuf, ← hrest, hα, hp]
    · intro h
      have hne : u.tail.drop i.val ≠ [] := by
        intro hnil
        have htail := congrArg GuardedString.tail h
        simp [gsSuffix, hnil] at htail
      have hi : i.val < u.length := by
        by_contra hge
        have hlen_eq := u.length_eq_tail_length
        exact hne (List.drop_eq_nil_iff.mpr (by omega))
      have hsuf := gsSuffix_eq_cons u i.val hi
      have hi_eq : (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (u.length + 1)) = i := Fin.ext rfl
      rw [hi_eq] at hsuf
      rw [hsuf] at h
      obtain ⟨hα, hp, hrest⟩ := GuardedString.cons_inj h
      refine ⟨hα.symm, ULift.up ⟨i.val + 1, Nat.succ_lt_succ hi⟩, ⟨hi, rfl, hp.symm⟩, ?_⟩
      exact (ih ⟨i.val + 1, Nat.succ_lt_succ hi⟩).mpr hrest

/-- Evaluation of any KAT expression `e` on the canonical path interpretation `pathInterp u`
decides membership `u ∈ ⟦e⟧`. -/
theorem mem_relSem_pathInterp_iff {T : Type u} {A : Type v} (u : GuardedString T A)
    (e : KATExp T A) :
    (ULift.up.{w} ⟨0, Nat.zero_lt_succ _⟩, ULift.up.{w} ⟨u.length, Nat.lt_succ_self _⟩) ∈
      relSem (pathInterp.{u, v, w} u) e ↔ u ∈ guardLang e := by
  rw [relSem_eq_biUnion_evalGS]
  simp only [Set.mem_iUnion, mem_evalGS_pathInterp, gsSuffix_zero]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hu
    exact ⟨u, hu, rfl⟩

/-- Kozen–Smith equivalence between guarded language semantics and universal relational semantics
of KAT expressions (`main.tex:263`): `⟦e⟧ = ⟦f⟧` iff `⟦e⟧_I = ⟦f⟧_I` for all relational
interpretations `I`. -/
theorem guardLang_eq_iff_forall_relSem_eq {T : Type u} {A : Type v} (e f : KATExp T A) :
    guardLang e = guardLang f ↔
      ∀ (S : Type w) (I : RelInterp T A S), relSem I e = relSem I f := by
  constructor
  · intro h S I
    rw [relSem_eq_biUnion_evalGS, relSem_eq_biUnion_evalGS, h]
  · intro h
    ext u
    rw [← mem_relSem_pathInterp_iff.{u, v, w} u e,
      ← mem_relSem_pathInterp_iff.{u, v, w} u f,
      h _ (pathInterp.{u, v, w} u)]

/-! ## GKAT functional relational semantics and direct `PFun` semantics (`main.tex:375-380`) -/

/-- If `I` is a functional interpretation, then every GKAT expression `e` denotes a functional
relation (`main.tex:376`). -/
theorem gkatRelSem_isFunctional {T : Type u} {A : Type v} {S : Type w}
    {I : RelInterp T A S} (hI : I.IsFunctional) (e : GExp T A) :
    IsFunctional (gkatRelSem I e) := by
  rw [RelInterp.isFunctional_iff] at hI
  rw [gkatRelSem_eq_relSem_toKAT]
  induction e with
  | test b =>
    rw [isFunctional_iff]
    intro s s₁ s₂ h₁ h₂
    rw [GExp.toKAT_test, relSem_test, mem_relSemBExp] at h₁ h₂
    exact h₁.1.symm.trans h₂.1
  | act p =>
    rw [GExp.toKAT_act, relSem_act]
    exact hI p
  | ite b e f ihe ihf =>
    rw [isFunctional_iff] at ihe ihf ⊢
    intro s s₁ s₂ h₁ h₂
    rw [GExp.toKAT_ite, relSem_ite] at h₁ h₂
    rcases h₁ with ⟨hb₁, he₁⟩ | ⟨hnb₁, hf₁⟩
    · rcases h₂ with ⟨_, he₂⟩ | ⟨hnb₂, _⟩
      · exact ihe he₁ he₂
      · exact (hnb₂ hb₁).elim
    · rcases h₂ with ⟨hb₂, _⟩ | ⟨_, hf₂⟩
      · exact (hnb₁ hb₂).elim
      · exact ihf hf₁ hf₂
  | seq e f ihe ihf =>
    rw [isFunctional_iff] at ihe ihf ⊢
    intro s s₁ s₂ h₁ h₂
    rw [GExp.toKAT_seq, relSem_mul, SetRel.mem_comp] at h₁ h₂
    rcases h₁ with ⟨m₁, he₁, hf₁⟩
    rcases h₂ with ⟨m₂, he₂, hf₂⟩
    have hm : m₁ = m₂ := ihe he₁ he₂
    exact ihf (hm ▸ hf₁) hf₂
  | loop b e ihe =>
    rw [isFunctional_iff] at ihe ⊢
    intro s s₁ s₂ h₁ h₂
    rw [GExp.toKAT_loop, whileKAT_eq, relSem_mul, SetRel.mem_comp] at h₁ h₂
    rcases h₁ with ⟨m₁, hstar₁, hnot₁⟩
    rcases h₂ with ⟨m₂, hstar₂, hnot₂⟩
    rw [relSem_test, mem_relSemBExp, BExp.evalAtom_not] at hnot₁ hnot₂
    rcases hnot₁ with ⟨rfl, hnb₁⟩
    rcases hnot₂ with ⟨rfl, hnb₂⟩
    rw [relSem_star, mem_relStar] at hstar₁ hstar₂
    have hstep_func :
        Relator.RightUnique (fun x y ↦ (x, y) ∈ relSem I (.mul (.test b) e.toKAT)) := by
      intro x y₁ y₂ hx₁ hx₂
      rw [relSem_mul, SetRel.mem_comp] at hx₁ hx₂
      rcases hx₁ with ⟨m, hm₁, hy₁⟩
      rcases hx₂ with ⟨m', hm₂, hy₂⟩
      rw [relSem_test, mem_relSemBExp] at hm₁ hm₂
      exact ihe (hm₁.1 ▸ hy₁) (hm₂.1 ▸ hy₂)
    have htot := Relation.ReflTransGen.total_of_right_unique hstep_func hstar₁ hstar₂
    rcases htot with h12 | h21
    · cases h12 using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head a c hac _ _ =>
        rw [relSem_mul, SetRel.mem_comp] at hac
        rcases hac with ⟨_, hm, _⟩
        rw [relSem_test, mem_relSemBExp] at hm
        exact (hnb₁ hm.2).elim
    · cases h21 using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head a c hac _ _ =>
        rw [relSem_mul, SetRel.mem_comp] at hac
        rcases hac with ⟨_, hm, _⟩
        rw [relSem_test, mem_relSemBExp] at hm
        exact (hnb₂ hm.2).elim

/-- Direct partial-function semantics `⟦e⟧_(σ, τ) : S →. S` of GKAT expressions using Mathlib's
`PFun` (`PFun.comp` for sequencing and `PFun.fix` for guarded loops; `main.tex:377-379`). -/
noncomputable def pfunSem {T : Type u} {A : Type v} {S : Type w}
    (σ : A → S →. S) (τ : T → Set S) : GExp T A → (S →. S)
  | .test b => fun s ↦ ⟨b.evalAtom {t | s ∈ τ t}, fun _ ↦ s⟩
  | .act p => σ p
  | .ite b e f => fun s ↦
      @ite (Part S) (b.evalAtom {t | s ∈ τ t}) (Classical.propDecidable _)
        (pfunSem σ τ e s) (pfunSem σ τ f s)
  | .seq e f => (pfunSem σ τ f).comp (pfunSem σ τ e)
  | .loop b e =>
      PFun.fix fun s ↦
        @ite (Part (S ⊕ S)) (b.evalAtom {t | s ∈ τ t}) (Classical.propDecidable _)
          ((pfunSem σ τ e s).map Sum.inr) (Part.some (Sum.inl s))

private theorem mem_pfun_graph' {α β : Type*} (f : α →. β) (a : α) (b : β) :
    (a, b) ∈ f.graph' ↔ b ∈ f a := Iff.rfl

/-- The graph of the direct partial-function semantics `pfunSem σ τ e` equals the relational
semantics `gkatRelSem` under the corresponding functional interpretation (`main.tex:376-379`). -/
theorem pfunSem_graph'_eq_gkatRelSem {T : Type u} {A : Type v} {S : Type w}
    (σ : A → S →. S) (τ : T → Set S) (e : GExp T A) :
    (pfunSem σ τ e).graph' = gkatRelSem ⟨fun p ↦ (σ p).graph', τ⟩ e := by
  let I : RelInterp T A S := ⟨fun p ↦ (σ p).graph', τ⟩
  have hAtom : ∀ s : S, I.stateAtom s = {t | s ∈ τ t} := by
    intro s; ext t; simp [I]
  rw [gkatRelSem_eq_relSem_toKAT]
  induction e with
  | test b =>
    ext ⟨s, s'⟩
    rw [mem_pfun_graph', GExp.toKAT_test, relSem_test, mem_relSemBExp, hAtom]
    simp only [pfunSem, Part.mem_mk_iff]
    constructor
    · rintro ⟨hb, rfl⟩
      exact ⟨rfl, hb⟩
    · rintro ⟨rfl, hb⟩
      exact ⟨hb, rfl⟩
  | act p =>
    rw [GExp.toKAT_act, relSem_act]
    rfl
  | ite b e f ihe ihf =>
    ext ⟨s, s'⟩
    rw [mem_pfun_graph', GExp.toKAT_ite, relSem_ite, Set.mem_union]
    simp only [Set.mem_ofPred_eq, ← ihe, ← ihf]
    have hs : ({ actRel := fun p ↦ (σ p).graph', testPred := τ } : RelInterp T A S).stateAtom s =
        {t | s ∈ τ t} := hAtom s
    rw [hs, mem_pfun_graph', mem_pfun_graph']
    change s' ∈ @ite (Part S) (b.evalAtom {t | s ∈ τ t}) (Classical.propDecidable _)
      (pfunSem σ τ e s) (pfunSem σ τ f s) ↔ _
    by_cases hb : b.evalAtom {t | s ∈ τ t}
    · simp [hb]
    · simp [hb]
  | seq e f ihe ihf =>
    ext ⟨s, s'⟩
    rw [mem_pfun_graph', GExp.toKAT_seq, relSem_mul, SetRel.mem_comp]
    have hcomp : s' ∈ pfunSem σ τ (.seq e f) s ↔ ∃ m ∈ pfunSem σ τ e s, s' ∈ pfunSem σ τ f m := by
      exact Part.mem_bind_iff (f := pfunSem σ τ e s) (g := fun m ↦ pfunSem σ τ f m)
    rw [hcomp]
    constructor
    · rintro ⟨m, hm₁, hm₂⟩
      exact ⟨m, by rwa [← ihe, mem_pfun_graph'], by rwa [← ihf, mem_pfun_graph']⟩
    · rintro ⟨m, hm₁, hm₂⟩
      exact ⟨m, by rwa [← ihe, mem_pfun_graph'] at hm₁, by rwa [← ihf, mem_pfun_graph'] at hm₂⟩
  | loop b e ihe =>
    let stepFn : S →. S ⊕ S := fun s ↦
      @ite (Part (S ⊕ S)) (b.evalAtom {t | s ∈ τ t}) (Classical.propDecidable _)
        ((pfunSem σ τ e s).map Sum.inr) (Part.some (Sum.inl s))
    have hstep_inl : ∀ s t, Sum.inl t ∈ stepFn s ↔ ¬ b.evalAtom (I.stateAtom s) ∧ s = t := by
      intro s t
      dsimp only [stepFn]
      rw [hAtom]
      by_cases hb : b.evalAtom {t | s ∈ τ t}
      · simp [hb]
      · simp [hb, eq_comm]
    have hstep_inr : ∀ s m, Sum.inr m ∈ stepFn s ↔
        (s, m) ∈ relSem I (.mul (.test b) e.toKAT) := by
      intro s m
      dsimp only [stepFn]
      rw [relSem_mul, SetRel.mem_comp]
      by_cases hb : b.evalAtom {t | s ∈ τ t}
      · simp only [hb, ↓reduceIte, Part.mem_map_iff, Sum.inr.injEq, exists_eq_right]
        constructor
        · intro hm
          refine ⟨s, ?_, ?_⟩
          · rw [relSem_test, mem_relSemBExp, hAtom]
            exact ⟨rfl, hb⟩
          · rw [← ihe, mem_pfun_graph']
            exact hm
        · rintro ⟨x, hx, hm⟩
          rw [relSem_test, mem_relSemBExp] at hx
          rw [← ihe, mem_pfun_graph'] at hm
          exact hx.1 ▸ hm
      · simp only [hb, ↓reduceIte, Part.mem_some_iff, reduceCtorEq, false_iff]
        rintro ⟨_, hm, _⟩
        rw [relSem_test, mem_relSemBExp, hAtom] at hm
        exact hb hm.2
    ext ⟨s, s'⟩
    rw [mem_pfun_graph', GExp.toKAT_loop, whileKAT_eq, relSem_mul, SetRel.mem_comp]
    change s' ∈ PFun.fix stepFn s ↔ _
    constructor
    · intro h
      refine PFun.fixInduction' h ?_ ?_
      · intro a ha
        obtain ⟨hnb, rfl⟩ := (hstep_inl a s').mp ha
        refine ⟨a, ?_, ?_⟩
        · rw [relSem_star, mem_relStar]
        · rw [relSem_test, mem_relSemBExp, BExp.evalAtom_not]
          exact ⟨rfl, hnb⟩
      · intro a₀ a₁ _ hstep ih
        rcases ih with ⟨m, hstar, hnot⟩
        rw [relSem_star, mem_relStar] at hstar
        refine ⟨m, ?_, hnot⟩
        rw [relSem_star, mem_relStar]
        exact Relation.ReflTransGen.head ((hstep_inr a₀ a₁).mp hstep) hstar
    · rintro ⟨m, hstar, hnot⟩
      rw [relSem_test, mem_relSemBExp, BExp.evalAtom_not] at hnot
      rcases hnot with ⟨rfl, hnb⟩
      rw [relSem_star, mem_relStar] at hstar
      induction hstar using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact PFun.fix_stop ((hstep_inl m m).mpr ⟨hnb, rfl⟩)
      | @head a c hac _ ih =>
        rw [PFun.mem_fix_iff]
        exact Or.inr ⟨c, (hstep_inr a c).mpr hac, ih⟩

/-- Guarded language equivalence of GKAT expressions coincides with universal equality over
functional relational interpretations (`main.tex:380`). -/
theorem gkatGuardLang_eq_iff_forall_functional_relSem_eq {T : Type u} {A : Type v}
    (e f : GExp T A) :
    gkatGuardLang e = gkatGuardLang f ↔
      ∀ (S : Type w) (I : RelInterp T A S), I.IsFunctional → gkatRelSem I e = gkatRelSem I f := by
  constructor
  · intro h S I _
    rw [gkatRelSem_eq_relSem_toKAT, gkatRelSem_eq_relSem_toKAT,
      relSem_eq_biUnion_evalGS, relSem_eq_biUnion_evalGS]
    rw [gkatGuardLang_eq_guardLang_toKAT, gkatGuardLang_eq_guardLang_toKAT] at h
    rw [h]
  · intro h
    rw [gkatGuardLang_eq_guardLang_toKAT, gkatGuardLang_eq_guardLang_toKAT]
    ext u
    have heq := h _ (pathInterp.{u, v, w} u) (pathInterp_isFunctional.{u, v, w} u)
    rw [gkatRelSem_eq_relSem_toKAT, gkatRelSem_eq_relSem_toKAT] at heq
    rw [← mem_relSem_pathInterp_iff.{u, v, w} u e.toKAT,
      ← mem_relSem_pathInterp_iff.{u, v, w} u f.toKAT, heq]

/-- Guarded language equivalence of GKAT expressions coincides with universal equality under
direct `PFun` partial-function interpretations (`main.tex:377-380`). -/
theorem gkatGuardLang_eq_iff_forall_pfunSem_eq {T : Type u} {A : Type v} (e f : GExp T A) :
    gkatGuardLang e = gkatGuardLang f ↔
      ∀ (S : Type w) (σ : A → S →. S) (τ : T → Set S), pfunSem σ τ e = pfunSem σ τ f := by
  rw [gkatGuardLang_eq_iff_forall_functional_relSem_eq.{u, v, w}]
  constructor
  · intro h S σ τ
    have hI : (RelInterp.mk (fun p ↦ (σ p).graph') τ).IsFunctional := by
      rw [RelInterp.isFunctional_iff]
      intro p
      rw [isFunctional_iff]
      intro s s₁ s₂ h₁ h₂
      rw [mem_pfun_graph'] at h₁ h₂
      exact Part.mem_unique h₁ h₂
    have hgr := h S ⟨fun p ↦ (σ p).graph', τ⟩ hI
    rw [← pfunSem_graph'_eq_gkatRelSem, ← pfunSem_graph'_eq_gkatRelSem] at hgr
    funext s
    ext s'
    have hmem : (s, s') ∈ (pfunSem σ τ e).graph' ↔ (s, s') ∈ (pfunSem σ τ f).graph' := by
      rw [hgr]
    simpa [mem_pfun_graph'] using hmem
  · intro h S I hI
    rw [RelInterp.isFunctional_iff] at hI
    let σ : A → S →. S := fun p s ↦ ⟨∃ s', (s, s') ∈ I.actRel p, fun h ↦ Classical.choose h⟩
    have hgraph : (fun p ↦ (σ p).graph') = I.actRel := by
      funext p
      ext ⟨s, s'⟩
      rw [mem_pfun_graph']
      dsimp only [σ]
      rw [Part.mem_mk_iff]
      constructor
      · rintro ⟨hex, rfl⟩
        exact Classical.choose_spec hex
      · intro hs
        have hex : ∃ y, (s, y) ∈ I.actRel p := ⟨s', hs⟩
        exact ⟨hex, (isFunctional_iff.mp (hI p)) (Classical.choose_spec hex) hs⟩
    have hIeq : (⟨fun p ↦ (σ p).graph', I.testPred⟩ : RelInterp T A S) = I := by
      ext1
      · exact hgraph
      · rfl
    rw [← hIeq, ← pfunSem_graph'_eq_gkatRelSem, ← pfunSem_graph'_eq_gkatRelSem, h S σ I.testPred]

/-! ## Determinism of Figure 2 and separation from classical determinism (`main.tex:384-385`) -/

/-- The automaton of Figure 2 (`exampleAutomaton`) is GKAT-deterministic whenever `α ≠ β`
(`main.tex:384`). -/
theorem exampleAutomaton_isDeterministic {T : Type u} {A : Type v}
    {α β : Atom T} (hαβ : α ≠ β) (p₁ p₂ : A) :
    (exampleAutomaton α β p₁ p₂).IsDeterministic := by
  rw [GSAutomaton.isDeterministic_iff]
  refine ⟨?_, ?_⟩
  · intro q γ p q' hacc hstep
    rw [exampleAutomaton_accept_iff] at hacc
    rw [exampleAutomaton_step_iff] at hstep
    rcases hacc with ⟨rfl, rfl⟩
    rcases hstep with ⟨h0, _, _, _⟩ | ⟨_, hβα, _, _⟩ | ⟨h0, _, _, _⟩
    · exact absurd h0 (by decide)
    · exact hαβ hβα.symm
    · exact absurd h0 (by decide)
  · intro q γ a₁ q₁ a₂ q₂ h₁ h₂
    rw [exampleAutomaton_step_iff] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rcases h₂ with ⟨_, _, rfl, rfl⟩ | ⟨h0, _, _, _⟩ | ⟨_, hαβ', _, _⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd h0 (by decide)
      · exact (hαβ hαβ').elim
    · rcases h₂ with ⟨h0, _, _, _⟩ | ⟨_, _, rfl, rfl⟩ | ⟨h0, _, _, _⟩
      · exact absurd h0 (by decide)
      · exact ⟨rfl, rfl⟩
      · exact absurd h0 (by decide)
    · rcases h₂ with ⟨_, hβα, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨_, _, rfl, rfl⟩
      · exact (hαβ hβα.symm).elim
      · exact absurd h0 (by decide)
      · exact ⟨rfl, rfl⟩

/-- Classical determinism does not imply GKAT determinism (`main.tex:385`): a single-state
automaton with two distinct actions `p₁ ≠ p₂` enabled on the same atom `α` is classically
deterministic yet not GKAT-deterministic. -/
theorem classicallyDeterministic_not_implies_deterministic :
    ∃ (M : GSAutomaton PUnit (Fin 2) PUnit),
      M.IsClassicallyDeterministic ∧ ¬ M.IsDeterministic := by
  let M : GSAutomaton PUnit (Fin 2) PUnit :=
    { step := fun _ γ p _ ↦ γ = ∅ ∧ (p = 0 ∨ p = 1)
      accept := fun _ _ ↦ False }
  refine ⟨M, ?_, ?_⟩
  · rw [GSAutomaton.isClassicallyDeterministic_iff]
    intro _ _ _ q₁ q₂ _ _
    cases q₁; cases q₂; rfl
  · intro hdet
    rw [GSAutomaton.isDeterministic_iff] at hdet
    have h01 := hdet.2 PUnit.unit ∅ 0 PUnit.unit 1 PUnit.unit ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
    exact absurd h01.1 (by decide)

end Papers.arxiv_2507_07480
