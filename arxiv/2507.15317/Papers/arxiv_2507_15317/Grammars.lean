module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, Walaa Yasin, "On some Classes
   of Reversible 2-head Automata", arXiv:2507.15317, https://arxiv.org/abs/2507.15317, DOI:
   https://doi.org/10.4204/EPTCS.422.7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15317.Defs
public import Papers.arxiv_2507_15317.BasicProperties

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Left Deterministic Linear Grammars and Theorem 12 (Section 5)

This module formalizes the left deterministic linear grammar (`LDLL`) results of Section 5 of
Nagy and Yasin (`arXiv:2507.15317`):

## Main results
* `Papers.arxiv_2507_15317.ldll_subset_twoDetLIN`: `LDLL ⊆ 2detLIN` (Theorem 12, part 1).
* `Papers.arxiv_2507_15317.langBinarySep_mem_twoDetLIN` and
  `Papers.arxiv_2507_15317.langBinarySep_not_mem_ldll`: binary separating language for
  `LDLL ⊂ 2detLIN`.
* `Papers.arxiv_2507_15317.ldll_ssubset_twoDetLIN`: proper inclusion `LDLL ⊂ 2detLIN` over
  any nontrivial alphabet (Theorem 12, part 2).
* `Papers.arxiv_2507_15317.langABAC_mem_twoDetLIN` and
  `Papers.arxiv_2507_15317.langABAC_not_mem_ldll`: Figure 1 example `L_{ab+ac} ∈ 2detLIN \ LDLL`.
* `Papers.arxiv_2507_15317.langAB_mem_ldll`: `L_{ab} ∈ LDLL` (Proposition 2).

## References
* Benedek Nagy, Walaa Yasin, *On some Classes of Reversible 2-head Automata*, EPTCS 422,
  DOI `10.4204/EPTCS.422.7`, `arXiv:2507.15317`.
-/

public section

namespace Papers.arxiv_2507_15317

open TwoHeadAutomaton

variable {V : Type*}

/-! ### Left Deterministic Linear Grammar Derivation Mechanics -/

private lemma map_terminal_injective {N : Type*} {u v : List V}
    (h : u.map (Symbol.terminal : V → Symbol V N) = v.map Symbol.terminal) : u = v :=
  List.map_injective_iff.mpr (fun _ _ h' ↦ Symbol.terminal.inj h') h

private lemma not_produces_of_all_terminal (g : ContextFreeGrammar V) (u : List V)
    (v : List (Symbol V g.NT)) : ¬ g.Produces (u.map Symbol.terminal) v := by
  rintro ⟨r, _, hrew⟩
  have hmem := hrew.nonterminal_input_mem
  simp only [List.mem_map] at hmem
  rcases hmem with ⟨_, _, hcontra⟩
  cases hcontra

private lemma derives_terminal_eq (g : ContextFreeGrammar V) {u w : List V}
    (h : g.Derives (u.map Symbol.terminal) (w.map Symbol.terminal)) : u = w := by
  rcases h.eq_or_head with heq | ⟨v, hprod, _⟩
  · exact map_terminal_injective heq
  · exact (not_produces_of_all_terminal g u v hprod).elim

private lemma rewrites_framed_nonterminal {N : Type*} {r : ContextFreeRule V N}
    {p q : List V} {T : N} {s : List (Symbol V N)}
    (h : r.Rewrites
      (p.map Symbol.terminal ++ [Symbol.nonterminal T] ++ q.map Symbol.terminal) s) :
    r.input = T ∧ s = p.map Symbol.terminal ++ r.output ++ q.map Symbol.terminal := by
  induction p generalizing s with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.cons_append] at h ⊢
    cases h with
    | head _ => exact ⟨rfl, rfl⟩
    | cons _ h' =>
      have hmem := h'.nonterminal_input_mem
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨_, _, hcontra⟩
      cases hcontra
  | cons x p' ih =>
    simp only [List.map_cons, List.cons_append] at h ⊢
    cases h with
    | cons _ h' =>
      rcases ih h' with ⟨h1, h2⟩
      exact ⟨h1, by rw [h2]⟩

private lemma ldlg_derives_framed {g : ContextFreeGrammar V}
    (hg : IsLeftDeterministicLinear g) {p q w : List V} {T : g.NT}
    (h : g.Derives
      (p.map Symbol.terminal ++ [Symbol.nonterminal T] ++ q.map Symbol.terminal)
      (w.map Symbol.terminal)) :
    ∃ w' : List V, w = p ++ w' ++ q ∧
      g.Derives [Symbol.nonterminal T] (w'.map Symbol.terminal) := by
  generalize hs :
    p.map Symbol.terminal ++ [Symbol.nonterminal T] ++ q.map Symbol.terminal = s at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing p q T with
  | refl =>
    have hmem : Symbol.nonterminal T ∈ w.map Symbol.terminal := by
      rw [← hs]
      simp
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨_, _, hcontra⟩
    cases hcontra
  | @head s₁ s₂ hprod hrest ih =>
    subst hs
    rcases hprod with ⟨r, hr, hrew⟩
    rcases rewrites_framed_nonterminal hrew with ⟨hrin, rfl⟩
    rcases (isLeftDeterministicLinear_iff.mp hg).1 r hr with hnil | ⟨a, T', u, hout⟩
    · rw [hnil, List.append_nil, ← List.map_append] at hrest
      have hw : p ++ q = w := derives_terminal_eq g hrest
      refine ⟨[], by simp [hw], ?_⟩
      have hreq : r = ⟨T, []⟩ := ContextFreeRule.ext hrin hnil
      have h1 : g.Produces [Symbol.nonterminal T] [] :=
        ⟨⟨T, []⟩, hreq ▸ hr, ContextFreeRule.Rewrites.input_output⟩
      exact h1.single
    · have hs' :
          (p ++ [a]).map Symbol.terminal ++ [Symbol.nonterminal T'] ++
            (u ++ q).map Symbol.terminal =
          p.map Symbol.terminal ++ r.output ++ q.map Symbol.terminal := by
        simp [hout, List.append_assoc]
      rcases ih hs' with ⟨w'', hw'', hder''⟩
      refine ⟨a :: w'' ++ u, by simp [hw'', List.append_assoc], ?_⟩
      have hreq : r = ⟨T, Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩ :=
        ContextFreeRule.ext hrin hout
      have h1 : g.Produces [Symbol.nonterminal T]
          (Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal) :=
        ⟨⟨T, Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩,
          hreq ▸ hr, ContextFreeRule.Rewrites.input_output⟩
      have h2 : g.Derives
          (Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal)
          ((a :: w'' ++ u).map Symbol.terminal) := by
        have hstep := (hder''.append_right (u.map Symbol.terminal)).append_left
          [Symbol.terminal a]
        simpa [List.append_assoc] using hstep
      exact h1.trans_derives h2

private lemma ldlg_derives_terminal_iff {g : ContextFreeGrammar V}
    (hg : IsLeftDeterministicLinear g) (T : g.NT) (w : List V) :
    g.Derives [Symbol.nonterminal T] (w.map Symbol.terminal) ↔
      (w = [] ∧ ⟨T, []⟩ ∈ g.rules) ∨
      ∃ (a : V) (T' : g.NT) (u w' : List V),
        ⟨T, Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩ ∈ g.rules ∧
        w = a :: (w' ++ u) ∧
        g.Derives [Symbol.nonterminal T'] (w'.map Symbol.terminal) := by
  constructor
  · intro hder
    rcases hder.eq_or_head with heq | ⟨s, ⟨r, hr, hrew⟩, hrest⟩
    · have hmem : Symbol.nonterminal T ∈ w.map Symbol.terminal := by
        rw [← heq]; simp
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨_, _, hcontra⟩
      cases hcontra
    · have hrew' : r.Rewrites
          (([] : List V).map Symbol.terminal ++ [Symbol.nonterminal T] ++
            ([] : List V).map Symbol.terminal) s := by
        simpa using hrew
      rcases rewrites_framed_nonterminal hrew' with ⟨hrin, rfl⟩
      simp only [List.map_nil, List.nil_append, List.append_nil] at hrest
      rcases (isLeftDeterministicLinear_iff.mp hg).1 r hr with hnil | ⟨a, T', u, hout⟩
      · rw [hnil] at hrest
        have hrest' : g.Derives (([] : List V).map Symbol.terminal) (w.map Symbol.terminal) :=
          hrest
        have hw : [] = w := derives_terminal_eq g hrest'
        left
        refine ⟨hw.symm, ?_⟩
        have hreq : r = ⟨T, []⟩ := ContextFreeRule.ext hrin hnil
        exact hreq ▸ hr
      · rw [hout] at hrest
        have hrest' : g.Derives
            ([a].map Symbol.terminal ++ [Symbol.nonterminal T'] ++ u.map Symbol.terminal)
            (w.map Symbol.terminal) := by
          simpa using hrest
        rcases ldlg_derives_framed hg hrest' with ⟨w', hw', hder'⟩
        right
        refine ⟨a, T', u, w', ?_, by simpa using hw', hder'⟩
        have hreq : r = ⟨T, Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩ :=
          ContextFreeRule.ext hrin hout
        exact hreq ▸ hr
  · rintro (⟨rfl, hr⟩ | ⟨a, T', u, w', hr, rfl, hder'⟩)
    · have h1 : g.Produces [Symbol.nonterminal T] [] :=
        ⟨⟨T, []⟩, hr, ContextFreeRule.Rewrites.input_output⟩
      exact h1.single
    · have h1 : g.Produces [Symbol.nonterminal T]
          (Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal) :=
        ⟨⟨T, Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩, hr,
          ContextFreeRule.Rewrites.input_output⟩
      have h2 : g.Derives
          (Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal)
          ((a :: w' ++ u).map Symbol.terminal) := by
        have hstep := (hder'.append_right (u.map Symbol.terminal)).append_left
          [Symbol.terminal a]
        simpa [List.append_assoc] using hstep
      exact h1.trans_derives h2

/-! ### Active Nonterminals and Rule Decoding for LDLGs -/

private noncomputable def ntOfRule {g : ContextFreeGrammar V}
    (r : ContextFreeRule V g.NT) : Finset g.NT := by
  classical
  exact match r.output with
    | _ :: Symbol.nonterminal T' :: _ => {r.input, T'}
    | _ => {r.input}

private noncomputable def activeNT (g : ContextFreeGrammar V) : Finset g.NT := by
  classical
  exact insert g.initial (g.rules.biUnion ntOfRule)

private lemma initial_mem_activeNT (g : ContextFreeGrammar V) : g.initial ∈ activeNT g := by
  classical simp [activeNT]

private lemma target_mem_activeNT {g : ContextFreeGrammar V} {T T' : g.NT} {a : V} {u : List V}
    (hr : ⟨T, Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩ ∈ g.rules) :
    T' ∈ activeNT g := by
  classical
  simp only [activeNT, Finset.mem_insert, Finset.mem_biUnion]
  right
  refine ⟨⟨T, Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩, hr, ?_⟩
  simp [ntOfRule]

private def rhsHead {N : Type*} (r : ContextFreeRule V N) : Option V :=
  match r.output with
  | Symbol.terminal a :: Symbol.nonterminal _ :: _ => some a
  | _ => none

private def rhsTarget {N : Type*} (r : ContextFreeRule V N) : Option N :=
  match r.output with
  | Symbol.terminal _ :: Symbol.nonterminal T' :: _ => some T'
  | _ => none

private def rhsSuffix {N : Type*} (r : ContextFreeRule V N) : List V :=
  (r.output.drop 2).filterMap fun s ↦
    match s with
    | Symbol.terminal x => some x
    | Symbol.nonterminal _ => none

private lemma rhsHead_ldlg {N : Type*} (T T' : N) (a : V) (u : List V) :
    rhsHead (⟨T, Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩ :
      ContextFreeRule V N) = some a := rfl

private lemma rhsTarget_ldlg {N : Type*} (T T' : N) (a : V) (u : List V) :
    rhsTarget (⟨T, Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩ :
      ContextFreeRule V N) = some T' := rfl

private lemma rhsSuffix_ldlg {N : Type*} (T T' : N) (a : V) (u : List V) :
    rhsSuffix (⟨T, Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩ :
      ContextFreeRule V N) = u := by
  simp only [rhsSuffix, List.drop_succ_cons, List.drop_zero]
  induction u with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma rhsSuffix_length_le {N : Type*} (r : ContextFreeRule V N) :
    (rhsSuffix r).length ≤ r.output.length := by
  calc (rhsSuffix r).length
      ≤ (r.output.drop 2).length := List.length_filterMap_le _ _
    _ ≤ r.output.length := by simp

/-! ### Theorem 12 (Part 1): `LDLL ⊆ 2detLIN` -/

/-- **Theorem 12 (Part 1)** (`main.tex:457–459`):
Every left deterministic linear language is accepted by a finite deterministic (in fact
1-limited) 2-head automaton: `LDLL ⊆ 2detLIN`. -/
theorem ldll_subset_twoDetLIN : ldll V ⊆ twoDetLIN V := by
  classical
  intro L hL
  rcases mem_ldll_iff.mp hL with ⟨g, hg, rfl⟩
  let act : Finset g.NT := activeNT g
  let eNT : Fin act.card ≃ { T : g.NT // T ∈ act } := act.equivFin.symm
  let eR : Fin g.rules.card ≃ { r : ContextFreeRule V g.NT // r ∈ g.rules } :=
    g.rules.equivFin.symm
  let maxLen : ℕ := g.rules.sup (fun r ↦ r.output.length)
  let Q : Type := Fin act.card ⊕ (Fin g.rules.card × Fin (maxLen + 1))
  have hlen_le_max : ∀ idx : Fin g.rules.card, (rhsSuffix (eR idx).val).length ≤ maxLen := by
    intro idx
    calc (rhsSuffix (eR idx).val).length
        ≤ (eR idx).val.output.length := rhsSuffix_length_le _
      _ ≤ maxLen := Finset.le_sup (f := fun r : ContextFreeRule V g.NT ↦ r.output.length)
          (eR idx).property
  have htarget_mem : ∀ (idx : Fin g.rules.card) (T' : g.NT),
      rhsTarget (eR idx).val = some T' → T' ∈ act := by
    intro idx T' ht
    rcases (isLeftDeterministicLinear_iff.mp hg).1 (eR idx).val (eR idx).property with
      hnil | ⟨a, T'', u, hout⟩
    · simp [rhsTarget, hnil] at ht
    · have hreq : (eR idx).val =
          ⟨(eR idx).val.input,
            Symbol.terminal a :: Symbol.nonterminal T'' :: u.map Symbol.terminal⟩ :=
        ContextFreeRule.ext rfl hout
      rw [hreq, rhsTarget_ldlg] at ht
      rcases Option.some.inj ht with rfl
      exact target_mem_activeNT (hreq ▸ (eR idx).property)
  let A : TwoHeadAutomaton V Q :=
    { start := Sum.inl (eNT.symm ⟨g.initial, initial_mem_activeNT g⟩)
      step := fun q o₁ o₂ ↦
        match q, o₁, o₂ with
        | Sum.inl i, some a, none =>
            { q' | ∃ (idx : Fin g.rules.card) (T' : g.NT)
                (ht : rhsTarget (eR idx).val = some T'),
                (eR idx).val.input = (eNT i).val ∧
                rhsHead (eR idx).val = some a ∧
                ((rhsSuffix (eR idx).val = [] ∧
                    q' = Sum.inl (eNT.symm ⟨T', htarget_mem idx T' ht⟩)) ∨
                 (∃ (m : ℕ) (hm : (rhsSuffix (eR idx).val).length = m + 1),
                    q' = Sum.inr (idx, ⟨m, Nat.lt_succ_of_le
                      (by have := hlen_le_max idx; omega)⟩))) }
        | Sum.inr (idx, k), none, some d =>
            { q' | ∃ (hk : k.val < (rhsSuffix (eR idx).val).length)
                (T' : g.NT) (ht : rhsTarget (eR idx).val = some T'),
                (rhsSuffix (eR idx).val)[k.val]'hk = d ∧
                ((k.val = 0 ∧ q' = Sum.inl (eNT.symm ⟨T', htarget_mem idx T' ht⟩)) ∨
                 (∃ (k' : ℕ) (hk' : k.val = k' + 1),
                    q' = Sum.inr (idx, ⟨k', Nat.lt_trans (by omega) k.isLt⟩))) }
        | _, _, _ => ∅
      accept := { q | ∃ i : Fin act.card, q = Sum.inl i ∧ ⟨(eNT i).val, []⟩ ∈ g.rules } }
  have hrule_unique : ∀ (i : Fin act.card) (a : V) (idx₁ idx₂ : Fin g.rules.card),
      (eR idx₁).val.input = (eNT i).val → rhsHead (eR idx₁).val = some a →
      (eR idx₂).val.input = (eNT i).val → rhsHead (eR idx₂).val = some a →
      idx₁ = idx₂ := by
    intro i a idx₁ idx₂ hin₁ hh₁ hin₂ hh₂
    rcases (isLeftDeterministicLinear_iff.mp hg).1 (eR idx₁).val (eR idx₁).property with
      hnil₁ | ⟨a₁, T₁, u₁, hout₁⟩
    · simp [rhsHead, hnil₁] at hh₁
    rcases (isLeftDeterministicLinear_iff.mp hg).1 (eR idx₂).val (eR idx₂).property with
      hnil₂ | ⟨a₂, T₂, u₂, hout₂⟩
    · simp [rhsHead, hnil₂] at hh₂
    have ha₁ : a₁ = a := by
      have h : rhsHead (eR idx₁).val = some a₁ := by simp [rhsHead, hout₁]
      exact Option.some.inj (h.symm.trans hh₁)
    have ha₂ : a₂ = a := by
      have h : rhsHead (eR idx₂).val = some a₂ := by simp [rhsHead, hout₂]
      exact Option.some.inj (h.symm.trans hh₂)
    subst a₁; subst a₂
    have hmem₁ : ⟨(eNT i).val,
        Symbol.terminal a :: Symbol.nonterminal T₁ :: u₁.map Symbol.terminal⟩ ∈ g.rules := by
      have heq : (eR idx₁).val =
          ⟨(eNT i).val, Symbol.terminal a :: Symbol.nonterminal T₁ :: u₁.map Symbol.terminal⟩ :=
        ContextFreeRule.ext hin₁ hout₁
      exact heq ▸ (eR idx₁).property
    have hmem₂ : ⟨(eNT i).val,
        Symbol.terminal a :: Symbol.nonterminal T₂ :: u₂.map Symbol.terminal⟩ ∈ g.rules := by
      have heq : (eR idx₂).val =
          ⟨(eNT i).val, Symbol.terminal a :: Symbol.nonterminal T₂ :: u₂.map Symbol.terminal⟩ :=
        ContextFreeRule.ext hin₂ hout₂
      exact heq ▸ (eR idx₂).property
    rcases (isLeftDeterministicLinear_iff.mp hg).2 _ _ _ _ _ _ hmem₁ hmem₂ with ⟨rfl, rfl⟩
    apply eR.injective
    apply Subtype.ext
    exact ContextFreeRule.ext (hin₁.trans hin₂.symm) (hout₁.trans hout₂.symm)
  have hdet : A.IsDeterministic := by
    rw [isDeterministic_iff_labelsDisjoint]
    refine ⟨isLambdaFree_iff.mpr (fun q ↦ by rcases q with i | ⟨idx, k⟩ <;> rfl), ?_⟩
    intro q q₁ q₂ o₁ o₂ o₁' o₂' h₁ h₂ hne
    rcases q with i | ⟨idx, k⟩
    · rcases o₁ with _ | a <;> rcases o₂ with _ | b
      · exact False.elim h₁
      · exact False.elim h₁
      · rcases o₁' with _ | a' <;> rcases o₂' with _ | b'
        · exact False.elim h₂
        · exact False.elim h₂
        · by_cases ha : a = a'
          · subst ha
            exfalso
            rcases h₁ with ⟨idx₁, T₁, ht₁, hin₁, hh₁, hcase₁⟩
            rcases h₂ with ⟨idx₂, T₂, ht₂, hin₂, hh₂, hcase₂⟩
            have hidx := hrule_unique i a idx₁ idx₂ hin₁ hh₁ hin₂ hh₂
            subst hidx
            have hT : T₁ = T₂ := Option.some.inj (ht₁.symm.trans ht₂)
            subst hT
            have hqeq : q₁ = q₂ := by
              rcases hcase₁ with ⟨hnil, rfl⟩ | ⟨m₁, hm₁, rfl⟩
              · rcases hcase₂ with ⟨_, rfl⟩ | ⟨m₂, hm₂, _⟩
                · rfl
                · simp [hnil] at hm₂
              · rcases hcase₂ with ⟨hnil, _⟩ | ⟨m₂, hm₂, rfl⟩
                · simp [hnil] at hm₁
                · have hm : m₁ = m₂ := by omega
                  subst hm; rfl
            exact hne (by simp [hqeq])
          · exact labelsDisjoint_iff.mpr (Or.inl ⟨a, a', rfl, rfl, ha⟩)
        · exact False.elim h₂
      · exact False.elim h₁
    · rcases o₁ with _ | a <;> rcases o₂ with _ | d
      · exact False.elim h₁
      · rcases o₁' with _ | a' <;> rcases o₂' with _ | d'
        · exact False.elim h₂
        · rcases h₁ with ⟨hk₁, T₁, ht₁, hd₁, hcase₁⟩
          rcases h₂ with ⟨hk₂, T₂, ht₂, hd₂, hcase₂⟩
          have hd : d = d' := hd₁.symm.trans hd₂
          subst hd
          exfalso
          have hT : T₁ = T₂ := Option.some.inj (ht₁.symm.trans ht₂)
          subst hT
          have hqeq : q₁ = q₂ := by
            rcases hcase₁ with ⟨hk0, rfl⟩ | ⟨k₁', hk₁', rfl⟩
            · rcases hcase₂ with ⟨_, rfl⟩ | ⟨k₂', hk₂', _⟩
              · rfl
              · omega
            · rcases hcase₂ with ⟨hk0, _⟩ | ⟨k₂', hk₂', rfl⟩
              · omega
              · have hk' : k₁' = k₂' := by omega
                subst hk'; rfl
          exact hne (by simp [hqeq])
        · exact False.elim h₂
        · exact False.elim h₂
      · exact False.elim h₁
      · exact False.elim h₁
  have hdrain_fwd : ∀ (idx : Fin g.rules.card) (T' : g.NT)
      (ht : rhsTarget (eR idx).val = some T') (k : ℕ)
      (hk : k < (rhsSuffix (eR idx).val).length) (w : List V),
      A.Reaches
        (Sum.inr (idx, ⟨k, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt hk) (hlen_le_max idx))⟩),
          w ++ (rhsSuffix (eR idx).val).take (k + 1))
        (Sum.inl (eNT.symm ⟨T', htarget_mem idx T' ht⟩), w) := by
    intro idx T' ht k
    induction k with
    | zero =>
      intro hk w
      have hstep : A.Step
          (Sum.inr (idx, ⟨0, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt hk) (hlen_le_max idx))⟩),
            w ++ (rhsSuffix (eR idx).val).take 1)
          (Sum.inl (eNT.symm ⟨T', htarget_mem idx T' ht⟩), w) := by
        refine step_iff.mpr ⟨none, some ((rhsSuffix (eR idx).val)[0]'hk), ?_, ?_⟩
        · exact ⟨hk, T', ht, rfl, Or.inl ⟨rfl, rfl⟩⟩
        · simp [List.take_succ_eq_append_getElem hk]
      exact Relation.ReflTransGen.single hstep
    | succ k' ih =>
      intro hk w
      have hk' : k' < (rhsSuffix (eR idx).val).length := Nat.lt_of_succ_lt hk
      have hstep : A.Step
          (Sum.inr (idx, ⟨k' + 1,
            Nat.lt_succ_of_le (le_trans (Nat.le_of_lt hk) (hlen_le_max idx))⟩),
            w ++ (rhsSuffix (eR idx).val).take (k' + 2))
          (Sum.inr (idx, ⟨k',
            Nat.lt_succ_of_le (le_trans (Nat.le_of_lt hk') (hlen_le_max idx))⟩),
            w ++ (rhsSuffix (eR idx).val).take (k' + 1)) := by
        refine step_iff.mpr ⟨none, some ((rhsSuffix (eR idx).val)[k' + 1]'hk), ?_, ?_⟩
        · exact ⟨hk, T', ht, rfl, Or.inr ⟨k', rfl, rfl⟩⟩
        · dsimp only
          rw [List.take_succ_eq_append_getElem hk]
          simp [List.append_assoc]
      exact Relation.ReflTransGen.head hstep (ih hk' w)
  have hdrain_bwd : ∀ (idx : Fin g.rules.card) (T' : g.NT)
      (ht : rhsTarget (eR idx).val = some T') (k : ℕ)
      (hk : k < (rhsSuffix (eR idx).val).length) (w : List V) (qf : Q),
      qf ∈ A.accept →
      A.Reaches
        (Sum.inr (idx, ⟨k, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt hk) (hlen_le_max idx))⟩), w)
        (qf, []) →
      ∃ w' : List V, w = w' ++ (rhsSuffix (eR idx).val).take (k + 1) ∧
        A.Reaches (Sum.inl (eNT.symm ⟨T', htarget_mem idx T' ht⟩), w') (qf, []) := by
    intro idx T' ht k
    induction k with
    | zero =>
      intro hk w qf hqf hreach
      rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨⟨q₁, w₁⟩, hstep, hrest⟩
      · rcases Prod.mk.inj heq with ⟨hqf_eq, _⟩
        rcases hqf with ⟨i, hi, _⟩
        rw [← hqf_eq] at hi
        cases hi
      · rcases step_iff.mp hstep with ⟨o₁, o₂, hm, hw⟩
        dsimp only at hm hw
        rcases o₁ with _ | a <;> rcases o₂ with _ | d
        · exact False.elim hm
        · rcases hm with ⟨_, T₁, ht₁, rfl, hcase⟩
          have hT : T₁ = T' := Option.some.inj (ht₁.symm.trans ht)
          subst hT
          rcases hcase with ⟨_, rfl⟩ | ⟨k', hk', _⟩
          · refine ⟨w₁, ?_, hrest⟩
            rw [List.take_succ_eq_append_getElem hk]
            simpa using hw
          · dsimp only at hk'; omega
        · exact False.elim hm
        · exact False.elim hm
    | succ k' ih =>
      intro hk w qf hqf hreach
      have hk' : k' < (rhsSuffix (eR idx).val).length := Nat.lt_of_succ_lt hk
      rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨⟨q₁, w₁⟩, hstep, hrest⟩
      · rcases Prod.mk.inj heq with ⟨hqf_eq, _⟩
        rcases hqf with ⟨i, hi, _⟩
        rw [← hqf_eq] at hi
        cases hi
      · rcases step_iff.mp hstep with ⟨o₁, o₂, hm, hw⟩
        dsimp only at hm hw
        rcases o₁ with _ | a <;> rcases o₂ with _ | d
        · exact False.elim hm
        · rcases hm with ⟨_, T₁, ht₁, rfl, hcase⟩
          rcases hcase with ⟨hk0, _⟩ | ⟨k₁, hk₁, rfl⟩
          · dsimp only at hk0; omega
          · dsimp only at hk₁
            have hk_eq : k₁ = k' := by omega
            subst hk_eq
            rcases ih hk' w₁ qf hqf hrest with ⟨w', hw', hr'⟩
            refine ⟨w', ?_, hr'⟩
            rw [List.take_succ_eq_append_getElem hk]
            simp only [Option.toList_none, Option.toList_some, List.nil_append] at hw
            rw [hw, hw', List.append_assoc]
        · exact False.elim hm
        · exact False.elim hm
  have hsim : ∀ (n : ℕ) (w : List V), w.length ≤ n →
      ∀ (i : Fin act.card),
        (∃ qf ∈ A.accept, A.Reaches (Sum.inl i, w) (qf, [])) ↔
          g.Derives [Symbol.nonterminal (eNT i).val] (w.map Symbol.terminal) := by
    intro n
    induction n with
    | zero =>
      intro w hlen i
      have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hw
      rw [ldlg_derives_terminal_iff hg]
      constructor
      · rintro ⟨qf, hqf, hreach⟩
        rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨⟨q₁, w₁⟩, hstep, _⟩
        · rcases Prod.mk.inj heq with ⟨rfl, _⟩
          rcases hqf with ⟨i', hi', hr⟩
          rcases Sum.inl.inj hi' with rfl
          exact Or.inl ⟨rfl, hr⟩
        · have hlt := hdet.step_length_lt hstep
          simp at hlt
      · rintro (⟨_, hr⟩ | ⟨_, _, _, _, _, hcontra, _⟩)
        · exact ⟨Sum.inl i, ⟨i, rfl, hr⟩, .refl⟩
        · cases hcontra
    | succ m ih =>
      intro w hlen i
      rw [ldlg_derives_terminal_iff hg]
      constructor
      · rintro ⟨qf, hqf, hreach⟩
        rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨⟨q₁, w₁⟩, hstep, hrest⟩
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rcases hqf with ⟨i', hi', hr⟩
          rcases Sum.inl.inj hi' with rfl
          exact Or.inl ⟨rfl, hr⟩
        · rcases step_iff.mp hstep with ⟨o₁, o₂, hm, hw⟩
          rcases o₁ with _ | a <;> rcases o₂ with _ | d
          · exact False.elim hm
          · exact False.elim hm
          · simp only [Option.toList_some, Option.toList_none, List.append_nil,
              List.singleton_append] at hw
            rcases hm with ⟨idx, T', ht, hin, hh, hcase⟩
            rcases (isLeftDeterministicLinear_iff.mp hg).1 (eR idx).val (eR idx).property with
              hnil | ⟨a₁, T₁, u, hout⟩
            · simp [rhsHead, hnil] at hh
            have ha₁ : a₁ = a := by
              have h : rhsHead (eR idx).val = some a₁ := by simp [rhsHead, hout]
              exact Option.some.inj (h.symm.trans hh)
            have hT₁ : T₁ = T' := by
              have h : rhsTarget (eR idx).val = some T₁ := by simp [rhsTarget, hout]
              exact Option.some.inj (h.symm.trans ht)
            subst a₁; subst T₁
            have hreq : (eR idx).val =
                ⟨(eNT i).val,
                  Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩ :=
              ContextFreeRule.ext hin hout
            have hru_mem :
                ⟨(eNT i).val,
                  Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩ ∈
                  g.rules :=
              hreq ▸ (eR idx).property
            have hsuf : rhsSuffix (eR idx).val = u := by
              rw [hreq]; exact rhsSuffix_ldlg _ _ _ _
            have hlen_w1 : w₁.length ≤ m := by
              have : w.length = w₁.length + 1 := by simp [hw]
              omega
            rcases hcase with ⟨hu_nil, rfl⟩ | ⟨k, hk, rfl⟩
            · have hu0 : u = [] := hsuf.symm.trans hu_nil
              subst hu0
              have hder' := (ih w₁ hlen_w1 (eNT.symm ⟨T', htarget_mem idx T' ht⟩)).mp
                ⟨qf, hqf, hrest⟩
              simp only [Equiv.apply_symm_apply] at hder'
              exact Or.inr ⟨a, T', [], w₁, hru_mem, by simp [hw], hder'⟩
            · have hklt : k < (rhsSuffix (eR idx).val).length := by omega
              rcases hdrain_bwd idx T' ht k hklt w₁ qf hqf hrest with ⟨w', hw', hr'⟩
              have htake : (rhsSuffix (eR idx).val).take (k + 1) = u := by
                rw [← hk, List.take_length, hsuf]
              rw [htake] at hw'
              have hlen_w' : w'.length ≤ m := by
                have : w₁.length = w'.length + u.length := by simp [hw']
                omega
              have hder' := (ih w' hlen_w' (eNT.symm ⟨T', htarget_mem idx T' ht⟩)).mp
                ⟨qf, hqf, hr'⟩
              simp only [Equiv.apply_symm_apply] at hder'
              exact Or.inr ⟨a, T', u, w', hru_mem, by simp [hw, hw'], hder'⟩
          · exact False.elim hm
      · rintro (⟨rfl, hr⟩ | ⟨a, T', u, w', hr, rfl, hder'⟩)
        · exact ⟨Sum.inl i, ⟨i, rfl, hr⟩, .refl⟩
        · let r : ContextFreeRule V g.NT :=
            ⟨(eNT i).val, Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩
          let idx : Fin g.rules.card := eR.symm ⟨r, hr⟩
          have hr_eq : (eR idx).val = r := by simp [idx]
          have ht : rhsTarget (eR idx).val = some T' := by
            rw [hr_eq]; exact rhsTarget_ldlg _ _ _ _
          have hh : rhsHead (eR idx).val = some a := by
            rw [hr_eq]; exact rhsHead_ldlg _ _ _ _
          have hin : (eR idx).val.input = (eNT i).val := by rw [hr_eq]
          have hsuf : rhsSuffix (eR idx).val = u := by
            rw [hr_eq]; exact rhsSuffix_ldlg _ _ _ _
          have hlen_w' : w'.length ≤ m := by
            have : (a :: (w' ++ u)).length = w'.length + u.length + 1 := by
              simp [List.length_append]
            omega
          have hi' : (eNT (eNT.symm ⟨T', htarget_mem idx T' ht⟩)).val = T' := by simp
          rcases (ih w' hlen_w' (eNT.symm ⟨T', htarget_mem idx T' ht⟩)).mpr
            (by simpa [hi'] using hder') with ⟨qf, hqf, hr'⟩
          cases hu : u.length with
          | zero =>
            have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hu
            have hstep : A.Step (Sum.inl i, a :: w' ++ u)
                (Sum.inl (eNT.symm ⟨T', htarget_mem idx T' ht⟩), w') := by
              refine step_iff.mpr ⟨some a, none, ?_, ?_⟩
              · exact ⟨idx, T', ht, hin, hh, Or.inl ⟨hsuf.trans hu_nil, rfl⟩⟩
              · simp [hu_nil]
            exact ⟨qf, hqf, Relation.ReflTransGen.head hstep hr'⟩
          | succ k =>
            have hk_eq : (rhsSuffix (eR idx).val).length = k + 1 := by rw [hsuf, hu]
            have hklt : k < (rhsSuffix (eR idx).val).length := by omega
            have hstep : A.Step (Sum.inl i, a :: w' ++ u)
                (Sum.inr (idx, ⟨k, Nat.lt_succ_of_le
                  (le_trans (Nat.le_of_lt hklt) (hlen_le_max idx))⟩), w' ++ u) := by
              refine step_iff.mpr ⟨some a, none, ?_, ?_⟩
              · exact ⟨idx, T', ht, hin, hh, Or.inr ⟨k, hk_eq, rfl⟩⟩
              · simp
            have hdrain := hdrain_fwd idx T' ht k hklt w'
            have htake : (rhsSuffix (eR idx).val).take (k + 1) = u := by
              rw [← hk_eq, List.take_length, hsuf]
            rw [htake] at hdrain
            exact ⟨qf, hqf, Relation.ReflTransGen.head hstep (hdrain.trans hr')⟩
  rw [mem_twoDetLIN_iff]
  refine ⟨Q, inferInstanceAs (Finite (Fin act.card ⊕ (Fin g.rules.card × Fin (maxLen + 1)))),
    A, hdet, ?_⟩
  ext w
  rw [mem_accepts_iff, ContextFreeGrammar.mem_language_iff]
  have h0 := hsim w.length w le_rfl (eNT.symm ⟨g.initial, initial_mem_activeNT g⟩)
  simpa [A] using h0

/-! ### Shared LDLG Separation Engine (Common Prefix with Distinct Final Letters) -/

private lemma ldlg_common_a_prefix_diff_last {g : ContextFreeGrammar V}
    (hg : IsLeftDeterministicLinear g) {a c₁ c₂ : V} (hc : c₁ ≠ c₂) :
    ∀ (n : ℕ) (T : g.NT), T ∈ activeNT g →
      ∀ (x₁ x₂ : List V),
        g.Derives [Symbol.nonterminal T]
          ((List.replicate n a ++ x₁ ++ [c₁]).map Symbol.terminal) →
        g.Derives [Symbol.nonterminal T]
          ((List.replicate n a ++ x₂ ++ [c₂]).map Symbol.terminal) →
        ∃ T' : g.NT, T' ∈ activeNT g ∧
          g.Derives [Symbol.nonterminal T'] ((x₁ ++ [c₁]).map Symbol.terminal) ∧
          g.Derives [Symbol.nonterminal T'] ((x₂ ++ [c₂]).map Symbol.terminal) ∧
          (∀ w' : List V,
            g.Derives [Symbol.nonterminal T'] (w'.map Symbol.terminal) →
            g.Derives [Symbol.nonterminal T] ((List.replicate n a ++ w').map Symbol.terminal)) := by
  intro n
  induction n with
  | zero =>
    intro T hT x₁ x₂ h₁ h₂
    exact ⟨T, hT, by simpa using h₁, by simpa using h₂, fun _ hw ↦ by simpa using hw⟩
  | succ k ih =>
    intro T _ x₁ x₂ h₁ h₂
    have h₁' : g.Derives [Symbol.nonterminal T]
        ((a :: (List.replicate k a ++ x₁ ++ [c₁])).map Symbol.terminal) := by
      simpa [List.replicate_succ] using h₁
    have h₂' : g.Derives [Symbol.nonterminal T]
        ((a :: (List.replicate k a ++ x₂ ++ [c₂])).map Symbol.terminal) := by
      simpa [List.replicate_succ] using h₂
    rcases (ldlg_derives_terminal_iff hg T _).mp h₁' with
      ⟨hcontra, _⟩ | ⟨a₁, T₁, u₁, w₁', hr₁, heq₁, hder₁⟩
    · cases hcontra
    rcases (ldlg_derives_terminal_iff hg T _).mp h₂' with
      ⟨hcontra, _⟩ | ⟨a₂, T₂, u₂, w₂', hr₂, heq₂, hder₂⟩
    · cases hcontra
    rcases List.cons.inj heq₁ with ⟨rfl, htail₁⟩
    rcases List.cons.inj heq₂ with ⟨rfl, htail₂⟩
    rcases (isLeftDeterministicLinear_iff.mp hg).2 T T₁ T₂ a u₁ u₂ hr₁ hr₂ with ⟨rfl, rfl⟩
    have hu_nil : u₁ = [] := by
      rcases List.eq_nil_or_concat u₁ with rfl | ⟨u₀, d, rfl⟩
      · rfl
      · exfalso
        have hl₁ : (List.replicate k a ++ x₁) ++ [c₁] = (w₁' ++ u₀) ++ [d] := by
          simpa [List.append_assoc] using htail₁
        have hl₂ : (List.replicate k a ++ x₂) ++ [c₂] = (w₂' ++ u₀) ++ [d] := by
          simpa [List.append_assoc] using htail₂
        have hc₁ : c₁ = d := List.singleton_inj.mp (List.append_inj_right' hl₁ rfl)
        have hc₂ : c₂ = d := List.singleton_inj.mp (List.append_inj_right' hl₂ rfl)
        exact hc (hc₁.trans hc₂.symm)
    subst hu_nil
    simp only [List.append_nil] at htail₁ htail₂
    subst htail₁; subst htail₂
    rcases ih T₁ (target_mem_activeNT hr₁) x₁ x₂ hder₁ hder₂ with
      ⟨T', hT', hT'₁, hT'₂, hpump⟩
    refine ⟨T', hT', hT'₁, hT'₂, fun w' hw' ↦ ?_⟩
    have hmid := hpump w' hw'
    rw [ldlg_derives_terminal_iff hg]
    exact Or.inr ⟨a, T₁, [], List.replicate k a ++ w', hr₁,
      by simp [List.replicate_succ], hmid⟩

/-! ### Theorem 12 (Part 2): Proper Inclusion `LDLL ⊂ 2detLIN` -/

/-- The binary separating language `L = { a^n b^n a | n ≥ 1 } ∪ { a^n b^{2n} b | n ≥ 1 }` is in
`2detLIN` whenever `a ≠ b`. -/
theorem langBinarySep_mem_twoDetLIN {a b : V} (hab : a ≠ b) :
    langBinarySep a b ∈ twoDetLIN V := by
  classical
  let A : TwoHeadAutomaton V (Fin 6) :=
    { start := 0
      step := fun q o₁ o₂ ↦
        if q = 0 ∧ o₁ = none ∧ o₂ = some a then {1}
        else if q = 0 ∧ o₁ = none ∧ o₂ = some b then {3}
        else if q = 1 ∧ o₁ = some a ∧ o₂ = some b then {2}
        else if q = 2 ∧ o₁ = some a ∧ o₂ = some b then {2}
        else if q = 3 ∧ o₁ = some a ∧ o₂ = some b then {4}
        else if q = 4 ∧ o₁ = none ∧ o₂ = some b then {5}
        else if q = 5 ∧ o₁ = some a ∧ o₂ = some b then {4}
        else ∅
      accept := {2, 5} }
  have hmem_step : ∀ q o₁ o₂ q', q' ∈ A.step q o₁ o₂ →
      (q = 0 ∧ o₁ = none ∧ o₂ = some a ∧ q' = 1) ∨
      (q = 0 ∧ o₁ = none ∧ o₂ = some b ∧ q' = 3) ∨
      (q = 1 ∧ o₁ = some a ∧ o₂ = some b ∧ q' = 2) ∨
      (q = 2 ∧ o₁ = some a ∧ o₂ = some b ∧ q' = 2) ∨
      (q = 3 ∧ o₁ = some a ∧ o₂ = some b ∧ q' = 4) ∨
      (q = 4 ∧ o₁ = none ∧ o₂ = some b ∧ q' = 5) ∨
      (q = 5 ∧ o₁ = some a ∧ o₂ = some b ∧ q' = 4) := by
    intro q o₁ o₂ q' h
    simp only [A] at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7
    · exact Or.inl ⟨h1.1, h1.2.1, h1.2.2, h⟩
    · exact Or.inr (Or.inl ⟨h2.1, h2.2.1, h2.2.2, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2.1, h3.2.2, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4.1, h4.2.1, h4.2.2, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.1, h5.2.1, h5.2.2, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6.1, h6.2.1, h6.2.2, h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h7.1, h7.2.1, h7.2.2, h⟩)))))
    · exact False.elim h
  have hdet : A.IsDeterministic := by
    rw [isDeterministic_iff_labelsDisjoint]
    refine ⟨isLambdaFree_iff.mpr (fun q ↦ by simp [A]), ?_⟩
    intro q q₁ q₂ o₁ o₂ o₁' o₂' h₁ h₂ hne
    rcases hmem_step q o₁ o₂ q₁ h₁ with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hmem_step _ o₁' o₂' q₂ h₂ with
      ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ |
      ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ |
      ⟨h0, rfl, rfl, rfl⟩
    all_goals first
      | exact (hne rfl).elim
      | exact labelsDisjoint_iff.mpr (Or.inr ⟨a, b, rfl, rfl, hab⟩)
      | exact labelsDisjoint_iff.mpr (Or.inr ⟨b, a, rfl, rfl, hab.symm⟩)
      | (exfalso; exact absurd h0 (by decide))
  have hreach2 : ∀ k : ℕ,
      A.Reaches (2, List.replicate k a ++ List.replicate k b) (2, []) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ m ih =>
      have hstep : A.Step (2, List.replicate (m + 1) a ++ List.replicate (m + 1) b)
          (2, List.replicate m a ++ List.replicate m b) := by
        refine step_iff.mpr ⟨some a, some b, by simp [A], ?_⟩
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      exact Relation.ReflTransGen.head hstep ih
  have hreach5 : ∀ k : ℕ,
      A.Reaches (5, List.replicate k a ++ List.replicate (2 * k) b) (5, []) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ m ih =>
      have hstep1 : A.Step (5, List.replicate (m + 1) a ++ List.replicate (2 * (m + 1)) b)
          (4, List.replicate m a ++ List.replicate (2 * m + 1) b) := by
        refine step_iff.mpr ⟨some a, some b, by simp [A], ?_⟩
        have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h2, List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      have hstep2 : A.Step (4, List.replicate m a ++ List.replicate (2 * m + 1) b)
          (5, List.replicate m a ++ List.replicate (2 * m) b) := by
        refine step_iff.mpr ⟨none, some b, by simp [A], ?_⟩
        simp [List.replicate_succ', List.append_assoc]
      exact Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.head hstep2 ih)
  rw [mem_twoDetLIN_iff]
  refine ⟨Fin 6, inferInstance, A, hdet, ?_⟩
  ext w
  rw [mem_accepts_iff, mem_langBinarySep_iff]
  constructor
  · rintro ⟨qf, hqf, hreach⟩
    have haux : ∀ q w, A.Reaches (q, w) (qf, []) →
        (q = 0 → ∃ n, 1 ≤ n ∧
          (w = List.replicate n a ++ List.replicate n b ++ [a] ∨
           w = List.replicate n a ++ List.replicate (2 * n) b ++ [b])) ∧
        (q = 1 → ∃ n, 1 ≤ n ∧ w = List.replicate n a ++ List.replicate n b) ∧
        (q = 2 → ∃ n, w = List.replicate n a ++ List.replicate n b) ∧
        (q = 3 → ∃ n, 1 ≤ n ∧ w = List.replicate n a ++ List.replicate (2 * n) b) ∧
        (q = 4 → ∃ n, w = List.replicate n a ++ List.replicate (2 * n + 1) b) ∧
        (q = 5 → ∃ n, w = List.replicate n a ++ List.replicate (2 * n) b) := by
      intro q w hr
      generalize hc : (q, w) = c at hr
      induction hr using Relation.ReflTransGen.head_induction_on generalizing q w with
      | refl =>
        rcases Prod.mk.inj hc with ⟨rfl, rfl⟩
        rcases hqf with rfl | rfl
        · exact ⟨by simp, by simp, fun _ ↦ ⟨0, rfl⟩, by simp, by simp, by simp⟩
        · exact ⟨by simp, by simp, by simp, by simp, by simp, fun _ ↦ ⟨0, rfl⟩⟩
      | @head u v hstep _ ih =>
        cases hc
        rcases ih (q := v.1) (w := v.2) rfl with ⟨ih0, ih1, ih2, ih3, ih4, ih5⟩
        rcases step_iff.mp hstep with ⟨o₁, o₂, hm, hw⟩
        dsimp only at hm hw
        rcases hmem_step q o₁ o₂ v.1 hm with
          ⟨rfl, rfl, rfl, hv⟩ | ⟨rfl, rfl, rfl, hv⟩ | ⟨rfl, rfl, rfl, hv⟩ |
          ⟨rfl, rfl, rfl, hv⟩ | ⟨rfl, rfl, rfl, hv⟩ | ⟨rfl, rfl, rfl, hv⟩ |
          ⟨rfl, rfl, rfl, hv⟩
        · refine ⟨fun _ ↦ ?_, by simp, by simp, by simp, by simp, by simp⟩
          rcases ih1 hv with ⟨n, hn, hv2⟩
          exact ⟨n, hn, Or.inl (by simpa [hv2] using hw)⟩
        · refine ⟨fun _ ↦ ?_, by simp, by simp, by simp, by simp, by simp⟩
          rcases ih3 hv with ⟨n, hn, hv2⟩
          exact ⟨n, hn, Or.inr (by simpa [hv2] using hw)⟩
        · refine ⟨by simp, fun _ ↦ ?_, by simp, by simp, by simp, by simp⟩
          rcases ih2 hv with ⟨n, hv2⟩
          refine ⟨n + 1, by omega, ?_⟩
          rw [List.replicate_succ, List.replicate_succ']
          simpa [hv2, List.append_assoc] using hw
        · refine ⟨by simp, by simp, fun _ ↦ ?_, by simp, by simp, by simp⟩
          rcases ih2 hv with ⟨n, hv2⟩
          refine ⟨n + 1, ?_⟩
          rw [List.replicate_succ, List.replicate_succ']
          simpa [hv2, List.append_assoc] using hw
        · refine ⟨by simp, by simp, by simp, fun _ ↦ ?_, by simp, by simp⟩
          rcases ih4 hv with ⟨n, hv2⟩
          refine ⟨n + 1, by omega, ?_⟩
          have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
          rw [h2, List.replicate_succ, List.replicate_succ']
          simpa [hv2, List.append_assoc] using hw
        · refine ⟨by simp, by simp, by simp, by simp, fun _ ↦ ?_, by simp⟩
          rcases ih5 hv with ⟨n, hv2⟩
          refine ⟨n, ?_⟩
          rw [List.replicate_succ']
          simpa [hv2, List.append_assoc] using hw
        · refine ⟨by simp, by simp, by simp, by simp, by simp, fun _ ↦ ?_⟩
          rcases ih4 hv with ⟨n, hv2⟩
          refine ⟨n + 1, ?_⟩
          have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
          rw [h2, List.replicate_succ, List.replicate_succ']
          simpa [hv2, List.append_assoc] using hw
    exact (haux 0 w hreach).1 rfl
  · rintro ⟨n, hn, rfl | rfl⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h0 : A.Step (0, List.replicate (k + 1) a ++ List.replicate (k + 1) b ++ [a])
          (1, List.replicate (k + 1) a ++ List.replicate (k + 1) b) :=
        step_iff.mpr ⟨none, some a, by simp [A], by simp⟩
      have h1 : A.Step (1, List.replicate (k + 1) a ++ List.replicate (k + 1) b)
          (2, List.replicate k a ++ List.replicate k b) := by
        refine step_iff.mpr ⟨some a, some b, by simp [A], ?_⟩
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      exact ⟨2, Or.inl rfl,
        Relation.ReflTransGen.head h0 (Relation.ReflTransGen.head h1 (hreach2 k))⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h0 : A.Step (0, List.replicate (k + 1) a ++ List.replicate (2 * (k + 1)) b ++ [b])
          (3, List.replicate (k + 1) a ++ List.replicate (2 * (k + 1)) b) :=
        step_iff.mpr ⟨none, some b, by simp [A, hab.symm], by simp⟩
      have h1 : A.Step (3, List.replicate (k + 1) a ++ List.replicate (2 * (k + 1)) b)
          (4, List.replicate k a ++ List.replicate (2 * k + 1) b) := by
        refine step_iff.mpr ⟨some a, some b, by simp [A], ?_⟩
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2, List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      have h2 : A.Step (4, List.replicate k a ++ List.replicate (2 * k + 1) b)
          (5, List.replicate k a ++ List.replicate (2 * k) b) := by
        refine step_iff.mpr ⟨none, some b, by simp [A], ?_⟩
        simp [List.replicate_succ', List.append_assoc]
      exact ⟨5, Or.inr rfl,
        Relation.ReflTransGen.head h0
          (Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (hreach5 k)))⟩

/-- The binary separating language `langBinarySep a b` is not generated by any left deterministic
linear grammar whenever `a ≠ b`. -/
theorem langBinarySep_not_mem_ldll {a b : V} (hab : a ≠ b) :
    langBinarySep a b ∉ ldll V := by
  classical
  intro hmem
  rcases mem_ldll_iff.mp hmem with ⟨g, hg, hlang⟩
  let K := (activeNT g).card
  have hchoice : ∀ i : Fin (K + 1),
      ∃ T : { T : g.NT // T ∈ activeNT g },
        g.Derives [Symbol.nonterminal T.val]
          ((List.replicate (i.val + 1) b ++ [a]).map Symbol.terminal) ∧
        (∀ w' : List V,
          g.Derives [Symbol.nonterminal T.val] (w'.map Symbol.terminal) →
          List.replicate (i.val + 1) a ++ w' ∈ g.language) := by
    intro i
    have h1 : List.replicate (i.val + 1) a ++ List.replicate (i.val + 1) b ++ [a] ∈ g.language := by
      rw [hlang, mem_langBinarySep_iff]
      exact ⟨i.val + 1, Nat.succ_pos _, Or.inl rfl⟩
    have h2 : List.replicate (i.val + 1) a ++ List.replicate (2 * (i.val + 1)) b ++ [b] ∈
        g.language := by
      rw [hlang, mem_langBinarySep_iff]
      exact ⟨i.val + 1, Nat.succ_pos _, Or.inr rfl⟩
    rcases ldlg_common_a_prefix_diff_last hg hab (i.val + 1) g.initial (initial_mem_activeNT g)
        (List.replicate (i.val + 1) b) (List.replicate (2 * (i.val + 1)) b)
        ((ContextFreeGrammar.mem_language_iff g _).mp h1)
        ((ContextFreeGrammar.mem_language_iff g _).mp h2) with
      ⟨T', hT', hT'1, _, hpump⟩
    exact ⟨⟨T', hT'⟩, hT'1, fun w' hw' ↦
      (ContextFreeGrammar.mem_language_iff g _).mpr (hpump w' hw')⟩
  choose f hf_der hf_pump using hchoice
  have hcard : Fintype.card { T : g.NT // T ∈ activeNT g } < Fintype.card (Fin (K + 1)) := by
    simp [K]
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨i, j, hij, hfeq⟩
  have hmix : List.replicate (i.val + 1) a ++ List.replicate (j.val + 1) b ++ [a] ∈
      langBinarySep a b := by
    rw [← hlang, List.append_assoc]
    exact hf_pump i (List.replicate (j.val + 1) b ++ [a]) (hfeq ▸ hf_der j)
  rcases mem_langBinarySep_iff.mp hmix with ⟨m, _, heq | heq⟩
  · have hca := congrArg (letterCount a) heq
    have hcb := congrArg (letterCount b) heq
    simp only [letterCount_append, letterCount_replicate_self,
      letterCount_replicate_ne hab, letterCount_replicate_ne hab.symm,
      letterCount_cons_self, letterCount_cons_ne hab, letterCount_nil] at hca hcb
    exact hij (Fin.ext (by omega))
  · have hlast : a = b := List.singleton_inj.mp (List.append_inj_right' heq rfl)
    exact hab hlast

/-- **Theorem 12 (Part 2)** (`main.tex:457–459`):
`LDLL` is a proper subclass of `2detLIN` over any alphabet with at least two symbols. -/
theorem ldll_ssubset_twoDetLIN [Nontrivial V] : ldll V ⊂ twoDetLIN V := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨ldll_subset_twoDetLIN, fun heq ↦ ?_⟩
  rcases exists_pair_ne V with ⟨a, b, hab⟩
  have hmem : langBinarySep a b ∈ ldll V := heq ▸ langBinarySep_mem_twoDetLIN hab
  exact langBinarySep_not_mem_ldll hab hmem

/-! ### Figure 1 Example: `L_{ab+ac} ∈ 2detLIN \ LDLL` -/

/-- `L_{ab+ac} = { a^n b^n | n ≥ 1 } ∪ { a^n c^n | n ≥ 1 }` is in `2detLIN` whenever `b ≠ c`
(Figure 1, `main.tex:501`). -/
theorem langABAC_mem_twoDetLIN {a b c : V} (hbc : b ≠ c) :
    langABAC a b c ∈ twoDetLIN V := by
  classical
  let A : TwoHeadAutomaton V (Fin 3) :=
    { start := 0
      step := fun q o₁ o₂ ↦
        if q = 0 ∧ o₁ = some a ∧ o₂ = some b then {1}
        else if q = 0 ∧ o₁ = some a ∧ o₂ = some c then {2}
        else if q = 1 ∧ o₁ = some a ∧ o₂ = some b then {1}
        else if q = 2 ∧ o₁ = some a ∧ o₂ = some c then {2}
        else ∅
      accept := {1, 2} }
  have hmem_step : ∀ q o₁ o₂ q', q' ∈ A.step q o₁ o₂ →
      (q = 0 ∧ o₁ = some a ∧ o₂ = some b ∧ q' = 1) ∨
      (q = 0 ∧ o₁ = some a ∧ o₂ = some c ∧ q' = 2) ∨
      (q = 1 ∧ o₁ = some a ∧ o₂ = some b ∧ q' = 1) ∨
      (q = 2 ∧ o₁ = some a ∧ o₂ = some c ∧ q' = 2) := by
    intro q o₁ o₂ q' h
    simp only [A] at h
    split_ifs at h with h1 h2 h3 h4
    · exact Or.inl ⟨h1.1, h1.2.1, h1.2.2, h⟩
    · exact Or.inr (Or.inl ⟨h2.1, h2.2.1, h2.2.2, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2.1, h3.2.2, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2.1, h4.2.2, h⟩))
    · exact False.elim h
  have hdet : A.IsDeterministic := by
    rw [isDeterministic_iff_labelsDisjoint]
    refine ⟨isLambdaFree_iff.mpr (fun q ↦ by simp [A]), ?_⟩
    intro q q₁ q₂ o₁ o₂ o₁' o₂' h₁ h₂ hne
    rcases hmem_step q o₁ o₂ q₁ h₁ with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hmem_step _ o₁' o₂' q₂ h₂ with
      ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ |
      ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩
    all_goals first
      | exact (hne rfl).elim
      | exact labelsDisjoint_iff.mpr (Or.inr ⟨b, c, rfl, rfl, hbc⟩)
      | exact labelsDisjoint_iff.mpr (Or.inr ⟨c, b, rfl, rfl, hbc.symm⟩)
  have hreach1 : ∀ k : ℕ, A.Reaches (1, List.replicate k a ++ List.replicate k b) (1, []) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ m ih =>
      have hstep : A.Step (1, List.replicate (m + 1) a ++ List.replicate (m + 1) b)
          (1, List.replicate m a ++ List.replicate m b) := by
        refine step_iff.mpr ⟨some a, some b, by simp [A], ?_⟩
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      exact Relation.ReflTransGen.head hstep ih
  have hreach2 : ∀ k : ℕ, A.Reaches (2, List.replicate k a ++ List.replicate k c) (2, []) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ m ih =>
      have hstep : A.Step (2, List.replicate (m + 1) a ++ List.replicate (m + 1) c)
          (2, List.replicate m a ++ List.replicate m c) := by
        refine step_iff.mpr ⟨some a, some c, by simp [A], ?_⟩
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      exact Relation.ReflTransGen.head hstep ih
  rw [mem_twoDetLIN_iff]
  refine ⟨Fin 3, inferInstance, A, hdet, ?_⟩
  ext w
  rw [mem_accepts_iff, mem_langABAC_iff]
  constructor
  · rintro ⟨qf, hqf, hreach⟩
    have haux : ∀ q w, A.Reaches (q, w) (qf, []) →
        (q = 0 → ∃ n, 1 ≤ n ∧
          (w = List.replicate n a ++ List.replicate n b ∨
           w = List.replicate n a ++ List.replicate n c)) ∧
        (q = 1 → ∃ n, w = List.replicate n a ++ List.replicate n b) ∧
        (q = 2 → ∃ n, w = List.replicate n a ++ List.replicate n c) := by
      intro q w hr
      generalize hcfg : (q, w) = cfg at hr
      induction hr using Relation.ReflTransGen.head_induction_on generalizing q w with
      | refl =>
        rcases Prod.mk.inj hcfg with ⟨rfl, rfl⟩
        rcases hqf with rfl | rfl
        · exact ⟨by simp, fun _ ↦ ⟨0, rfl⟩, by simp⟩
        · exact ⟨by simp, by simp, fun _ ↦ ⟨0, rfl⟩⟩
      | @head u v hstep _ ih =>
        cases hcfg
        rcases ih (q := v.1) (w := v.2) rfl with ⟨_, ih1, ih2⟩
        rcases step_iff.mp hstep with ⟨o₁, o₂, hm, hw⟩
        dsimp only at hm hw
        rcases hmem_step q o₁ o₂ v.1 hm with
          ⟨rfl, rfl, rfl, hv⟩ | ⟨rfl, rfl, rfl, hv⟩ |
          ⟨rfl, rfl, rfl, hv⟩ | ⟨rfl, rfl, rfl, hv⟩
        · refine ⟨fun _ ↦ ?_, by simp, by simp⟩
          rcases ih1 hv with ⟨n, hv2⟩
          refine ⟨n + 1, by omega, Or.inl ?_⟩
          rw [List.replicate_succ, List.replicate_succ']
          simpa [hv2, List.append_assoc] using hw
        · refine ⟨fun _ ↦ ?_, by simp, by simp⟩
          rcases ih2 hv with ⟨n, hv2⟩
          refine ⟨n + 1, by omega, Or.inr ?_⟩
          rw [List.replicate_succ, List.replicate_succ']
          simpa [hv2, List.append_assoc] using hw
        · refine ⟨by simp, fun _ ↦ ?_, by simp⟩
          rcases ih1 hv with ⟨n, hv2⟩
          refine ⟨n + 1, ?_⟩
          rw [List.replicate_succ, List.replicate_succ']
          simpa [hv2, List.append_assoc] using hw
        · refine ⟨by simp, by simp, fun _ ↦ ?_⟩
          rcases ih2 hv with ⟨n, hv2⟩
          refine ⟨n + 1, ?_⟩
          rw [List.replicate_succ, List.replicate_succ']
          simpa [hv2, List.append_assoc] using hw
    exact (haux 0 w hreach).1 rfl
  · rintro ⟨n, hn, rfl | rfl⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h0 : A.Step (0, List.replicate (k + 1) a ++ List.replicate (k + 1) b)
          (1, List.replicate k a ++ List.replicate k b) := by
        refine step_iff.mpr ⟨some a, some b, by simp [A], ?_⟩
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      exact ⟨1, Or.inl rfl, Relation.ReflTransGen.head h0 (hreach1 k)⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h0 : A.Step (0, List.replicate (k + 1) a ++ List.replicate (k + 1) c)
          (2, List.replicate k a ++ List.replicate k c) := by
        refine step_iff.mpr ⟨some a, some c, by simp [A, hbc.symm], ?_⟩
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      exact ⟨2, Or.inr rfl, Relation.ReflTransGen.head h0 (hreach2 k)⟩

/-- `L_{ab+ac}` is not in `LDLL` whenever `a ≠ b` and `b ≠ c` (Figure 1, `main.tex:501`). -/
theorem langABAC_not_mem_ldll {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) :
    langABAC a b c ∉ ldll V := by
  classical
  intro hmem
  rcases mem_ldll_iff.mp hmem with ⟨g, hg, hlang⟩
  let K := (activeNT g).card
  have hchoice : ∀ i : Fin (K + 1),
      ∃ T : { T : g.NT // T ∈ activeNT g },
        g.Derives [Symbol.nonterminal T.val]
          ((List.replicate i.val b ++ [b]).map Symbol.terminal) ∧
        (∀ w' : List V,
          g.Derives [Symbol.nonterminal T.val] (w'.map Symbol.terminal) →
          List.replicate (i.val + 1) a ++ w' ∈ g.language) := by
    intro i
    have h1 : List.replicate (i.val + 1) a ++ List.replicate i.val b ++ [b] ∈ g.language := by
      rw [hlang, mem_langABAC_iff]
      exact ⟨i.val + 1, Nat.succ_pos _, Or.inl (by simp [List.replicate_succ', List.append_assoc])⟩
    have h2 : List.replicate (i.val + 1) a ++ List.replicate i.val c ++ [c] ∈ g.language := by
      rw [hlang, mem_langABAC_iff]
      exact ⟨i.val + 1, Nat.succ_pos _, Or.inr (by simp [List.replicate_succ', List.append_assoc])⟩
    rcases ldlg_common_a_prefix_diff_last hg hbc (i.val + 1) g.initial (initial_mem_activeNT g)
        (List.replicate i.val b) (List.replicate i.val c)
        ((ContextFreeGrammar.mem_language_iff g _).mp h1)
        ((ContextFreeGrammar.mem_language_iff g _).mp h2) with
      ⟨T', hT', hT'1, _, hpump⟩
    exact ⟨⟨T', hT'⟩, hT'1, fun w' hw' ↦
      (ContextFreeGrammar.mem_language_iff g _).mpr (hpump w' hw')⟩
  choose f hf_der hf_pump using hchoice
  have hcard : Fintype.card { T : g.NT // T ∈ activeNT g } < Fintype.card (Fin (K + 1)) := by
    simp [K]
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨i, j, hij, hfeq⟩
  have hmix : List.replicate (i.val + 1) a ++ List.replicate (j.val + 1) b ∈ langABAC a b c := by
    have hjb : List.replicate (j.val + 1) b = List.replicate j.val b ++ [b] := List.replicate_succ'
    rw [← hlang, hjb]
    exact hf_pump i (List.replicate j.val b ++ [b]) (hfeq ▸ hf_der j)
  rcases mem_langABAC_iff.mp hmix with ⟨m, _, heq | heq⟩
  · have hca := congrArg (letterCount a) heq
    have hcb := congrArg (letterCount b) heq
    simp only [letterCount_append, letterCount_replicate_self,
      letterCount_replicate_ne hab, letterCount_replicate_ne hab.symm] at hca hcb
    exact hij (Fin.ext (by omega))
  · have hcb := congrArg (letterCount b) heq
    simp only [letterCount_append, letterCount_replicate_self,
      letterCount_replicate_ne hab, letterCount_replicate_ne hbc.symm] at hcb
    omega

/-! ### Proposition 2: `L_{ab} ∈ LDLL` and Regularity of `L_{ab}` -/

/-- **Proposition 2** (`main.tex:463–464`):
The language `L_{ab} = { a^n b^m | n, m ≥ 0 }` is a left deterministic linear language (`LDLL`). -/
theorem langAB_mem_ldll (a b : V) : langAB a b ∈ ldll V := by
  classical
  by_cases hab : a = b
  · subst hab
    let r₁ : ContextFreeRule V Unit := ⟨(), [Symbol.terminal a, Symbol.nonterminal ()]⟩
    let r₂ : ContextFreeRule V Unit := ⟨(), []⟩
    let g : ContextFreeGrammar V := ⟨Unit, (), {r₁, r₂}⟩
    have hg : IsLeftDeterministicLinear g := by
      rw [isLeftDeterministicLinear_iff]
      refine ⟨?_, ?_⟩
      · intro r hr
        simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Or.inr ⟨a, (), [], rfl⟩
        · exact Or.inl rfl
      · intro _ T' T'' x u v h₁ h₂
        simp only [g, r₁, r₂, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
        rcases h₁ with h1 | h1
        · rcases h₂ with h2 | h2
          · have hu : u.map (Symbol.terminal : V → Symbol V Unit) = [] := by
              have := congrArg ContextFreeRule.output h1
              simp only [List.cons.injEq] at this
              exact this.2.2
            have hv : v.map (Symbol.terminal : V → Symbol V Unit) = [] := by
              have := congrArg ContextFreeRule.output h2
              simp only [List.cons.injEq] at this
              exact this.2.2
            exact ⟨rfl, (List.map_eq_nil_iff.mp hu).trans (List.map_eq_nil_iff.mp hv).symm⟩
          · have := congrArg ContextFreeRule.output h2; simp at this
        · have := congrArg ContextFreeRule.output h1; simp at this
    rw [mem_ldll_iff]
    refine ⟨g, hg, ?_⟩
    ext w
    rw [ContextFreeGrammar.mem_language_iff, mem_langAB_iff]
    constructor
    · intro hder
      have hlen : ∀ n w, w.length ≤ n →
          g.Derives [Symbol.nonterminal ()] (w.map Symbol.terminal) →
          ∃ k, w = List.replicate k a := by
        intro n
        induction n with
        | zero =>
          intro w hw _
          exact ⟨0, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)⟩
        | succ m ih =>
          intro w hw hd
          rcases (ldlg_derives_terminal_iff hg () w).mp hd with
            ⟨rfl, _⟩ | ⟨x, _, u, w', hr, rfl, hd'⟩
          · exact ⟨0, rfl⟩
          · simp only [g, r₁, r₂, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with hr | hr
            · have hout := congrArg ContextFreeRule.output hr
              simp only [List.cons.injEq, Symbol.terminal.injEq] at hout
              rcases hout with ⟨rfl, _, hu⟩
              have hu_nil : u = [] := List.map_eq_nil_iff.mp hu
              subst hu_nil
              have hle : w'.length ≤ m := by simp at hw; omega
              rcases ih w' hle hd' with ⟨k, rfl⟩
              exact ⟨k + 1, by simp [List.replicate_succ]⟩
            · have := congrArg ContextFreeRule.output hr; simp at this
      rcases hlen w.length w le_rfl hder with ⟨k, rfl⟩
      exact ⟨k, 0, by simp⟩
    · rintro ⟨n, m, rfl⟩
      have hrep : ∀ k : ℕ,
          g.Derives [Symbol.nonterminal ()] ((List.replicate k a).map Symbol.terminal) := by
        intro k
        induction k with
        | zero =>
          rw [ldlg_derives_terminal_iff hg]
          exact Or.inl ⟨rfl, by simp [g, r₂]⟩
        | succ j ih =>
          rw [ldlg_derives_terminal_iff hg]
          exact Or.inr ⟨a, (), [], List.replicate j a, by simp [g, r₁],
            by simp [List.replicate_succ], ih⟩
      simpa [← List.replicate_add] using hrep (n + m)
  · let rSA : ContextFreeRule V Bool := ⟨false, [Symbol.terminal a, Symbol.nonterminal false]⟩
    let rSB : ContextFreeRule V Bool := ⟨false, [Symbol.terminal b, Symbol.nonterminal true]⟩
    let rSe : ContextFreeRule V Bool := ⟨false, []⟩
    let rBB : ContextFreeRule V Bool := ⟨true, [Symbol.terminal b, Symbol.nonterminal true]⟩
    let rBe : ContextFreeRule V Bool := ⟨true, []⟩
    let g : ContextFreeGrammar V := ⟨Bool, false, {rSA, rSB, rSe, rBB, rBe}⟩
    have hg : IsLeftDeterministicLinear g := by
      rw [isLeftDeterministicLinear_iff]
      refine ⟨?_, ?_⟩
      · intro r hr
        simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨a, false, [], rfl⟩
        · exact Or.inr ⟨b, true, [], rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b, true, [], rfl⟩
        · exact Or.inl rfl
      · intro T T' T'' x u v h₁ h₂
        have hinv : ∀ (S S' : Bool) (y : V) (w : List V),
            ⟨S, Symbol.terminal y :: Symbol.nonterminal S' :: w.map Symbol.terminal⟩ ∈ g.rules →
            (S = false ∧ y = a ∧ S' = false ∧ w = []) ∨
            (S = false ∧ y = b ∧ S' = true ∧ w = []) ∨
            (S = true ∧ y = b ∧ S' = true ∧ w = []) := by
          intro S S' y w h
          simp only [g, rSA, rSB, rSe, rBB, rBe, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h | h
          · have hi := congrArg ContextFreeRule.input h
            have ho := congrArg ContextFreeRule.output h
            simp only [List.cons.injEq, Symbol.terminal.injEq, Symbol.nonterminal.injEq] at ho
            exact Or.inl ⟨hi, ho.1, ho.2.1, List.map_eq_nil_iff.mp ho.2.2⟩
          · have hi := congrArg ContextFreeRule.input h
            have ho := congrArg ContextFreeRule.output h
            simp only [List.cons.injEq, Symbol.terminal.injEq, Symbol.nonterminal.injEq] at ho
            exact Or.inr (Or.inl ⟨hi, ho.1, ho.2.1, List.map_eq_nil_iff.mp ho.2.2⟩)
          · have ho := congrArg ContextFreeRule.output h; cases ho
          · have hi := congrArg ContextFreeRule.input h
            have ho := congrArg ContextFreeRule.output h
            simp only [List.cons.injEq, Symbol.terminal.injEq, Symbol.nonterminal.injEq] at ho
            exact Or.inr (Or.inr ⟨hi, ho.1, ho.2.1, List.map_eq_nil_iff.mp ho.2.2⟩)
          · have ho := congrArg ContextFreeRule.output h; cases ho
        rcases hinv T T' x u h₁ with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        rcases hinv _ T'' _ v h₂ with
          ⟨hS, hx, rfl, rfl⟩ | ⟨hS, hx, rfl, rfl⟩ | ⟨hS, hx, rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact (hab hx).elim
        · exact (Bool.false_ne_true hS).elim
        · exact (hab hx.symm).elim
        · exact ⟨rfl, rfl⟩
        · exact (Bool.false_ne_true hS).elim
        · exact (Bool.false_ne_true hS.symm).elim
        · exact (Bool.false_ne_true hS.symm).elim
        · exact ⟨rfl, rfl⟩
    rw [mem_ldll_iff]
    refine ⟨g, hg, ?_⟩
    ext w
    rw [ContextFreeGrammar.mem_language_iff, mem_langAB_iff]
    constructor
    · intro hder
      have haux : ∀ n (T : Bool) (w : List V), w.length ≤ n →
          g.Derives [Symbol.nonterminal T] (w.map Symbol.terminal) →
          (T = false → ∃ p q, w = List.replicate p a ++ List.replicate q b) ∧
          (T = true → ∃ q, w = List.replicate q b) := by
        intro n
        induction n with
        | zero =>
          intro T w hlen _
          have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
          subst hw
          exact ⟨fun _ ↦ ⟨0, 0, rfl⟩, fun _ ↦ ⟨0, rfl⟩⟩
        | succ k ih =>
          intro T w hlen hd
          rcases (ldlg_derives_terminal_iff hg T w).mp hd with
            ⟨rfl, _⟩ | ⟨x, T', u, w', hr, rfl, hd'⟩
          · exact ⟨fun _ ↦ ⟨0, 0, rfl⟩, fun _ ↦ ⟨0, rfl⟩⟩
          · simp only [g, rSA, rSB, rSe, rBB, rBe, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with hr | hr | hr | hr | hr
            · have hi := congrArg ContextFreeRule.input hr
              have ho := congrArg ContextFreeRule.output hr
              simp only [List.cons.injEq, Symbol.terminal.injEq, Symbol.nonterminal.injEq] at ho
              rcases ho with ⟨rfl, rfl, hu⟩
              have hu_nil : u = [] := List.map_eq_nil_iff.mp hu
              subst hu_nil
              have hle : w'.length ≤ k := by simp at hlen; omega
              rcases (ih false w' hle hd').1 rfl with ⟨p, q, rfl⟩
              exact ⟨fun _ ↦ ⟨p + 1, q, by simp [List.replicate_succ]⟩,
                fun h ↦ (Bool.false_ne_true (hi.symm.trans h)).elim⟩
            · have hi := congrArg ContextFreeRule.input hr
              have ho := congrArg ContextFreeRule.output hr
              simp only [List.cons.injEq, Symbol.terminal.injEq, Symbol.nonterminal.injEq] at ho
              rcases ho with ⟨rfl, rfl, hu⟩
              have hu_nil : u = [] := List.map_eq_nil_iff.mp hu
              subst hu_nil
              have hle : w'.length ≤ k := by simp at hlen; omega
              rcases (ih true w' hle hd').2 rfl with ⟨q, rfl⟩
              exact ⟨fun _ ↦ ⟨0, q + 1, by simp [List.replicate_succ]⟩,
                fun h ↦ (Bool.false_ne_true (hi.symm.trans h)).elim⟩
            · have := congrArg ContextFreeRule.output hr; simp at this
            · have hi := congrArg ContextFreeRule.input hr
              have ho := congrArg ContextFreeRule.output hr
              simp only [List.cons.injEq, Symbol.terminal.injEq, Symbol.nonterminal.injEq] at ho
              rcases ho with ⟨rfl, rfl, hu⟩
              have hu_nil : u = [] := List.map_eq_nil_iff.mp hu
              subst hu_nil
              have hle : w'.length ≤ k := by simp at hlen; omega
              rcases (ih true w' hle hd').2 rfl with ⟨q, rfl⟩
              exact ⟨fun h ↦ (Bool.false_ne_true (h.symm.trans hi)).elim,
                fun _ ↦ ⟨q + 1, by simp [List.replicate_succ]⟩⟩
            · have := congrArg ContextFreeRule.output hr; simp at this
      exact (haux w.length false w le_rfl hder).1 rfl
    · rintro ⟨n, m, rfl⟩
      have hb_der : ∀ m : ℕ,
          g.Derives [Symbol.nonterminal true] ((List.replicate m b).map Symbol.terminal) := by
        intro m
        induction m with
        | zero =>
          rw [ldlg_derives_terminal_iff hg]
          exact Or.inl ⟨rfl, by simp [g, rBe]⟩
        | succ k ih =>
          rw [ldlg_derives_terminal_iff hg]
          exact Or.inr ⟨b, true, [], List.replicate k b, by simp [g, rBB],
            by simp [List.replicate_succ], ih⟩
      have h0 : g.Derives [Symbol.nonterminal false]
          ((List.replicate m b).map Symbol.terminal) := by
        cases m with
        | zero =>
          rw [ldlg_derives_terminal_iff hg]
          exact Or.inl ⟨rfl, by simp [g, rSe]⟩
        | succ k =>
          rw [ldlg_derives_terminal_iff hg]
          exact Or.inr ⟨b, true, [], List.replicate k b, by simp [g, rSB],
            by simp [List.replicate_succ], hb_der k⟩
      induction n with
      | zero => simpa using h0
      | succ k ih =>
        rw [ldlg_derives_terminal_iff hg]
        exact Or.inr ⟨a, false, [], List.replicate k a ++ List.replicate m b, by simp [g, rSA],
          by simp [List.replicate_succ], ih⟩

end Papers.arxiv_2507_15317
