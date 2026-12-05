module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, Markus Frohme, "Deconstructing
   Subset Construction -- Reducing While Determinizing", arXiv:2505.10319,
   https://arxiv.org/abs/2505.10319. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10319.OTF

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.List.Nodup

/-!
# Worklist-Paired OTF Variant and Exponential Determinization Lower Bound

Formalizes the worklist-paired variant of Algorithm 1 (sound under `RegistrySpec` alone without
requiring unexplored-binding preservation on `GET`) together with the Sipser exponential
determinization lower bound cited in Section 3.3 (Complexity, `main.tex:387`) of John Nicol and
Markus Frohme, *Deconstructing Subset Construction -- Reducing While Determinizing*
(`arXiv:2505.10319`).

## Main definitions

* `Papers.arxiv_2505_10319.OTFPairedState`, `Papers.arxiv_2505_10319.otfRunPaired`: worklist-
  paired variant of Algorithm 1 storing `(C, c')` directly on the stack.
* `Papers.arxiv_2505_10319.sipserNFA`: `(n + 1)`-state NFA over `Bool` accepting words whose
  `n`-th symbol from the end is `true` (`main.tex:387`).

## Main results

* `Papers.arxiv_2505_10319.otfRunPaired_terminates_and_correct`: termination in at most `2 ^ |S|`
  iterations and language equivalence under `RegistrySpec` alone.
* `Papers.arxiv_2505_10319.exists_nfa_exponential_dfa_blowup`: every finite total DFA accepting
  `language (sipserNFA n)` has at least `2 ^ n` states (`main.tex:387`).
-/

public section

namespace Papers.arxiv_2505_10319

open Cslib Cslib.Automata Cslib.Automata.Acceptor Cslib.LTS

section PairedWorklistVariant

/-- Worklist-paired OTF runtime state carrying `(C, c') : Finset S × ℕ` directly on the stack,
eliminating reliance on `GET` returning the original unexplored state ID at pop time. -/
structure OTFPairedState (S α RState TState : Type*) [DecidableEq S] where
  /-- Current partial DFA `A'`. -/
  dfa : PartialDFA α
  /-- Current equivalence registry state `R`. -/
  regState : RState
  /-- Pending `(metastate, unexploredStateId)` pairs. -/
  queue : List (Finset S × ℕ)
  /-- Current threshold predicate state. -/
  threshState : TState
  /-- Completed loop iterations. -/
  steps : ℕ

/-- Initialization for the worklist-paired OTF variant. -/
noncomputable def otfPairedInit {S α : Type*} [Fintype S] [DecidableEq S]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (thresh : ThresholdPred α) : OTFPairedState S α reg.State thresh.State :=
  let s0 := nfaStartFinset A
  let acc : Finset ℕ := if isAcceptingMetastate A s0 then {0} else ∅
  { dfa :=
      { states := {0}
        start := 0
        accept := acc
        explored := ∅
        trans := fun _ _ ↦ none
        cntr := 0 }
    regState := reg.put reg.init s0 0
    queue := [(s0, 0)]
    threshState := thresh.init
    steps := 0 }

/-- Single symbol transition step for the worklist-paired OTF variant. -/
noncomputable def otfPairedStepSymbol {S α : Type*} [Fintype S] [DecidableEq S]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (C : Finset S) (c' : ℕ) (acc : PartialDFA α × reg.State × List (Finset S × ℕ)) (i : α) :
    PartialDFA α × reg.State × List (Finset S × ℕ) := by
  classical
  let D := acc.1
  let r := acc.2.1
  let q := acc.2.2
  let N := nfaStepFinset A C i
  exact match reg.get r N with
    | some n' =>
      let D' : PartialDFA α :=
        { D with trans := fun s a ↦ if s = c' ∧ a = i then some n' else D.trans s a }
      (D', r, q)
    | none =>
      let n' := D.cntr + 1
      let D' : PartialDFA α :=
        { states := insert n' D.states
          start := D.start
          accept := if isAcceptingMetastate A N then insert n' D.accept else D.accept
          explored := D.explored
          trans := fun s a ↦ if s = c' ∧ a = i then some n' else D.trans s a
          cntr := n' }
      (D', reg.put r N n', (N, n') :: q)

/-- Single exploration loop step for the worklist-paired OTF variant. -/
noncomputable def otfPairedStep {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (thresh : ThresholdPred α) (alphabet : List α)
    (st : OTFPairedState S α reg.State thresh.State) : OTFPairedState S α reg.State thresh.State :=
  match st.queue with
  | [] => st
  | (C, c') :: rest =>
    let res := alphabet.foldl (otfPairedStepSymbol A reg C c') (st.dfa, st.regState, rest)
    let D₁ : PartialDFA α := { res.1 with explored := insert c' res.1.explored }
    let r₁ := res.2.1
    let q₁ := res.2.2
    let (trig, t') := thresh.check st.threshState D₁
    if trig then
      let (D₂, pairs) := D₁.minimize
      let r₂ := applyUnifyPairs reg r₁ pairs
      { dfa := D₂, regState := r₂, queue := q₁, threshState := t', steps := st.steps + 1 }
    else
      { dfa := D₁, regState := r₁, queue := q₁, threshState := t', steps := st.steps + 1 }

/-- Fuel-bounded execution of the worklist-paired OTF variant. -/
noncomputable def otfRunPairedFuel {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (thresh : ThresholdPred α) (alphabet : List α) :
    ℕ → OTFPairedState S α reg.State thresh.State → OTFPairedState S α reg.State thresh.State
  | 0, st => st
  | fuel + 1, st =>
    if st.queue.isEmpty then st
    else otfRunPairedFuel A reg thresh alphabet fuel (otfPairedStep A reg thresh alphabet st)

/-- Canonical execution of the worklist-paired OTF variant with budget `2 ^ |S|`. -/
noncomputable def otfRunPaired {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (thresh : ThresholdPred α) (alphabet : List α) :
    OTFPairedState S α reg.State thresh.State :=
  otfRunPairedFuel A reg thresh alphabet (2 ^ Fintype.card S) (otfPairedInit A reg thresh)

/-- Potential function for the worklist-paired OTF variant. -/
noncomputable def otfPairedPotential {S : Type*} [Fintype S] [DecidableEq S]
    (reg : EquivalenceRegistry S) (r : reg.State) (q : List (Finset S × ℕ)) : ℕ :=
  ((Finset.univ : Finset (Finset S)).filter (fun M ↦ (reg.get r M).isNone)).card + q.length

private structure OTFPairedInv {S α : Type*} [DecidableEq S] (A : NA.FinAcc S α)
    (reg : EquivalenceRegistry S) (hspec : RegistrySpec A reg) {TState : Type*}
    (st : OTFPairedState S α reg.State TState) (lang : ℕ → Language α) : Prop where
  wf : st.dfa.WellFormed
  cons : st.dfa.LangConsistent (language A) lang
  reg_inv : hspec.Inv st.regState st.dfa.states lang
  outside_trans_none : ∀ q, q ∉ st.dfa.states → ∀ j : α, st.dfa.trans q j = none
  queue_spec : ∀ p ∈ st.queue, p.2 ∈ st.dfa.states ∧ p.2 ∉ st.dfa.explored ∧
    lang p.2 = metastateLang A (p.1 : Set S)
  queue_nodup : (st.queue.map Prod.snd).Nodup
  unexplored_queued : ∀ q ∈ st.dfa.states, q ∉ st.dfa.explored → ∃ C, (C, q) ∈ st.queue

private lemma otfPairedInit_inv {S α : Type*} [Fintype S] [DecidableEq S]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (thresh : ThresholdPred α) (hspec : RegistrySpec A reg) :
    OTFPairedInv A reg hspec (otfPairedInit A reg thresh)
      (Function.update (fun _ : ℕ ↦ (0 : Language α)) 0
        (metastateLang A (nfaStartFinset A : Set S))) := by
  have h := otfInit_inv A reg thresh hspec
  refine ⟨h.wf, h.cons, h.reg_inv, fun _ _ _ ↦ rfl, ?_, List.nodup_singleton 0, ?_⟩
  · intro p hp
    have hp0 : p = (nfaStartFinset A, 0) := List.mem_singleton.mp hp
    subst hp0
    exact ⟨Finset.mem_singleton_self 0, Finset.notMem_empty 0, Function.update_self ..⟩
  · intro q hq _
    have hq0 : q = 0 := Finset.mem_singleton.mp hq
    subst hq0
    exact ⟨nfaStartFinset A, List.mem_singleton_self _⟩

private lemma otfPairedStepSymbol_preserves {S α : Type*} [Fintype S] [DecidableEq S]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) (hspec : RegistrySpec A reg)
    {C : Finset S} {c' : ℕ} {done : List α} {i : α}
    {D : PartialDFA α} {r : reg.State} {qList : List (Finset S × ℕ)} {L : ℕ → Language α}
    (hwf : D.WellFormed) (hcons : D.LangConsistent (language A) L)
    (hr : hspec.Inv r D.states L)
    (hout : ∀ q, q ∉ D.states → ∀ j : α, D.trans q j = none)
    (hc's : c' ∈ D.states) (hc'e : c' ∉ D.explored)
    (hc'L : L c' = metastateLang A (C : Set S))
    (hdone : ∀ j ∈ done, ∃ r' ∈ D.states, D.trans c' j = some r' ∧ L r' = (L c').leftQuotient [j])
    (hqS : ∀ p ∈ qList, p.2 ∈ D.states ∧ p.2 ∉ D.explored ∧ p.2 ≠ c' ∧
      L p.2 = metastateLang A (p.1 : Set S))
    (hqN : (qList.map Prod.snd).Nodup)
    (hunexp : ∀ q ∈ D.states, q ∉ D.explored → q ≠ c' → ∃ M, (M, q) ∈ qList) :
    let res := otfPairedStepSymbol A reg C c' (D, r, qList) i
    ∃ L',
      res.1.WellFormed ∧
      res.1.LangConsistent (language A) L' ∧
      hspec.Inv res.2.1 res.1.states L' ∧
      (∀ q, q ∉ res.1.states → ∀ j : α, res.1.trans q j = none) ∧
      c' ∈ res.1.states ∧
      c' ∉ res.1.explored ∧
      L' c' = metastateLang A (C : Set S) ∧
      (∀ j ∈ i :: done, ∃ r' ∈ res.1.states, res.1.trans c' j = some r' ∧
        L' r' = (L' c').leftQuotient [j]) ∧
      (∀ p ∈ res.2.2, p.2 ∈ res.1.states ∧ p.2 ∉ res.1.explored ∧ p.2 ≠ c' ∧
        L' p.2 = metastateLang A (p.1 : Set S)) ∧
      (res.2.2.map Prod.snd).Nodup ∧
      (∀ q ∈ res.1.states, q ∉ res.1.explored → q ≠ c' → ∃ M, (M, q) ∈ res.2.2) ∧
      otfPairedPotential reg res.2.1 res.2.2 ≤ otfPairedPotential reg r qList := by
  classical
  let N := nfaStepFinset A C i
  have hNlang : metastateLang A (N : Set S) = (L c').leftQuotient [i] := by
    rw [hc'L, coe_nfaStepFinset, leftQuotient_metastateLang_singleton]
  cases hget : reg.get r N with
  | some n' =>
    obtain ⟨hn'st, hn'lang⟩ := hspec.get_sound hr hget
    let D' : PartialDFA α :=
      { D with trans := fun s a ↦ if s = c' ∧ a = i then some n' else D.trans s a }
    have hstep_eq : otfPairedStepSymbol A reg C c' (D, r, qList) i = (D', r, qList) := by
      simp only [otfPairedStepSymbol, N, hget, D']
    rw [hstep_eq]
    refine ⟨L, ?_, ?_, hr, ?_, hc's, hc'e, hc'L, ?_, hqS, hqN, hunexp, le_rfl⟩
    · refine ⟨hwf.start_mem, hwf.accept_sub, hwf.explored_sub, hwf.le_cntr, ?_, ?_⟩
      · intro q hqe j
        have hqne : q ≠ c' := fun hEq ↦ hc'e (hEq ▸ hqe)
        obtain ⟨t, ht_st, ht_tr⟩ := hwf.explored_total q hqe j
        exact ⟨t, ht_st, by simp [D', hqne, ht_tr]⟩
      · intro q hqs j t ht
        change (if q = c' ∧ j = i then some n' else D.trans q j) = some t at ht
        split_ifs at ht
        · exact Option.some.inj ht ▸ hn'st
        · exact hwf.trans_closed q hqs j t ht
    · refine ⟨hcons.start_lang, hcons.accept_iff, ?_⟩
      intro q hqe j
      have hqne : q ≠ c' := fun hEq ↦ hc'e (hEq ▸ hqe)
      obtain ⟨t, ht_st, ht_tr, ht_lang⟩ := hcons.trans_explored q hqe j
      exact ⟨t, ht_st, by simp [D', hqne, ht_tr], ht_lang⟩
    · intro q hqn j
      have hqne : q ≠ c' := fun hEq ↦ hqn (hEq ▸ hc's)
      simp [D', hqne, hout q hqn j]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hjdone
      · exact ⟨n', hn'st, by simp [D'], hn'lang.symm.trans hNlang⟩
      · by_cases hji : j = i
        · subst hji; exact ⟨n', hn'st, by simp [D'], hn'lang.symm.trans hNlang⟩
        · obtain ⟨t, ht_st, ht_tr, ht_lang⟩ := hdone j hjdone
          exact ⟨t, ht_st, by simp [D', hji, ht_tr], ht_lang⟩
  | none =>
    let n' := D.cntr + 1
    have hn'fresh : n' ∉ D.states := fun h ↦ by have := hwf.le_cntr n' h; omega
    have hn'ne_c' : n' ≠ c' := fun hEq ↦ hn'fresh (hEq ▸ hc's)
    have hn'unexp : n' ∉ D.explored := fun h ↦ hn'fresh (hwf.explored_sub h)
    let D' : PartialDFA α :=
      { states := insert n' D.states
        start := D.start
        accept := if isAcceptingMetastate A N then insert n' D.accept else D.accept
        explored := D.explored
        trans := fun s a ↦ if s = c' ∧ a = i then some n' else D.trans s a
        cntr := n' }
    let r' := reg.put r N n'
    let L' := Function.update L n' (metastateLang A (N : Set S))
    have hstep_eq :
        otfPairedStepSymbol A reg C c' (D, r, qList) i = (D', r', (N, n') :: qList) := by
      simp only [otfPairedStepSymbol, N, hget, D', r', n']
    rw [hstep_eq]
    have hL'old : ∀ q ∈ D.states, L' q = L q := fun q hq ↦
      Function.update_of_ne (fun hEq ↦ hn'fresh (by rwa [← hEq])) _ _
    have hL'n' : L' n' = metastateLang A (N : Set S) := Function.update_self ..
    have hput_self : reg.get r' N = some n' := hspec.put_get_self hr hget hn'fresh
    have hD'wf : D'.WellFormed := by
      refine ⟨Finset.mem_insert_of_mem hwf.start_mem, ?_,
        hwf.explored_sub.trans (Finset.subset_insert _ _), ?_, ?_, ?_⟩
      · intro q hq
        change q ∈ (if isAcceptingMetastate A N then insert n' D.accept else D.accept) at hq
        split_ifs at hq
        · rcases Finset.mem_insert.mp hq with rfl | hqa
          · exact Finset.mem_insert_self ..
          · exact Finset.mem_insert_of_mem (hwf.accept_sub hqa)
        · exact Finset.mem_insert_of_mem (hwf.accept_sub hq)
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqs
        · exact le_rfl
        · exact Nat.le_succ_of_le (hwf.le_cntr q hqs)
      · intro q hqe j
        have hqne : q ≠ c' := fun hEq ↦ hc'e (hEq ▸ hqe)
        obtain ⟨t, ht_st, ht_tr⟩ := hwf.explored_total q hqe j
        exact ⟨t, Finset.mem_insert_of_mem ht_st, by simp [D', hqne, ht_tr]⟩
      · intro q hqs j t ht
        change (if q = c' ∧ j = i then some n' else D.trans q j) = some t at ht
        split_ifs at ht
        · exact Option.some.inj ht ▸ Finset.mem_insert_self ..
        · rcases Finset.mem_insert.mp hqs with rfl | hqD
          · rw [hout n' hn'fresh j] at ht; cases ht
          · exact Finset.mem_insert_of_mem (hwf.trans_closed q hqD j t ht)
    have hD'cons : D'.LangConsistent (language A) L' := by
      refine ⟨(hL'old D.start hwf.start_mem).trans hcons.start_lang, ?_, ?_⟩
      · intro q hqs
        rcases Finset.mem_insert.mp hqs with rfl | hqD
        · rw [hL'n']
          change n' ∈ (if isAcceptingMetastate A N then insert n' D.accept else D.accept) ↔ _
          cases hacc : isAcceptingMetastate A N with
          | true =>
            simp only [↓reduceIte, Finset.mem_insert_self, true_iff]
            exact (isAcceptingMetastate_eq_true_iff A N).mp hacc
          | false =>
            have hnot : n' ∉ D.accept := fun h ↦ hn'fresh (hwf.accept_sub h)
            simp only [Bool.false_eq_true, ↓reduceIte, hnot, false_iff]
            intro hmem
            have htr := (isAcceptingMetastate_eq_true_iff A N).mpr hmem
            rw [hacc] at htr
            cases htr
        · rw [hL'old q hqD]
          have hqne : q ≠ n' := fun hEq ↦ hn'fresh (hEq ▸ hqD)
          have hacc_iff : q ∈ D'.accept ↔ q ∈ D.accept := by
            change q ∈ (if isAcceptingMetastate A N then insert n' D.accept else D.accept) ↔ _
            split_ifs
            · exact ⟨fun h ↦ (Finset.mem_insert.mp h).resolve_left hqne, Finset.mem_insert_of_mem⟩
            · exact Iff.rfl
          rw [hacc_iff]
          exact hcons.accept_iff q hqD
      · intro q hqe j
        have hqne : q ≠ c' := fun hEq ↦ hc'e (hEq ▸ hqe)
        have hqD : q ∈ D.states := hwf.explored_sub hqe
        obtain ⟨t, ht_st, ht_tr, ht_lang⟩ := hcons.trans_explored q hqe j
        refine ⟨t, Finset.mem_insert_of_mem ht_st, by simp [D', hqne, ht_tr], ?_⟩
        rw [hL'old t ht_st, hL'old q hqD]
        exact ht_lang
    have hpot : otfPairedPotential reg r' ((N, n') :: qList) ≤ otfPairedPotential reg r qList := by
      unfold otfPairedPotential
      have hcard : (Finset.univ.filter (fun M : Finset S ↦ (reg.get r' M).isNone)).card + 1 ≤
          (Finset.univ.filter (fun M : Finset S ↦ (reg.get r M).isNone)).card :=
        uncovered_card_put_le hget (by simp only [hput_self, Option.isSome_some])
          (fun X hX ↦ hspec.put_covers_mono hr hget hn'fresh hX)
      simp only [List.length_cons]
      omega
    refine ⟨L', hD'wf, hD'cons, hspec.put_inv hr hget hn'fresh, ?_,
      Finset.mem_insert_of_mem hc's, hc'e, (hL'old c' hc's).trans hc'L, ?_, ?_, ?_, ?_, hpot⟩
    · intro q hqn j
      have hqne : q ≠ c' := fun hEq ↦ hqn (Finset.mem_insert_of_mem (hEq ▸ hc's))
      have hqnD : q ∉ D.states := fun h ↦ hqn (Finset.mem_insert_of_mem h)
      simp [D', hqne, hout q hqnD j]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hjdone
      · refine ⟨n', Finset.mem_insert_self .., by simp [D'], ?_⟩
        rw [hL'n', hL'old c' hc's]
        exact hNlang
      · by_cases hji : j = i
        · subst hji
          refine ⟨n', Finset.mem_insert_self .., by simp [D'], ?_⟩
          rw [hL'n', hL'old c' hc's]
          exact hNlang
        · obtain ⟨t, ht_st, ht_tr, ht_lang⟩ := hdone j hjdone
          refine ⟨t, Finset.mem_insert_of_mem ht_st, by simp [D', hji, ht_tr], ?_⟩
          rw [hL'old t ht_st, hL'old c' hc's]
          exact ht_lang
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpq
      · exact ⟨Finset.mem_insert_self .., hn'unexp, hn'ne_c', hL'n'⟩
      · obtain ⟨hst, hne, hnc, hpl⟩ := hqS p hpq
        exact ⟨Finset.mem_insert_of_mem hst, hne, hnc, (hL'old p.2 hst).trans hpl⟩
    · refine List.nodup_cons.mpr ⟨?_, hqN⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hp2⟩
      dsimp only at hp2
      exact hn'fresh (by rw [← hp2]; exact (hqS p hp).1)
    · intro q hqs hqe hqne
      rcases Finset.mem_insert.mp hqs with rfl | hqD
      · exact ⟨N, List.mem_cons_self ..⟩
      · obtain ⟨M, hMq⟩ := hunexp q hqD hqe hqne
        exact ⟨M, List.mem_cons_of_mem (N, n') hMq⟩

private lemma otfPairedStep_preserves_and_decreases {S α : Type*}
    [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) (thresh : ThresholdPred α)
    (hspec : RegistrySpec A reg) (alphabet : List α) (hα : ∀ i : α, i ∈ alphabet)
    {st : OTFPairedState S α reg.State thresh.State} {lang : ℕ → Language α}
    (hinv : OTFPairedInv A reg hspec st lang) (hnon : st.queue ≠ []) :
    ∃ lang',
      OTFPairedInv A reg hspec (otfPairedStep A reg thresh alphabet st) lang' ∧
      otfPairedPotential reg (otfPairedStep A reg thresh alphabet st).regState
        (otfPairedStep A reg thresh alphabet st).queue + 1 ≤
        otfPairedPotential reg st.regState st.queue ∧
      (otfPairedStep A reg thresh alphabet st).steps = st.steps + 1 := by
  cases hq : st.queue with
  | nil => exact (hnon hq).elim
  | cons p rest =>
    rcases p with ⟨C, c'⟩
    obtain ⟨hc'st, hc'unexp, hc'lang⟩ := hinv.queue_spec (C, c') (hq ▸ List.mem_cons_self ..)
    have hnd_cons : c' ∉ rest.map Prod.snd ∧ (rest.map Prod.snd).Nodup := by
      have h := hinv.queue_nodup
      rw [hq, List.map_cons] at h
      exact List.nodup_cons.mp h
    have hinner : ∀ (syms done : List α)
        (D : PartialDFA α) (r : reg.State) (qList : List (Finset S × ℕ)) (L : ℕ → Language α),
        D.WellFormed →
        D.LangConsistent (language A) L →
        hspec.Inv r D.states L →
        (∀ q, q ∉ D.states → ∀ j : α, D.trans q j = none) →
        c' ∈ D.states →
        c' ∉ D.explored →
        L c' = metastateLang A (C : Set S) →
        (∀ j ∈ done, ∃ r' ∈ D.states, D.trans c' j = some r' ∧ L r' = (L c').leftQuotient [j]) →
        (∀ p ∈ qList, p.2 ∈ D.states ∧ p.2 ∉ D.explored ∧ p.2 ≠ c' ∧
          L p.2 = metastateLang A (p.1 : Set S)) →
        (qList.map Prod.snd).Nodup →
        (∀ q ∈ D.states, q ∉ D.explored → q ≠ c' → ∃ M, (M, q) ∈ qList) →
        ∃ L',
          let res := syms.foldl (otfPairedStepSymbol A reg C c') (D, r, qList)
          res.1.WellFormed ∧
          res.1.LangConsistent (language A) L' ∧
          hspec.Inv res.2.1 res.1.states L' ∧
          (∀ q, q ∉ res.1.states → ∀ j : α, res.1.trans q j = none) ∧
          c' ∈ res.1.states ∧
          c' ∉ res.1.explored ∧
          (∀ j ∈ syms ++ done, ∃ r' ∈ res.1.states, res.1.trans c' j = some r' ∧
            L' r' = (L' c').leftQuotient [j]) ∧
          (∀ p ∈ res.2.2, p.2 ∈ res.1.states ∧ p.2 ∉ res.1.explored ∧ p.2 ≠ c' ∧
            L' p.2 = metastateLang A (p.1 : Set S)) ∧
          (res.2.2.map Prod.snd).Nodup ∧
          (∀ q ∈ res.1.states, q ∉ res.1.explored → q ≠ c' → ∃ M, (M, q) ∈ res.2.2) ∧
          otfPairedPotential reg res.2.1 res.2.2 ≤ otfPairedPotential reg r qList := by
      intro syms
      induction syms with
      | nil =>
        intro done D r qList L hwf hcons hr hout hc's hc'e _ hdone hqS hqN hunexp
        exact ⟨L, hwf, hcons, hr, hout, hc's, hc'e, hdone, hqS, hqN, hunexp, le_rfl⟩
      | cons i tail ih =>
        intro done D r qList L hwf hcons hr hout hc's hc'e hc'L hdone hqS hqN hunexp
        obtain ⟨L₁, hwf₁, hcons₁, hr₁, hout₁, hc's₁, hc'e₁, hc'L₁, hdone₁, hqS₁, hqN₁, hunexp₁,
          hpot₁⟩ :=
          otfPairedStepSymbol_preserves A reg hspec hwf hcons hr hout hc's hc'e hc'L
            hdone hqS hqN hunexp
        obtain ⟨L₂, hwf₂, hcons₂, hr₂, hout₂, hc's₂, hc'e₂, hdone₂, hqS₂, hqN₂, hunexp₂, hpot₂⟩ :=
          ih (i :: done) _ _ _ L₁ hwf₁ hcons₁ hr₁ hout₁ hc's₁ hc'e₁ hc'L₁
            hdone₁ hqS₁ hqN₁ hunexp₁
        refine ⟨L₂, hwf₂, hcons₂, hr₂, hout₂, hc's₂, hc'e₂, ?_, hqS₂, hqN₂, hunexp₂,
          hpot₂.trans hpot₁⟩
        intro j hj
        have hj' : j ∈ tail ++ i :: done := by
          simp only [List.mem_append, List.mem_cons] at hj ⊢
          tauto
        exact hdone₂ j hj'
    have hqS₀ : ∀ p ∈ rest, p.2 ∈ st.dfa.states ∧ p.2 ∉ st.dfa.explored ∧ p.2 ≠ c' ∧
        lang p.2 = metastateLang A (p.1 : Set S) := by
      intro p hp
      obtain ⟨hst, hne, hpl⟩ := hinv.queue_spec p (hq ▸ List.mem_cons_of_mem (C, c') hp)
      exact ⟨hst, hne, fun hEq ↦ hnd_cons.1 (List.mem_map.mpr ⟨p, hp, hEq⟩), hpl⟩
    have hunexp₀ : ∀ q ∈ st.dfa.states, q ∉ st.dfa.explored → q ≠ c' → ∃ M, (M, q) ∈ rest := by
      intro q hqs hqe hqne
      obtain ⟨M, hMq⟩ := hinv.unexplored_queued q hqs hqe
      rw [hq] at hMq
      rcases List.mem_cons.mp hMq with hEq | hMr
      · exact (hqne (Prod.mk.inj hEq).2).elim
      · exact ⟨M, hMr⟩
    obtain ⟨L₁, hwf₁, hcons₁, hr₁, hout₁, hc's₁, _, hall₁, hqS₁, hqN₁, hunexp₁, hpot₁⟩ :=
      hinner alphabet [] st.dfa st.regState rest lang hinv.wf hinv.cons hinv.reg_inv
        hinv.outside_trans_none hc'st hc'unexp hc'lang (fun _ h ↦ (List.not_mem_nil h).elim)
        hqS₀ hnd_cons.2 hunexp₀
    let res := alphabet.foldl (otfPairedStepSymbol A reg C c') (st.dfa, st.regState, rest)
    let D₁ : PartialDFA α := { res.1 with explored := insert c' res.1.explored }
    let r₁ := res.2.1
    let q₁ := res.2.2
    have hD₁wf : D₁.WellFormed := by
      refine ⟨hwf₁.start_mem, hwf₁.accept_sub,
        Finset.insert_subset_iff.mpr ⟨hc's₁, hwf₁.explored_sub⟩,
        hwf₁.le_cntr, ?_, hwf₁.trans_closed⟩
      intro q hqe i
      rcases Finset.mem_insert.mp hqe with rfl | hqe'
      · obtain ⟨t, ht_st, ht_tr, _⟩ := hall₁ i (List.mem_append_left [] (hα i))
        exact ⟨t, ht_st, ht_tr⟩
      · exact hwf₁.explored_total q hqe' i
    have hD₁cons : D₁.LangConsistent (language A) L₁ := by
      refine ⟨hcons₁.start_lang, hcons₁.accept_iff, ?_⟩
      intro q hqe i
      rcases Finset.mem_insert.mp hqe with rfl | hqe'
      · exact hall₁ i (List.mem_append_left [] (hα i))
      · exact hcons₁.trans_explored q hqe' i
    have hD₁inv_for : ∀ t' : thresh.State, OTFPairedInv A reg hspec
        { dfa := D₁, regState := r₁, queue := q₁,
          threshState := t', steps := st.steps + 1 } L₁ := by
      intro t'
      refine ⟨hD₁wf, hD₁cons, hr₁, hout₁, ?_, hqN₁, ?_⟩
      · intro p hp
        obtain ⟨hst, hne, hnc, hpl⟩ := hqS₁ p hp
        refine ⟨hst, ?_, hpl⟩
        simp only [D₁, Finset.mem_insert, not_or]
        exact ⟨hnc, hne⟩
      · intro q hqs hqe
        simp only [D₁, Finset.mem_insert, not_or] at hqe
        exact hunexp₁ q hqs hqe.2 hqe.1
    have hpot_drop : otfPairedPotential reg r₁ q₁ + 1 ≤
        otfPairedPotential reg st.regState st.queue := by
      have hpop : otfPairedPotential reg st.regState rest + 1 =
          otfPairedPotential reg st.regState st.queue := by
        unfold otfPairedPotential
        rw [hq, List.length_cons]
        omega
      change otfPairedPotential reg r₁ q₁ ≤ otfPairedPotential reg st.regState rest at hpot₁
      omega
    have hstep_unfold : otfPairedStep A reg thresh alphabet st =
        let (trig, t') := thresh.check st.threshState D₁
        if trig then
          let (D₂, pairs) := D₁.minimize
          { dfa := D₂, regState := applyUnifyPairs reg r₁ pairs, queue := q₁,
            threshState := t', steps := st.steps + 1 }
        else
          { dfa := D₁, regState := r₁, queue := q₁, threshState := t', steps := st.steps + 1 } := by
      simp only [otfPairedStep, hq, res, D₁, r₁, q₁]
    rw [hstep_unfold]
    cases htr : thresh.check st.threshState D₁ with
    | mk trig t' =>
      cases trig with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨L₁, hD₁inv_for t', hq ▸ hpot_drop, trivial⟩
      | true =>
        simp only [↓reduceIte]
        have hD₁inv := hD₁inv_for t'
        obtain ⟨hr₂, hmono₂⟩ := applyUnifyPairs_preserves A reg hspec hD₁wf hD₁cons hr₁
        let D₂ := (D₁.minimize).1
        let r₂ := applyUnifyPairs reg r₁ (D₁.minimize).2
        have hD₂inv : OTFPairedInv A reg hspec
            { dfa := D₂, regState := r₂, queue := q₁,
              threshState := t', steps := st.steps + 1 } L₁ := by
          refine ⟨PartialDFA.minimize_wellFormed D₁ hD₁wf,
            PartialDFA.minimize_langConsistent D₁ hD₁wf hD₁cons, hr₂, ?_, ?_, hqN₁, ?_⟩
          · intro q hqn j
            change (if q ∈ D₂.states then (D₁.trans q j).map D₁.refineRep else none) = none
            simp [hqn]
          · intro p hp
            obtain ⟨hst, hne, hpl⟩ := hD₁inv.queue_spec p hp
            have hfix : D₁.refineRep p.2 = p.2 := PartialDFA.refineRep_unexplored hne
            have hst₂ : p.2 ∈ D₂.states := PartialDFA.mem_minimize_states_iff.mpr ⟨hst, hfix⟩
            have hne₂ : p.2 ∉ D₂.explored := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨u, hu, hup⟩
              exact hne (hup ▸ (PartialDFA.refineRep_explored_iff (hD₁wf.explored_sub hu)).mpr hu)
            exact ⟨hst₂, hne₂, hpl⟩
          · intro q hqs hqe
            have hqD₁ := PartialDFA.mem_minimize_states_iff.mp hqs
            have hq_unexp₁ : q ∉ D₁.explored := fun hmem ↦
              hqe (Finset.mem_image.mpr ⟨q, hmem, hqD₁.2⟩)
            exact hD₁inv.unexplored_queued q hqD₁.1 hq_unexp₁
        have hpot₂ : otfPairedPotential reg r₂ q₁ ≤ otfPairedPotential reg r₁ q₁ := by
          unfold otfPairedPotential
          have hle : (Finset.univ.filter (fun M : Finset S ↦ (reg.get r₂ M).isNone)).card ≤
              (Finset.univ.filter (fun M : Finset S ↦ (reg.get r₁ M).isNone)).card :=
            uncovered_card_mono hmono₂
          omega
        refine ⟨L₁, hD₂inv, ?_, trivial⟩
        have hdrop' : otfPairedPotential reg r₂ q₁ + 1 ≤
            otfPairedPotential reg st.regState st.queue := by
          omega
        exact hq ▸ hdrop'

private lemma otfRunPairedFuel_terminates_and_inv {S α : Type*}
    [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) (thresh : ThresholdPred α)
    (hspec : RegistrySpec A reg) (alphabet : List α) (hα : ∀ i : α, i ∈ alphabet) :
    ∀ (fuel : ℕ) (st : OTFPairedState S α reg.State thresh.State) (lang : ℕ → Language α),
      OTFPairedInv A reg hspec st lang →
      otfPairedPotential reg st.regState st.queue ≤ fuel →
      ∃ lang',
        let fin := otfRunPairedFuel A reg thresh alphabet fuel st
        OTFPairedInv A reg hspec fin lang' ∧
        fin.queue = [] ∧
        fin.steps ≤ st.steps + otfPairedPotential reg st.regState st.queue := by
  intro fuel
  induction fuel with
  | zero =>
    intro st lang hinv hpot
    have hq_nil : st.queue = [] := by
      have hlen : st.queue.length = 0 := by unfold otfPairedPotential at hpot; omega
      exact List.eq_nil_of_length_eq_zero hlen
    exact ⟨lang, hinv, hq_nil, Nat.le_add_right ..⟩
  | succ fuel ih =>
    intro st lang hinv hpot
    by_cases hemp : st.queue.isEmpty
    · have hq_nil : st.queue = [] := List.isEmpty_iff.mp hemp
      simp only [otfRunPairedFuel, hemp, ↓reduceIte]
      exact ⟨lang, hinv, hq_nil, Nat.le_add_right ..⟩
    · have hnon : st.queue ≠ [] := fun h ↦ hemp (List.isEmpty_iff.mpr h)
      obtain ⟨lang₁, hinv₁, hdrop, hsteps₁⟩ :=
        otfPairedStep_preserves_and_decreases A reg thresh hspec alphabet hα hinv hnon
      obtain ⟨lang₂, hinv₂, hnil₂, hsteps₂⟩ :=
        ih (otfPairedStep A reg thresh alphabet st) lang₁ hinv₁ (by omega)
      have hf : st.queue.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [otfRunPairedFuel, hf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨lang₂, hinv₂, hnil₂, ?_⟩
      omega

/-- **Termination and Correctness for the Worklist-Paired OTF Variant**:
storing `(C, c')` on the worklist yields termination in at most `2 ^ |S|` iterations and full
language equivalence under `RegistrySpec` alone (without requiring `RegistryBindingPreserving`). -/
theorem otfRunPaired_terminates_and_correct {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) (thresh : ThresholdPred α)
    (hspec : RegistrySpec A reg) (alphabet : List α) (hα : ∀ i : α, i ∈ alphabet) :
    let fin := otfRunPaired A reg thresh alphabet
    fin.queue = [] ∧
    fin.steps ≤ 2 ^ Fintype.card S ∧
    ∃ (hwf : fin.dfa.WellFormed) (htot : fin.dfa.states ⊆ fin.dfa.explored),
      language (fin.dfa.toDAFinAcc hwf htot) = language A := by
  have hpot0 : otfPairedPotential reg (otfPairedInit A reg thresh).regState
      (otfPairedInit A reg thresh).queue ≤ 2 ^ Fintype.card S :=
    otfInit_potential_le A reg thresh hspec
  obtain ⟨lang, hinv, hnil, hsteps⟩ :=
    otfRunPairedFuel_terminates_and_inv A reg thresh hspec alphabet hα (2 ^ Fintype.card S)
      (otfPairedInit A reg thresh) _ (otfPairedInit_inv A reg thresh hspec) hpot0
  have htot : (otfRunPaired A reg thresh alphabet).dfa.states ⊆
      (otfRunPaired A reg thresh alphabet).dfa.explored := by
    intro q hqs
    by_contra hqe
    obtain ⟨M, hMq⟩ := hinv.unexplored_queued q hqs hqe
    rw [hnil] at hMq
    exact List.not_mem_nil hMq
  refine ⟨hnil, ?_, hinv.wf, htot, PartialDFA.language_toDAFinAcc_eq _ hinv.wf htot hinv.cons⟩
  unfold otfRunPaired
  have h0 : (otfPairedInit A reg thresh).steps = 0 := rfl
  omega

end PairedWorklistVariant

section ExponentialLowerBound

/-- Sipser's `(n + 1)`-state NFA over `Bool` (`main.tex:387`): accepts all binary words whose
`n`-th symbol from the end (for `n ≥ 1`) is `true` (and all words for `n = 0`). -/
@[expose]
def sipserNFA (n : ℕ) : NA.FinAcc (Fin (n + 1)) Bool where
  Tr s a t :=
    (s.val = 0 ∧ t.val = 0) ∨
    (s.val = 0 ∧ a = true ∧ t.val = 1) ∨
    (1 ≤ s.val ∧ t.val = s.val + 1)
  start := {⟨0, Nat.zero_lt_succ n⟩}
  accept := {⟨n, Nat.lt_succ_self n⟩}

private lemma sipserNFA_mtr_step_from_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (v : List Bool) (hv : v.length = n - k) :
    (sipserNFA n).MTr ⟨k, Nat.lt_succ_of_le hkn⟩ v ⟨n, Nat.lt_succ_self n⟩ := by
  induction v generalizing k with
  | nil =>
    have hEq : k = n := by simp at hv; omega
    subst hEq
    exact MTr.refl
  | cons a vs ih =>
    have hklt : k < n := by simp at hv; omega
    have htr : (sipserNFA n).Tr ⟨k, Nat.lt_succ_of_le hkn⟩ a ⟨k + 1, Nat.succ_lt_succ hklt⟩ :=
      Or.inr (Or.inr ⟨hk1, rfl⟩)
    exact MTr.stepL htr (ih (by omega) hklt (by simp at hv; omega))

private lemma sipserNFA_mtr_zero_loop (n : ℕ) (u : List Bool) :
    (sipserNFA n).MTr ⟨0, Nat.zero_lt_succ n⟩ u ⟨0, Nat.zero_lt_succ n⟩ := by
  induction u with
  | nil => exact MTr.refl
  | cons a us ih => exact MTr.stepL (Or.inl ⟨rfl, rfl⟩) ih

private lemma sipserNFA_mtr_from_pos_val {n : ℕ} {s t : Fin (n + 1)} {w : List Bool}
    (hs : 1 ≤ s.val) (hmtr : (sipserNFA n).MTr s w t) : t.val = s.val + w.length := by
  induction hmtr with
  | refl => simp
  | @stepL a i b xs c htr _ ih =>
    rcases htr with ⟨h0, _⟩ | ⟨h0, _, _⟩ | ⟨_, hb⟩
    · omega
    · omega
    · have := ih (by omega)
      simp only [List.length_cons]
      omega

private lemma sipserNFA_accepts_iff {n : ℕ} (hn : 1 ≤ n) (w : List Bool) :
    w ∈ language (sipserNFA n) ↔
      ∃ (u v : List Bool), w = u ++ true :: v ∧ v.length = n - 1 := by
  simp only [Acceptor.mem_language, Acceptor.Accepts, sipserNFA, Set.mem_singleton_iff,
    exists_eq_left]
  constructor
  · intro hmtr
    have haux : ∀ (w : List Bool) (s : Fin (n + 1)),
        s.val = 0 → (sipserNFA n).MTr s w ⟨n, Nat.lt_succ_self n⟩ →
        ∃ (u v : List Bool), w = u ++ true :: v ∧ v.length = n - 1 := by
      intro w
      induction w with
      | nil =>
        intro s hs h
        have hEq : s.val = n := congrArg Fin.val (LTS.MTr.nil_eq (sipserNFA n).toLTS h)
        omega
      | cons a xs ih =>
        intro s hs h
        rcases LTS.MTr.cons_iff.mp h with ⟨b, htr, hrest⟩
        rcases htr with ⟨_, hb0⟩ | ⟨_, rfl, hb1⟩ | ⟨h1, _⟩
        · obtain ⟨u, v, hxs, hv⟩ := ih b hb0 hrest
          exact ⟨a :: u, v, by simp [hxs], hv⟩
        · have hlen : n = b.val + xs.length :=
            sipserNFA_mtr_from_pos_val (by omega : 1 ≤ b.val) hrest
          exact ⟨[], xs, rfl, by omega⟩
        · omega
    exact haux w ⟨0, Nat.zero_lt_succ n⟩ rfl hmtr
  · rintro ⟨u, v, rfl, hv⟩
    have h1 : (sipserNFA n).MTr ⟨0, Nat.zero_lt_succ n⟩ u ⟨0, Nat.zero_lt_succ n⟩ :=
      sipserNFA_mtr_zero_loop n u
    have h2 : (sipserNFA n).Tr ⟨0, Nat.zero_lt_succ n⟩ true ⟨1, Nat.succ_lt_succ hn⟩ :=
      Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    have h3 : (sipserNFA n).MTr ⟨1, Nat.succ_lt_succ hn⟩ v ⟨n, Nat.lt_succ_self n⟩ :=
      sipserNFA_mtr_step_from_pos le_rfl hn v hv
    exact LTS.MTr.comp (sipserNFA n).toLTS h1 (MTr.stepL h2 h3)

/-- Exponential determinization lower bound (`main.tex:387`, citing Sipser):
for every `n : ℕ`, `sipserNFA n` has `n + 1` states, yet every finite total DFA accepting
`language (sipserNFA n)` has at least `2 ^ n` states. -/
theorem exists_nfa_exponential_dfa_blowup (n : ℕ) :
    Fintype.card (Fin (n + 1)) = n + 1 ∧
    ∀ {State : Type} [Finite State] (M : DA.FinAcc State Bool),
      language M = language (sipserNFA n) → 2 ^ n ≤ Nat.card State := by
  refine ⟨Fintype.card_fin (n + 1), ?_⟩
  intro State hfin M hM
  cases n with
  | zero =>
    have hpos : 0 < Nat.card State := Nat.card_pos_iff.mpr ⟨⟨M.start⟩, hfin⟩
    rw [pow_zero]
    exact hpos
  | succ m =>
    let ws : Set (List Bool) := {w | w.length = m + 1}
    let e : (Fin (m + 1) → Bool) ≃ ws :=
      { toFun := fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩
        invFun := fun w i ↦ w.val[i.val]'(w.prop.symm ▸ i.isLt)
        left_inv := fun f ↦ by
          funext i
          exact List.getElem_ofFn (h := by simp [i.isLt])
        right_inv := fun w ↦ by
          apply Subtype.ext
          apply List.ext_getElem
          · rw [List.length_ofFn]
            exact w.prop.symm
          · intro i hi₁ hi₂
            exact List.getElem_ofFn (h := hi₁) }
    have hws_fin : Finite ws := Finite.of_equiv (Fin (m + 1) → Bool) e
    have hws_card : Nat.card ws = 2 ^ (m + 1) := by
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    have hpair :
        ws.Pairwise (fun x y ↦ ¬ ((language (sipserNFA (m + 1))).NerodeCongruence).r x y) := by
      intro x hx y hy hne hner
      have hxlen : x.length = m + 1 := hx
      have hylen : y.length = m + 1 := hy
      apply hne
      apply List.ext_getElem (hxlen.trans hylen.symm)
      intro j hjx hjy
      have hjm : j < m + 1 := hxlen ▸ hjx
      have hdist := hner (List.replicate j false)
      have hchar : ∀ (w : List Bool) (hw : w.length = m + 1),
          (w ++ List.replicate j false ∈ language (sipserNFA (m + 1)) ↔
            w[j]'(hw ▸ hjm) = true) := by
        intro w hw
        rw [sipserNFA_accepts_iff (Nat.succ_pos m)]
        constructor
        · rintro ⟨u, v, heq, hvlen⟩
          have hlen := congrArg List.length heq
          simp only [List.length_append, List.length_cons, List.length_replicate, hw, hvlen] at hlen
          have hulen : u.length = j := by omega
          have hidx_l : j < (w ++ List.replicate j false).length := by
            rw [List.length_append, hw]; omega
          have hidx_r : j < (u ++ true :: v).length := heq ▸ hidx_l
          have hidx : (w ++ List.replicate j false)[j]'hidx_l = (u ++ true :: v)[j]'hidx_r := by
            congr 1
          rw [List.getElem_append_left (hw ▸ hjm)] at hidx
          rw [List.getElem_append_right (by omega : u.length ≤ j)] at hidx
          simpa [hulen] using hidx
        · intro htrue
          refine ⟨w.take j, w.drop (j + 1) ++ List.replicate j false, ?_, ?_⟩
          · have hsplit : w = w.take j ++ w[j]'(hw ▸ hjm) :: w.drop (j + 1) := by
              conv_lhs => rw [← List.take_append_drop j w]
              congr 1
              exact (List.getElem_cons_drop (hw ▸ hjm)).symm
            rw [htrue] at hsplit
            conv_lhs => rw [hsplit]
            simp [List.append_assoc]
          · simp only [List.length_append, List.length_drop, List.length_replicate, hw]
            omega
      have hxj := hchar x hxlen
      have hyj := hchar y hylen
      have hiff : x[j] = true ↔ y[j] = true := hxj.symm.trans (hdist.trans hyj)
      cases hxval : x[j] <;> cases hyval : y[j] <;> simp_all
    have hge := Language.dfa_num_state_ge (l := language (sipserNFA (m + 1))) (ws := ws) hpair hM
    rwa [hws_card] at hge

end ExponentialLowerBound

end Papers.arxiv_2505_10319
