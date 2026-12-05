module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibashis Guha, Anirban Majumdar, Prince
   Mathew, A. V. Sreejith, "Scalable Learning of One-Counter Automata via State-Merging
   Algorithms", arXiv:2509.05762, https://arxiv.org/abs/2509.05762. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2509_05762.PartialDFA

import Mathlib.Data.Fintype.Quotient

/-!
# RPNI: Passive Learning of Deterministic Finite Automata

This module formalizes Section 2.1 (Algorithm 1, `alg:rpni`, `main.tex:300-343`) of *Scalable
Learning of One-Counter Automata via State-Merging Algorithms* (`arXiv:2509.05762`):

- The prefix tree acceptor `pta` built from `S_+`, proved to recognize `S_+` exactly
- The `<_llex`-ordered pair list `rpniPairList` of pairs `(u, v)` with `v <_llex u`
- The iterative state-merging loop (`rpniMergeStep`, `rpniCongruence`, `rpni`)
- Termination (structural recursion over the finite sorted pair list), finiteness of the state
  space, quotient-homomorphism lifting from `pta`, and consistency with any consistent sample set
  (`rpni_consistent`)

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2509_05762

/-! ## Prefix Tree Acceptor (PTA) -/

/-- State set of the prefix tree acceptor built from `Spos`: all prefixes of `Spos`, together
with `[]` so that the initial state `q_ε` always exists even when `Spos = ∅`. -/
def ptaStateFinset {α : Type*} [DecidableEq α] (Spos : Finset (List α)) : Finset (List α) :=
  insert [] (prefixes Spos)

/-- When `Spos` is nonempty, `ptaStateFinset Spos` coincides with `Pref(Spos)` (`main.tex:333`). -/
theorem ptaStateFinset_eq_prefixes {α : Type*} [DecidableEq α] {Spos : Finset (List α)}
    (hne : Spos.Nonempty) : ptaStateFinset Spos = prefixes Spos :=
  Finset.insert_eq_of_mem (nil_mem_prefixes hne)

/-- Every prefix of `Spos` is a state of the prefix tree acceptor. -/
theorem mem_ptaStateFinset_of_mem_prefixes {α : Type*} [DecidableEq α] {Spos : Finset (List α)}
    {u : List α} (hu : u ∈ prefixes Spos) : u ∈ ptaStateFinset Spos :=
  Finset.mem_insert_of_mem hu

/-- State type `{q_u | u ∈ Pref(S_+) ∪ {ε}}` of the prefix tree acceptor. -/
abbrev PTAState {α : Type*} [DecidableEq α] (Spos : Finset (List α)) : Type _ :=
  { u : List α // u ∈ ptaStateFinset Spos }

/-- Membership of a nonempty word in `ptaStateFinset Spos` is equivalent to membership in
`prefixes Spos`. -/
theorem mem_ptaStateFinset_of_ne_nil {α : Type*} [DecidableEq α] {Spos : Finset (List α)}
    {w : List α} (hw : w ≠ []) :
    w ∈ ptaStateFinset Spos ↔ w ∈ prefixes Spos := by
  simp [ptaStateFinset, hw]

/-- `ptaStateFinset Spos` is closed under taking prefixes. -/
theorem ptaStateFinset_prefix_closed {α : Type*} [DecidableEq α] {Spos : Finset (List α)}
    {u v : List α} (hv : v ∈ ptaStateFinset Spos) (huv : u <+: v) :
    u ∈ ptaStateFinset Spos := by
  rcases Finset.mem_insert.mp hv with rfl | hv'
  · rw [List.prefix_nil.mp huv]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (prefixes_prefix_closed hv' huv)

/-- The prefix tree acceptor `PT` constructed from positive samples `Spos`
(Section 2.1, `main.tex:333`). -/
def pta {α : Type*} [DecidableEq α] (Spos : Finset (List α)) : PartialDFA α (PTAState Spos) where
  step q a :=
    if h : q.1 ++ [a] ∈ ptaStateFinset Spos then some ⟨q.1 ++ [a], h⟩ else none
  start := ⟨[], Finset.mem_insert_self _ _⟩
  accept := { q | q.1 ∈ Spos }

/-- Exact characterization of transitions in the prefix tree acceptor `pta Spos`. -/
theorem pta_step_eq_some_iff {α : Type*} [DecidableEq α] (Spos : Finset (List α))
    (p q : PTAState Spos) (a : α) :
    (pta Spos).step p a = some q ↔ q.1 = p.1 ++ [a] := by
  change (if h : p.1 ++ [a] ∈ ptaStateFinset Spos then some ⟨p.1 ++ [a], h⟩ else none) = some q ↔ _
  constructor
  · intro h
    split_ifs at h with hmem
    · injection h with hq
      rw [← hq]
  · intro hq
    have hmem : p.1 ++ [a] ∈ ptaStateFinset Spos := hq ▸ q.2
    simp only [hmem, ↓reduceDIte, Option.some.injEq]
    exact Subtype.ext hq.symm

/-- Every defined transition `p --a--> q` in `pta Spos` arises from a prefix
`p.1 ++ [a] ∈ prefixes Spos`. -/
theorem pta_step_mem_prefixes {α : Type*} [DecidableEq α] {Spos : Finset (List α)}
    {p q : PTAState Spos} {a : α} (h : (pta Spos).step p a = some q) :
    p.1 ++ [a] ∈ prefixes Spos := by
  have hq := (pta_step_eq_some_iff Spos p q a).mp h
  have hmem : p.1 ++ [a] ∈ ptaStateFinset Spos := hq ▸ q.2
  exact (mem_ptaStateFinset_of_ne_nil (List.append_ne_nil_of_right_ne_nil p.1 (by simp))).mp hmem

/-- Evaluating `pta Spos` on a word `w` reaches state `q` iff `q` is the state representing `w`. -/
theorem pta_eval?_eq_some_iff {α : Type*} [DecidableEq α] (Spos : Finset (List α))
    (w : List α) (q : PTAState Spos) :
    (pta Spos).eval? w = some q ↔ q.1 = w := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
      rw [PartialDFA.eval?_nil]
      constructor
      · intro h
        injection h with hq
        rw [← hq]
        rfl
      · intro hq
        congr 1
        exact Subtype.ext hq.symm
  | append_singleton u a ih =>
      rw [PartialDFA.eval?_append_singleton]
      constructor
      · intro h
        cases hu : (pta Spos).eval? u with
        | none => simp [hu] at h
        | some p =>
            simp only [hu, Option.bind_some] at h
            have hp : p.1 = u := (ih p).mp hu
            have hq : q.1 = p.1 ++ [a] := (pta_step_eq_some_iff Spos p q a).mp h
            rw [hq, hp]
      · intro hq
        have hwa : u ++ [a] ∈ ptaStateFinset Spos := hq ▸ q.2
        have hu_mem : u ∈ ptaStateFinset Spos :=
          ptaStateFinset_prefix_closed hwa (List.prefix_append u [a])
        have hev : (pta Spos).eval? u = some ⟨u, hu_mem⟩ := (ih ⟨u, hu_mem⟩).mpr rfl
        rw [hev]
        exact (pta_step_eq_some_iff Spos ⟨u, hu_mem⟩ q a).mpr hq

/-- Every prefix `u ∈ ptaStateFinset Spos` has a defined run in `pta Spos` reaching `⟨u, hu⟩`. -/
theorem pta_eval?_of_mem {α : Type*} [DecidableEq α] (Spos : Finset (List α))
    {u : List α} (hu : u ∈ ptaStateFinset Spos) :
    (pta Spos).eval? u = some ⟨u, hu⟩ :=
  (pta_eval?_eq_some_iff Spos u ⟨u, hu⟩).mpr rfl

/-- The prefix tree acceptor `PT` accepts precisely the positive sample words `S_+`
(Section 2.1, `main.tex:333`). -/
theorem pta_accepts_iff {α : Type*} [DecidableEq α] (Spos : Finset (List α)) (w : List α) :
    (pta Spos).Accepts w ↔ w ∈ Spos := by
  rw [PartialDFA.accepts_iff]
  constructor
  · rintro ⟨q, hq, hev⟩
    have hqw : q.1 = w := (pta_eval?_eq_some_iff Spos w q).mp hev
    exact hqw ▸ hq
  · intro hw
    have hmem : w ∈ ptaStateFinset Spos :=
      Finset.mem_insert_of_mem (subset_prefixes Spos hw)
    exact ⟨⟨w, hmem⟩, hw, pta_eval?_of_mem Spos hmem⟩

/-- The prefix tree acceptor of a consistent sample set `S` is consistent with `S`. -/
theorem pta_consistentWith {α : Type*} [DecidableEq α] {S : SampleSet α}
    (hS : S.IsConsistent) : (pta S.pos).ConsistentWith S := by
  rw [PartialDFA.consistentWith_iff]
  refine ⟨fun w hw => (pta_accepts_iff S.pos w).mpr hw, fun w hw hacc => ?_⟩
  exact (SampleSet.isConsistent_iff.mp hS) w ((pta_accepts_iff S.pos w).mp hacc) hw

/-- The quotient of `pta S.pos` by the equality congruence has the exact same acceptance behavior
as `pta S.pos`. -/
theorem pta_quotient_eq_accepts_iff {α : Type*} [DecidableEq α] (Spos : Finset (List α))
    (w : List α) :
    ((pta Spos).quotient (PartialDFA.Congruence.eq (pta Spos))).Accepts w ↔ w ∈ Spos := by
  rw [← pta_accepts_iff Spos w]
  let c := PartialDFA.Congruence.eq (pta Spos)
  constructor
  · intro hacc
    obtain ⟨q, hq, hev⟩ := (PartialDFA.accepts_iff _ _).mp hacc
    obtain ⟨p, hp, rfl⟩ := ((pta Spos).mem_quotient_accept_iff c q).mp hq
    have hlift : ∀ v : List α, ∀ r : Quotient c.toSetoid,
        ((pta Spos).quotient c).eval? v = some r →
          ∃ p' : PTAState Spos, Quotient.mk c.toSetoid p' = r ∧ (pta Spos).eval? v = some p' := by
      intro v
      induction v using List.reverseRecOn with
      | nil =>
          intro r hr
          rw [PartialDFA.eval?_nil, PartialDFA.quotient_start] at hr
          injection hr with hr'
          exact ⟨(pta Spos).start, hr', PartialDFA.eval?_nil _⟩
      | append_singleton u a ih =>
          intro r hr
          rw [PartialDFA.eval?_append_singleton] at hr
          cases hu : ((pta Spos).quotient c).eval? u with
          | none => simp [hu] at hr
          | some r₀ =>
              simp only [hu, Option.bind_some] at hr
              obtain ⟨p₀, hp₀, hev₀⟩ := ih r₀ hu
              obtain ⟨p₁, p₂, hp₁, hp₂, hstep⟩ :=
                ((pta Spos).quotient_step_eq_some_iff c r₀ a r).mp hr
              have heq : p₀ = p₁ := PartialDFA.eq_of_quotient_eq (hp₀.trans hp₁.symm)
              subst heq
              refine ⟨p₂, hp₂, ?_⟩
              rw [PartialDFA.eval?_append_singleton, hev₀]
              exact hstep
    obtain ⟨p', hp', hev'⟩ := hlift w _ hev
    have heq : p' = p := PartialDFA.eq_of_quotient_eq hp'
    subst heq
    exact (PartialDFA.accepts_iff _ _).mpr ⟨p', hp, hev'⟩
  · exact ((pta Spos).quotientHom c).map_accepts

/-! ## Pairing, Ordering, and the RPNI Algorithm (Algorithm 1) -/

/-- The finite set of candidate merge pairs `P = {(u, v) | v <_llex u and u, v ∈ Pref(S_+)}`
(Algorithm 1, line 2, `main.tex:320`). -/
def rpniPairFinset {α : Type*} [LinearOrder α] (Spos : Finset (List α)) :
    Finset (List α × List α) :=
  ((prefixes Spos).product (prefixes Spos)).filter fun p ↦ llex p.2 p.1

/-- Membership characterization of `rpniPairFinset`. -/
theorem mem_rpniPairFinset {α : Type*} [LinearOrder α] {Spos : Finset (List α)}
    {p : List α × List α} :
    p ∈ rpniPairFinset Spos ↔
      p.1 ∈ prefixes Spos ∧ p.2 ∈ prefixes Spos ∧ llex p.2 p.1 := by
  simp [rpniPairFinset, and_assoc]

private instance instIsTransPairLlexLE {α : Type*} [LinearOrder α] :
    IsTrans (List α × List α) (pairLlexLE (α := α)) :=
  ⟨fun _ _ _ => pairLlexLE_trans⟩

private instance instAntisymmPairLlexLE {α : Type*} [LinearOrder α] :
    Std.Antisymm (pairLlexLE (α := α)) :=
  ⟨fun _ _ => pairLlexLE_antisymm⟩

private instance instTotalPairLlexLE {α : Type*} [LinearOrder α] :
    Std.Total (pairLlexLE (α := α)) :=
  ⟨pairLlexLE_total⟩

/-- The candidate merge pairs `P` sorted in increasing `<_llex` order
(Algorithm 1, line 3, `main.tex:321`). -/
def rpniPairList {α : Type*} [LinearOrder α] (Spos : Finset (List α)) :
    List (List α × List α) :=
  (rpniPairFinset Spos).sort pairLlexLE

/-- Elements of `rpniPairList Spos` are precisely the pairs `(u, v)` with `u, v ∈ Pref(S_+)`
and `v <_llex u`. -/
theorem mem_rpniPairList {α : Type*} [LinearOrder α] {Spos : Finset (List α)}
    {p : List α × List α} :
    p ∈ rpniPairList Spos ↔
      p.1 ∈ prefixes Spos ∧ p.2 ∈ prefixes Spos ∧ llex p.2 p.1 := by
  rw [rpniPairList, Finset.mem_sort, mem_rpniPairFinset]

/-- `rpniPairList Spos` is sorted in increasing `pairLlexLE` order. -/
theorem rpniPairList_sorted {α : Type*} [LinearOrder α] (Spos : Finset (List α)) :
    (rpniPairList Spos).Pairwise pairLlexLE :=
  Finset.pairwise_sort (rpniPairFinset Spos) pairLlexLE

/-- The number of RPNI merge iterations is bounded by `|Pref(S_+)|^2`. -/
theorem rpniPairList_length_le {α : Type*} [LinearOrder α] (Spos : Finset (List α)) :
    (rpniPairList Spos).length ≤ (prefixes Spos).card * (prefixes Spos).card := by
  rw [rpniPairList, Finset.length_sort]
  calc
    (rpniPairFinset Spos).card ≤ ((prefixes Spos).product (prefixes Spos)).card :=
      Finset.card_filter_le _ _
    _ = (prefixes Spos).card * (prefixes Spos).card := Finset.card_product _ _

/-- Single iteration of the RPNI while-loop (Algorithm 1, lines 6-8, `main.tex:324-327`):
tentatively merge the states reached on `u = p.1` and `v = p.2`, keeping the merge iff the
resulting quotient automaton remains consistent with `S`. -/
noncomputable def rpniMergeStep {α : Type*} [DecidableEq α] (S : SampleSet α)
    (c : (pta S.pos).Congruence) (p : List α × List α) : (pta S.pos).Congruence := by
  classical
  exact
    if h : p.1 ∈ ptaStateFinset S.pos ∧ p.2 ∈ ptaStateFinset S.pos then
      if ((pta S.pos).quotient (c.merge ⟨p.1, h.1⟩ ⟨p.2, h.2⟩)).ConsistentWith S then
        c.merge ⟨p.1, h.1⟩ ⟨p.2, h.2⟩
      else c
    else
      c

/-- Consistency of the quotient by `c.merge q₁ q₂` is equivalent to consistency of directly
merging `⟦q₁⟧` and `⟦q₂⟧` in `D.quotient c`, matching lines 7-8 of Algorithm 1
(`main.tex:325-326`). -/
theorem quotient_merge_consistentWith_iff {α Q : Type*} (D : PartialDFA α Q)
    (c : D.Congruence) (q₁ q₂ : Q) (S : SampleSet α) :
    (D.quotient (c.merge q₁ q₂)).ConsistentWith S ↔
      ((D.quotient c).merge (Quotient.mk c.toSetoid q₁)
        (Quotient.mk c.toSetoid q₂)).ConsistentWith S := by
  let e := D.quotientMergeEquiv c q₁ q₂
  let M₁ := D.quotient (c.merge q₁ q₂)
  let M₂ := (D.quotient c).merge (Quotient.mk c.toSetoid q₁) (Quotient.mk c.toSetoid q₂)
  have heval : ∀ w : List α, M₂.eval? w = (M₁.eval? w).map e := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
        rw [PartialDFA.eval?_nil, PartialDFA.eval?_nil, Option.map_some]
        exact congrArg some (D.quotientMergeEquiv_start c q₁ q₂).symm
    | append_singleton u a ih =>
        rw [PartialDFA.eval?_append_singleton, PartialDFA.eval?_append_singleton, ih]
        cases h : M₁.eval? u with
        | none => rfl
        | some q =>
            simp only [Option.map_some, Option.bind_some]
            exact D.quotientMergeEquiv_step c q₁ q₂ q a
  have hacc : ∀ w : List α, M₁.Accepts w ↔ M₂.Accepts w := by
    intro w
    rw [PartialDFA.accepts_iff, PartialDFA.accepts_iff]
    constructor
    · rintro ⟨q, hq, hev⟩
      refine ⟨e q, (D.quotientMergeEquiv_accept c q₁ q₂ q).mpr hq, ?_⟩
      rw [heval, hev, Option.map_some]
    · rintro ⟨q', hq', hev⟩
      rw [heval] at hev
      cases h : M₁.eval? w with
      | none => simp [h] at hev
      | some q =>
          simp only [h, Option.map_some, Option.some.injEq] at hev
          subst hev
          exact ⟨q, (D.quotientMergeEquiv_accept c q₁ q₂ q).mp hq', rfl⟩
  rw [PartialDFA.consistentWith_iff, PartialDFA.consistentWith_iff]
  change ((∀ w ∈ S.pos, M₁.Accepts w) ∧ (∀ w ∈ S.neg, ¬ M₁.Accepts w)) ↔
    ((∀ w ∈ S.pos, M₂.Accepts w) ∧ (∀ w ∈ S.neg, ¬ M₂.Accepts w))
  simp only [hacc]

/-- Each step of RPNI preserves consistency with `S`. -/
theorem rpniMergeStep_preserves_consistent {α : Type*} [DecidableEq α] (S : SampleSet α)
    {c : (pta S.pos).Congruence} (hc : ((pta S.pos).quotient c).ConsistentWith S)
    (p : List α × List α) :
    ((pta S.pos).quotient (rpniMergeStep S c p)).ConsistentWith S := by
  by_cases h₁ : p.1 ∈ ptaStateFinset S.pos ∧ p.2 ∈ ptaStateFinset S.pos
  · by_cases h₂ : ((pta S.pos).quotient (c.merge ⟨p.1, h₁.1⟩ ⟨p.2, h₁.2⟩)).ConsistentWith S
    · have heq : rpniMergeStep S c p = c.merge ⟨p.1, h₁.1⟩ ⟨p.2, h₁.2⟩ := by
        unfold rpniMergeStep
        split_ifs
        rfl
      rw [heq]
      exact h₂
    · have heq : rpniMergeStep S c p = c := by
        unfold rpniMergeStep
        split_ifs
        rfl
      rw [heq]
      exact hc
  · have heq : rpniMergeStep S c p = c := by
      unfold rpniMergeStep
      split_ifs
      rfl
    rw [heq]
    exact hc

/-- The final deterministic congruence computed by Algorithm 1 (RPNI) on sample set `S`. -/
noncomputable def rpniCongruence {α : Type*} [LinearOrder α] (S : SampleSet α) :
    (pta S.pos).Congruence :=
  (rpniPairList S.pos).foldl (rpniMergeStep S) (PartialDFA.Congruence.eq (pta S.pos))

/-- State type of the DFA returned by Algorithm 1 (RPNI) on sample set `S`. -/
abbrev RPNIState {α : Type*} [LinearOrder α] (S : SampleSet α) : Type _ :=
  Quotient (rpniCongruence S).toSetoid

/-- Algorithm 1 (`alg:rpni`, `main.tex:313-330`): the RPNI passive learning algorithm for DFAs.
It builds the prefix tree acceptor `pta S.pos`, iterates over `rpniPairList S.pos` in increasing
`<_{llex}` order accepting every merge preserving consistency with `S`, and returns the resulting
partial DFA. -/
noncomputable def rpni {α : Type*} [LinearOrder α] (S : SampleSet α) :
    PartialDFA α (RPNIState S) :=
  (pta S.pos).quotient (rpniCongruence S)

/-- The canonical quotient homomorphism from `pta S.pos` onto `rpni S`. -/
noncomputable def rpniHom {α : Type*} [LinearOrder α] (S : SampleSet α) :
    PartialDFA.Hom (pta S.pos) (rpni S) :=
  (pta S.pos).quotientHom (rpniCongruence S)

/-- `rpniHom S` is a quotient homomorphism: every state and transition of `rpni S` lifts to the
prefix tree acceptor `pta S.pos`. -/
theorem rpniHom_isQuotientHom {α : Type*} [LinearOrder α] (S : SampleSet α) :
    PartialDFA.IsQuotientHom (rpniHom S) :=
  (pta S.pos).quotientHom_isQuotientHom (rpniCongruence S)

/-- The state space of `rpni S` is finite. -/
noncomputable instance instFintypeRPNIState {α : Type*} [LinearOrder α] (S : SampleSet α) :
    Fintype (RPNIState S) := by
  classical
  exact Quotient.fintype (rpniCongruence S).toSetoid

/-- The state space of `rpni S` is nonempty. -/
instance instNonemptyRPNIState {α : Type*} [LinearOrder α] (S : SampleSet α) :
    Nonempty (RPNIState S) :=
  ⟨(rpni S).start⟩

/-- Every prefix `u ∈ ptaStateFinset S.pos` has a defined run in `rpni S` reaching the quotient
class of `⟨u, hu⟩`. -/
theorem rpni_eval?_of_mem {α : Type*} [LinearOrder α] (S : SampleSet α)
    {u : List α} (hu : u ∈ ptaStateFinset S.pos) :
    (rpni S).eval? u = some ((rpniHom S).toFun ⟨u, hu⟩) :=
  (rpniHom S).map_eval? (pta_eval?_of_mem S.pos hu)

private theorem foldl_rpniMergeStep_consistent {α : Type*} [DecidableEq α] (S : SampleSet α)
    (ps : List (List α × List α)) (c : (pta S.pos).Congruence)
    (hc : ((pta S.pos).quotient c).ConsistentWith S) :
    ((pta S.pos).quotient (ps.foldl (rpniMergeStep S) c)).ConsistentWith S := by
  induction ps generalizing c with
  | nil => exact hc
  | cons p ps ih =>
      exact ih (rpniMergeStep S c p) (rpniMergeStep_preserves_consistent S hc p)

/-- Correctness of Algorithm 1 (RPNI, `main.tex:342`): for every consistent finite sample set `S`,
`rpni S` terminates (as a total structural fold over the finite list `rpniPairList S.pos`) and
returns a finite-state partial DFA consistent with `S`. -/
theorem rpni_consistent {α : Type*} [LinearOrder α] {S : SampleSet α}
    (hS : S.IsConsistent) : (rpni S).ConsistentWith S := by
  unfold rpni rpniCongruence
  apply foldl_rpniMergeStep_consistent
  rw [PartialDFA.consistentWith_iff]
  refine ⟨fun w hw => (pta_quotient_eq_accepts_iff S.pos w).mpr hw, fun w hw hacc => ?_⟩
  exact (SampleSet.isConsistent_iff.mp hS) w ((pta_quotient_eq_accepts_iff S.pos w).mp hacc) hw

end Papers.arxiv_2509_05762
