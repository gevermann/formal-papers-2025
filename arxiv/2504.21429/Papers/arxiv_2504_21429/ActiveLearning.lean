module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Aristote, "Active Learning of
   Upward-Closed Sets of Words", arXiv:2504.21429, https://arxiv.org/abs/2504.21429, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2025.16. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21429.QOAutomaton
public import Mathlib.Computability.MyhillNerode

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card

/-!
# Active Learning of Quasi-Ordered Automata (`thm:qo-automata-active-learning`)

This file formalizes Section 3 (`main.tex` lines 663–711) of Aristote (2025):

1. Minimally Adequate Teacher (MAT) interfaces for classical DFAs (`ClassicalMAT`) and
   quasi-ordered automata (`QOMAT`).
2. An unconditional, self-contained formalization of Angluin's $L^*$ active learning algorithm
   (`lstarLearn`) with proofs of correctness, minimality, and explicit polynomial bounds on
   membership queries, equivalence queries, and computational work steps.
3. The polynomial-time reduction `classicalMATOfQOMAT` from a `QOMAT` to a `ClassicalMAT` via
   `decideUpwardClosedM` (`prop:minimal-DFA-quasi-ordered-iff-language-upwards-closed`).
4. **Theorem `thm:qo-automata-active-learning`** (`qoActiveLearn`, `qoActiveLearn_spec`,
   `qoActiveLearn_poly_complexity`): active learning of the minimal quasi-ordered automaton
   recognizing an upwards-closed language $U \subseteq (\Sigma^*, \preceq_*)$ in complexity
   polynomial in the size of the minimal automaton and the maximum counterexample length.

## References

* D. Angluin, *Learning regular sets from queries and counterexamples*, Information and
  Computation 75(2):87–106 (1987).
* Q. Aristote, *Active Learning of Upward-Closed Sets of Words*, CALCO 2025 / arXiv:2504.21429.
-/

public section

namespace Papers.arxiv_2504_21429

universe u

variable {α : Type u}

/-! ### Minimally Adequate Teacher (MAT) interfaces -/

/-- A Minimally Adequate Teacher (MAT) oracle for classical DFA active learning of a language `L`
(`main.tex` lines 686–697): answers membership queries `w ∈? L` and equivalence queries on minimal
finite DFAs. -/
structure ClassicalMAT (α : Type u) (L : Language α) where
  /-- Membership query oracle: decides whether `w ∈ L`. -/
  memQuery : List α → Bool
  /-- Soundness and completeness of `memQuery`. -/
  memQuery_spec : ∀ w : List α, memQuery w = true ↔ w ∈ L
  /-- Equivalence query oracle on minimal DFAs: returns `none` iff `L(A) = L`, else a
  counterexample word witnessing `L(A) ≠ L`. -/
  equivQuery : (A : FinDFA α) → DFAIsMinimal A.toDFA → Option (List α)
  /-- Returning `none` guarantees `L(A) = L`. -/
  equivQuery_none : ∀ (A : FinDFA α) (hMin : DFAIsMinimal A.toDFA),
    equivQuery A hMin = none → A.toDFA.accepts = L
  /-- Returning `some w` guarantees `w` separates `L` and `L(A)`. -/
  equivQuery_some : ∀ (A : FinDFA α) (hMin : DFAIsMinimal A.toDFA) (w : List α),
    equivQuery A hMin = some w → (w ∈ L ↔ w ∉ A.toDFA.accepts)

/-- A Minimally Adequate Teacher (MAT) oracle for active learning of quasi-ordered automata
recognizing an upwards-closed language `U` (`main.tex` lines 663–675). -/
structure QOMAT (α : Type u) [Preorder α] (U : Language α) where
  /-- Membership query oracle: decides whether `w ∈ U`. -/
  memQuery : List α → Bool
  /-- Soundness and completeness of `memQuery`. -/
  memQuery_spec : ∀ w : List α, memQuery w = true ↔ w ∈ U
  /-- Equivalence query oracle on minimal quasi-ordered automata. -/
  equivQuery : (A : FinQOAutomaton α) → DFAIsMinimal A.toFinDFA.toDFA → Option (List α)
  /-- Returning `none` guarantees `L(A) = U`. -/
  equivQuery_none : ∀ (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA),
    equivQuery A hMin = none → A.toFinDFA.toDFA.accepts = U
  /-- Returning `some w` guarantees `w` separates `U` and `L(A)`. -/
  equivQuery_some : ∀ (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA) (w : List α),
    equivQuery A hMin = some w → (w ∈ U ↔ w ∉ A.toFinDFA.toDFA.accepts)

/-- Output and resource accounting of classical active learning (`lstarLearn`). -/
structure LearnResult (α : Type u) where
  /-- The learned minimal finite DFA. -/
  automaton : FinDFA α
  /-- Total membership queries issued to the oracle. -/
  memQueries : ℕ
  /-- Total equivalence queries issued to the oracle. -/
  equivQueries : ℕ
  /-- Maximum length of any counterexample returned by the equivalence oracle (`0` if none). -/
  maxCeLen : ℕ
  /-- Total computational work steps performed by the learner. -/
  workSteps : ℕ

/-- Output and resource accounting of quasi-ordered automaton active learning (`qoActiveLearn`). -/
structure QOLearnResult (α : Type u) [Preorder α] where
  /-- The learned minimal quasi-ordered automaton. -/
  automaton : FinQOAutomaton α
  /-- Total membership queries issued to the `QOMAT` oracle. -/
  memQueries : ℕ
  /-- Total equivalence queries issued to the `QOMAT` oracle. -/
  equivQueries : ℕ
  /-- Maximum length of any counterexample returned by the `QOMAT` oracle (`0` if none). -/
  maxCeLen : ℕ
  /-- Total computational work steps performed by the learner (including `decideUpwardClosedM`). -/
  workSteps : ℕ

/-! ### Reduction from `QOMAT` to `ClassicalMAT` (`main.tex` lines 690–710) -/

/-- **Reduction `QOMAT → ClassicalMAT`** (`main.tex` lines 690–710): simulates a classical MAT
for an upwards-closed language `U` using a `QOMAT` for `U` and the polynomial-time decision
procedure `decideUpwardClosedM`. -/
def classicalMATOfQOMAT [FinEnum α] [Preorder α] [DecidableLE α]
    (U : Language α) (hUp : IsUpperSet (Subword.ofList '' {w : List α | w ∈ U}))
    (oracle : QOMAT α U) : ClassicalMAT α U where
  memQuery := oracle.memQuery
  memQuery_spec := oracle.memQuery_spec
  equivQuery A hMin :=
    match (decideUpwardClosedM A).ret with
    | Sum.inl qo => oracle.equivQuery ⟨A, qo⟩ hMin
    | Sum.inr (w, w') =>
      if oracle.memQuery w then some w' else some w
  equivQuery_none A hMin hEq := by
    cases hDec : (decideUpwardClosedM A).ret with
    | inl qo =>
      simp only [hDec] at hEq
      exact oracle.equivQuery_none ⟨A, qo⟩ hMin hEq
    | inr ww =>
      simp only [hDec] at hEq
      split_ifs at hEq
  equivQuery_some A hMin t hEq := by
    have hSpec := decideUpwardClosedM_spec A hMin.1
    cases hDec : (decideUpwardClosedM A).ret with
    | inl qo =>
      simp only [hDec] at hEq
      exact oracle.equivQuery_some ⟨A, qo⟩ hMin t hEq
    | inr ww =>
      rcases ww with ⟨w, w'⟩
      simp only [hDec] at hSpec hEq
      obtain ⟨hSub, hwA, hw'A, _, _, _⟩ := hSpec
      split_ifs at hEq with hmem
      · have ht : w' = t := Option.some.inj hEq
        subst ht
        have hwU : w ∈ U := (oracle.memQuery_spec w).mp hmem
        have hw'U : w' ∈ U := by
          have hmem' := hUp hSub ⟨w, hwU, rfl⟩
          rcases hmem' with ⟨z, hz, heq⟩
          have hz' : z = w' := congrArg Subword.toList heq
          exact hz' ▸ hz
        exact ⟨fun _ => hw'A, fun _ => hw'U⟩
      · have ht : w = t := Option.some.inj hEq
        subst ht
        have hwU : w ∉ U := by
          intro hw; exact hmem ((oracle.memQuery_spec w).mpr hw)
        exact ⟨fun h => absurd h hwU, fun h => absurd hwA h⟩

/-! ### Angluin's $L^*$ observation table and hypothesis construction -/

/-- An observation table `(S, E)` for Angluin's $L^*$ algorithm. -/
structure ObsTable (α : Type u) where
  /-- Prefix-closed list of access words `S` (containing `[]`). -/
  S : List (List α)
  /-- Suffix-closed list of distinguishing words `E` (ending in `[]`). -/
  E : List (List α)

/-- Prefix list of a word `w`, in order from `[]` to `w` (length `w.length + 1`). -/
private def prefixesOf : List α → List (List α)
  | [] => [[]]
  | a :: w => [] :: (prefixesOf w).map (a :: ·)

private lemma prefixesOf_length (w : List α) : (prefixesOf w).length = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [prefixesOf, ih]

private lemma mem_prefixesOf_iff (u w : List α) : u ∈ prefixesOf w ↔ u <+: w := by
  induction w generalizing u with
  | nil =>
    simp only [prefixesOf, List.mem_singleton, List.prefix_nil]
  | cons a w ih =>
    cases u with
    | nil => simp [prefixesOf]
    | cons b u =>
      simp only [prefixesOf, List.mem_cons, List.mem_map, List.cons_prefix_cons,
        reduceCtorEq, false_or]
      constructor
      · rintro ⟨v, hv, hEq⟩
        rcases List.cons.inj hEq with ⟨rfl, rfl⟩
        exact ⟨rfl, (ih v).mp hv⟩
      · rintro ⟨rfl, hp⟩
        exact ⟨u, (ih u).mpr hp, rfl⟩

/-- The row of a word `u` in an observation table with suffix list `E` and membership oracle
`mem`. -/
private def tableRow (E : List (List α)) (mem : List α → Bool) (u : List α) : List Bool :=
  E.map (fun e => mem (u ++ e))

private lemma tableRow_eq_iff (E : List (List α)) (mem : List α → Bool) (u v : List α) :
    tableRow E mem u = tableRow E mem v ↔ ∀ e ∈ E, mem (u ++ e) = mem (v ++ e) := by
  induction E with
  | nil => simp [tableRow]
  | cons e es ih =>
    simp only [tableRow, List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp]
    exact and_congr Iff.rfl ih

/-- The deduplicated list of distinct rows appearing in `T.S`. -/
private def distinctRows (T : ObsTable α) (mem : List α → Bool) : List (List Bool) :=
  (T.S.map (tableRow T.E mem)).dedup

private lemma distinctRows_nodup (T : ObsTable α) (mem : List α → Bool) :
    (distinctRows T mem).Nodup :=
  List.nodup_dedup _

private lemma mem_distinctRows_iff (T : ObsTable α) (mem : List α → Bool) (r : List Bool) :
    r ∈ distinctRows T mem ↔ ∃ s ∈ T.S, tableRow T.E mem s = r := by
  simp [distinctRows, List.mem_dedup]

private lemma distinctRows_pos (T : ObsTable α) (mem : List α → Bool) (hNil : [] ∈ T.S) :
    0 < (distinctRows T mem).length := by
  apply List.length_pos_of_mem (a := tableRow T.E mem [])
  exact (mem_distinctRows_iff T mem _).mpr ⟨[], hNil, rfl⟩

/-- Structural validity invariant of an observation table: `S` is prefix-closed with `[] ∈ S`,
and `E` is suffix-closed with `E ≠ []` and last element `[]`. -/
private structure TableValid (T : ObsTable α) : Prop where
  nil_mem_S : [] ∈ T.S
  prefix_closed_S : ∀ u : List α, ∀ a : α, u ++ [a] ∈ T.S → u ∈ T.S
  E_ne_nil : T.E ≠ []
  getLast_E : T.E.getLast E_ne_nil = []
  suffix_closed_E : ∀ a : α, ∀ e : List α, a :: e ∈ T.E → e ∈ T.E

private lemma TableValid.nil_mem_E {T : ObsTable α} (h : TableValid T) : [] ∈ T.E := by
  rw [← h.getLast_E]
  exact List.getLast_mem h.E_ne_nil

private lemma TableValid.append_singleton {T : ObsTable α} (h : TableValid T)
    {s : List α} (hs : s ∈ T.S) (a : α) : TableValid ⟨T.S ++ [s ++ [a]], T.E⟩ where
  nil_mem_S := List.mem_append_left _ h.nil_mem_S
  prefix_closed_S v b hvb := by
    rcases List.mem_append.mp hvb with hS | hU
    · exact List.mem_append_left _ (h.prefix_closed_S v b hS)
    · simp only [List.mem_singleton] at hU
      exact List.mem_append_left _ (List.append_inj_left' hU rfl ▸ hs)
  E_ne_nil := h.E_ne_nil
  getLast_E := h.getLast_E
  suffix_closed_E := h.suffix_closed_E

private lemma TableValid.cons_suffix {T : ObsTable α} (h : TableValid T)
    (a : α) {e : List α} (he : e ∈ T.E) : TableValid ⟨T.S, (a :: e) :: T.E⟩ where
  nil_mem_S := h.nil_mem_S
  prefix_closed_S := h.prefix_closed_S
  E_ne_nil := List.cons_ne_nil _ _
  getLast_E := by rw [List.getLast_cons h.E_ne_nil]; exact h.getLast_E
  suffix_closed_E b e' hbe := by
    rcases List.mem_cons.mp hbe with hEq | hOld
    · rcases List.cons.inj hEq with ⟨_, rfl⟩; exact List.mem_cons_of_mem _ he
    · exact List.mem_cons_of_mem _ (h.suffix_closed_E b e' hOld)

private lemma TableValid.append_prefixes {T : ObsTable α} (h : TableValid T) (t : List α) :
    TableValid ⟨T.S ++ prefixesOf t, T.E⟩ where
  nil_mem_S := List.mem_append_left _ h.nil_mem_S
  prefix_closed_S v b hvb := by
    rcases List.mem_append.mp hvb with hS | hP
    · exact List.mem_append_left _ (h.prefix_closed_S v b hS)
    · apply List.mem_append_right
      rw [mem_prefixesOf_iff] at hP ⊢
      exact (List.prefix_append v [b]).trans hP
  E_ne_nil := h.E_ne_nil
  getLast_E := h.getLast_E
  suffix_closed_E := h.suffix_closed_E

/-- Closedness of an observation table: every one-letter extension `s ++ [a]` of `s ∈ S` has its
row already in `S`. -/
private def TableClosed (T : ObsTable α) (mem : List α → Bool) : Prop :=
  ∀ s ∈ T.S, ∀ a : α, tableRow T.E mem (s ++ [a]) ∈ distinctRows T mem

/-- Consistency of an observation table: whenever `s₁, s₂ ∈ S` have equal rows, so do
`s₁ ++ [a]` and `s₂ ++ [a]` for every `a : α`. -/
private def TableConsistent (T : ObsTable α) (mem : List α → Bool) : Prop :=
  ∀ s₁ ∈ T.S, ∀ s₂ ∈ T.S,
    tableRow T.E mem s₁ = tableRow T.E mem s₂ →
      ∀ a : α, tableRow T.E mem (s₁ ++ [a]) = tableRow T.E mem (s₂ ++ [a])

/-- Look up the index of a row `r` inside `rows` (defaulting to `0` if absent). -/
private def findRowIdx (rows : List (List Bool)) (hpos : 0 < rows.length) (r : List Bool) :
    Fin rows.length :=
  if h : rows.idxOf r < rows.length then ⟨rows.idxOf r, h⟩ else ⟨0, hpos⟩

private lemma getElem_findRowIdx (rows : List (List Bool)) (hpos : 0 < rows.length)
    {r : List Bool} (hr : r ∈ rows) :
    rows[(findRowIdx rows hpos r).val]'(findRowIdx rows hpos r).isLt = r := by
  have hlt : rows.idxOf r < rows.length := List.idxOf_lt_length_of_mem hr
  simp only [findRowIdx, hlt, ↓reduceDIte, List.getElem_idxOf]

/-- Pick a representative word `s ∈ T.S` whose row equals `r`. -/
private def repOfRow (T : ObsTable α) (mem : List α → Bool) (r : List Bool) : List α :=
  (T.S.find? (fun s => decide (tableRow T.E mem s = r))).getD []

private lemma repOfRow_spec (T : ObsTable α) (mem : List α → Bool) {r : List Bool}
    (hr : r ∈ distinctRows T mem) :
    repOfRow T mem r ∈ T.S ∧ tableRow T.E mem (repOfRow T mem r) = r := by
  obtain ⟨s₀, hs₀, hr₀⟩ := (mem_distinctRows_iff T mem r).mp hr
  cases hfind : T.S.find? (fun s => decide (tableRow T.E mem s = r)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind s₀ hs₀
    simp [hr₀] at hnone
  | some s =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred
    simp only [repOfRow, hfind, Option.getD_some]
    exact ⟨hmem, hpred⟩

/-- Build the hypothesis finite DFA from a valid observation table `T`. -/
private def buildHypothesis (T : ObsTable α) (mem : List α → Bool)
    (hNil : [] ∈ T.S) : FinDFA α :=
  let rows := distinctRows T mem
  let hpos := distinctRows_pos T mem hNil
  { numStates := rows.length
    start := findRowIdx rows hpos (tableRow T.E mem [])
    step := fun i a =>
      let s := repOfRow T mem rows[i.val]
      findRowIdx rows hpos (tableRow T.E mem (s ++ [a]))
    acceptBool := fun i =>
      (rows[i.val]).getLast? |>.getD false }

private lemma buildHypothesis_acceptBool (T : ObsTable α) (mem : List α → Bool)
    (hValid : TableValid T) (i : Fin (buildHypothesis T mem hValid.nil_mem_S).numStates) :
    (buildHypothesis T mem hValid.nil_mem_S).acceptBool i =
      mem (repOfRow T mem (distinctRows T mem)[i.val]) := by
  have hmem : (distinctRows T mem)[i.val] ∈ distinctRows T mem := List.getElem_mem i.isLt
  obtain ⟨_, hrow⟩ := repOfRow_spec T mem hmem
  dsimp only [buildHypothesis]
  conv_lhs => rw [← hrow]
  have hne : tableRow T.E mem (repOfRow T mem (distinctRows T mem)[i.val]) ≠ [] := by
    simp [tableRow, hValid.E_ne_nil]
  rw [List.getLast?_eq_some_getLast hne, Option.getD_some]
  simp only [tableRow, List.getLast_map, hValid.getLast_E, List.append_nil]

private lemma buildHypothesis_eval_mem_S (T : ObsTable α) (mem : List α → Bool)
    (hValid : TableValid T) (hClosed : TableClosed T mem) (hCons : TableConsistent T mem)
    {s : List α} (hs : s ∈ T.S) :
    (distinctRows T mem)[((buildHypothesis T mem hValid.nil_mem_S).toDFA.eval s).val] =
      tableRow T.E mem s := by
  induction s using List.reverseRecOn with
  | nil =>
    simp only [DFA.eval_nil, FinDFA.toDFA_start, buildHypothesis]
    exact getElem_findRowIdx _ _ ((mem_distinctRows_iff T mem _).mpr ⟨[], hValid.nil_mem_S, rfl⟩)
  | append_singleton u a ih =>
    have hu : u ∈ T.S := hValid.prefix_closed_S u a hs
    have ihu := ih hu
    rw [DFA.eval_append_singleton, FinDFA.toDFA_step]
    set q := (buildHypothesis T mem hValid.nil_mem_S).toDFA.eval u
    have hq_mem : (distinctRows T mem)[q.val] ∈ distinctRows T mem := List.getElem_mem q.isLt
    obtain ⟨hrepS, hrepRow⟩ := repOfRow_spec T mem hq_mem
    have hEqRow : tableRow T.E mem (repOfRow T mem (distinctRows T mem)[q.val]) =
        tableRow T.E mem u := hrepRow.trans ihu
    have hStepRow : tableRow T.E mem (repOfRow T mem (distinctRows T mem)[q.val] ++ [a]) =
        tableRow T.E mem (u ++ [a]) := hCons _ hrepS u hu hEqRow a
    have hMemRow : tableRow T.E mem (repOfRow T mem (distinctRows T mem)[q.val] ++ [a]) ∈
        distinctRows T mem := hStepRow ▸ hClosed u hu a
    simpa [buildHypothesis, hStepRow] using
      getElem_findRowIdx (distinctRows T mem) (distinctRows_pos T mem hValid.nil_mem_S) hMemRow

private lemma buildHypothesis_evalFrom_mem_E (T : ObsTable α) (mem : List α → Bool)
    (hValid : TableValid T) (hClosed : TableClosed T mem)
    {e : List α} (he : e ∈ T.E) :
    ∀ i : Fin (buildHypothesis T mem hValid.nil_mem_S).numStates,
      (buildHypothesis T mem hValid.nil_mem_S).acceptBool
        ((buildHypothesis T mem hValid.nil_mem_S).toDFA.evalFrom i e) =
      mem (repOfRow T mem (distinctRows T mem)[i.val] ++ e) := by
  induction e with
  | nil =>
    intro i
    simp only [List.append_nil]
    exact buildHypothesis_acceptBool T mem hValid i
  | cons a e' ih =>
    intro i
    have he' : e' ∈ T.E := hValid.suffix_closed_E a e' he
    let M := buildHypothesis T mem hValid.nil_mem_S
    change M.acceptBool (M.toDFA.evalFrom i (a :: e')) =
      mem (repOfRow T mem (distinctRows T mem)[i.val] ++ (a :: e'))
    rw [DFA.evalFrom_cons, FinDFA.toDFA_step]
    have hi_mem : (distinctRows T mem)[i.val] ∈ distinctRows T mem := List.getElem_mem i.isLt
    obtain ⟨hs₀S, _⟩ := repOfRow_spec T mem hi_mem
    have hClosed_s₀ : tableRow T.E mem (repOfRow T mem (distinctRows T mem)[i.val] ++ [a]) ∈
        distinctRows T mem := hClosed _ hs₀S a
    have hStepRow : (distinctRows T mem)[(M.step i a).val] =
        tableRow T.E mem (repOfRow T mem (distinctRows T mem)[i.val] ++ [a]) :=
      getElem_findRowIdx (distinctRows T mem) (distinctRows_pos T mem hValid.nil_mem_S) hClosed_s₀
    have hj_mem : (distinctRows T mem)[(M.step i a).val] ∈ distinctRows T mem :=
      List.getElem_mem (M.step i a).isLt
    obtain ⟨_, hrepRow⟩ := repOfRow_spec T mem hj_mem
    have hEq := (tableRow_eq_iff T.E mem _ _).mp (hrepRow.trans hStepRow) e' he'
    rw [ih he' (M.step i a), hEq, List.append_assoc, List.singleton_append]

/-- The hypothesis DFA built from a valid, closed, consistent observation table is always
minimal (`DFAIsMinimal`). -/
private lemma buildHypothesis_isMinimal (T : ObsTable α) (mem : List α → Bool)
    (hValid : TableValid T) (hClosed : TableClosed T mem) (hCons : TableConsistent T mem) :
    DFAIsMinimal (buildHypothesis T mem hValid.nil_mem_S).toDFA := by
  let M := buildHypothesis T mem hValid.nil_mem_S
  have hNodup := distinctRows_nodup T mem
  refine ⟨?_, ?_⟩
  · intro i
    have hi_mem : (distinctRows T mem)[i.val] ∈ distinctRows T mem := List.getElem_mem i.isLt
    obtain ⟨hsS, hsRow⟩ := repOfRow_spec T mem hi_mem
    refine ⟨repOfRow T mem (distinctRows T mem)[i.val], ?_⟩
    have heval := buildHypothesis_eval_mem_S T mem hValid hClosed hCons hsS
    have hEq :
        (distinctRows T mem)[(M.toDFA.eval (repOfRow T mem (distinctRows T mem)[i.val])).val] =
        (distinctRows T mem)[i.val] := heval.trans hsRow
    exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq)
  · intro i j hij
    by_contra hne
    have hRowNe : (distinctRows T mem)[i.val] ≠ (distinctRows T mem)[j.val] := by
      intro hEq
      exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq))
    obtain ⟨_, hiRow⟩ := repOfRow_spec T mem (List.getElem_mem i.isLt)
    obtain ⟨_, hjRow⟩ := repOfRow_spec T mem (List.getElem_mem j.isLt)
    have hTabNe : tableRow T.E mem (repOfRow T mem (distinctRows T mem)[i.val]) ≠
        tableRow T.E mem (repOfRow T mem (distinctRows T mem)[j.val]) :=
      fun h => hRowNe (hiRow.symm.trans (h.trans hjRow))
    have hExists : ∃ e ∈ T.E,
        mem (repOfRow T mem (distinctRows T mem)[i.val] ++ e) ≠
        mem (repOfRow T mem (distinctRows T mem)[j.val] ++ e) := by
      by_contra hall
      push Not at hall
      exact hTabNe ((tableRow_eq_iff T.E mem _ _).mpr hall)
    obtain ⟨e, he, hdiff⟩ := hExists
    have hi_e := buildHypothesis_evalFrom_mem_E T mem hValid hClosed he i
    have hj_e := buildHypothesis_evalFrom_mem_E T mem hValid hClosed he j
    have hiff : e ∈ M.toDFA.acceptsFrom i ↔ e ∈ M.toDFA.acceptsFrom j := by rw [hij]
    simp only [DFA.mem_acceptsFrom, FinDFA.mem_toDFA_accept] at hiff
    rw [hi_e, hj_e] at hiff
    cases h1 : mem (repOfRow T mem (distinctRows T mem)[i.val] ++ e) <;>
    cases h2 : mem (repOfRow T mem (distinctRows T mem)[j.val] ++ e) <;>
    simp_all

/-- Adding all prefixes of a counterexample `t` to `S` either increases the number of distinct rows
or destroys consistency. -/
private lemma counterexample_progress (L : Language α)
    (T : ObsTable α) (mem : List α → Bool) (hMem : ∀ w, mem w = true ↔ w ∈ L)
    (hValid : TableValid T) (hClosed : TableClosed T mem)
    {t : List α}
    (ht : t ∈ L ↔ t ∉ (buildHypothesis T mem hValid.nil_mem_S).toDFA.accepts) :
    let T' : ObsTable α := ⟨T.S ++ prefixesOf t, T.E⟩
    (distinctRows T mem).length < (distinctRows T' mem).length ∨
      ¬ TableConsistent T' mem := by
  intro T'
  by_cases hLt : (distinctRows T mem).length < (distinctRows T' mem).length
  · exact Or.inl hLt
  · right
    intro hCons'
    set M := buildHypothesis T mem hValid.nil_mem_S
    have hEvalT' : ∀ s ∈ T'.S,
        (distinctRows T mem)[(M.toDFA.eval s).val] = tableRow T.E mem s := by
      intro s hs
      induction s using List.reverseRecOn with
      | nil =>
        simp only [DFA.eval_nil, FinDFA.toDFA_start, M, buildHypothesis]
        exact getElem_findRowIdx _ _
          ((mem_distinctRows_iff T mem _).mpr ⟨[], hValid.nil_mem_S, rfl⟩)
      | append_singleton u a ih =>
        have hu : u ∈ T'.S := (hValid.append_prefixes t).prefix_closed_S u a hs
        have ihu := ih hu
        rw [DFA.eval_append_singleton, FinDFA.toDFA_step]
        set q := M.toDFA.eval u
        have hq_mem : (distinctRows T mem)[q.val] ∈ distinctRows T mem := List.getElem_mem q.isLt
        obtain ⟨hrepS, hrepRow⟩ := repOfRow_spec T mem hq_mem
        have hEqRow : tableRow T.E mem (repOfRow T mem (distinctRows T mem)[q.val]) =
            tableRow T.E mem u := hrepRow.trans ihu
        have hStepRow : tableRow T.E mem (repOfRow T mem (distinctRows T mem)[q.val] ++ [a]) =
            tableRow T.E mem (u ++ [a]) :=
          hCons' _ (List.mem_append_left _ hrepS) u hu hEqRow a
        have hMemRow : tableRow T.E mem (repOfRow T mem (distinctRows T mem)[q.val] ++ [a]) ∈
            distinctRows T mem := hClosed _ hrepS a
        simpa [M, buildHypothesis, hStepRow] using
          getElem_findRowIdx (distinctRows T mem) (distinctRows_pos T mem hValid.nil_mem_S) hMemRow
    have ht_mem : t ∈ T'.S :=
      List.mem_append_right _ ((mem_prefixesOf_iff t t).mpr (List.prefix_refl t))
    have hEval_t := hEvalT' t ht_mem
    have hAcc : t ∈ M.toDFA.accepts ↔ mem t = true := by
      rw [DFA.mem_accepts, FinDFA.mem_toDFA_accept]
      have h1 := buildHypothesis_acceptBool T mem hValid (M.toDFA.eval t)
      change M.acceptBool (M.toDFA.eval t) = true ↔ mem t = true
      rw [h1]
      obtain ⟨_, hrepRow⟩ := repOfRow_spec T mem (List.getElem_mem (M.toDFA.eval t).isLt)
      have hEq : tableRow T.E mem (repOfRow T mem (distinctRows T mem)[(M.toDFA.eval t).val]) =
          tableRow T.E mem t := hrepRow.trans hEval_t
      have hNilE := (tableRow_eq_iff T.E mem _ _).mp hEq [] hValid.nil_mem_E
      simp only [List.append_nil] at hNilE
      rw [hNilE]
    have ht_iff : t ∈ L ↔ t ∈ M.toDFA.accepts := (hMem t).symm.trans hAcc.symm
    by_cases hL : t ∈ L
    · exact (ht.mp hL) (ht_iff.mp hL)
    · exact hL (ht.mpr (fun h => hL (ht_iff.mpr h)))

/-- The number of distinct rows in any observation table for `L` is at most the Myhill–Nerode
index `Nat.card (Set.range L.leftQuotient)`. -/
private lemma distinctRows_length_le_nerode (L : Language α)
    (hFin : (Set.range L.leftQuotient).Finite) (T : ObsTable α) (mem : List α → Bool)
    (hMem : ∀ w, mem w = true ↔ w ∈ L) :
    (distinctRows T mem).length ≤ Nat.card (Set.range L.leftQuotient) := by
  have _ : Fintype (Set.range L.leftQuotient) := hFin.fintype
  rw [Nat.card_eq_fintype_card]
  let f : Fin (distinctRows T mem).length → Set.range L.leftQuotient := fun i =>
    let s := repOfRow T mem (distinctRows T mem)[i.val]
    ⟨L.leftQuotient s, ⟨s, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hEqQ : L.leftQuotient (repOfRow T mem (distinctRows T mem)[i.val]) =
        L.leftQuotient (repOfRow T mem (distinctRows T mem)[j.val]) :=
      congrArg Subtype.val hij
    have hRowEq : tableRow T.E mem (repOfRow T mem (distinctRows T mem)[i.val]) =
        tableRow T.E mem (repOfRow T mem (distinctRows T mem)[j.val]) := by
      apply (tableRow_eq_iff T.E mem _ _).mpr
      intro e _
      have hiff : repOfRow T mem (distinctRows T mem)[i.val] ++ e ∈ L ↔
          repOfRow T mem (distinctRows T mem)[j.val] ++ e ∈ L := by
        change e ∈ L.leftQuotient _ ↔ e ∈ L.leftQuotient _
        rw [hEqQ]
      have h1 := hMem (repOfRow T mem (distinctRows T mem)[i.val] ++ e)
      have h2 := hMem (repOfRow T mem (distinctRows T mem)[j.val] ++ e)
      cases hb1 : mem (repOfRow T mem (distinctRows T mem)[i.val] ++ e) <;>
      cases hb2 : mem (repOfRow T mem (distinctRows T mem)[j.val] ++ e) <;>
      simp_all
    obtain ⟨_, hiRow⟩ := repOfRow_spec T mem (List.getElem_mem i.isLt)
    obtain ⟨_, hjRow⟩ := repOfRow_spec T mem (List.getElem_mem j.isLt)
    have hElemEq : (distinctRows T mem)[i.val] = (distinctRows T mem)[j.val] :=
      hiRow.symm.trans (hRowEq.trans hjRow)
    exact Fin.ext ((List.Nodup.getElem_inj_iff (distinctRows_nodup T mem)).mp hElemEq)
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-! ### Computable closedness and consistency finders -/

/-- Find the first suffix `e ∈ E` where two equal-length rows differ. -/
private def findDiffSuffix : List (List α) → List Bool → List Bool → Option (List α)
  | e :: es, b₁ :: bs₁, b₂ :: bs₂ =>
    if b₁ ≠ b₂ then some e else findDiffSuffix es bs₁ bs₂
  | _, _, _ => none

private lemma findDiffSuffix_some (E : List (List α)) (mem : List α → Bool) (u v : List α)
    {e : List α} (h : findDiffSuffix E (tableRow E mem u) (tableRow E mem v) = some e) :
    e ∈ E ∧ mem (u ++ e) ≠ mem (v ++ e) := by
  induction E with
  | nil => simp [findDiffSuffix] at h
  | cons e₀ es ih =>
    simp only [tableRow, List.map_cons, findDiffSuffix] at h
    split_ifs at h with hne
    · cases h; exact ⟨List.mem_cons_self, hne⟩
    · obtain ⟨hmem, hdiff⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, hdiff⟩

private lemma findDiffSuffix_none (E : List (List α)) (mem : List α → Bool) (u v : List α)
    (h : findDiffSuffix E (tableRow E mem u) (tableRow E mem v) = none) :
    tableRow E mem u = tableRow E mem v := by
  induction E with
  | nil => rfl
  | cons e₀ es ih =>
    simp only [tableRow, List.map_cons, findDiffSuffix] at h
    split_ifs at h with hne
    simp only [not_not] at hne
    simp only [tableRow, List.map_cons, hne]
    exact congrArg (mem (v ++ e₀) :: ·) (ih h)

/-- Find an unclosed extension `(s, a)` (with `s ∈ S`, `a ∈ α`) whose row is absent from
`distinctRows T mem`. -/
private def findUnclosed [FinEnum α] (T : ObsTable α) (mem : List α → Bool) :
    Option (List α × α) :=
  let rows := distinctRows T mem
  T.S.findSome? fun s =>
    (FinEnum.toList α).findSome? fun a =>
      if tableRow T.E mem (s ++ [a]) ∈ rows then none else some (s, a)

private lemma findUnclosed_none_iff [FinEnum α] (T : ObsTable α) (mem : List α → Bool) :
    findUnclosed T mem = none ↔ TableClosed T mem := by
  simp only [findUnclosed, List.findSome?_eq_none_iff, TableClosed]
  constructor
  · intro h s hs a
    have h' := h s hs a (FinEnum.mem_toList a)
    by_contra hnot
    simp [hnot] at h'
  · intro h s hs a _
    simp [h s hs a]

private lemma findUnclosed_some [FinEnum α] (T : ObsTable α) (mem : List α → Bool)
    {sa : List α × α} (h : findUnclosed T mem = some sa) :
    sa.1 ∈ T.S ∧ tableRow T.E mem (sa.1 ++ [sa.2]) ∉ distinctRows T mem := by
  simp only [findUnclosed, List.findSome?_eq_some_iff] at h
  obtain ⟨_, s, _, hEqS, hInner, _⟩ := h
  obtain ⟨_, a, _, _, hCond, _⟩ := hInner
  have hsS : s ∈ T.S := by rw [hEqS]; simp
  split_ifs at hCond with hmem
  cases hCond
  exact ⟨hsS, hmem⟩

/-- Find a distinguishing suffix pair `(a, e)` (`e ∈ E`) witnessing an inconsistency in `T`. -/
private def findInconsistent [FinEnum α] (T : ObsTable α) (mem : List α → Bool) :
    Option (α × List α) :=
  T.S.findSome? fun s₁ =>
    T.S.findSome? fun s₂ =>
      if tableRow T.E mem s₁ = tableRow T.E mem s₂ then
        (FinEnum.toList α).findSome? fun a =>
          (findDiffSuffix T.E (tableRow T.E mem (s₁ ++ [a]))
            (tableRow T.E mem (s₂ ++ [a]))).map (fun e => (a, e))
      else none

private lemma findInconsistent_none_iff [FinEnum α] (T : ObsTable α) (mem : List α → Bool) :
    findInconsistent T mem = none ↔ TableConsistent T mem := by
  simp only [findInconsistent, List.findSome?_eq_none_iff, TableConsistent]
  constructor
  · intro h s₁ hs₁ s₂ hs₂ hEq a
    have h' := h s₁ hs₁ s₂ hs₂
    simp only [hEq, ↓reduceIte, List.findSome?_eq_none_iff] at h'
    have h'' := h' a (FinEnum.mem_toList a)
    cases hdiff : findDiffSuffix T.E (tableRow T.E mem (s₁ ++ [a]))
        (tableRow T.E mem (s₂ ++ [a])) with
    | none => exact findDiffSuffix_none T.E mem _ _ hdiff
    | some e => simp [hdiff] at h''
  · intro h s₁ hs₁ s₂ hs₂
    split_ifs with hEq
    · rw [List.findSome?_eq_none_iff]
      intro a _
      have hStep := h s₁ hs₁ s₂ hs₂ hEq a
      cases hdiff : findDiffSuffix T.E (tableRow T.E mem (s₁ ++ [a]))
          (tableRow T.E mem (s₂ ++ [a])) with
      | none => rfl
      | some e =>
        obtain ⟨he, hne⟩ := findDiffSuffix_some T.E mem _ _ hdiff
        exact absurd ((tableRow_eq_iff T.E mem _ _).mp hStep e he) hne
    · rfl

private lemma findInconsistent_some [FinEnum α] (T : ObsTable α) (mem : List α → Bool)
    {ae : α × List α} (h : findInconsistent T mem = some ae) :
    ae.2 ∈ T.E ∧
      ∃ s₁ ∈ T.S, ∃ s₂ ∈ T.S,
        tableRow T.E mem s₁ = tableRow T.E mem s₂ ∧
        mem (s₁ ++ (ae.1 :: ae.2)) ≠ mem (s₂ ++ (ae.1 :: ae.2)) := by
  simp only [findInconsistent, List.findSome?_eq_some_iff] at h
  obtain ⟨_, s₁, _, hEq1, h2, _⟩ := h
  obtain ⟨_, s₂, _, hEq2, h3, _⟩ := h2
  have hs₁ : s₁ ∈ T.S := by rw [hEq1]; simp
  have hs₂ : s₂ ∈ T.S := by rw [hEq2]; simp
  split_ifs at h3 with hEq
  rw [List.findSome?_eq_some_iff] at h3
  obtain ⟨_, a, _, _, h4, _⟩ := h3
  cases hdiff : findDiffSuffix T.E (tableRow T.E mem (s₁ ++ [a]))
      (tableRow T.E mem (s₂ ++ [a])) with
  | none => simp [hdiff] at h4
  | some e =>
    simp only [hdiff, Option.map_some, Option.some.injEq] at h4
    cases h4
    obtain ⟨he, hne⟩ := findDiffSuffix_some T.E mem _ _ hdiff
    simp only [List.append_assoc, List.singleton_append] at hne
    exact ⟨he, s₁, hs₁, s₂, hs₂, hEq, hne⟩

/-- Adding an unclosed word `u` to `T.S` strictly increases `(distinctRows T mem).length`. -/
private lemma distinctRows_lt_of_append_unclosed (T : ObsTable α) (mem : List α → Bool)
    {u : List α} (hu : tableRow T.E mem u ∉ distinctRows T mem) :
    (distinctRows T mem).length < (distinctRows ⟨T.S ++ [u], T.E⟩ mem).length := by
  set T' : ObsTable α := ⟨T.S ++ [u], T.E⟩
  have hSub : ∀ r ∈ tableRow T.E mem u :: distinctRows T mem, r ∈ distinctRows T' mem := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact (mem_distinctRows_iff T' mem _).mpr ⟨u, List.mem_append_right _ List.mem_cons_self, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := (mem_distinctRows_iff T mem r).mp hr'
      exact (mem_distinctRows_iff T' mem _).mpr ⟨s, List.mem_append_left _ hs, rfl⟩
  have hNodup : (tableRow T.E mem u :: distinctRows T mem).Nodup :=
    List.nodup_cons.mpr ⟨hu, distinctRows_nodup T mem⟩
  have hLe := List.Nodup.length_le_of_subset hNodup hSub
  simp only [List.length_cons] at hLe
  omega

/-- Prepending a distinguishing suffix `w` to `T.E` strictly increases
`(distinctRows T mem).length`. -/
private lemma distinctRows_lt_of_cons_inconsistent (T : ObsTable α) (mem : List α → Bool)
    {s₁ s₂ w : List α} (hs₁ : s₁ ∈ T.S) (hs₂ : s₂ ∈ T.S)
    (hEq : tableRow T.E mem s₁ = tableRow T.E mem s₂)
    (hDiff : mem (s₁ ++ w) ≠ mem (s₂ ++ w)) :
    (distinctRows T mem).length < (distinctRows ⟨T.S, w :: T.E⟩ mem).length := by
  set T' : ObsTable α := ⟨T.S, w :: T.E⟩
  set r₁ := tableRow T'.E mem s₁
  set r₂ := tableRow T'.E mem s₂
  have hr₁ : r₁ ∈ distinctRows T' mem := (mem_distinctRows_iff T' mem _).mpr ⟨s₁, hs₁, rfl⟩
  have hr₂ : r₂ ∈ distinctRows T' mem := (mem_distinctRows_iff T' mem _).mpr ⟨s₂, hs₂, rfl⟩
  have hne : r₁ ≠ r₂ := by
    intro h
    have hhead := congrArg List.head? h
    simp only [r₁, r₂, T', tableRow, List.map_cons, List.head?_cons, Option.some.injEq] at hhead
    exact hDiff hhead
  have hSub : ∀ r ∈ distinctRows T mem,
      r ∈ ((distinctRows T' mem).erase r₁).map List.tail := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := (mem_distinctRows_iff T mem r).mp hr
    have hs' : tableRow T'.E mem s ∈ distinctRows T' mem :=
      (mem_distinctRows_iff T' mem _).mpr ⟨s, hs, rfl⟩
    by_cases hEqr : tableRow T'.E mem s = r₁
    · refine List.mem_map.mpr ⟨r₂, (List.mem_erase_of_ne hne.symm).mpr hr₂, ?_⟩
      change tableRow T.E mem s₂ = tableRow T.E mem s
      have htail : (tableRow T'.E mem s).tail = r₁.tail := congrArg List.tail hEqr
      exact hEq.symm.trans htail.symm
    · exact List.mem_map.mpr ⟨tableRow T'.E mem s, (List.mem_erase_of_ne hEqr).mpr hs', rfl⟩
  have hLe := List.Nodup.length_le_of_subset (distinctRows_nodup T mem) hSub
  rw [List.length_map, List.length_erase_of_mem hr₁] at hLe
  have hpos : 0 < (distinctRows T' mem).length := List.length_pos_of_mem hr₁
  omega

/-! ### Generalized $L^*$ loop with exact query & work-step accounting -/

/-- Outcome of one equivalence-oracle invocation in the unified $L^*$ runner. -/
private structure EquivStepOut (α : Type u) where
  /-- Counterexample returned to $L^*$ (`none` if hypothesis is correct). -/
  ce : Option (List α)
  /-- Extra membership queries made to the underlying teacher. -/
  extraMem : ℕ
  /-- Number of equivalence queries made to the underlying teacher (`1` or `0`). -/
  usedEquiv : ℕ
  /-- Length of counterexample returned by the underlying teacher (`0` if none or simulated). -/
  oracleCeLen : ℕ
  /-- Computational work steps spent answering this equivalence query. -/
  workSteps : ℕ

/-- State of the iterative $L^*$ runner, carrying the `TableValid` witness directly in `running`. -/
private inductive LStarState (α : Type u)
  | running (T : ObsTable α) (hValid : TableValid T) (k₁ k₂ k₃ : ℕ)
      (memQ equivQ maxCe oracleMaxCe work : ℕ)
  | done (A : FinDFA α) (memQ equivQ maxCe oracleMaxCe work : ℕ)

private lemma lstarInit_valid : TableValid (⟨[[]], [[]]⟩ : ObsTable α) where
  nil_mem_S := List.mem_cons_self
  prefix_closed_S u a h := by
    simp only [List.mem_singleton] at h
    have := congrArg List.length h
    simp at this
  E_ne_nil := List.cons_ne_nil _ _
  getLast_E := rfl
  suffix_closed_E a e h := by simp at h

/-- Initial state of Angluin's $L^*$ with `S = [[]]`, `E = [[]]`. -/
private def lstarInit : LStarState α :=
  .running ⟨[[]], [[]]⟩ lstarInit_valid 0 0 0 0 0 0 0 0

/-- Membership queries paid in one table-filling iteration of $L^*$ on `(S, E)` over alphabet `α`:
evaluating `(S ∪ S·Σ) × E` costs `|S| * (|Σ| + 1) * |E|` membership queries. -/
private def iterMemCost (s e k : ℕ) : ℕ :=
  s * (k + 1) * e

/-- Work steps paid in one iteration of $L^*$ (table fill + dedup + closedness check +
consistency check + hypothesis construction). -/
private def iterWorkCost (s e k : ℕ) : ℕ :=
  s * (k + 1) * e + s * s * (k + 1) * (e + 1) + s * (k + 1) * (s + 1) * (e + 1) + 1

/-- Execute one step of Angluin's $L^*$ algorithm. -/
private def lstarStep [FinEnum α] (mem : List α → Bool)
    (equivStep : (A : FinDFA α) → DFAIsMinimal A.toDFA → EquivStepOut α) :
    LStarState α → LStarState α
  | .done A m eq mc omc w => .done A m eq mc omc w
  | .running T hValid k₁ k₂ k₃ m eq mc omc w =>
    let k := FinEnum.card α
    let m' := m + iterMemCost T.S.length T.E.length k
    let w' := w + iterWorkCost T.S.length T.E.length k
    match hUnc : findUnclosed T mem with
    | some sa =>
      have hsa := (findUnclosed_some T mem hUnc).1
      .running ⟨T.S ++ [sa.1 ++ [sa.2]], T.E⟩ (hValid.append_singleton hsa sa.2)
        (k₁ + 1) k₂ k₃ m' eq mc omc w'
    | none =>
      match hInc : findInconsistent T mem with
      | some ae =>
        have hae := (findInconsistent_some T mem hInc).1
        .running ⟨T.S, (ae.1 :: ae.2) :: T.E⟩ (hValid.cons_suffix ae.1 hae)
          k₁ (k₂ + 1) k₃ m' eq mc omc w'
      | none =>
        let hClosed := (findUnclosed_none_iff T mem).mp hUnc
        let hCons := (findInconsistent_none_iff T mem).mp hInc
        let M := buildHypothesis T mem hValid.nil_mem_S
        let hMin := buildHypothesis_isMinimal T mem hValid hClosed hCons
        let out := equivStep M hMin
        let m'' := m' + out.extraMem
        let eq'' := eq + out.usedEquiv
        let omc'' := max omc out.oracleCeLen
        let w'' := w' + out.workSteps
        match out.ce with
        | none => .done M m'' eq'' mc omc'' w''
        | some t =>
          .running ⟨T.S ++ prefixesOf t, T.E⟩ (hValid.append_prefixes t)
            k₁ k₂ (k₃ + 1) m'' eq'' (max mc t.length) omc'' w''

/-- Iterate `lstarStep` for `steps` iterations from `lstarInit`. -/
private def lstarIter [FinEnum α] (mem : List α → Bool)
    (equivStep : (A : FinDFA α) → DFAIsMinimal A.toDFA → EquivStepOut α) :
    ℕ → LStarState α
  | 0 => lstarInit
  | steps + 1 => lstarStep mem equivStep (lstarIter mem equivStep steps)

/-- Termination potential `Φ` for a running state: strictly decreases on every non-done step. -/
private def lstarPotential [FinEnum α] (n : ℕ) (T : ObsTable α) (mem : List α → Bool) : ℕ :=
  2 * (n - (distinctRows T mem).length) +
    if findUnclosed T mem = none ∧ findInconsistent T mem = none then 1 else 0

/-- Specification of an equivalence-step handler for a target language `L`. -/
private structure EquivStepSpec (L : Language α)
    (equivStep : (A : FinDFA α) → DFAIsMinimal A.toDFA → EquivStepOut α)
    (extraMemBound ceSlack workBound : ℕ → ℕ) : Prop where
  ce_none : ∀ A hMin, (equivStep A hMin).ce = none → A.toDFA.accepts = L
  ce_some : ∀ A hMin t, (equivStep A hMin).ce = some t → (t ∈ L ↔ t ∉ A.toDFA.accepts)
  usedEquiv_le : ∀ A hMin, (equivStep A hMin).usedEquiv ≤ 1
  extraMem_le : ∀ A hMin, (equivStep A hMin).extraMem ≤ extraMemBound A.numStates
  ce_len_le : ∀ A hMin t, (equivStep A hMin).ce = some t →
    t.length ≤ max (equivStep A hMin).oracleCeLen (ceSlack A.numStates)
  work_le : ∀ A hMin, (equivStep A hMin).workSteps ≤ workBound A.numStates

/-- Inductive invariant maintained across all iterations of `lstarIter`. -/
private def LStarInv [FinEnum α] (L : Language α) (n : ℕ) (mem : List α → Bool)
    (extraMemBound ceSlack workBound : ℕ → ℕ)
    (steps : ℕ) : LStarState α → Prop
  | .done A m eq mc omc w =>
    A.toDFA.accepts = L ∧
    DFAIsMinimal A.toDFA ∧
    A.numStates = n ∧
    eq ≤ n ∧
    mc ≤ max omc (ceSlack n) ∧
    m ≤ 2 * n * iterMemCost (n * mc + 2 * n + 1) n (FinEnum.card α) + n * extraMemBound n ∧
    w ≤ 2 * n * iterWorkCost (n * mc + 2 * n + 1) n (FinEnum.card α) + n * workBound n
  | .running T _ k₁ k₂ k₃ m eq mc omc w =>
    (distinctRows T mem).length ≤ n ∧
    k₁ + k₂ + 1 ≤ (distinctRows T mem).length ∧
    k₃ ≤ ((distinctRows T mem).length - 1) +
      (if findUnclosed T mem = none ∧ findInconsistent T mem = none then 0 else 1) ∧
    eq ≤ k₃ ∧
    T.E.length = 1 + k₂ ∧
    T.S.length ≤ 1 + k₁ + k₃ * (mc + 1) ∧
    mc ≤ max omc (ceSlack n) ∧
    steps + lstarPotential n T mem ≤ 2 * n - 1 ∧
    m ≤ steps * iterMemCost (n * mc + 2 * n + 1) n (FinEnum.card α) + k₃ * extraMemBound n ∧
    w ≤ steps * iterWorkCost (n * mc + 2 * n + 1) n (FinEnum.card α) + k₃ * workBound n

private lemma iterMemCost_mono {s₁ s₂ e₁ e₂ k : ℕ} (hs : s₁ ≤ s₂) (he : e₁ ≤ e₂) :
    iterMemCost s₁ e₁ k ≤ iterMemCost s₂ e₂ k :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ hs) he

private lemma iterWorkCost_mono {s₁ s₂ e₁ e₂ k : ℕ} (hs : s₁ ≤ s₂) (he : e₁ ≤ e₂) :
    iterWorkCost s₁ e₁ k ≤ iterWorkCost s₂ e₂ k := by
  unfold iterWorkCost
  have h1 : s₁ * (k + 1) * e₁ ≤ s₂ * (k + 1) * e₂ :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hs) he
  have h2 : s₁ * s₁ * (k + 1) * (e₁ + 1) ≤ s₂ * s₂ * (k + 1) * (e₂ + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hs)) (Nat.add_le_add_right he 1)
  have h3 : s₁ * (k + 1) * (s₁ + 1) * (e₁ + 1) ≤ s₂ * (k + 1) * (s₂ + 1) * (e₂ + 1) :=
    Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ hs) (Nat.add_le_add_right hs 1))
      (Nat.add_le_add_right he 1)
  omega

private lemma minimal_numStates_eq_nerode {L : Language α}
    (hFin : (Set.range L.leftQuotient).Finite) (A : FinDFA α)
    (hMin : DFAIsMinimal A.toDFA) (hAcc : A.toDFA.accepts = L) :
    A.numStates = Nat.card (Set.range L.leftQuotient) := by
  have _ : Fintype (Set.range L.leftQuotient) := hFin.fintype
  rw [Nat.card_eq_fintype_card]
  have hL : L.toDFA.accepts = L := Language.accepts_toDFA L
  have h1 := card_le_of_isMinimal hMin (hL.trans hAcc.symm)
  have h2 := card_le_of_isMinimal (toDFA_isMinimal L) (hAcc.trans hL.symm)
  simp only [Fintype.card_fin] at h1 h2
  omega

private lemma lstarStep_of_unclosed [FinEnum α] (mem : List α → Bool)
    (equivStep : (A : FinDFA α) → DFAIsMinimal A.toDFA → EquivStepOut α)
    (T : ObsTable α) (hValid : TableValid T) (k₁ k₂ k₃ m eq mc omc w : ℕ)
    {sa : List α × α} (hUnc : findUnclosed T mem = some sa) :
    lstarStep mem equivStep (.running T hValid k₁ k₂ k₃ m eq mc omc w) =
      .running ⟨T.S ++ [sa.1 ++ [sa.2]], T.E⟩
        (hValid.append_singleton (findUnclosed_some T mem hUnc).1 sa.2)
        (k₁ + 1) k₂ k₃ (m + iterMemCost T.S.length T.E.length (FinEnum.card α))
        eq mc omc (w + iterWorkCost T.S.length T.E.length (FinEnum.card α)) := by
  unfold lstarStep; dsimp only
  split
  · rename_i sa' h; rw [hUnc] at h; cases h; rfl
  · rename_i h; rw [hUnc] at h; cases h

private lemma lstarStep_of_inconsistent [FinEnum α] (mem : List α → Bool)
    (equivStep : (A : FinDFA α) → DFAIsMinimal A.toDFA → EquivStepOut α)
    (T : ObsTable α) (hValid : TableValid T) (k₁ k₂ k₃ m eq mc omc w : ℕ)
    (hUnc : findUnclosed T mem = none) {ae : α × List α} (hInc : findInconsistent T mem = some ae) :
    lstarStep mem equivStep (.running T hValid k₁ k₂ k₃ m eq mc omc w) =
      .running ⟨T.S, (ae.1 :: ae.2) :: T.E⟩
        (hValid.cons_suffix ae.1 (findInconsistent_some T mem hInc).1)
        k₁ (k₂ + 1) k₃ (m + iterMemCost T.S.length T.E.length (FinEnum.card α))
        eq mc omc (w + iterWorkCost T.S.length T.E.length (FinEnum.card α)) := by
  unfold lstarStep; dsimp only
  split
  · rename_i _ h; rw [hUnc] at h; cases h
  · split
    · rename_i _ ae' h; rw [hInc] at h; cases h; rfl
    · rename_i _ h; rw [hInc] at h; cases h

private lemma lstarStep_of_ready [FinEnum α] (mem : List α → Bool)
    (equivStep : (A : FinDFA α) → DFAIsMinimal A.toDFA → EquivStepOut α)
    (T : ObsTable α) (hValid : TableValid T) (k₁ k₂ k₃ m eq mc omc w : ℕ)
    (hUnc : findUnclosed T mem = none) (hInc : findInconsistent T mem = none) :
    let hClosed := (findUnclosed_none_iff T mem).mp hUnc
    let hCons := (findInconsistent_none_iff T mem).mp hInc
    let M := buildHypothesis T mem hValid.nil_mem_S
    let hMin := buildHypothesis_isMinimal T mem hValid hClosed hCons
    let out := equivStep M hMin
    let m'' := m + iterMemCost T.S.length T.E.length (FinEnum.card α) + out.extraMem
    let eq'' := eq + out.usedEquiv
    let omc'' := max omc out.oracleCeLen
    let w'' := w + iterWorkCost T.S.length T.E.length (FinEnum.card α) + out.workSteps
    lstarStep mem equivStep (.running T hValid k₁ k₂ k₃ m eq mc omc w) =
      match out.ce with
      | none => .done M m'' eq'' mc omc'' w''
      | some t =>
        .running ⟨T.S ++ prefixesOf t, T.E⟩ (hValid.append_prefixes t)
          k₁ k₂ (k₃ + 1) m'' eq'' (max mc t.length) omc'' w'' := by
  unfold lstarStep; dsimp only
  split
  · rename_i _ h; rw [hUnc] at h; cases h
  · split
    · rename_i _ _ h; rw [hInc] at h; cases h
    · rfl

private lemma lstarIter_inv [FinEnum α] (L : Language α)
    (hFin : (Set.range L.leftQuotient).Finite) (mem : List α → Bool)
    (hMem : ∀ w, mem w = true ↔ w ∈ L)
    (equivStep : (A : FinDFA α) → DFAIsMinimal A.toDFA → EquivStepOut α)
    (extraMemBound ceSlack workBound : ℕ → ℕ)
    (hMonoM : Monotone extraMemBound) (hMonoC : Monotone ceSlack) (hMonoW : Monotone workBound)
    (hSpec : EquivStepSpec L equivStep extraMemBound ceSlack workBound) :
    ∀ steps : ℕ, LStarInv L (Nat.card (Set.range L.leftQuotient)) mem
      extraMemBound ceSlack workBound steps (lstarIter mem equivStep steps) := by
  set n := Nat.card (Set.range L.leftQuotient)
  have hn_pos : 1 ≤ n := by
    have _ : Fintype (Set.range L.leftQuotient) := hFin.fintype
    have _ : Nonempty (Set.range L.leftQuotient) := ⟨⟨L.leftQuotient [], ⟨[], rfl⟩⟩⟩
    rw [show n = Fintype.card (Set.range L.leftQuotient) from Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  intro steps
  induction steps with
  | zero =>
    dsimp only [lstarIter, lstarInit, LStarInv]
    have hRpos := distinctRows_pos (⟨[[]], [[]]⟩ : ObsTable α) mem List.mem_cons_self
    have hRle := distinctRows_length_le_nerode L hFin ⟨[[]], [[]]⟩ mem hMem
    refine ⟨hRle, by omega, by omega, Nat.zero_le _, rfl, by simp, Nat.zero_le _, ?_,
      by simp, by simp⟩
    unfold lstarPotential; split_ifs <;> omega
  | succ steps ih =>
    dsimp only [lstarIter]
    cases hSt : lstarIter mem equivStep steps with
    | done A m eq mc omc w =>
      rw [hSt] at ih; simpa [lstarStep, LStarInv] using ih
    | running T hValid k₁ k₂ k₃ m eq mc omc w =>
      rw [hSt] at ih
      obtain ⟨hRle, hk12, hk3, heq, hElen, hSlen, hmc, hPot, hm, hw⟩ := ih
      have hRpos := distinctRows_pos T mem hValid.nil_mem_S
      have hT_E_le : T.E.length ≤ n := by omega
      have hk3_le_n : k₃ ≤ n := by split_ifs at hk3 <;> omega
      have hT_S_le : T.S.length ≤ n * mc + 2 * n + 1 := by
        have hmul : k₃ * (mc + 1) ≤ n * (mc + 1) := Nat.mul_le_mul_right _ hk3_le_n
        have h1 : k₁ ≤ n := by omega
        calc
          T.S.length ≤ 1 + k₁ + k₃ * (mc + 1) := hSlen
          _ ≤ 1 + n + n * (mc + 1) := by omega
          _ = n * mc + 2 * n + 1 := by ring
      have hMemIter := iterMemCost_mono (k := FinEnum.card α) hT_S_le hT_E_le
      have hWorkIter := iterWorkCost_mono (k := FinEnum.card α) hT_S_le hT_E_le
      cases hUnc : findUnclosed T mem with
      | some sa =>
        rw [lstarStep_of_unclosed mem equivStep T hValid k₁ k₂ k₃ m eq mc omc w hUnc]
        dsimp only [LStarInv]
        have hnotMem := (findUnclosed_some T mem hUnc).2
        have hRlt := distinctRows_lt_of_append_unclosed T mem hnotMem
        have hRle' := distinctRows_length_le_nerode L hFin ⟨T.S ++ [sa.1 ++ [sa.2]], T.E⟩ mem hMem
        have hPotOld : lstarPotential n T mem = 2 * (n - (distinctRows T mem).length) := by
          unfold lstarPotential; simp [hUnc]
        have hPot' : lstarPotential n ⟨T.S ++ [sa.1 ++ [sa.2]], T.E⟩ mem ≤
            2 * (n - (distinctRows ⟨T.S ++ [sa.1 ++ [sa.2]], T.E⟩ mem).length) + 1 := by
          unfold lstarPotential; split_ifs <;> omega
        refine ⟨hRle', by omega, ?_, heq, hElen, by simp; omega, hmc, by omega, ?_, ?_⟩
        · simp only [hUnc, reduceCtorEq, false_and, ↓reduceIte] at hk3
          split_ifs <;> omega
        · have : (steps + 1) * iterMemCost (n * mc + 2 * n + 1) n (FinEnum.card α) =
              steps * iterMemCost (n * mc + 2 * n + 1) n (FinEnum.card α) +
              iterMemCost (n * mc + 2 * n + 1) n (FinEnum.card α) := by ring
          omega
        · have : (steps + 1) * iterWorkCost (n * mc + 2 * n + 1) n (FinEnum.card α) =
              steps * iterWorkCost (n * mc + 2 * n + 1) n (FinEnum.card α) +
              iterWorkCost (n * mc + 2 * n + 1) n (FinEnum.card α) := by ring
          omega
      | none =>
        have hClosed : TableClosed T mem := (findUnclosed_none_iff T mem).mp hUnc
        cases hInc : findInconsistent T mem with
        | some ae =>
          rw [lstarStep_of_inconsistent mem equivStep T hValid k₁ k₂ k₃ m eq mc omc w hUnc hInc]
          dsimp only [LStarInv]
          obtain ⟨_, s₁, hs₁, s₂, hs₂, hEqRow, hDiff⟩ := findInconsistent_some T mem hInc
          have hRlt := distinctRows_lt_of_cons_inconsistent T mem hs₁ hs₂ hEqRow hDiff
          have hRle' := distinctRows_length_le_nerode L hFin ⟨T.S, (ae.1 :: ae.2) :: T.E⟩ mem hMem
          have hPotOld : lstarPotential n T mem = 2 * (n - (distinctRows T mem).length) := by
            unfold lstarPotential; simp [hInc]
          have hPot' : lstarPotential n ⟨T.S, (ae.1 :: ae.2) :: T.E⟩ mem ≤
              2 * (n - (distinctRows ⟨T.S, (ae.1 :: ae.2) :: T.E⟩ mem).length) + 1 := by
            unfold lstarPotential; split_ifs <;> omega
          refine ⟨hRle', by omega, ?_, heq, by simp [hElen]; omega, hSlen, hmc, by omega, ?_, ?_⟩
          · simp only [hInc, reduceCtorEq, and_false, ↓reduceIte] at hk3
            split_ifs <;> omega
          · have : (steps + 1) * iterMemCost (n * mc + 2 * n + 1) n (FinEnum.card α) =
                steps * iterMemCost (n * mc + 2 * n + 1) n (FinEnum.card α) +
                iterMemCost (n * mc + 2 * n + 1) n (FinEnum.card α) := by ring
            omega
          · have : (steps + 1) * iterWorkCost (n * mc + 2 * n + 1) n (FinEnum.card α) =
                steps * iterWorkCost (n * mc + 2 * n + 1) n (FinEnum.card α) +
                iterWorkCost (n * mc + 2 * n + 1) n (FinEnum.card α) := by ring
            omega
        | none =>
          rw [lstarStep_of_ready mem equivStep T hValid k₁ k₂ k₃ m eq mc omc w hUnc hInc]
          have hCons : TableConsistent T mem := (findInconsistent_none_iff T mem).mp hInc
          set M := buildHypothesis T mem hValid.nil_mem_S
          set hMin := buildHypothesis_isMinimal T mem hValid hClosed hCons
          set out := equivStep M hMin
          have hMsize : M.numStates ≤ n := hRle
          have hk3_strict : k₃ ≤ (distinctRows T mem).length - 1 := by
            simpa [hUnc, hInc] using hk3
          have hPotOld : lstarPotential n T mem = 2 * (n - (distinctRows T mem).length) + 1 := by
            unfold lstarPotential; simp [hUnc, hInc]
          have hStepsLe : steps + 1 ≤ 2 * n := by omega
          have hExtraM : out.extraMem ≤ extraMemBound n :=
            (hSpec.extraMem_le M hMin).trans (hMonoM hMsize)
          have hWorkOut : out.workSteps ≤ workBound n :=
            (hSpec.work_le M hMin).trans (hMonoW hMsize)
          have hUsedEq : out.usedEquiv ≤ 1 := hSpec.usedEquiv_le M hMin
          cases hCe : out.ce with
          | none =>
            dsimp only [LStarInv]
            have hAcc := hSpec.ce_none M hMin hCe
            have hNumEq := minimal_numStates_eq_nerode hFin M hMin hAcc
            refine ⟨hAcc, hMin, hNumEq, by omega, ?_, ?_, ?_⟩
            · exact hmc.trans (max_le_max_right _ (le_max_left _ _))
            · have h1 := Nat.mul_le_mul_right
                (iterMemCost (n * mc + 2 * n + 1) n (FinEnum.card α)) hStepsLe
              have h2 := Nat.mul_le_mul_right (extraMemBound n) (show k₃ + 1 ≤ n by omega)
              rw [Nat.succ_mul] at h1 h2; omega
            · have h1 := Nat.mul_le_mul_right
                (iterWorkCost (n * mc + 2 * n + 1) n (FinEnum.card α)) hStepsLe
              have h2 := Nat.mul_le_mul_right (workBound n) (show k₃ + 1 ≤ n by omega)
              rw [Nat.succ_mul] at h1 h2; omega
          | some t =>
            dsimp only [LStarInv]
            have ht := hSpec.ce_some M hMin t hCe
            have hProg := counterexample_progress L T mem hMem hValid hClosed ht
            have hRle' := distinctRows_length_le_nerode L hFin ⟨T.S ++ prefixesOf t, T.E⟩ mem hMem
            have hRmono : (distinctRows T mem).length ≤
                (distinctRows ⟨T.S ++ prefixesOf t, T.E⟩ mem).length := by
              apply List.Nodup.length_le_of_subset (distinctRows_nodup T mem)
              intro r hr
              obtain ⟨s, hs, rfl⟩ := (mem_distinctRows_iff T mem r).mp hr
              exact (mem_distinctRows_iff ⟨T.S ++ prefixesOf t, T.E⟩ mem _).mpr
                ⟨s, List.mem_append_left _ hs, rfl⟩
            have hPotDrop :
                lstarPotential n ⟨T.S ++ prefixesOf t, T.E⟩ mem < lstarPotential n T mem ∧
                k₃ + 1 ≤ ((distinctRows ⟨T.S ++ prefixesOf t, T.E⟩ mem).length - 1) +
                  (if findUnclosed ⟨T.S ++ prefixesOf t, T.E⟩ mem = none ∧
                      findInconsistent ⟨T.S ++ prefixesOf t, T.E⟩ mem = none
                    then 0 else 1) := by
              rcases hProg with hLt | hNotCons
              · rw [hPotOld]; unfold lstarPotential; split_ifs <;> omega
              · have hNotNone : findInconsistent ⟨T.S ++ prefixesOf t, T.E⟩ mem ≠ none := by
                  intro hN
                  exact hNotCons ((findInconsistent_none_iff ⟨T.S ++ prefixesOf t, T.E⟩ mem).mp hN)
                have hFalse : ¬ (findUnclosed ⟨T.S ++ prefixesOf t, T.E⟩ mem = none ∧
                    findInconsistent ⟨T.S ++ prefixesOf t, T.E⟩ mem = none) := fun h => hNotNone h.2
                rw [hPotOld]; unfold lstarPotential
                simp only [hFalse, ↓reduceIte]
                omega
            have hmc' : max mc t.length ≤ max (max omc out.oracleCeLen) (ceSlack n) := by
              apply max_le
              · exact hmc.trans (max_le_max_right _ (le_max_left _ _))
              · exact ((hSpec.ce_len_le M hMin t hCe).trans
                  (max_le_max_left _ (hMonoC hMsize))).trans (max_le_max_right _ (le_max_right _ _))
            have hSlen' :
                (T.S ++ prefixesOf t).length ≤ 1 + k₁ + (k₃ + 1) * (max mc t.length + 1) := by
              have h1 := Nat.mul_le_mul_left k₃ (Nat.add_le_add_right (le_max_left mc t.length) 1)
              have h2 := Nat.add_le_add_right (le_max_right mc t.length) 1
              have h3 : (k₃ + 1) * (max mc t.length + 1) =
                  k₃ * (max mc t.length + 1) + (max mc t.length + 1) := by ring
              simp only [List.length_append, prefixesOf_length]; omega
            have hMcLe : n * mc + 2 * n + 1 ≤ n * max mc t.length + 2 * n + 1 := by
              have := Nat.mul_le_mul_left n (le_max_left mc t.length); omega
            have hMemGrow := iterMemCost_mono (k := FinEnum.card α) hMcLe (le_refl n)
            have hWorkGrow := iterWorkCost_mono (k := FinEnum.card α) hMcLe (le_refl n)
            refine ⟨hRle', by omega, hPotDrop.2, by omega, hElen, hSlen', hmc', by omega, ?_, ?_⟩
            · have hm1 := Nat.mul_le_mul_left steps hMemGrow
              have hm2 := hMemIter.trans hMemGrow
              have hm3 : (steps + 1) *
                    iterMemCost (n * max mc t.length + 2 * n + 1) n (FinEnum.card α) =
                  steps * iterMemCost (n * max mc t.length + 2 * n + 1) n (FinEnum.card α) +
                  iterMemCost (n * max mc t.length + 2 * n + 1) n (FinEnum.card α) := by ring
              have hm4 : (k₃ + 1) * extraMemBound n = k₃ * extraMemBound n + extraMemBound n := by
                ring
              omega
            · have hw1 := Nat.mul_le_mul_left steps hWorkGrow
              have hw2 := hWorkIter.trans hWorkGrow
              have hw3 : (steps + 1) *
                    iterWorkCost (n * max mc t.length + 2 * n + 1) n (FinEnum.card α) =
                  steps * iterWorkCost (n * max mc t.length + 2 * n + 1) n (FinEnum.card α) +
                  iterWorkCost (n * max mc t.length + 2 * n + 1) n (FinEnum.card α) := by ring
              have hw4 : (k₃ + 1) * workBound n = k₃ * workBound n + workBound n := by ring
              omega

private def LStarState.isDone : LStarState α → Bool
  | .done _ _ _ _ _ _ => true
  | .running _ _ _ _ _ _ _ _ _ _ => false

private lemma lstarIter_terminates [FinEnum α] (L : Language α)
    (hFin : (Set.range L.leftQuotient).Finite) (mem : List α → Bool)
    (hMem : ∀ w, mem w = true ↔ w ∈ L)
    (equivStep : (A : FinDFA α) → DFAIsMinimal A.toDFA → EquivStepOut α)
    (extraMemBound ceSlack workBound : ℕ → ℕ)
    (hMonoM : Monotone extraMemBound) (hMonoC : Monotone ceSlack) (hMonoW : Monotone workBound)
    (hSpec : EquivStepSpec L equivStep extraMemBound ceSlack workBound) :
    ∃ steps : ℕ, (lstarIter mem equivStep steps).isDone = true := by
  set n := Nat.card (Set.range L.leftQuotient)
  have hn_pos : 1 ≤ n := by
    have _ : Fintype (Set.range L.leftQuotient) := hFin.fintype
    have _ : Nonempty (Set.range L.leftQuotient) := ⟨⟨L.leftQuotient [], ⟨[], rfl⟩⟩⟩
    rw [show n = Fintype.card (Set.range L.leftQuotient) from Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  refine ⟨2 * n, ?_⟩
  have hInv := lstarIter_inv L hFin mem hMem equivStep extraMemBound ceSlack workBound
    hMonoM hMonoC hMonoW hSpec (2 * n)
  cases hSt : lstarIter mem equivStep (2 * n) with
  | done _ _ _ _ _ _ => rfl
  | running T hV k₁ k₂ k₃ m eq mc omc w =>
    rw [hSt] at hInv
    dsimp only [LStarInv] at hInv
    have hPot := hInv.2.2.2.2.2.2.2.1
    omega

/-! ### Classical Angluin's $L^*$ algorithm (`lstarLearn`) -/

private def classicalEquivStep {L : Language α} (oracle : ClassicalMAT α L)
    (A : FinDFA α) (hMin : DFAIsMinimal A.toDFA) : EquivStepOut α :=
  let res := oracle.equivQuery A hMin
  { ce := res
    extraMem := 0
    usedEquiv := 1
    oracleCeLen := match res with | none => 0 | some w => w.length
    workSteps := 1 }

private lemma classicalEquivStep_spec {L : Language α} (oracle : ClassicalMAT α L) :
    EquivStepSpec L (classicalEquivStep oracle) (fun _ => 0) (fun _ => 0) (fun _ => 1) where
  ce_none A hMin h := oracle.equivQuery_none A hMin h
  ce_some A hMin t h := oracle.equivQuery_some A hMin t h
  usedEquiv_le _ _ := le_rfl
  extraMem_le _ _ := le_rfl
  ce_len_le A hMin t h := by
    dsimp only [classicalEquivStep] at h ⊢
    rw [h]
    exact le_max_left _ _
  work_le _ _ := le_rfl

/-- **Angluin's $L^*$ algorithm** (Angluin 1987): computes the minimal finite DFA recognizing a
regular language `L` from a `ClassicalMAT α L`, returning the automaton together with exact
query and computational work-step counts. -/
def lstarLearn [FinEnum α] (L : Language α) (hReg : L.IsRegular)
    (oracle : ClassicalMAT α L) : LearnResult α :=
  let hFin := hReg.finite_range_leftQuotient
  let hTerm := lstarIter_terminates L hFin oracle.memQuery oracle.memQuery_spec
    (classicalEquivStep oracle) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    monotone_const monotone_const monotone_const (classicalEquivStep_spec oracle)
  let steps := Nat.find hTerm
  match lstarIter oracle.memQuery (classicalEquivStep oracle) steps with
  | .done A m eq _ omc w => ⟨A, m, eq, omc, w⟩
  | .running _ _ _ _ _ _ _ _ _ _ =>
    ⟨⟨1, ⟨0, Nat.one_pos⟩, fun q _ => q, fun _ => false⟩, 0, 0, 0, 0⟩

/-- Correctness, minimality, and polynomial query/work complexity of Angluin's $L^*$
(`lstarLearn`). -/
theorem lstarLearn_spec [FinEnum α] (L : Language α) (hReg : L.IsRegular)
    (oracle : ClassicalMAT α L) :
    let res := lstarLearn L hReg oracle
    let n := res.automaton.numStates
    let m := res.maxCeLen
    let k := FinEnum.card α
    res.automaton.toDFA.accepts = L ∧
    DFAIsMinimal res.automaton.toDFA ∧
    n = Nat.card (Set.range L.leftQuotient) ∧
    res.equivQueries ≤ n ∧
    res.memQueries ≤ 2 * n * ((n * m + 2 * n + 1) * (k + 1) * n) ∧
    res.workSteps ≤
      2 * n * ((n * m + 2 * n + 1) * (k + 1) * n +
        (n * m + 2 * n + 1) * (n * m + 2 * n + 1) * (k + 1) * (n + 1) +
        (n * m + 2 * n + 1) * (k + 1) * (n * m + 2 * n + 2) * (n + 1) + 1) + n := by
  have hFin := hReg.finite_range_leftQuotient
  have hTerm := lstarIter_terminates L hFin oracle.memQuery oracle.memQuery_spec
    (classicalEquivStep oracle) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    monotone_const monotone_const monotone_const (classicalEquivStep_spec oracle)
  set steps := Nat.find hTerm
  have hDone := Nat.find_spec hTerm
  have hInv := lstarIter_inv L hFin oracle.memQuery oracle.memQuery_spec
    (classicalEquivStep oracle) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    monotone_const monotone_const monotone_const (classicalEquivStep_spec oracle) steps
  dsimp only [lstarLearn]
  cases hSt : lstarIter oracle.memQuery (classicalEquivStep oracle) steps with
  | running _ _ _ _ _ _ _ _ _ _ =>
    rw [hSt] at hDone; cases hDone
  | done A memQ eqQ mc omc work =>
    rw [hSt] at hInv
    obtain ⟨hAcc, hMin, hNum, hEqLe, hMcLe, hMemLe, hWorkLe⟩ := hInv
    have hmc_eq : mc ≤ omc := by simpa using hMcLe
    have hS_le : A.numStates * mc + 2 * A.numStates + 1 ≤
        A.numStates * omc + 2 * A.numStates + 1 := by
      have := Nat.mul_le_mul_left A.numStates hmc_eq; omega
    have hMemMono := iterMemCost_mono (k := FinEnum.card α) hS_le (le_refl A.numStates)
    have hWorkMono := iterWorkCost_mono (k := FinEnum.card α) hS_le (le_refl A.numStates)
    refine ⟨hAcc, hMin, hNum, hNum ▸ hEqLe, ?_, ?_⟩
    · rw [← hNum] at hMemLe
      simp only [Nat.mul_zero, Nat.add_zero] at hMemLe
      simpa [iterMemCost] using hMemLe.trans (Nat.mul_le_mul_left _ hMemMono)
    · rw [← hNum] at hWorkLe
      simp only [Nat.mul_one] at hWorkLe
      have h1 := Nat.mul_le_mul_left (2 * A.numStates) hWorkMono
      simpa [iterWorkCost, Nat.add_assoc] using hWorkLe.trans (Nat.add_le_add_right h1 A.numStates)

/-! ### Active learning of quasi-ordered automata (`thm:qo-automata-active-learning`) -/

/-- Upper bound polynomial on `(decideUpwardClosedM A).time` for `A.numStates ≤ n`. -/
private def decideTimeBound (k n : ℕ) : ℕ :=
  n + n ^ 2 * (n * k + 1) + (n ^ 2 + n ^ 4 * (k + 1)) + (n * k ^ 2 + 1) + (n * k + 1)

private lemma decideTimeBound_mono (k : ℕ) : Monotone (decideTimeBound k) := by
  intro a b hab
  unfold decideTimeBound
  have h2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  have h4 : a ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hab 4
  have h1 : a ^ 2 * (a * k + 1) ≤ b ^ 2 * (b * k + 1) :=
    Nat.mul_le_mul h2 (Nat.add_le_add_right (Nat.mul_le_mul_right k hab) 1)
  have h3 : a ^ 4 * (k + 1) ≤ b ^ 4 * (k + 1) := Nat.mul_le_mul_right _ h4
  have h5 : a * k ^ 2 ≤ b * k ^ 2 := Nat.mul_le_mul_right _ hab
  have h6 : a * k ≤ b * k := Nat.mul_le_mul_right _ hab
  omega

private def qoEquivStep [FinEnum α] [Preorder α] [DecidableLE α]
    (U : Language α) (oracle : QOMAT α U)
    (A : FinDFA α) (hMin : DFAIsMinimal A.toDFA) : EquivStepOut α :=
  let dec := decideUpwardClosedM A
  match dec.ret with
  | Sum.inl qo =>
    let res := oracle.equivQuery ⟨A, qo⟩ hMin
    { ce := res
      extraMem := 0
      usedEquiv := 1
      oracleCeLen := match res with | none => 0 | some w => w.length
      workSteps := dec.time + 1 }
  | Sum.inr (w, w') =>
    let b := oracle.memQuery w
    { ce := some (if b then w' else w)
      extraMem := 1
      usedEquiv := 0
      oracleCeLen := 0
      workSteps := dec.time + 1 }

private lemma qoEquivStep_ce_eq_classicalMAT [FinEnum α] [Preorder α] [DecidableLE α]
    (U : Language α) (hUp : IsUpperSet (Subword.ofList '' {w : List α | w ∈ U}))
    (oracle : QOMAT α U) (A : FinDFA α) (hMin : DFAIsMinimal A.toDFA) :
    (qoEquivStep U oracle A hMin).ce =
      (classicalMATOfQOMAT U hUp oracle).equivQuery A hMin := by
  dsimp only [qoEquivStep, classicalMATOfQOMAT]
  cases hDec : (decideUpwardClosedM A).ret with
  | inl qo => rfl
  | inr ww =>
    rcases ww with ⟨w, w'⟩
    dsimp only
    split_ifs <;> rfl

private lemma qoEquivStep_spec [FinEnum α] [Preorder α] [DecidableLE α]
    (U : Language α) (hUp : IsUpperSet (Subword.ofList '' {w : List α | w ∈ U}))
    (oracle : QOMAT α U) :
    EquivStepSpec U (qoEquivStep U oracle)
      (fun _ => 1)
      (fun n => n * n + n + 1)
      (fun n => decideTimeBound (FinEnum.card α) n + 1) where
  ce_none A hMin h := by
    rw [qoEquivStep_ce_eq_classicalMAT U hUp oracle A hMin] at h
    exact (classicalMATOfQOMAT U hUp oracle).equivQuery_none A hMin h
  ce_some A hMin t h := by
    rw [qoEquivStep_ce_eq_classicalMAT U hUp oracle A hMin] at h
    exact (classicalMATOfQOMAT U hUp oracle).equivQuery_some A hMin t h
  usedEquiv_le A hMin := by
    dsimp only [qoEquivStep]
    cases (decideUpwardClosedM A).ret <;> simp
  extraMem_le A hMin := by
    dsimp only [qoEquivStep]
    cases (decideUpwardClosedM A).ret <;> simp
  ce_len_le A hMin t h := by
    have hSpec := decideUpwardClosedM_spec A hMin.1
    dsimp only [qoEquivStep] at h ⊢
    cases hDec : (decideUpwardClosedM A).ret with
    | inl qo =>
      simp only [hDec] at h ⊢
      rw [h]
      exact le_max_left _ _
    | inr ww =>
      rcases ww with ⟨w, w'⟩
      simp only [hDec] at hSpec h ⊢
      obtain ⟨_, _, _, _, hwLen, hw'Len⟩ := hSpec
      cases hq : oracle.memQuery w <;> simp_all
  work_le A hMin := by
    have hTime := decideUpwardClosedM_time_le A
    dsimp only [qoEquivStep]
    cases (decideUpwardClosedM A).ret <;>
    exact Nat.add_le_add_right hTime 1

private def trivFinQOAutomaton [Preorder α] : FinQOAutomaton α :=
  let triv : FinDFA α := ⟨1, ⟨0, Nat.one_pos⟩, fun q _ => q, fun _ => false⟩
  { toFinDFA := triv
    order :=
      { leBool := fun _ _ => true
        leBool_refl := fun _ => rfl
        leBool_trans := fun _ _ _ _ _ => rfl
        step_mono_bool := fun _ _ _ _ _ _ => rfl
        le_step_bool := fun _ _ => rfl
        accept_upper_bool := fun _ _ _ h => h } }

private lemma ceSlack_mono : Monotone (fun n : ℕ => n * n + n + 1) := by
  intro a b hab
  dsimp only
  have := Nat.mul_le_mul hab hab
  omega

private lemma qoLStar_terminates [FinEnum α] [Preorder α] [DecidableLE α]
    (U : Language α) (hUp : IsUpperSet (Subword.ofList '' {w : List α | w ∈ U}))
    (oracle : QOMAT α U) :
    ∃ steps : ℕ, (lstarIter oracle.memQuery (qoEquivStep U oracle) steps).isDone = true :=
  lstarIter_terminates U (isRegular_of_isUpperSet_subword hUp).finite_range_leftQuotient
    oracle.memQuery oracle.memQuery_spec (qoEquivStep U oracle)
    (fun _ => 1) (fun n => n * n + n + 1) (fun n => decideTimeBound (FinEnum.card α) n + 1)
    monotone_const ceSlack_mono
    (fun _ _ hab => Nat.add_le_add_right (decideTimeBound_mono (FinEnum.card α) hab) 1)
    (qoEquivStep_spec U hUp oracle)

/-- **Theorem `thm:qo-automata-active-learning`** (`main.tex` lines 678–711): computable active
learning algorithm that learns the minimal quasi-ordered automaton recognizing an upwards-closed
language `U ⊆ (α*, ⪯*)` from a `QOMAT α U` by reducing to Angluin's $L^*$ via
`decideUpwardClosedM` and equipping the learned minimal DFA with its syntactic quasi-order. -/
def qoActiveLearn [FinEnum α] [Preorder α] [DecidableLE α]
    (U : Language α) (hUp : IsUpperSet (Subword.ofList '' {w : List α | w ∈ U}))
    (oracle : QOMAT α U) : QOLearnResult α :=
  let steps := Nat.find (qoLStar_terminates U hUp oracle)
  match lstarIter oracle.memQuery (qoEquivStep U oracle) steps with
  | .done A m eq _ omc w =>
    let dec := decideUpwardClosedM A
    match dec.ret with
    | Sum.inl qo => ⟨⟨A, qo⟩, m, eq, omc, w + dec.time⟩
    | Sum.inr _ => ⟨trivFinQOAutomaton, m, eq, omc, w + dec.time⟩
  | .running _ _ _ _ _ _ _ _ _ _ => ⟨trivFinQOAutomaton, 0, 0, 0, 0⟩

private lemma qoActiveLearn_eq_of_done [FinEnum α] [Preorder α] [DecidableLE α]
    (U : Language α) (hUp : IsUpperSet (Subword.ofList '' {w : List α | w ∈ U}))
    (oracle : QOMAT α U) {A : FinDFA α} {m eq mc omc w : ℕ} {qo : QOOrderOn A}
    (hSt : lstarIter oracle.memQuery (qoEquivStep U oracle)
      (Nat.find (qoLStar_terminates U hUp oracle)) = .done A m eq mc omc w)
    (hDec : (decideUpwardClosedM A).ret = Sum.inl qo) :
    qoActiveLearn U hUp oracle = ⟨⟨A, qo⟩, m, eq, omc, w + (decideUpwardClosedM A).time⟩ := by
  unfold qoActiveLearn
  dsimp only
  rw [hSt]
  dsimp only
  rw [hDec]

private lemma qoActiveLearn_done_witness [FinEnum α] [Preorder α] [DecidableLE α]
    (U : Language α) (hUp : IsUpperSet (Subword.ofList '' {w : List α | w ∈ U}))
    (oracle : QOMAT α U) :
    ∃ (A : FinDFA α) (qo : QOOrderOn A) (m eq mc omc w : ℕ),
      qoActiveLearn U hUp oracle = ⟨⟨A, qo⟩, m, eq, omc, w + (decideUpwardClosedM A).time⟩ ∧
      LStarInv U (Nat.card (Set.range U.leftQuotient)) oracle.memQuery
        (fun _ => 1) (fun n => n * n + n + 1) (fun n => decideTimeBound (FinEnum.card α) n + 1)
        (Nat.find (qoLStar_terminates U hUp oracle)) (.done A m eq mc omc w) ∧
      (∀ q₁ q₂ : Fin A.numStates,
        qo.leBool q₁ q₂ = true ↔
          ∀ u : List α, u ∈ A.toDFA.acceptsFrom q₁ → u ∈ A.toDFA.acceptsFrom q₂) := by
  have hTerm := qoLStar_terminates U hUp oracle
  set steps := Nat.find hTerm
  have hDone := Nat.find_spec hTerm
  have hInv := lstarIter_inv U (isRegular_of_isUpperSet_subword hUp).finite_range_leftQuotient
    oracle.memQuery oracle.memQuery_spec (qoEquivStep U oracle)
    (fun _ => 1) (fun n => n * n + n + 1) (fun n => decideTimeBound (FinEnum.card α) n + 1)
    monotone_const ceSlack_mono
    (fun _ _ hab => Nat.add_le_add_right (decideTimeBound_mono (FinEnum.card α) hab) 1)
    (qoEquivStep_spec U hUp oracle) steps
  cases hSt : lstarIter oracle.memQuery (qoEquivStep U oracle) steps with
  | running _ _ _ _ _ _ _ _ _ _ => rw [hSt] at hDone; cases hDone
  | done A m eq mc omc w =>
    rw [hSt] at hInv
    have hDecSpec := decideUpwardClosedM_spec A hInv.2.1.1
    cases hDec : (decideUpwardClosedM A).ret with
    | inl qo =>
      simp only [hDec] at hDecSpec
      exact ⟨A, qo, m, eq, mc, omc, w,
        qoActiveLearn_eq_of_done U hUp oracle hSt hDec, hInv, hDecSpec.1⟩
    | inr ww =>
      rcases ww with ⟨u, u'⟩
      simp only [hDec] at hDecSpec
      have hNotUp := hDecSpec.2.2.2.1
      rw [hInv.1] at hNotUp
      exact absurd hUp hNotUp

/-- Correctness, minimality, and syntactic quasi-order characterization of `qoActiveLearn`
(`thm:qo-automata-active-learning`, `main.tex` lines 678–711). -/
theorem qoActiveLearn_spec [FinEnum α] [Preorder α] [DecidableLE α]
    (U : Language α) (hUp : IsUpperSet (Subword.ofList '' {w : List α | w ∈ U}))
    (oracle : QOMAT α U) :
    let res := qoActiveLearn U hUp oracle
    res.automaton.toFinDFA.toDFA.accepts = U ∧
    DFAIsMinimal res.automaton.toFinDFA.toDFA ∧
    res.automaton.toFinDFA.numStates = Nat.card (Set.range U.leftQuotient) ∧
    (∀ q₁ q₂ : Fin res.automaton.toFinDFA.numStates,
      res.automaton.order.leBool q₁ q₂ = true ↔
        ∀ w : List α,
          w ∈ res.automaton.toFinDFA.toDFA.acceptsFrom q₁ →
          w ∈ res.automaton.toFinDFA.toDFA.acceptsFrom q₂) := by
  obtain ⟨A, qo, m, eq, mc, omc, w, hRes, hInv, hQO⟩ := qoActiveLearn_done_witness U hUp oracle
  dsimp only
  rw [hRes]
  exact ⟨hInv.1, hInv.2.1, hInv.2.2.1, hQO⟩

/-- Explicit polynomial query and computational step complexity of `qoActiveLearn`
(`thm:qo-automata-active-learning`, `main.tex` lines 680–683): total equivalence queries,
membership queries, and computational work steps are all bounded by explicit polynomials in the
size `n` of the learned minimal quasi-ordered automaton, the maximum length `m` of a
counterexample outputted by the oracle, and `FinEnum.card α`. -/
theorem qoActiveLearn_poly_complexity [FinEnum α] [Preorder α] [DecidableLE α]
    (U : Language α) (hUp : IsUpperSet (Subword.ofList '' {w : List α | w ∈ U}))
    (oracle : QOMAT α U) :
    let res := qoActiveLearn U hUp oracle
    let n := res.automaton.toFinDFA.numStates
    let m := res.maxCeLen
    let k := FinEnum.card α
    let ceCap := max m (n * n + n + 1)
    let sCap := n * ceCap + 2 * n + 1
    res.equivQueries ≤ n ∧
    res.memQueries ≤ 2 * n * (sCap * (k + 1) * n) + n ∧
    res.workSteps ≤
      2 * n * (sCap * (k + 1) * n + sCap * sCap * (k + 1) * (n + 1) +
        sCap * (k + 1) * (sCap + 1) * (n + 1) + 1) +
      (n + 1) * (n + n ^ 2 * (n * k + 1) + (n ^ 2 + n ^ 4 * (k + 1)) +
        (n * k ^ 2 + 1) + (n * k + 1)) + n := by
  obtain ⟨A, qo, m, eq, mc, omc, w, hRes, hInv, _⟩ := qoActiveLearn_done_witness U hUp oracle
  obtain ⟨_, _, hNum, hEqLe, hMcLe, hMemLe, hWorkLe⟩ := hInv
  dsimp only
  rw [hRes]
  dsimp only
  set n := A.numStates
  set k := FinEnum.card α
  set ceCap := max omc (n * n + n + 1)
  set sCap := n * ceCap + 2 * n + 1
  have hmc_le' : mc ≤ ceCap := by rw [← hNum] at hMcLe; exact hMcLe
  have hS_le : n * mc + 2 * n + 1 ≤ sCap := by
    have := Nat.mul_le_mul_left n hmc_le'; omega
  have hMemMono := iterMemCost_mono (k := k) hS_le (le_refl n)
  have hWorkMono := iterWorkCost_mono (k := k) hS_le (le_refl n)
  have hDecTime : (decideUpwardClosedM A).time ≤ decideTimeBound k n :=
    decideUpwardClosedM_time_le A
  refine ⟨by rw [← hNum] at hEqLe; exact hEqLe, ?_, ?_⟩
  · rw [← hNum] at hMemLe
    simp only [Nat.mul_one] at hMemLe
    have h1 := Nat.mul_le_mul_left (2 * n) hMemMono
    simpa [iterMemCost] using hMemLe.trans (Nat.add_le_add_right h1 n)
  · rw [← hNum] at hWorkLe
    dsimp only at hWorkLe
    have h1 := Nat.mul_le_mul_left (2 * n) hWorkMono
    have h2 : n * (decideTimeBound k n + 1) + decideTimeBound k n =
        (n + 1) * decideTimeBound k n + n := by ring
    have h3 : w + (decideUpwardClosedM A).time ≤
        2 * n * iterWorkCost sCap n k + ((n + 1) * decideTimeBound k n + n) := by omega
    simpa [iterWorkCost, decideTimeBound, Nat.add_assoc] using h3

end Papers.arxiv_2504_21429

end
