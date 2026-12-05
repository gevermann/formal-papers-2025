module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sérgio Queiroz de Medeiros, Fabio
   Mascarenhas, "Towards Automatic Error Recovery in Parsing Expression", arXiv:2507.03629,
   https://arxiv.org/abs/2507.03629, DOI: https://doi.org/10.1145/3264637.3264638. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03629.FirstFollow
import Mathlib.Tactic.Common

/-!
# Algorithm 1: Automatic Insertion of Labels and Recovery Expressions

This module formalizes Section 3 (`sec:algo`, `main.tex:451-630`) — specifically Algorithm 1
(`alg:annotate`, `main.tex:492-553`) — and the modified repetition recovery scheme of
Section 4.2 (`main.tex:870-882`) from *Towards Automatic Error Recovery in Parsing Expression
Grammars* (`arXiv:2507.03629`).

## Main definitions

* `matchLookahead`, `recoveryExpr`: concrete PEG realization of `flw` and `(!flw .)*`
  (`main.tex:426, 546`).
* `AnnotState`: label-allocation counter and recovery-expression map threaded by Algorithm 1.
* `addlab`: Algorithm 1 lines 36–39 (`main.tex:544-548`).
* `labexp`: Algorithm 1 lines 7–28 (`main.tex:505-530`).
* `annotate`, `annotateWithState`, `annotateSubsetWithState`: Algorithm 1 lines 1–5
  (`main.tex:495-501`).
* `modifiedStarExpr`: Section 4.2 repetition-recovery pattern `(!flw [p₁]^l)*`
  (`main.tex:870-882`).
* `IsLL1Expr`, `IsLL1Grammar`: strong LL(1) disjointness conditions justifying Algorithm 1
  (`main.tex:465-476`).

## Main results

* `eval_recoveryExpr`: every generated recovery expression `(!flw .)*` terminates and skips
  exactly until a synchronizing terminal in `flw` or end-of-input.
* `annotate_eraseInsertedLabels`: erasing labels inserted by Algorithm 1 recovers the original
  grammar rules.
* `annotate_recovery_inr_isSome`: every label inserted by Algorithm 1 is assigned a generated
  recovery expression `(!flw .)*`.
* `annotate_fullLanguage_subset`: on any unlabeled predicate-free PEG, Algorithm 1 never
  accepts strings outside the original language.
* `annotate_fullLanguage_eq_of_isLL1`, `evalRec_annotate_zero_errors_of_isLL1`: on any LL(1)
  PEG, Algorithm 1 preserves the exact recognized language and parses every valid input with
  zero errors logged under `EvalRec`.
* `eval_modifiedStar_of_head_mem`, `eval_modifiedStar_throws_of_fail_off_follow`: exact
  behavior of Section 4.2's `(!flw [p₁]^l)*` scheme.
* `isLL1Grammar_nonvacuity`: unconditional witness showing a recursive multi-nonterminal
  arithmetic PEG satisfies `IsLL1Grammar` and behaves faithfully on valid and erroneous inputs.
-/

public section

namespace Papers.arxiv_2507_03629

universe u v w w'

/-! ### Synchronization Expressions `matchLookahead` and `recoveryExpr` -/

/-- Extract the finite set of terminals present in a lookahead list `flw`. -/
@[expose] def syncTerminals {T : Type v} [DecidableEq T]
    (terms : List T) (flw : List (Lookahead T)) : Finset T :=
  (terms.filter (fun a ↦ decide (Lookahead.term a ∈ flw))).toFinset

/-- Membership characterization of `syncTerminals`. -/
theorem mem_syncTerminals_iff {T : Type v} [DecidableEq T]
    {terms : List T} (hT : ∀ a : T, a ∈ terms)
    (flw : List (Lookahead T)) (a : T) :
    a ∈ syncTerminals terms flw ↔ Lookahead.term a ∈ flw := by
  simp [syncTerminals, hT a]

/-- Parsing expression matching a lookahead list `flw`: matches any terminal `a` with
`.term a ∈ flw`, and also matches end-of-input `!.` when `.eof ∈ flw`. -/
@[expose] def matchLookahead {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (terms : List T) (flw : List (Lookahead T)) : ParsingExpr V T L :=
  let ts := terms.filter (fun a ↦ decide (Lookahead.term a ∈ flw))
  if Lookahead.eof ∈ flw then
    match ts with
    | [] => .notPred (.anyTerm terms)
    | _ :: _ => .choice (.matchAnyOf ts) (.notPred (.anyTerm terms))
  else
    .matchAnyOf ts

/-- Generated recovery expression `(!flw .)*` from Algorithm 1 line 38 (`main.tex:546`). -/
@[expose] def recoveryExpr {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (terms : List T) (flw : List (Lookahead T)) : ParsingExpr V T L :=
  .star (.seq (.notPred (matchLookahead terms flw)) (.anyTerm terms))

/-- `matchLookahead` succeeds on `[]` when `eof ∈ flw`. -/
theorem eval_matchLookahead_nil_of_eof {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (G : LabeledPEG V T L) (terms : List T) {flw : List (Lookahead T)}
    (heof : Lookahead.eof ∈ flw) :
    Eval G (matchLookahead terms flw) [] (.ok []) := by
  simp only [matchLookahead, heof, ↓reduceIte]
  split
  · exact .notPred_fail _ [] (eval_anyTerm_nil G terms)
  · exact .choice_fail _ _ [] (.ok []) (eval_matchAnyOf_nil G _)
      (.notPred_fail _ [] (eval_anyTerm_nil G terms))

/-- `matchLookahead` fails on `[]` when `eof ∉ flw`. -/
theorem eval_matchLookahead_nil_of_not_eof {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (G : LabeledPEG V T L) (terms : List T) {flw : List (Lookahead T)}
    (heof : Lookahead.eof ∉ flw) :
    Eval G (matchLookahead terms flw) [] .fail := by
  simp only [matchLookahead, heof, ↓reduceIte]
  exact eval_matchAnyOf_nil G _

/-- `matchLookahead` succeeds on `a :: rest` when `term a ∈ flw`. -/
theorem eval_matchLookahead_cons_of_mem {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (G : LabeledPEG V T L) {terms : List T} (hT : ∀ x : T, x ∈ terms)
    {flw : List (Lookahead T)} {a : T} (ha : Lookahead.term a ∈ flw) (rest : List T) :
    Eval G (matchLookahead terms flw) (a :: rest) (.ok rest) := by
  have hmem : a ∈ terms.filter (fun x ↦ decide (Lookahead.term x ∈ flw)) := by
    simp [hT a, ha]
  simp only [matchLookahead]
  split_ifs
  · generalize hts : terms.filter (fun x ↦ decide (Lookahead.term x ∈ flw)) = ts at hmem ⊢
    cases ts with
    | nil => cases hmem
    | cons b bs =>
      exact .choice_ok _ _ (a :: rest) rest (eval_matchAnyOf_cons_of_mem G hmem rest)
  · exact eval_matchAnyOf_cons_of_mem G hmem rest

/-- `matchLookahead` fails on `a :: rest` when `term a ∉ flw`. -/
theorem eval_matchLookahead_cons_of_notMem {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (G : LabeledPEG V T L) {terms : List T} (hT : ∀ x : T, x ∈ terms)
    {flw : List (Lookahead T)} {a : T} (ha : Lookahead.term a ∉ flw) (rest : List T) :
    Eval G (matchLookahead terms flw) (a :: rest) .fail := by
  have hnotmem : a ∉ terms.filter (fun x ↦ decide (Lookahead.term x ∈ flw)) := by
    simp [ha]
  simp only [matchLookahead]
  split_ifs
  · generalize hts : terms.filter (fun x ↦ decide (Lookahead.term x ∈ flw)) = ts at hnotmem ⊢
    cases ts with
    | nil => exact .notPred_ok _ (a :: rest) rest (eval_anyTerm_cons G hT a rest)
    | cons b bs =>
      exact .choice_fail _ _ (a :: rest) .fail
        (eval_matchAnyOf_cons_of_notMem G hnotmem rest)
        (.notPred_ok _ (a :: rest) rest (eval_anyTerm_cons G hT a rest))
  · exact eval_matchAnyOf_cons_of_notMem G hnotmem rest

/-- Every recovery expression `(!flw .)*` generated by Algorithm 1 (`main.tex:546`) always
terminates and skips input terminals until reaching a terminal in `flw` or end-of-input. -/
theorem eval_recoveryExpr {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (G : LabeledPEG V T L) {terms : List T} (hT : ∀ x : T, x ∈ terms)
    (flw : List (Lookahead T)) (s : List T) :
    Eval G (recoveryExpr terms flw) s (.ok (skipUntil (syncTerminals terms flw) s)) := by
  refine eval_recoveryStar G hT ?_ ?_ ?_ s
  · by_cases heof : Lookahead.eof ∈ flw
    · exact ⟨.ok [], eval_matchLookahead_nil_of_eof G terms heof⟩
    · exact ⟨.fail, eval_matchLookahead_nil_of_not_eof G terms heof⟩
  · intro a rest ha
    rw [mem_syncTerminals_iff hT] at ha
    exact ⟨rest, eval_matchLookahead_cons_of_mem G hT ha rest⟩
  · intro a rest ha
    rw [mem_syncTerminals_iff hT] at ha
    exact eval_matchLookahead_cons_of_notMem G hT ha rest

/-- Under `EvalRec`, every generated recovery expression `(!flw .)*` terminates with an empty
error log and returns `skipUntil (syncTerminals terms flw) s`. -/
theorem evalRec_recoveryExpr {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (G : LabeledPEG V T L) {terms : List T} (hT : ∀ x : T, x ∈ terms)
    (flw : List (Lookahead T)) (s : List T) :
    EvalRec G (recoveryExpr terms flw) s (.ok (skipUntil (syncTerminals terms flw) s)) [] :=
  evalRec_ok_of_eval (eval_recoveryExpr G hT flw s)

/-! ### Algorithm 1 (`alg:annotate`, `main.tex:492-553`) -/

/-- State threaded by Algorithm 1: next fresh label ID and recovery map `R'`. -/
@[ext]
structure AnnotState (V : Type u) (T : Type v) (L : Type w) : Type (max u v w) where
  /-- Next fresh natural-number label identifier. -/
  nextLabel : ℕ := 0
  /-- Recovery expression `R'(l)` associated with each freshly allocated label `l`. -/
  recMap : ℕ → Option (ParsingExpr V T (L ⊕ ℕ)) := fun _ ↦ none

/-- Algorithm 1's `addlab(p, flw)` (`main.tex:544-548`): allocates a fresh label `l`, assigns
`R'(l) ← (!flw .)*`, and returns `[p]^l`. -/
@[expose] def addlab {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (terms : List T) (p : ParsingExpr V T (L ⊕ ℕ)) (flw : List (Lookahead T))
    (st : AnnotState V T L) : ParsingExpr V T (L ⊕ ℕ) × AnnotState V T L :=
  let l := st.nextLabel
  let r := recoveryExpr terms flw
  let st' : AnnotState V T L := {
    nextLabel := l + 1
    recMap := fun k ↦ if k = l then some r else st.recMap k
  }
  (p.labeled (Sum.inr l), st')

/-- Algorithm 1's `labexp(p, seq, flw)` (`main.tex:505-530`): recursively inserts labels and
builds recovery expressions for the LL(1) parts of `p`. -/
@[expose] def labexp {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (terms : List T) (firstFn : V → List (Lookahead T)) :
    ParsingExpr V T L → Bool → List (Lookahead T) → AnnotState V T L →
    ParsingExpr V T (L ⊕ ℕ) × AnnotState V T L
  | .term a, seq, flw, st =>
      if seq then
        addlab terms (.term a) flw st
      else
        (.term a, st)
  | .nonTerm A, seq, flw, st =>
      if Lookahead.eps ∉ firstFn A ∧ seq then
        addlab terms (.nonTerm A) flw st
      else
        (.nonTerm A, st)
  | .seq p₁ p₂, seq, flw, st =>
      let (px, st₁) := labexp terms firstFn p₁ seq (calckList firstFn p₂ flw) st
      let seq₂ := seq || decide (Lookahead.eps ∉ firstExprList firstFn p₁)
      let (py, st₂) := labexp terms firstFn p₂ seq₂ flw st₁
      (.seq px py, st₂)
  | .choice p₁ p₂, seq, flw, st =>
      let (px, st₁) :=
        if listDisjoint (firstExprList firstFn p₁) (calckList firstFn p₂ flw) then
          labexp terms firstFn p₁ false flw st
        else
          (p₁.mapLabel Sum.inl, st)
      let (py, st₂) := labexp terms firstFn p₂ false flw st₁
      if seq ∧ Lookahead.eps ∉ firstExprList firstFn (.choice p₁ p₂) then
        addlab terms (.choice px py) flw st₂
      else
        (.choice px py, st₂)
  | .star p₁, _, flw, st =>
      if listDisjoint (firstExprList firstFn p₁) flw then
        let (px, st₁) := labexp terms firstFn p₁ false flw st
        (.star px, st₁)
      else
        (.star (p₁.mapLabel Sum.inl), st)
  | .eps, _, _, st => (.eps, st)
  | .notPred p₁, _, _, st => (.notPred (p₁.mapLabel Sum.inl), st)
  | .throw l, _, _, st => (.throw (Sum.inl l), st)

/-- Loop body of Algorithm 1's `annotate(G)` (`main.tex:497-499`), iterating over a list of
non-terminals `targets`. -/
@[expose] def annotateLoop {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    (terms : List T) (firstFn followFn : V → List (Lookahead T))
    (G : LabeledPEG V T L) :
    List V → (V → ParsingExpr V T (L ⊕ ℕ)) → AnnotState V T L →
    (V → ParsingExpr V T (L ⊕ ℕ)) × AnnotState V T L
  | [], rules', st => (rules', st)
  | A :: rest, rules', st =>
      let (rhs', st') := labexp terms firstFn (G.rules A) false (followFn A) st
      let rules'' : V → ParsingExpr V T (L ⊕ ℕ) := fun B ↦ if B = A then rhs' else rules' B
      annotateLoop terms firstFn followFn G rest rules'' st'

/-- Run Algorithm 1 on a specified subset of non-terminals `targets`, returning both the
annotated grammar `G'` and the final label-allocation state. -/
@[expose] def annotateSubsetWithState {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    (nonTerms : List V) (terms : List T) (targets : List V) (G : LabeledPEG V T L) :
    LabeledPEG V T (L ⊕ ℕ) × AnnotState V T L :=
  let firstFn := firstNTList nonTerms terms G
  let followFn := followNTList nonTerms terms G
  let initRules : V → ParsingExpr V T (L ⊕ ℕ) := fun A ↦ (G.rules A).mapLabel Sum.inl
  let (rules', stFinal) := annotateLoop terms firstFn followFn G targets initRules {}
  let G' : LabeledPEG V T (L ⊕ ℕ) := {
    rules := rules'
    recovery := fun l ↦ match l with
      | .inl l₀ => (G.recovery l₀).map (ParsingExpr.mapLabel Sum.inl)
      | .inr k => stFinal.recMap k
    start := G.start.mapLabel Sum.inl
  }
  (G', stFinal)

/-- Algorithm 1 (`alg:annotate`, `main.tex:495-501`) returning both the annotated grammar `G'`
and the final label-allocation state. -/
@[expose] def annotateWithState {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    (nonTerms : List V) (terms : List T) (G : LabeledPEG V T L) :
    LabeledPEG V T (L ⊕ ℕ) × AnnotState V T L :=
  annotateSubsetWithState nonTerms terms nonTerms G

/-- Algorithm 1 (`alg:annotate`, `main.tex:495-501`): automatically annotates every rule of `G`
with fresh labels and their generated recovery expressions `(!flw .)*`. -/
@[expose] def annotate {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    (nonTerms : List V) (terms : List T) (G : LabeledPEG V T L) :
    LabeledPEG V T (L ⊕ ℕ) :=
  (annotateWithState nonTerms terms G).1

/-- Section 4.2 modified repetition recovery pattern `(!flw [body]^l)*` (`main.tex:870-882`). -/
@[expose] def modifiedStarExpr {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (terms : List T) (flw : List (Lookahead T))
    (body : ParsingExpr V T (L ⊕ ℕ)) (l : ℕ) : ParsingExpr V T (L ⊕ ℕ) :=
  .star (.seq (.notPred (matchLookahead terms flw)) (body.labeled (Sum.inr l)))

/-- On an input whose leading lookahead belongs to `flw`, Section 4.2's `(!flw [body]^l)*`
exits cleanly without throwing `l` (`main.tex:874-882`). -/
theorem eval_modifiedStar_of_head_mem {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (G : LabeledPEG V T (L ⊕ ℕ)) {terms : List T} (hT : ∀ x : T, x ∈ terms)
    {flw : List (Lookahead T)} (body : ParsingExpr V T (L ⊕ ℕ)) (l : ℕ)
    {s : List T} (hs : headLookahead s ∈ flw) :
    Eval G (modifiedStarExpr terms flw body l) s (.ok s) := by
  cases s with
  | nil =>
    have hflw : Eval G (matchLookahead terms flw) [] (.ok []) :=
      eval_matchLookahead_nil_of_eof G terms hs
    exact .star_fail _ [] (.seq_fail _ _ [] (.notPred_ok _ [] [] hflw))
  | cons a rest =>
    have hflw : Eval G (matchLookahead terms flw) (a :: rest) (.ok rest) :=
      eval_matchLookahead_cons_of_mem G hT hs rest
    exact .star_fail _ (a :: rest) (.seq_fail _ _ (a :: rest) (.notPred_ok _ _ rest hflw))

/-- On an input whose leading lookahead is not in `flw`, if `body` fails, Section 4.2's
`(!flw [body]^l)*` throws label `l` instead of silently exiting the repetition
(`main.tex:877-882`). -/
theorem eval_modifiedStar_throws_of_fail_off_follow {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq T]
    (G : LabeledPEG V T (L ⊕ ℕ)) {terms : List T} (hT : ∀ x : T, x ∈ terms)
    {flw : List (Lookahead T)} {body : ParsingExpr V T (L ⊕ ℕ)} (l : ℕ)
    {s : List T} (hs : headLookahead s ∉ flw) (hfail : Eval G body s .fail) :
    Eval G (modifiedStarExpr terms flw body l) s (.err (Sum.inr l) s) := by
  have hnot : Eval G (.notPred (matchLookahead terms flw)) s (.ok s) := by
    cases s with
    | nil => exact .notPred_fail _ [] (eval_matchLookahead_nil_of_not_eof G terms hs)
    | cons a rest =>
      exact .notPred_fail _ (a :: rest) (eval_matchLookahead_cons_of_notMem G hT hs rest)
  exact .star_err _ s s (Sum.inr l)
    (.seq_ok _ _ s s (.err (Sum.inr l) s) hnot (eval_labeled_fail hfail))

/-! ### Structural Invariants of Algorithm 1 -/

private def StateStepInv {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (terms : List T) (st st' : AnnotState V T L) : Prop :=
  st.nextLabel ≤ st'.nextLabel ∧
  (∀ k < st.nextLabel, st'.recMap k = st.recMap k) ∧
  (∀ k, st.nextLabel ≤ k → k < st'.nextLabel →
    ∃ flw', st'.recMap k = some (recoveryExpr terms flw'))

private theorem stateStepInv_refl {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (terms : List T) (st : AnnotState V T L) : StateStepInv terms st st :=
  ⟨le_rfl, fun _ _ ↦ rfl, fun _ h₁ h₂ ↦ (Nat.not_lt.mpr h₁ h₂).elim⟩

private theorem stateStepInv_trans {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    {terms : List T} {st₁ st₂ st₃ : AnnotState V T L}
    (h₁₂ : StateStepInv terms st₁ st₂) (h₂₃ : StateStepInv terms st₂ st₃) :
    StateStepInv terms st₁ st₃ := by
  refine ⟨h₁₂.1.trans h₂₃.1, ?_, ?_⟩
  · intro k hk
    rw [h₂₃.2.1 k (lt_of_lt_of_le hk h₁₂.1), h₁₂.2.1 k hk]
  · intro k hge hlt
    by_cases hmid : k < st₂.nextLabel
    · rw [h₂₃.2.1 k hmid]
      exact h₁₂.2.2 k hge hmid
    · exact h₂₃.2.2 k (Nat.le_of_not_lt hmid) hlt

private theorem addlab_state_inv {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (terms : List T) (p : ParsingExpr V T (L ⊕ ℕ)) (flw : List (Lookahead T))
    (st : AnnotState V T L) :
    StateStepInv terms st (addlab terms p flw st).2 := by
  refine ⟨Nat.le_succ _, ?_, ?_⟩
  · intro k hk
    simp [addlab, Nat.ne_of_lt hk]
  · intro k hge hlt
    simp only [addlab] at hlt ⊢
    have hk : k = st.nextLabel := by omega
    subst hk
    exact ⟨flw, by simp⟩

private theorem labexp_state_inv {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (terms : List T) (firstFn : V → List (Lookahead T))
    (p : ParsingExpr V T L) :
    ∀ (seq : Bool) (flw : List (Lookahead T)) (st : AnnotState V T L),
      StateStepInv terms st (labexp terms firstFn p seq flw st).2 := by
  induction p with
  | eps | notPred _ | throw _ =>
    intro _ _ st
    exact stateStepInv_refl terms st
  | term a =>
    intro seq flw st
    simp only [labexp]
    split_ifs
    · exact addlab_state_inv terms (.term a) flw st
    · exact stateStepInv_refl terms st
  | nonTerm A =>
    intro seq flw st
    simp only [labexp]
    split_ifs
    · exact addlab_state_inv terms (.nonTerm A) flw st
    · exact stateStepInv_refl terms st
  | seq p₁ p₂ ih₁ ih₂ =>
    intro seq flw st
    simp only [labexp]
    exact stateStepInv_trans (ih₁ seq (calckList firstFn p₂ flw) st) (ih₂ _ flw _)
  | choice p₁ p₂ ih₁ ih₂ =>
    intro seq flw st
    simp only [labexp]
    by_cases hdisj : listDisjoint (firstExprList firstFn p₁) (calckList firstFn p₂ flw) = true
    · simp only [hdisj, ↓reduceIte]
      have h₁₂ := stateStepInv_trans (ih₁ false flw st) (ih₂ false flw _)
      split_ifs
      · exact stateStepInv_trans h₁₂ (addlab_state_inv terms _ flw _)
      · exact h₁₂
    · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
      have h₂ := ih₂ false flw st
      split_ifs
      · exact stateStepInv_trans h₂ (addlab_state_inv terms _ flw _)
      · exact h₂
  | star p₁ ih =>
    intro _ flw st
    simp only [labexp]
    split_ifs
    · exact ih false flw st
    · exact stateStepInv_refl terms st

private theorem annotateLoop_state_inv {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    (terms : List T) (firstFn followFn : V → List (Lookahead T))
    (G : LabeledPEG V T L) (targets : List V) :
    ∀ (rules' : V → ParsingExpr V T (L ⊕ ℕ)) (st : AnnotState V T L),
      StateStepInv terms st (annotateLoop terms firstFn followFn G targets rules' st).2 := by
  induction targets with
  | nil => intro _ st; exact stateStepInv_refl terms st
  | cons A rest ih =>
    intro rules' st
    simp only [annotateLoop]
    exact stateStepInv_trans (labexp_state_inv terms firstFn (G.rules A) false (followFn A) st)
      (ih _ _)

/-- Every label `k < stFinal.nextLabel` freshly inserted by Algorithm 1 receives a generated
recovery expression `(!flw' .)*` in the annotated grammar (`main.tex:544-548`). -/
theorem annotate_recovery_inr_isSome {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    (nonTerms : List V) (terms : List T) (G : LabeledPEG V T L)
    {k : ℕ} (hk : k < (annotateWithState nonTerms terms G).2.nextLabel) :
    ∃ flw' : List (Lookahead T),
      (annotate nonTerms terms G).recovery (Sum.inr k) = some (recoveryExpr terms flw') := by
  have hinv := annotateLoop_state_inv terms (firstNTList nonTerms terms G)
    (followNTList nonTerms terms G) G nonTerms (fun A ↦ (G.rules A).mapLabel Sum.inl) {}
  exact hinv.2.2 k (Nat.zero_le k) hk

private theorem labexp_ne_throw_inr {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (terms : List T) (firstFn : V → List (Lookahead T))
    (p : ParsingExpr V T L) (seq : Bool) (flw : List (Lookahead T))
    (st : AnnotState V T L) (k : ℕ) :
    (labexp terms firstFn p seq flw st).1 ≠ .throw (Sum.inr k) := by
  cases p with
  | eps | notPred _ | throw _ => intro h; simp [labexp] at h
  | term _ =>
    intro h; simp only [labexp] at h; split_ifs at h
    exact ParsingExpr.labeled_ne_throw _ _ _ h
  | nonTerm _ =>
    intro h; simp only [labexp] at h; split_ifs at h
    exact ParsingExpr.labeled_ne_throw _ _ _ h
  | seq _ _ => intro h; simp [labexp] at h
  | choice _ _ =>
    intro h; simp only [labexp] at h; split_ifs at h <;> exact ParsingExpr.labeled_ne_throw _ _ _ h
  | star _ => intro h; simp only [labexp] at h; split_ifs at h

/-- Erasing inserted (`Sum.inr`) labels from `labexp` recovers the original expression. -/
theorem labexp_eraseInsertedLabels {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (terms : List T) (firstFn : V → List (Lookahead T))
    (p : ParsingExpr V T L) :
    ∀ (seq : Bool) (flw : List (Lookahead T)) (st : AnnotState V T L),
      (labexp terms firstFn p seq flw st).1.eraseInsertedLabels = p := by
  induction p with
  | eps => intros; rfl
  | term a =>
    intro seq flw st
    simp only [labexp]
    split_ifs <;> rfl
  | nonTerm A =>
    intro seq flw st
    simp only [labexp]
    split_ifs <;> rfl
  | seq p₁ p₂ ih₁ ih₂ =>
    intro seq flw st
    simp only [labexp, ParsingExpr.eraseInsertedLabels_seq]
    rw [ih₁, ih₂]
  | choice p₁ p₂ ih₁ ih₂ =>
    intro seq flw st
    simp only [labexp]
    by_cases hdisj : listDisjoint (firstExprList firstFn p₁) (calckList firstFn p₂ flw) = true
    · simp only [hdisj, ↓reduceIte]
      have hne := labexp_ne_throw_inr terms firstFn p₂ false flw
        (labexp terms firstFn p₁ false flw st).2
      split_ifs
      · change ((ParsingExpr.choice _ _).labeled (Sum.inr _)).eraseInsertedLabels = _
        rw [ParsingExpr.eraseInsertedLabels_labeled_inr,
          ParsingExpr.eraseInsertedLabels_choice_of_ne hne, ih₁, ih₂]
      · rw [ParsingExpr.eraseInsertedLabels_choice_of_ne hne, ih₁, ih₂]
    · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
      have hne := labexp_ne_throw_inr terms firstFn p₂ false flw st
      split_ifs
      · change ((ParsingExpr.choice _ _).labeled (Sum.inr _)).eraseInsertedLabels = _
        rw [ParsingExpr.eraseInsertedLabels_labeled_inr,
          ParsingExpr.eraseInsertedLabels_choice_of_ne hne,
          ParsingExpr.eraseInsertedLabels_mapLabel_inl, ih₂]
      · rw [ParsingExpr.eraseInsertedLabels_choice_of_ne hne,
          ParsingExpr.eraseInsertedLabels_mapLabel_inl, ih₂]
  | star p₁ ih =>
    intro _ flw st
    simp only [labexp]
    split_ifs
    · rw [ParsingExpr.eraseInsertedLabels_star, ih]
    · rw [ParsingExpr.eraseInsertedLabels_star, ParsingExpr.eraseInsertedLabels_mapLabel_inl]
  | notPred p₁ =>
    intro _ _ _
    simp only [labexp]
    rw [ParsingExpr.eraseInsertedLabels_notPred, ParsingExpr.eraseInsertedLabels_mapLabel_inl]
  | throw l =>
    intro _ _ _
    rfl

private theorem annotateLoop_eraseInsertedLabels {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    (terms : List T) (firstFn followFn : V → List (Lookahead T))
    (G : LabeledPEG V T L) (targets : List V) :
    ∀ (rules' : V → ParsingExpr V T (L ⊕ ℕ)) (st : AnnotState V T L),
      (∀ B, (rules' B).eraseInsertedLabels = G.rules B) →
      ∀ B, ((annotateLoop terms firstFn followFn G targets rules' st).1 B).eraseInsertedLabels =
        G.rules B := by
  induction targets with
  | nil => intro _ _ h B; exact h B
  | cons A rest ih =>
    intro rules' st h B
    simp only [annotateLoop]
    refine ih _ _ (fun C ↦ ?_) B
    by_cases hCA : C = A
    · subst hCA
      simp only [↓reduceIte]
      exact labexp_eraseInsertedLabels terms firstFn (G.rules C) false (followFn C) st
    · simp only [hCA, ↓reduceIte]
      exact h C

/-- Erasing all labels inserted by Algorithm 1 from every production rule of `annotate G`
recovers the exact production rules of `G`. -/
theorem annotate_eraseInsertedLabels {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    (nonTerms : List V) (terms : List T) (G : LabeledPEG V T L) (A : V) :
    ((annotate nonTerms terms G).rules A).eraseInsertedLabels = G.rules A :=
  annotateLoop_eraseInsertedLabels terms (firstNTList nonTerms terms G)
    (followNTList nonTerms terms G) G nonTerms (fun B ↦ (G.rules B).mapLabel Sum.inl) {}
    (fun B ↦ ParsingExpr.eraseInsertedLabels_mapLabel_inl (G.rules B)) A

/-! ### Characterization of Algorithm 1 Output and Sublanguage Theorem -/

/-- Structural relation stating that `p'` is a valid `labexp`-annotation of `p` with parameter
`seq` (decoupling semantic proofs from label-counter threading). -/
def IsLabExpRel {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) : ParsingExpr V T L → Bool → ParsingExpr V T (L ⊕ ℕ) → Prop
  | .eps, _, p' => p' = .eps
  | .term a, false, p' => p' = .term a
  | .term a, true, p' => ∃ l : ℕ, p' = (ParsingExpr.term a).labeled (Sum.inr l)
  | .nonTerm A, false, p' => p' = .nonTerm A
  | .nonTerm A, true, p' =>
      p' = .nonTerm A ∨
        (Lookahead.eps ∉ first G (.nonTerm A) ∧
          ∃ l : ℕ, p' = (ParsingExpr.nonTerm A).labeled (Sum.inr l))
  | .seq p₁ p₂, seq, p' =>
      ∃ px py, ∃ seq₂ : Bool, p' = .seq px py ∧ IsLabExpRel G p₁ seq px ∧
        (seq₂ = true ↔ seq = true ∨ Lookahead.eps ∉ first G p₁) ∧
        IsLabExpRel G p₂ seq₂ py
  | .choice p₁ p₂, seq, p' =>
      ∃ px py,
        (px = p₁.mapLabel Sum.inl ∨ IsLabExpRel G p₁ false px) ∧
        IsLabExpRel G p₂ false py ∧
        (p' = .choice px py ∨
          (seq = true ∧ Lookahead.eps ∉ first G (.choice p₁ p₂) ∧
            ∃ l : ℕ, p' = (ParsingExpr.choice px py).labeled (Sum.inr l)))
  | .star p₁, _, p' =>
      p' = .star (p₁.mapLabel Sum.inl) ∨ ∃ px, p' = .star px ∧ IsLabExpRel G p₁ false px
  | .notPred p₁, _, p' => p' = .notPred (p₁.mapLabel Sum.inl)
  | .throw l, _, p' => p' = .throw (Sum.inl l)

/-- Every expression produced by `labexp` satisfies `IsLabExpRel`. -/
theorem isLabExpRel_labexp {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    {nonTerms : List V} (hV : ∀ A : V, A ∈ nonTerms)
    {terms : List T} (hT : ∀ a : T, a ∈ terms)
    (G : LabeledPEG V T L) (p : ParsingExpr V T L) :
    ∀ (seq : Bool) (flw : List (Lookahead T)) (st : AnnotState V T L),
      IsLabExpRel G p seq (labexp terms (firstNTList nonTerms terms G) p seq flw st).1 := by
  induction p with
  | eps => intro _ _ _; rfl
  | notPred _ => intro _ _ _; rfl
  | throw _ => intro _ _ _; rfl
  | term a =>
    intro seq flw st
    cases seq
    · rfl
    · exact ⟨st.nextLabel, rfl⟩
  | nonTerm A =>
    intro seq flw st
    cases seq with
    | false => simp [labexp, IsLabExpRel]
    | true =>
      simp only [labexp, IsLabExpRel, and_true]
      by_cases hne : Lookahead.eps ∉ firstNTList nonTerms terms G A
      · simp only [hne]
        right
        refine ⟨?_, st.nextLabel, rfl⟩
        rw [← setOf_firstExprList_eq_first hV hT G (.nonTerm A)]
        simpa [firstExprList_nonTerm] using hne
      · simp [hne]
  | seq p₁ p₂ ih₁ ih₂ =>
    intro seq flw st
    simp only [labexp, IsLabExpRel]
    refine ⟨_, _, _, rfl, ih₁ seq _ st, ?_, ih₂ _ flw _⟩
    have hf := setOf_firstExprList_eq_first hV hT G p₁
    rw [← hf]
    simp [Bool.or_eq_true]
  | choice p₁ p₂ ih₁ ih₂ =>
    intro seq flw st
    simp only [labexp, IsLabExpRel]
    by_cases hdisj :
        listDisjoint (firstExprList (firstNTList nonTerms terms G) p₁)
          (calckList (firstNTList nonTerms terms G) p₂ flw) = true
    · simp only [hdisj, ↓reduceIte]
      let st₁ := (labexp terms (firstNTList nonTerms terms G) p₁ false flw st).2
      refine ⟨(labexp terms (firstNTList nonTerms terms G) p₁ false flw st).1,
        (labexp terms (firstNTList nonTerms terms G) p₂ false flw st₁).1,
        Or.inr (ih₁ false flw st), ih₂ false flw st₁, ?_⟩
      split_ifs with h
      · obtain ⟨rfl, hne⟩ := h
        right
        refine ⟨rfl, ?_, _, rfl⟩
        rw [← setOf_firstExprList_eq_first hV hT G (.choice p₁ p₂)]
        simpa using hne
      · exact Or.inl rfl
    · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
      refine ⟨p₁.mapLabel Sum.inl,
        (labexp terms (firstNTList nonTerms terms G) p₂ false flw st).1,
        Or.inl rfl, ih₂ false flw st, ?_⟩
      split_ifs with h
      · obtain ⟨rfl, hne⟩ := h
        right
        refine ⟨rfl, ?_, _, rfl⟩
        rw [← setOf_firstExprList_eq_first hV hT G (.choice p₁ p₂)]
        simpa using hne
      · exact Or.inl rfl
  | star p₁ ih =>
    intro _ flw st
    simp only [labexp, IsLabExpRel]
    split_ifs
    · exact Or.inr ⟨_, rfl, ih false flw st⟩
    · exact Or.inl rfl

private theorem annotateLoop_isLabExpRel {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    {nonTerms : List V} (hV : ∀ A : V, A ∈ nonTerms)
    {terms : List T} (hT : ∀ a : T, a ∈ terms)
    (G : LabeledPEG V T L) (targets : List V) :
    ∀ (rules' : V → ParsingExpr V T (L ⊕ ℕ)) (st : AnnotState V T L) (B : V),
      (B ∈ targets ∨ IsLabExpRel G (G.rules B) false (rules' B)) →
      IsLabExpRel G (G.rules B) false
        ((annotateLoop terms (firstNTList nonTerms terms G)
          (followNTList nonTerms terms G) G targets rules' st).1 B) := by
  induction targets with
  | nil =>
    intro _ _ B h
    exact h.resolve_left (List.not_mem_nil)
  | cons A rest ih =>
    intro rules' st B h
    simp only [annotateLoop]
    refine ih _ _ B ?_
    rcases h with hmem | hrel
    · rw [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · right
        simp only [↓reduceIte]
        exact isLabExpRel_labexp hV hT G (G.rules B) false _ st
      · exact Or.inl hrest
    · right
      by_cases hBA : B = A
      · subst hBA
        simp only [↓reduceIte]
        exact isLabExpRel_labexp hV hT G (G.rules B) false _ st
      · simp only [hBA, ↓reduceIte]
        exact hrel

/-- Every production rule of `annotate nonTerms terms G` satisfies `IsLabExpRel` with
`seq = false`. -/
theorem isLabExpRel_annotate_rules {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    {nonTerms : List V} (hV : ∀ A : V, A ∈ nonTerms)
    {terms : List T} (hT : ∀ a : T, a ∈ terms)
    (G : LabeledPEG V T L) (A : V) :
    IsLabExpRel G (G.rules A) false ((annotate nonTerms terms G).rules A) :=
  annotateLoop_isLabExpRel hV hT G nonTerms (fun B ↦ (G.rules B).mapLabel Sum.inl) {} A
    (Or.inl (hV A))

/-- Map labels inside a `ParseOutcome`. -/
@[expose] def ParseOutcome.mapLabel {T : Type v} {L : Type w} {L' : Type w'}
    (f : L → L') : ParseOutcome T L → ParseOutcome T L'
  | .ok s => .ok s
  | .fail => .fail
  | .err l pos => .err (f l) pos

private theorem isPredicateFree_of_isLabExpRel {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} :
    ∀ {seq : Bool} {p' : ParsingExpr V T (L ⊕ ℕ)},
      IsLabExpRel G p seq p' → p.IsPredicateFree → p'.IsPredicateFree := by
  induction p with
  | eps =>
    intro _ _ hrel _
    rw [IsLabExpRel] at hrel; subst hrel; trivial
  | term a =>
    intro seq p' hrel _
    cases seq
    · rw [IsLabExpRel] at hrel; subst hrel; trivial
    · rcases hrel with ⟨l, rfl⟩; exact ⟨trivial, trivial⟩
  | nonTerm A =>
    intro seq p' hrel _
    cases seq
    · rw [IsLabExpRel] at hrel; subst hrel; trivial
    · rcases hrel with rfl | ⟨_, l, rfl⟩
      · trivial
      · exact ⟨trivial, trivial⟩
  | seq p₁ p₂ ih₁ ih₂ =>
    intro seq p' hrel hpf
    rcases hrel with ⟨px, py, _, rfl, h₁, _, h₂⟩
    exact ⟨ih₁ h₁ hpf.1, ih₂ h₂ hpf.2⟩
  | choice p₁ p₂ ih₁ ih₂ =>
    intro seq p' hrel hpf
    rcases hrel with ⟨px, py, hpx, hpy, rfl | ⟨_, _, l, rfl⟩⟩
    · refine ⟨?_, ih₂ hpy hpf.2⟩
      rcases hpx with rfl | hrel₁
      · exact ParsingExpr.isPredicateFree_mapLabel _ hpf.1
      · exact ih₁ hrel₁ hpf.1
    · refine ⟨⟨?_, ih₂ hpy hpf.2⟩, trivial⟩
      rcases hpx with rfl | hrel₁
      · exact ParsingExpr.isPredicateFree_mapLabel _ hpf.1
      · exact ih₁ hrel₁ hpf.1
  | star p₁ ih =>
    intro seq p' hrel hpf
    rcases hrel with rfl | ⟨px, rfl, hrel₁⟩
    · exact ParsingExpr.isPredicateFree_mapLabel _ hpf
    · change px.IsPredicateFree
      exact ih hrel₁ hpf
  | notPred _ =>
    intro _ _ _ hpf
    exact False.elim hpf
  | throw _ =>
    intro _ _ hrel _
    rw [IsLabExpRel] at hrel; subst hrel; trivial

/-- Reverse soundness (monotonicity) for any predicate-free grammar `G` and any label-annotated
grammar `G'` whose rules erase to `G`: non-error outcomes (`ok` and `fail`) of `G'` lift back
to identical outcomes of `G` on `eraseInsertedLabels`. -/
theorem eval_eraseInsertedLabels_of_eval {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {G' : LabeledPEG V T (L ⊕ ℕ)}
    (hrules : ∀ A : V, (G'.rules A).eraseInsertedLabels = G.rules A)
    (hpfG' : ∀ A : V, (G'.rules A).IsPredicateFree)
    {p' : ParsingExpr V T (L ⊕ ℕ)} (hpf : p'.IsPredicateFree)
    {s : List T} {res : ParseOutcome T (L ⊕ ℕ)} (h : Eval G' p' s res) :
    (∀ s', res = .ok s' → Eval G p'.eraseInsertedLabels s (.ok s')) ∧
    (res = .fail → Eval G p'.eraseInsertedLabels s .fail) := by
  induction h with
  | eps s =>
    exact ⟨fun s' h' ↦ by cases h'; exact .eps s, fun h' ↦ (nomatch h')⟩
  | term_ok a rest =>
    exact ⟨fun s' h' ↦ by cases h'; exact .term_ok a rest, fun h' ↦ (nomatch h')⟩
  | term_fail_nil a =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun _ ↦ .term_fail_nil a⟩
  | term_fail_ne a b rest hne =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun _ ↦ .term_fail_ne a b rest hne⟩
  | nonTerm A s res _ ih =>
    have h' := ih (hpfG' A)
    rw [hrules A] at h'
    exact ⟨fun s' hs ↦ .nonTerm A s (.ok s') (h'.1 s' hs),
      fun hf ↦ .nonTerm A s .fail (h'.2 hf)⟩
  | seq_ok p₁ p₂ s s₁ res _ _ ih₁ ih₂ =>
    have h₁ := (ih₁ hpf.1).1 s₁ rfl
    have h₂ := ih₂ hpf.2
    exact ⟨fun s' hs ↦ .seq_ok _ _ s s₁ (.ok s') h₁ (h₂.1 s' hs),
      fun hf ↦ .seq_ok _ _ s s₁ .fail h₁ (h₂.2 hf)⟩
  | seq_fail p₁ p₂ s _ ih =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun _ ↦ .seq_fail _ _ s ((ih hpf.1).2 rfl)⟩
  | seq_err =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun h' ↦ (nomatch h')⟩
  | choice_ok p₁ p₂ s s' _ ih =>
    have h₁ := (ih hpf.1).1 s' rfl
    refine ⟨fun s'' hs ↦ ?_, fun h' ↦ (nomatch h')⟩
    cases hs
    cases p₂ with
    | throw l =>
      cases l with
      | inl l₀ => exact .choice_ok _ _ s s' h₁
      | inr k => exact h₁
    | eps | term _ | nonTerm _ | seq _ _ | choice _ _ | star _ | notPred _ =>
      exact .choice_ok _ _ s s' h₁
  | choice_fail p₁ p₂ s res _ h₂ ih₁ ih₂ =>
    have h₁ := (ih₁ hpf.1).2 rfl
    have h₂' := ih₂ hpf.2
    cases p₂ with
    | throw l =>
      cases l with
      | inl l₀ =>
        cases h₂
        exact ⟨fun _ h' ↦ (nomatch h'), fun h' ↦ (nomatch h')⟩
      | inr k =>
        cases h₂
        exact ⟨fun _ h' ↦ (nomatch h'), fun h' ↦ (nomatch h')⟩
    | eps | term _ | nonTerm _ | seq _ _ | choice _ _ | star _ | notPred _ =>
      exact ⟨fun s' hs ↦ .choice_fail _ _ s (.ok s') h₁ (h₂'.1 s' hs),
        fun hf ↦ .choice_fail _ _ s .fail h₁ (h₂'.2 hf)⟩
  | choice_err =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun h' ↦ (nomatch h')⟩
  | star_ok p s s₁ res _ _ ih₁ ih₂ =>
    have h₁ := (ih₁ hpf).1 s₁ rfl
    have h₂ := ih₂ hpf
    exact ⟨fun s' hs ↦ .star_ok _ s s₁ (.ok s') h₁ (h₂.1 s' hs),
      fun hf ↦ .star_ok _ s s₁ .fail h₁ (h₂.2 hf)⟩
  | star_fail p s _ ih =>
    exact ⟨fun s' hs ↦ by cases hs; exact .star_fail _ s ((ih hpf).2 rfl),
      fun h' ↦ (nomatch h')⟩
  | star_err =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun h' ↦ (nomatch h')⟩
  | notPred_ok | notPred_fail | notPred_err => exact False.elim hpf
  | throw =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun h' ↦ (nomatch h')⟩

/-- Sublanguage monotonicity (`main.tex:737-739`): for any predicate-free PEG `G`, Algorithm 1
never accepts strings outside `G.fullLanguage` (annotation can only turn failures into errors,
never into successes). -/
theorem annotate_fullLanguage_subset {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    {nonTerms : List V} (hV : ∀ A : V, A ∈ nonTerms)
    {terms : List T} (hT : ∀ a : T, a ∈ terms)
    (G : LabeledPEG V T L) (hpf : G.IsPredicateFree) :
    (annotate nonTerms terms G).fullLanguage ≤ G.fullLanguage := by
  rw [LabeledPEG.isPredicateFree_iff] at hpf
  rw [LabeledPEG.fullLanguage_le_iff]
  intro w hw
  have hpfG' : ∀ A : V, ((annotate nonTerms terms G).rules A).IsPredicateFree :=
    fun A ↦ isPredicateFree_of_isLabExpRel (isLabExpRel_annotate_rules hV hT G A) (hpf.1 A)
  have hpfStart : ((annotate nonTerms terms G).start).IsPredicateFree :=
    ParsingExpr.isPredicateFree_mapLabel _ hpf.2
  have hres := (eval_eraseInsertedLabels_of_eval (annotate_eraseInsertedLabels nonTerms terms G)
    hpfG' hpfStart hw).1 [] rfl
  simpa [annotate, annotateWithState, annotateSubsetWithState,
    ParsingExpr.eraseInsertedLabels_mapLabel_inl] using hres

/-- Sublanguage monotonicity for prefix languages of predicate-free PEGs. -/
theorem annotate_prefixLanguage_subset {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    {nonTerms : List V} (hV : ∀ A : V, A ∈ nonTerms)
    {terms : List T} (hT : ∀ a : T, a ∈ terms)
    (G : LabeledPEG V T L) (hpf : G.IsPredicateFree) :
    (annotate nonTerms terms G).prefixLanguage ≤ G.prefixLanguage := by
  rw [LabeledPEG.isPredicateFree_iff] at hpf
  rw [LabeledPEG.prefixLanguage_le_iff]
  intro w s' hw'
  have hpfG' : ∀ A : V, ((annotate nonTerms terms G).rules A).IsPredicateFree :=
    fun A ↦ isPredicateFree_of_isLabExpRel (isLabExpRel_annotate_rules hV hT G A) (hpf.1 A)
  have hpfStart : ((annotate nonTerms terms G).start).IsPredicateFree :=
    ParsingExpr.isPredicateFree_mapLabel _ hpf.2
  have hres := (eval_eraseInsertedLabels_of_eval (annotate_eraseInsertedLabels nonTerms terms G)
    hpfG' hpfStart hw').1 s' rfl
  refine ⟨s', ?_⟩
  simpa [annotate, annotateWithState, annotateSubsetWithState,
    ParsingExpr.eraseInsertedLabels_mapLabel_inl] using hres

/-! ### Disjoint-Head Non-Throwing Lemma & LL(1) Language Preservation -/

/-- Strong LL(1) disjointness condition for an expression `p` in context follow set `flw`
(`main.tex:465-476, 516, 525`). -/
def IsLL1Expr {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) : ParsingExpr V T L → Set (Lookahead T) → Prop
  | .eps, _ => True
  | .term _, _ => True
  | .nonTerm _, _ => True
  | .seq p₁ p₂, flw => IsLL1Expr G p₁ (calck G p₂ flw) ∧ IsLL1Expr G p₂ flw
  | .choice p₁ p₂, flw =>
      Disjoint (first G p₁) (calck G p₂ flw) ∧ IsLL1Expr G p₁ flw ∧ IsLL1Expr G p₂ flw
  | .star p₁, flw =>
      Disjoint (first G p₁) flw ∧ IsLL1Expr G p₁ (calck G (.star p₁) flw)
  | .notPred _, _ => False
  | .throw _, _ => False

/-- An LL(1) PEG (`main.tex:465-476`): `G.start` is LL(1) in context `{eof}` and every
production `G.rules A` is LL(1) in context `FOLLOW(A)`. -/
def IsLL1Grammar {V : Type u} {T : Type v} {L : Type w} (G : LabeledPEG V T L) : Prop :=
  IsLL1Expr G G.start {.eof} ∧ ∀ A : V, IsLL1Expr G (G.rules A) (followNT G A)

/-- Characterization of `IsLL1Grammar`. -/
theorem isLL1Grammar_iff {V : Type u} {T : Type v} {L : Type w} (G : LabeledPEG V T L) :
    IsLL1Grammar G ↔
      IsLL1Expr G G.start {.eof} ∧ ∀ A : V, IsLL1Expr G (G.rules A) (followNT G A) :=
  Iff.rfl

/-- `ε` is always LL(1). -/
theorem isLL1Expr_eps {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (flw : Set (Lookahead T)) : IsLL1Expr G .eps flw :=
  trivial

/-- Any terminal `a` is LL(1). -/
theorem isLL1Expr_term {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (a : T) (flw : Set (Lookahead T)) : IsLL1Expr G (.term a) flw :=
  trivial

/-- Any non-terminal reference `A` is LL(1). -/
theorem isLL1Expr_nonTerm {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (A : V) (flw : Set (Lookahead T)) : IsLL1Expr G (.nonTerm A) flw :=
  trivial

/-- Concatenation `p₁ p₂` is LL(1) when `p₁` is LL(1) in `calck(p₂, flw)` and `p₂` is LL(1) in
`flw`. -/
theorem isLL1Expr_seq {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p₁ p₂ : ParsingExpr V T L} {flw : Set (Lookahead T)}
    (h₁ : IsLL1Expr G p₁ (calck G p₂ flw)) (h₂ : IsLL1Expr G p₂ flw) :
    IsLL1Expr G (.seq p₁ p₂) flw :=
  ⟨h₁, h₂⟩

/-- Choice `p₁ / p₂` is LL(1) when `FIRST(p₁)` and `calck(p₂, flw)` are disjoint and both
branches are LL(1). -/
theorem isLL1Expr_choice {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p₁ p₂ : ParsingExpr V T L} {flw : Set (Lookahead T)}
    (hd : Disjoint (first G p₁) (calck G p₂ flw))
    (h₁ : IsLL1Expr G p₁ flw) (h₂ : IsLL1Expr G p₂ flw) :
    IsLL1Expr G (.choice p₁ p₂) flw :=
  ⟨hd, h₁, h₂⟩

/-- Repetition `p₁*` is LL(1) when `FIRST(p₁)` is disjoint from `flw` and `p₁` is LL(1) in
`calck(p₁*, flw)`. -/
theorem isLL1Expr_star {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p₁ : ParsingExpr V T L} {flw : Set (Lookahead T)}
    (hd : Disjoint (first G p₁) flw) (h₁ : IsLL1Expr G p₁ (calck G (.star p₁) flw)) :
    IsLL1Expr G (.star p₁) flw :=
  ⟨hd, h₁⟩

/-- Every LL(1) expression is unlabeled and predicate-free. -/
theorem isLL1Expr_unlabeled_and_predicateFree {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {flw : Set (Lookahead T)}
    (h : IsLL1Expr G p flw) : p.IsUnlabeled ∧ p.IsPredicateFree := by
  induction p generalizing flw with
  | eps | term _ | nonTerm _ => exact ⟨trivial, trivial⟩
  | notPred _ | throw _ => exact False.elim h
  | seq _ _ ih₁ ih₂ =>
    exact ⟨⟨(ih₁ h.1).1, (ih₂ h.2).1⟩, ⟨(ih₁ h.1).2, (ih₂ h.2).2⟩⟩
  | choice _ _ ih₁ ih₂ =>
    exact ⟨⟨(ih₁ h.2.1).1, (ih₂ h.2.2).1⟩, ⟨(ih₁ h.2.1).2, (ih₂ h.2.2).2⟩⟩
  | star _ ih => exact ih h.2

/-- Every LL(1) grammar is unlabeled and predicate-free. -/
theorem isLL1Grammar_unlabeled_and_predicateFree {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} (h : IsLL1Grammar G) :
    G.IsUnlabeled ∧ G.IsPredicateFree := by
  rw [LabeledPEG.isUnlabeled_iff, LabeledPEG.isPredicateFree_iff]
  exact ⟨⟨fun A ↦ (isLL1Expr_unlabeled_and_predicateFree (h.2 A)).1,
      (isLL1Expr_unlabeled_and_predicateFree h.1).1⟩,
   ⟨fun A ↦ (isLL1Expr_unlabeled_and_predicateFree (h.2 A)).2,
      (isLL1Expr_unlabeled_and_predicateFree h.1).2⟩⟩

/-- **Disjoint-Head Non-Throwing Lemma**: for any unlabeled, predicate-free PEG `G` and any
annotated grammar `G'` whose rules satisfy `IsLabExpRel G (G.rules A) false (G'.rules A)`,
evaluating either `p.mapLabel Sum.inl` or any `IsLabExpRel G p false p'` on an input `s` whose
leading terminal (if any) is outside `FIRST(p)` never throws a label and produces the exact
same result as `p` in `G`. -/
theorem eval_annotated_of_head_notMem_first {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {G' : LabeledPEG V T (L ⊕ ℕ)}
    (hUnlab : ∀ A : V, (G.rules A).IsUnlabeled)
    (hPF : ∀ A : V, (G.rules A).IsPredicateFree)
    (hRules : ∀ A : V, IsLabExpRel G (G.rules A) false (G'.rules A))
    {p : ParsingExpr V T L} {s : List T} {res : ParseOutcome T L}
    (hpU : p.IsUnlabeled) (hpPF : p.IsPredicateFree)
    (hhead : ∀ a rest, s = a :: rest → Lookahead.term a ∉ first G p)
    (heval : Eval G p s res) :
    Eval G' (p.mapLabel Sum.inl) s (res.mapLabel Sum.inl) ∧
    ∀ p', IsLabExpRel G p false p' → Eval G' p' s (res.mapLabel Sum.inl) := by
  induction heval with
  | eps s =>
    refine ⟨.eps s, fun p' hrel ↦ ?_⟩
    rw [IsLabExpRel] at hrel; subst hrel; exact .eps s
  | term_ok a rest =>
    exact absurd (by simp : Lookahead.term a ∈ first G (.term a)) (hhead a rest rfl)
  | term_fail_nil a =>
    refine ⟨.term_fail_nil a, fun p' hrel ↦ ?_⟩
    rw [IsLabExpRel] at hrel; subst hrel; exact .term_fail_nil a
  | term_fail_ne a b rest hne =>
    refine ⟨.term_fail_ne a b rest hne, fun p' hrel ↦ ?_⟩
    rw [IsLabExpRel] at hrel; subst hrel; exact .term_fail_ne a b rest hne
  | nonTerm A s res _ ih =>
    rw [first_nonTerm G A] at hhead
    have hres := (ih (hUnlab A) (hPF A) hhead).2 (G'.rules A) (hRules A)
    refine ⟨.nonTerm A s _ hres, fun p' hrel ↦ ?_⟩
    rw [IsLabExpRel] at hrel; subst hrel; exact .nonTerm A s _ hres
  | seq_ok p₁ p₂ s s₁ res h₁ h₂ ih₁ ih₂ =>
    have hhead₁ : ∀ a rest, s = a :: rest → Lookahead.term a ∉ first G p₁ :=
      fun a rest hcons ha ↦ hhead a rest hcons (term_mem_first_seq_of_left G ha)
    have hs₁_eq : s₁ = s := by
      cases s with
      | nil => exact List.suffix_nil.mp (eval_ok_isSuffix h₁)
      | cons a rest =>
        by_contra hne
        exact hhead₁ a rest rfl (eval_ok_strict_suffix_imp_term_mem_first h₁ hne)
    have heps₁ : Lookahead.eps ∈ first G p₁ :=
      eval_ok_same_imp_eps_mem_first (hs₁_eq ▸ h₁)
    have hhead₂ : ∀ a rest, s₁ = a :: rest → Lookahead.term a ∉ first G p₂ := by
      intro a rest hcons ha
      exact hhead a rest (hs₁_eq ▸ hcons) (first_right_subset_first_seq G heps₁ ha)
    have h₁' := ih₁ hpU.1 hpPF.1 hhead₁
    have h₂' := ih₂ hpU.2 hpPF.2 hhead₂
    refine ⟨.seq_ok _ _ s s₁ _ h₁'.1 h₂'.1, fun p' hrel ↦ ?_⟩
    rcases hrel with ⟨px, py, seq₂, rfl, hrel₁, hseq₂, hrel₂⟩
    have hseq₂_false : seq₂ = false := by
      cases seq₂
      · rfl
      · exact absurd (hseq₂.mp rfl) (by simp [heps₁])
    rw [hseq₂_false] at hrel₂
    exact .seq_ok px py s s₁ _ (h₁'.2 px hrel₁) (h₂'.2 py hrel₂)
  | seq_fail p₁ p₂ s _ ih₁ =>
    have hhead₁ : ∀ a rest, s = a :: rest → Lookahead.term a ∉ first G p₁ :=
      fun a rest hcons ha ↦ hhead a rest hcons (term_mem_first_seq_of_left G ha)
    have h₁' := ih₁ hpU.1 hpPF.1 hhead₁
    refine ⟨.seq_fail _ _ s h₁'.1, fun p' hrel ↦ ?_⟩
    rcases hrel with ⟨px, py, _, rfl, hrel₁, _, _⟩
    exact .seq_fail px py s (h₁'.2 px hrel₁)
  | seq_err p₁ p₂ s pos l h₁ =>
    exact (eval_unlabeled_ne_err hUnlab hpU.1 h₁ l pos rfl).elim
  | choice_ok p₁ p₂ s s' _ ih₁ =>
    have hhead₁ : ∀ a rest, s = a :: rest → Lookahead.term a ∉ first G p₁ :=
      fun a rest hcons ha ↦ hhead a rest hcons (by rw [first_choice]; exact Or.inl ha)
    have h₁' := ih₁ hpU.1 hpPF.1 hhead₁
    refine ⟨.choice_ok _ _ s s' h₁'.1, fun p' hrel ↦ ?_⟩
    rcases hrel with ⟨px, py, hpx, _, rfl | ⟨hfalse, _, _, _⟩⟩
    · rcases hpx with rfl | hrel₁
      · exact .choice_ok _ py s s' h₁'.1
      · exact .choice_ok px py s s' (h₁'.2 px hrel₁)
    · cases hfalse
  | choice_fail p₁ p₂ s res _ _ ih₁ ih₂ =>
    have hhead₁ : ∀ a rest, s = a :: rest → Lookahead.term a ∉ first G p₁ :=
      fun a rest hcons ha ↦ hhead a rest hcons (by rw [first_choice]; exact Or.inl ha)
    have hhead₂ : ∀ a rest, s = a :: rest → Lookahead.term a ∉ first G p₂ :=
      fun a rest hcons ha ↦ hhead a rest hcons (by rw [first_choice]; exact Or.inr ha)
    have h₁' := ih₁ hpU.1 hpPF.1 hhead₁
    have h₂' := ih₂ hpU.2 hpPF.2 hhead₂
    refine ⟨.choice_fail _ _ s _ h₁'.1 h₂'.1, fun p' hrel ↦ ?_⟩
    rcases hrel with ⟨px, py, hpx, hrel₂, rfl | ⟨hfalse, _, _, _⟩⟩
    · rcases hpx with rfl | hrel₁
      · exact .choice_fail _ py s _ h₁'.1 (h₂'.2 py hrel₂)
      · exact .choice_fail px py s _ (h₁'.2 px hrel₁) (h₂'.2 py hrel₂)
    · cases hfalse
  | choice_err p₁ p₂ s pos l h₁ =>
    exact (eval_unlabeled_ne_err hUnlab hpU.1 h₁ l pos rfl).elim
  | star_ok p s s₁ res h₁ _ ih₁ ih₂ =>
    have hhead₁ : ∀ a rest, s = a :: rest → Lookahead.term a ∉ first G p :=
      fun a rest hcons ha ↦ hhead a rest hcons (by rw [first_star]; exact Or.inl ha)
    have hs₁_eq : s₁ = s := by
      cases s with
      | nil => exact List.suffix_nil.mp (eval_ok_isSuffix h₁)
      | cons a rest =>
        by_contra hne
        exact hhead₁ a rest rfl (eval_ok_strict_suffix_imp_term_mem_first h₁ hne)
    have hhead₂ : ∀ a rest, s₁ = a :: rest → Lookahead.term a ∉ first G (.star p) :=
      fun a rest hcons ha ↦ hhead a rest (hs₁_eq ▸ hcons) ha
    have h₁' := ih₁ hpU hpPF hhead₁
    have h₂' := ih₂ hpU hpPF hhead₂
    refine ⟨.star_ok _ s s₁ _ h₁'.1 h₂'.1, fun p' hrel ↦ ?_⟩
    rcases hrel with rfl | ⟨px, rfl, hrel₁⟩
    · exact .star_ok _ s s₁ _ h₁'.1 h₂'.1
    · exact .star_ok px s s₁ _ (h₁'.2 px hrel₁) (h₂'.2 (.star px) (Or.inr ⟨px, rfl, hrel₁⟩))
  | star_fail p s _ ih =>
    have hhead₁ : ∀ a rest, s = a :: rest → Lookahead.term a ∉ first G p :=
      fun a rest hcons ha ↦ hhead a rest hcons (by rw [first_star]; exact Or.inl ha)
    have h₁' := ih hpU hpPF hhead₁
    refine ⟨.star_fail _ s h₁'.1, fun p' hrel ↦ ?_⟩
    rcases hrel with rfl | ⟨px, rfl, hrel₁⟩
    · exact .star_fail _ s h₁'.1
    · exact .star_fail px s (h₁'.2 px hrel₁)
  | star_err p s pos l h₁ =>
    have hpU' : p.IsUnlabeled := hpU
    exact (eval_unlabeled_ne_err hUnlab hpU' h₁ l pos rfl).elim
  | notPred_ok | notPred_fail | notPred_err => exact False.elim hpPF
  | throw => exact False.elim hpU

/-- Forward soundness for LL(1) PEGs: every successful derivation of `G` in a sound follow
context `flw` is preserved with zero error labels thrown in `G'`. -/
theorem eval_annotated_ok_of_isLL1 {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {G' : LabeledPEG V T (L ⊕ ℕ)}
    (hLL1G : IsLL1Grammar G)
    (hRules : ∀ A : V, IsLabExpRel G (G.rules A) false (G'.rules A))
    {p : ParsingExpr V T L} {s s' : List T}
    (heval : Eval G p s (.ok s')) :
    ∀ (flw : Set (Lookahead T)),
      IsLL1Expr G p flw →
      followExpr G p flw ≤ followNT G →
      headLookahead s' ∈ flw →
      Eval G' (p.mapLabel Sum.inl) s (.ok s') ∧
      ∀ (seq : Bool) (p' : ParsingExpr V T (L ⊕ ℕ)),
        IsLabExpRel G p seq p' → Eval G' p' s (.ok s') := by
  have ⟨hUnlabG, hPFG⟩ := isLL1Grammar_unlabeled_and_predicateFree hLL1G
  rw [LabeledPEG.isUnlabeled_iff] at hUnlabG
  rw [LabeledPEG.isPredicateFree_iff] at hPFG
  generalize hres : ParseOutcome.ok s' = res at heval
  induction heval generalizing s' with
  | eps s =>
    cases hres
    intro _ _ _ _
    refine ⟨.eps s, fun _ p' hrel ↦ ?_⟩
    rw [IsLabExpRel] at hrel; subst hrel; exact .eps s
  | term_ok a rest =>
    cases hres
    intro _ _ _ _
    refine ⟨.term_ok a rest, fun seq p' hrel ↦ ?_⟩
    cases seq
    · rw [IsLabExpRel] at hrel; subst hrel; exact .term_ok a rest
    · rcases hrel with ⟨l, rfl⟩; exact eval_labeled_ok (.term_ok a rest)
  | term_fail_nil | term_fail_ne | seq_fail | seq_err | choice_err | star_err
  | notPred_ok | throw =>
    cases hres
  | nonTerm A s res _ ih =>
    intro flw _ hflw_le hs'
    have hA_sub : flw ⊆ followNT G A :=
      (followExpr_nonTerm_self G A flw).trans (hflw_le A)
    have hrule := (ih hres (followNT G A) (hLL1G.2 A) (followExpr_rules_le_followNT G A)
      (hA_sub hs')).2 false (G'.rules A) (hRules A)
    have hNT : Eval G' (.nonTerm A) s (.ok s') := .nonTerm A s (.ok s') hrule
    refine ⟨hNT, fun seq p' hrel ↦ ?_⟩
    cases seq
    · rw [IsLabExpRel] at hrel; subst hrel; exact hNT
    · rcases hrel with rfl | ⟨_, l, rfl⟩
      · exact hNT
      · exact eval_labeled_ok hNT
  | seq_ok p₁ p₂ s s₁ res h₁ h₂ ih₁ ih₂ =>
    intro flw hll1 hflw_le hs'
    have hflw₁ : followExpr G p₁ (calck G p₂ flw) ≤ followNT G :=
      (followExpr_seq_left G p₁ p₂ flw).trans hflw_le
    have hflw₂ : followExpr G p₂ flw ≤ followNT G :=
      (followExpr_seq_right G p₁ p₂ flw).trans hflw_le
    have hs₁_mem : headLookahead s₁ ∈ calck G p₂ flw :=
      eval_ok_headLookahead_mem_calck (hres ▸ h₂) hs'
    have h₁' := ih₁ rfl (calck G p₂ flw) hll1.1 hflw₁ hs₁_mem
    have h₂' := ih₂ hres flw hll1.2 hflw₂ hs'
    refine ⟨.seq_ok _ _ s s₁ (.ok s') h₁'.1 h₂'.1, fun _ p' hrel ↦ ?_⟩
    rcases hrel with ⟨px, py, _, rfl, hrel₁, _, hrel₂⟩
    exact .seq_ok px py s s₁ (.ok s') (h₁'.2 _ px hrel₁) (h₂'.2 _ py hrel₂)
  | choice_ok p₁ p₂ s s₁ _ ih₁ =>
    cases hres
    intro flw hll1 hflw_le hs'
    have hflw₁ : followExpr G p₁ flw ≤ followNT G :=
      (followExpr_choice_left G p₁ p₂ flw).trans hflw_le
    have h₁' := ih₁ rfl flw hll1.2.1 hflw₁ hs'
    refine ⟨.choice_ok _ _ s s₁ h₁'.1, fun _ p' hrel ↦ ?_⟩
    rcases hrel with ⟨px, py, hpx, _, rfl | ⟨_, _, l, rfl⟩⟩
    · rcases hpx with rfl | hrel₁
      · exact .choice_ok _ py s s₁ h₁'.1
      · exact .choice_ok px py s s₁ (h₁'.2 false px hrel₁)
    · rcases hpx with rfl | hrel₁
      · exact eval_labeled_ok (.choice_ok _ py s s₁ h₁'.1)
      · exact eval_labeled_ok (.choice_ok px py s s₁ (h₁'.2 false px hrel₁))
  | choice_fail p₁ p₂ s res h₁ h₂ _ ih₂ =>
    intro flw hll1 hflw_le hs'
    have hflw₂ : followExpr G p₂ flw ≤ followNT G :=
      (followExpr_choice_right G p₁ p₂ flw).trans hflw_le
    have hs_mem : headLookahead s ∈ calck G p₂ flw :=
      eval_ok_headLookahead_mem_calck (hres ▸ h₂) hs'
    have hhead₁ : ∀ a rest, s = a :: rest → Lookahead.term a ∉ first G p₁ := by
      intro a rest hcons ha
      rw [hcons] at hs_mem
      exact Set.disjoint_left.mp hll1.1 ha hs_mem
    have ⟨hU₁, hPF₁⟩ := isLL1Expr_unlabeled_and_predicateFree hll1.2.1
    have hfail₁ := eval_annotated_of_head_notMem_first hUnlabG.1 hPFG.1 hRules hU₁ hPF₁ hhead₁ h₁
    have h₂' := ih₂ hres flw hll1.2.2 hflw₂ hs'
    refine ⟨.choice_fail _ _ s (.ok s') hfail₁.1 h₂'.1, fun _ p' hrel ↦ ?_⟩
    rcases hrel with ⟨px, py, hpx, hrel₂, rfl | ⟨_, _, l, rfl⟩⟩
    · rcases hpx with rfl | hrel₁
      · exact .choice_fail _ py s (.ok s') hfail₁.1 (h₂'.2 false py hrel₂)
      · exact .choice_fail px py s (.ok s') (hfail₁.2 px hrel₁) (h₂'.2 false py hrel₂)
    · rcases hpx with rfl | hrel₁
      · exact eval_labeled_ok (.choice_fail _ py s (.ok s') hfail₁.1 (h₂'.2 false py hrel₂))
      · exact eval_labeled_ok
          (.choice_fail px py s (.ok s') (hfail₁.2 px hrel₁) (h₂'.2 false py hrel₂))
  | star_ok p s s₁ res _ h₂ ih₁ ih₂ =>
    intro flw hll1 hflw_le hs'
    have hflw₁ : followExpr G p (calck G (.star p) flw) ≤ followNT G :=
      (followExpr_star_le G p flw).trans hflw_le
    have hs₁_mem : headLookahead s₁ ∈ calck G (.star p) flw :=
      eval_ok_headLookahead_mem_calck (hres ▸ h₂) hs'
    have h₁' := ih₁ rfl (calck G (.star p) flw) hll1.2 hflw₁ hs₁_mem
    have h₂' := ih₂ hres flw hll1 hflw_le hs'
    refine ⟨.star_ok _ s s₁ (.ok s') h₁'.1 h₂'.1, fun seq p' hrel ↦ ?_⟩
    rcases hrel with rfl | ⟨px, rfl, hrel₁⟩
    · exact .star_ok _ s s₁ (.ok s') h₁'.1 h₂'.1
    · exact .star_ok px s s₁ (.ok s') (h₁'.2 false px hrel₁)
        (h₂'.2 seq (.star px) (Or.inr ⟨px, rfl, hrel₁⟩))
  | star_fail p s h₁ =>
    cases hres
    intro flw hll1 _ hs'
    have hhead₁ : ∀ a rest, s = a :: rest → Lookahead.term a ∉ first G p := by
      intro a rest hcons ha
      rw [hcons] at hs'
      exact Set.disjoint_left.mp hll1.1 ha hs'
    have ⟨hU₁, hPF₁⟩ := isLL1Expr_unlabeled_and_predicateFree hll1.2
    have hfail₁ := eval_annotated_of_head_notMem_first hUnlabG.1 hPFG.1 hRules hU₁ hPF₁ hhead₁ h₁
    refine ⟨.star_fail _ s hfail₁.1, fun _ p' hrel ↦ ?_⟩
    rcases hrel with rfl | ⟨px, rfl, hrel₁⟩
    · exact .star_fail _ s hfail₁.1
    · exact .star_fail px s (hfail₁.2 px hrel₁)
  | notPred_fail | notPred_err =>
    intro _ hll1 _ _
    exact False.elim hll1

/-- **Main Soundness Theorem (LL(1) Language Preservation of Algorithm 1)** (`main.tex:460-476`):
for any finite LL(1) PEG `G`, Algorithm 1 preserves the exact full-input language:
`(annotate nonTerms terms G).fullLanguage = G.fullLanguage`. -/
theorem annotate_fullLanguage_eq_of_isLL1 {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    {nonTerms : List V} (hV : ∀ A : V, A ∈ nonTerms)
    {terms : List T} (hT : ∀ a : T, a ∈ terms)
    (G : LabeledPEG V T L) (hLL1 : IsLL1Grammar G) :
    (annotate nonTerms terms G).fullLanguage = G.fullLanguage := by
  have ⟨_, hPF⟩ := isLL1Grammar_unlabeled_and_predicateFree hLL1
  refine le_antisymm (annotate_fullLanguage_subset hV hT G hPF) ?_
  rw [LabeledPEG.fullLanguage_le_iff]
  intro w hw
  exact (eval_annotated_ok_of_isLL1 hLL1 (isLabExpRel_annotate_rules hV hT G) hw {.eof}
    hLL1.1 (followExpr_start_le_followNT G) (by simp)).1

/-- **Zero-Error Recovery Theorem for LL(1) PEGs**: on any LL(1) PEG `G`, every valid input
`w ∈ G.fullLanguage` is parsed to `.ok []` with an empty error log `[]` under `EvalRec`
even with all automatically generated recovery expressions enabled. -/
theorem evalRec_annotate_zero_errors_of_isLL1 {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    {nonTerms : List V} (hV : ∀ A : V, A ∈ nonTerms)
    {terms : List T} (hT : ∀ a : T, a ∈ terms)
    (G : LabeledPEG V T L) (hLL1 : IsLL1Grammar G)
    {w : List T} (hw : w ∈ G.fullLanguage) :
    EvalRec (annotate nonTerms terms G) (annotate nonTerms terms G).start w (.ok []) [] := by
  have hw' : w ∈ (annotate nonTerms terms G).fullLanguage := by
    rw [annotate_fullLanguage_eq_of_isLL1 hV hT G hLL1]
    exact hw
  rw [LabeledPEG.mem_fullLanguage_iff] at hw'
  exact evalRec_ok_of_eval hw'

/-! ### Unconditional Non-Degenerate Witness for `IsLL1Grammar` -/

/-- Non-terminals of a recursive LL(1) arithmetic expression grammar (`Expr`, `Term`). -/
inductive ArithNT : Type where
  /-- Addition expression `Expr ← Term ('+' Term)*`. -/
  | expr : ArithNT
  /-- Atomic/parenthesized term `Term ← '(' Expr ')' / 'n'`. -/
  | term : ArithNT
  deriving DecidableEq, Repr

/-- Terminals of the recursive LL(1) arithmetic expression grammar. -/
inductive ArithTerm : Type where
  /-- Numeric literal `n`. -/
  | num : ArithTerm
  /-- Addition operator `+`. -/
  | plus : ArithTerm
  /-- Left parenthesis `(`. -/
  | lpar : ArithTerm
  /-- Right parenthesis `)`. -/
  | rpar : ArithTerm
  deriving DecidableEq, Repr

/-- Complete list of `ArithNT` non-terminals. -/
@[expose] def arithNTs : List ArithNT := [.expr, .term]

/-- Complete list of `ArithTerm` terminals. -/
@[expose] def arithTerms : List ArithTerm := [.num, .plus, .lpar, .rpar]

/-- A recursive, multi-nonterminal LL(1) PEG for parenthesized addition expressions:
`Expr ← Term ('+' Term)*`, `Term ← '(' Expr ')' / 'n'`. -/
@[expose] def arithPEG : LabeledPEG ArithNT ArithTerm Empty where
  rules
    | .expr => .seq (.nonTerm .term) (.star (.seq (.term .plus) (.nonTerm .term)))
    | .term => .choice (.seq (.term .lpar) (.seq (.nonTerm .expr) (.term .rpar))) (.term .num)
  recovery := Empty.elim
  start := .nonTerm .expr

private theorem mem_arithNTs (A : ArithNT) : A ∈ arithNTs := by
  cases A <;> simp [arithNTs]

private theorem mem_arithTerms (a : ArithTerm) : a ∈ arithTerms := by
  cases a <;> simp [arithTerms]

/-- Unconditional non-degenerate joint-hypothesis witness: the recursive arithmetic grammar
`arithPEG` satisfies `IsLL1Grammar`, its annotated version preserves the exact language,
accepts `(n + n) + n` with zero errors, and throws on the erroneous input `n + )`. -/
theorem isLL1Grammar_nonvacuity :
    IsLL1Grammar arithPEG ∧
    (annotate arithNTs arithTerms arithPEG).fullLanguage = arithPEG.fullLanguage ∧
    EvalRec (annotate arithNTs arithTerms arithPEG)
      (annotate arithNTs arithTerms arithPEG).start
      [.lpar, .num, .plus, .num, .rpar, .plus, .num] (.ok []) [] ∧
    (∃ l pos, Eval (annotate arithNTs arithTerms arithPEG)
      (annotate arithNTs arithTerms arithPEG).start [.num, .plus, .rpar] (.err l pos)) := by
  have hdisj_expr :
      Disjoint (first arithPEG (.seq (.term .plus) (.nonTerm .term)))
        (followNT arithPEG .expr) := by
    rw [← setOf_firstExprList_eq_first mem_arithNTs mem_arithTerms arithPEG,
      ← setOf_followNTList_eq_followNT mem_arithNTs mem_arithTerms arithPEG,
      ← listDisjoint_eq_true_iff]
    rfl
  have hdisj_term :
      Disjoint (first arithPEG (.seq (.term .lpar) (.seq (.nonTerm .expr) (.term .rpar))))
        (calck arithPEG (.term .num) (followNT arithPEG .term)) := by
    rw [← setOf_firstExprList_eq_first mem_arithNTs mem_arithTerms arithPEG,
      ← setOf_followNTList_eq_followNT mem_arithNTs mem_arithTerms arithPEG,
      ← setOf_calckList_eq_calck mem_arithNTs mem_arithTerms arithPEG,
      ← listDisjoint_eq_true_iff]
    rfl
  have hLL1 : IsLL1Grammar arithPEG := by
    refine ⟨trivial, fun A ↦ ?_⟩
    cases A with
    | expr => exact ⟨trivial, hdisj_expr, trivial, trivial⟩
    | term => exact ⟨hdisj_term, ⟨trivial, trivial, trivial⟩, trivial⟩
  have hLang := annotate_fullLanguage_eq_of_isLL1 mem_arithNTs mem_arithTerms arithPEG hLL1
  have hValid : [.lpar, .num, .plus, .num, .rpar, .plus, .num] ∈ arithPEG.fullLanguage := by
    rw [LabeledPEG.mem_fullLanguage_iff]
    refine .nonTerm ArithNT.expr _ _ (.seq_ok _ _ _ [ArithTerm.plus, ArithTerm.num] _ ?_ ?_)
    · refine .nonTerm ArithNT.term _ _ (.choice_ok _ _ _ _
        (.seq_ok _ _ _ _ _ (.term_ok ArithTerm.lpar _)
          (.seq_ok _ _ _ [ArithTerm.rpar, ArithTerm.plus, ArithTerm.num] _ ?_
            (.term_ok ArithTerm.rpar _))))
      refine .nonTerm ArithNT.expr _ _
        (.seq_ok _ _ _ [ArithTerm.plus, ArithTerm.num, ArithTerm.rpar, ArithTerm.plus,
          ArithTerm.num] _ ?_ ?_)
      · exact .nonTerm ArithNT.term _ _ (.choice_fail _ _ _ _
          (.seq_fail _ _ _ (.term_fail_ne _ _ _ (by decide))) (.term_ok ArithTerm.num _))
      · refine .star_ok _ _ [ArithTerm.rpar, ArithTerm.plus, ArithTerm.num] _
          (.seq_ok _ _ _ [ArithTerm.num, ArithTerm.rpar, ArithTerm.plus, ArithTerm.num] _
            (.term_ok ArithTerm.plus _)
            (.nonTerm ArithNT.term _ _ (.choice_fail _ _ _ _
              (.seq_fail _ _ _ (.term_fail_ne _ _ _ (by decide))) (.term_ok ArithTerm.num _))))
          (.star_fail _ _ (.seq_fail _ _ _ (.term_fail_ne _ _ _ (by decide))))
    · refine .star_ok _ _ [] _
        (.seq_ok _ _ _ [ArithTerm.num] _ (.term_ok ArithTerm.plus _)
          (.nonTerm ArithNT.term _ _ (.choice_fail _ _ _ _
            (.seq_fail _ _ _ (.term_fail_ne _ _ _ (by decide))) (.term_ok ArithTerm.num _))))
        (.star_fail _ _ (.seq_fail _ _ _ (.term_fail_nil ArithTerm.plus)))
  have hZeroErr := evalRec_annotate_zero_errors_of_isLL1 mem_arithNTs mem_arithTerms arithPEG
    hLL1 hValid
  have hErr :
      Eval (annotate arithNTs arithTerms arithPEG)
        (annotate arithNTs arithTerms arithPEG).start [.num, .plus, .rpar]
        (.err (Sum.inr 0) [.rpar]) := by
    have hExprRule :
        (annotate arithNTs arithTerms arithPEG).rules ArithNT.expr =
          ParsingExpr.seq (ParsingExpr.nonTerm ArithNT.term)
            (ParsingExpr.star (ParsingExpr.seq (ParsingExpr.term ArithTerm.plus)
              ((ParsingExpr.nonTerm ArithNT.term).labeled (Sum.inr 0)))) := by rfl
    have hTermRule :
        (annotate arithNTs arithTerms arithPEG).rules ArithNT.term =
          ParsingExpr.choice
            (ParsingExpr.seq (ParsingExpr.term ArithTerm.lpar)
              (ParsingExpr.seq ((ParsingExpr.nonTerm ArithNT.expr).labeled (Sum.inr 1))
                ((ParsingExpr.term ArithTerm.rpar).labeled (Sum.inr 2))))
            (ParsingExpr.term ArithTerm.num) := by rfl
    refine .nonTerm ArithNT.expr _ _ ?_
    rw [hExprRule]
    refine .seq_ok _ _ _ [ArithTerm.plus, ArithTerm.rpar] _ ?_ ?_
    · refine .nonTerm ArithNT.term _ _ ?_
      rw [hTermRule]
      exact .choice_fail _ _ _ _ (.seq_fail _ _ _ (.term_fail_ne _ _ _ (by decide)))
        (.term_ok ArithTerm.num _)
    · refine .star_err _ _ [ArithTerm.rpar] (Sum.inr 0)
        (.seq_ok _ _ _ [ArithTerm.rpar] _ (.term_ok ArithTerm.plus _) (eval_labeled_fail ?_))
      refine .nonTerm ArithNT.term _ _ ?_
      rw [hTermRule]
      exact .choice_fail _ _ _ _ (.seq_fail _ _ _ (.term_fail_ne _ _ _ (by decide)))
        (.term_fail_ne _ _ _ (by decide))
  exact ⟨hLL1, hLang, hZeroErr, Sum.inr 0, [.rpar], hErr⟩

end Papers.arxiv_2507_03629

end
