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
public import Papers.arxiv_2507_15317.OneLimited
public import Papers.arxiv_2507_15317.WcbnSeparation
public import Papers.arxiv_2507_15317.Complete
public import Papers.arxiv_2507_15317.Grammars

import Mathlib.Computability.DFA

/-!
# Summary Hierarchy, Regularity of `L_{ab}`, and Non-Vacuity Witnesses (Section 5)

This module assembles the summary results from Section 5 of Nagy and Yasin (`arXiv:2507.15317`):

## Main results
* `Papers.arxiv_2507_15317.langAB_isRegular`: `L_{ab} = { a^n b^m | n, m ≥ 0 }` is regular
  (`main.tex:463, 468`).
* `Papers.arxiv_2507_15317.exists_isRegular_not_mem_twoRevLIN`: there exist regular languages
  outside `2revLIN` over any nontrivial alphabet (`main.tex:468`).
* `Papers.arxiv_2507_15317.proper_hierarchy`: full strict hierarchy
  `2CrevLIN ⊂ 2rev1LIN ⊂ 2revLIN ⊂ 2detLIN` together with `LDLL ⊂ 2detLIN` (`main.tex:468`).
* `Papers.arxiv_2507_15317.nonvacuity_proper_hierarchy_fin3`: concrete instantiation on `Fin 3`.
* `Papers.arxiv_2507_15317.nonvacuity_trim_complete_reversible`: non-degenerate 2-state trim
  `RC-2H` automaton over `Bool` witnessing joint non-vacuity of the main structural hypotheses.

## References
* Benedek Nagy, Walaa Yasin, *On some Classes of Reversible 2-head Automata*, EPTCS 422,
  DOI `10.4204/EPTCS.422.7`, `arXiv:2507.15317`.
-/

public section

namespace Papers.arxiv_2507_15317

open TwoHeadAutomaton

variable {V : Type*}

/-! ### Regularity of `L_{ab}` -/

/-- `L_{ab} = { a^n b^m | n, m ≥ 0 }` is a regular language (`main.tex:463, 468`). -/
theorem langAB_isRegular (a b : V) : (langAB a b).IsRegular := by
  classical
  let M : DFA V (Fin 3) :=
    { step := fun q x ↦
        if q = 0 then (if x = a then 0 else if x = b then 1 else 2)
        else if q = 1 then (if x = b then 1 else 2)
        else 2
      start := 0
      accept := {0, 1} }
  refine ⟨Fin 3, inferInstance, M, ?_⟩
  ext w
  rw [DFA.mem_accepts, mem_langAB_iff]
  have htrap : ∀ u, M.evalFrom 2 u = 2 := by
    intro u
    induction u with
    | nil => rfl
    | cons y ys ihy => simp [DFA.evalFrom_cons, M, ihy]
  have h1 : ∀ w : List V,
      M.evalFrom 1 w ∈ ({0, 1} : Set (Fin 3)) ↔ ∃ m, w = List.replicate m b := by
    intro w
    induction w with
    | nil => simp [M]
    | cons x xs ih =>
      simp only [DFA.evalFrom_cons]
      by_cases hxb : x = b
      · subst hxb
        have hstep : M.step 1 x = 1 := by simp [M]
        rw [hstep, ih]
        constructor
        · rintro ⟨m, rfl⟩; exact ⟨m + 1, by simp [List.replicate_succ]⟩
        · rintro ⟨m, hm⟩
          cases m with
          | zero => cases hm
          | succ k =>
            simp only [List.replicate_succ, List.cons.injEq] at hm
            exact ⟨k, hm.2⟩
      · have hstep : M.step 1 x = 2 := by simp [M, hxb]
        rw [hstep, htrap]
        constructor
        · intro h; simp at h
        · rintro ⟨m, hm⟩
          cases m with
          | zero => cases hm
          | succ k =>
            simp only [List.replicate_succ, List.cons.injEq] at hm
            exact (hxb hm.1).elim
  have h0 : ∀ w : List V,
      M.evalFrom 0 w ∈ ({0, 1} : Set (Fin 3)) ↔
        ∃ n m, w = List.replicate n a ++ List.replicate m b := by
    intro w
    induction w with
    | nil =>
      simp only [DFA.evalFrom_nil, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, true_iff]
      exact ⟨0, 0, rfl⟩
    | cons x xs ih =>
      simp only [DFA.evalFrom_cons]
      by_cases hxa : x = a
      · subst hxa
        have hstep : M.step 0 x = 0 := by simp [M]
        rw [hstep, ih]
        constructor
        · rintro ⟨n, m, rfl⟩; exact ⟨n + 1, m, by simp [List.replicate_succ]⟩
        · rintro ⟨n, m, hm⟩
          cases n with
          | zero =>
            cases m with
            | zero => cases hm
            | succ k =>
              simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                List.cons.injEq] at hm
              exact ⟨0, k, by simp [hm.2]⟩
          | succ k =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hm
            exact ⟨k, m, hm.2⟩
      · by_cases hxb : x = b
        · subst hxb
          have hstep : M.step 0 x = 1 := by simp [M, hxa]
          rw [hstep, h1]
          constructor
          · rintro ⟨m, rfl⟩; exact ⟨0, m + 1, by simp [List.replicate_succ]⟩
          · rintro ⟨n, m, hm⟩
            cases n with
            | zero =>
              cases m with
              | zero => cases hm
              | succ k =>
                simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                  List.cons.injEq] at hm
                exact ⟨k, hm.2⟩
            | succ k =>
              simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hm
              exact (hxa hm.1).elim
        · have hstep : M.step 0 x = 2 := by simp [M, hxa, hxb]
          rw [hstep, htrap]
          constructor
          · intro h; simp at h
          · rintro ⟨n, m, hm⟩
            cases n with
            | zero =>
              cases m with
              | zero => cases hm
              | succ k =>
                simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                  List.cons.injEq] at hm
                exact (hxb hm.1).elim
            | succ k =>
              simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hm
              exact (hxa hm.1).elim
  simpa [DFA.eval, M] using h0 w

/-- There exists a regular language not in `2revLIN` over any nontrivial alphabet
(`main.tex:468`). -/
theorem exists_isRegular_not_mem_twoRevLIN [Nontrivial V] :
    ∃ L : Language V, L.IsRegular ∧ L ∉ twoRevLIN V := by
  rcases exists_pair_ne V with ⟨a, b, hab⟩
  exact ⟨langAB a b, langAB_isRegular a b, langAB_not_mem_twoRevLIN hab⟩

/-! ### Summary Proper Hierarchy (`main.tex:468`) -/

/-- **Summary Proper Hierarchy** (`main.tex:468`, Figure 1):
Over any finite alphabet with at least three pairwise distinct symbols, the full strict inclusion
hierarchy holds:
`2CrevLIN ⊂ 2rev1LIN ⊂ 2revLIN ⊂ 2detLIN` together with `LDLL ⊂ 2detLIN`. -/
theorem proper_hierarchy [Finite V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    twoCrevLIN V ⊂ twoRev1LIN V ∧
    twoRev1LIN V ⊂ twoRevLIN V ∧
    twoRevLIN V ⊂ twoDetLIN V ∧
    ldll V ⊂ twoDetLIN V := by
  have : Nontrivial V := ⟨⟨a, b, hab⟩⟩
  exact ⟨twoCrevLIN_ssubset_twoRev1LIN,
    twoRev1LIN_ssubset_twoRevLIN ⟨a, b, c, hab, hac, hbc⟩,
    twoRevLIN_ssubset_twoDetLIN,
    ldll_ssubset_twoDetLIN⟩

/-! ### Joint Non-Vacuity Witnesses -/

/-- Concrete instantiation of the full proper hierarchy on `V = Fin 3`. -/
theorem nonvacuity_proper_hierarchy_fin3 :
    twoCrevLIN (Fin 3) ⊂ twoRev1LIN (Fin 3) ∧
    twoRev1LIN (Fin 3) ⊂ twoRevLIN (Fin 3) ∧
    twoRevLIN (Fin 3) ⊂ twoDetLIN (Fin 3) ∧
    ldll (Fin 3) ⊂ twoDetLIN (Fin 3) :=
  proper_hierarchy (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- Non-degenerate 2-state trim complete reversible 2-head automaton (`RC-2H`) over `Bool`
recognizing even-length binary words, witnessing joint non-vacuity of `IsTrim`,
`AllStatesReachable`, `IsReversibleComplete`, `IsReversibleOneLimited`, `IsReversible`,
`IsDeterministic`, `theorem_state_classification`, and `complete_reversible_stronglyConnected`. -/
theorem nonvacuity_trim_complete_reversible :
    ∃ (A : TwoHeadAutomaton Bool Bool),
      A.IsTrim ∧ A.AllStatesReachable ∧ A.IsReversibleComplete ∧
      A.IsReversibleOneLimited ∧
      (∃ q o₁ o₂ q', q' ∈ A.step q o₁ o₂) ∧
      [] ∈ A.accepts ∧ [true] ∉ A.accepts ∧ [true, false] ∈ A.accepts := by
  let A : TwoHeadAutomaton Bool Bool :=
    { start := false
      step := fun q o₁ o₂ ↦
        match o₁, o₂ with
        | some _, none => {!q}
        | _, _ => ∅
      accept := {false} }
  have h1lim : A.IsOneLimited := by
    rw [isOneLimited_iff]
    intro q o₁ o₂ ⟨q', hm⟩
    cases o₁ <;> cases o₂ <;> simp [A] at hm ⊢
  have hdet : A.IsDeterministic := by
    rw [isDeterministic_iff_labelsDisjoint]
    refine ⟨isLambdaFree_iff.mpr (fun q ↦ by simp [A]), ?_⟩
    intro q q₁ q₂ o₁ o₂ o₁' o₂' h₁ h₂ hne
    cases o₁ with
    | none => cases o₂ <;> simp [A] at h₁
    | some a =>
      cases o₂ with
      | some _ => simp [A] at h₁
      | none =>
        cases o₁' with
        | none => cases o₂' <;> simp [A] at h₂
        | some a' =>
          cases o₂' with
          | some _ => simp [A] at h₂
          | none =>
            simp only [A, Set.mem_singleton_iff] at h₁ h₂
            by_cases ha : a = a'
            · subst ha; subst h₁; subst h₂; exact (hne rfl).elim
            · exact labelsDisjoint_iff.mpr (Or.inl ⟨a, a', rfl, rfl, ha⟩)
  have hbdet : A.IsBackwardDeterministic := by
    rw [isBackwardDeterministic_iff_labelsDisjoint]
    intro q₁ q₂ q' o₁ o₂ o₁' o₂' h₁ h₂ hne
    cases o₁ with
    | none => cases o₂ <;> simp [A] at h₁
    | some a =>
      cases o₂ with
      | some _ => simp [A] at h₁
      | none =>
        cases o₁' with
        | none => cases o₂' <;> simp [A] at h₂
        | some a' =>
          cases o₂' with
          | some _ => simp [A] at h₂
          | none =>
            simp only [A, Set.mem_singleton_iff] at h₁ h₂
            by_cases ha : a = a'
            · subst ha
              have hq : q₁ = q₂ := by
                have hnot : (!q₁) = (!q₂) := h₁.symm.trans h₂
                cases q₁ <;> cases q₂ <;> simp_all
              exact (hne (by simp [hq])).elim
            · exact labelsDisjoint_iff.mpr (Or.inl ⟨a, a', rfl, rfl, ha⟩)
  have hrev : A.IsReversible := isReversible_iff.mpr ⟨hdet, hbdet⟩
  have hcomp : A.IsComplete := by
    rw [isComplete_iff]
    refine ⟨hdet, fun c hc ↦ ?_⟩
    rcases c with ⟨l, q, w, r⟩
    cases w with
    | nil => exact (hc rfl).elim
    | cons x xs =>
      exact ⟨⟨l ++ [x], !q, xs, r⟩,
        configStep_iff.mpr ⟨some x, none, by simp [A], by simp, by simp, by simp⟩⟩
  have hreach : A.AllStatesReachable := by
    rw [allStatesReachable_iff]
    intro q
    cases q with
    | false => exact reachable_iff.mpr ⟨[], [], .refl⟩
    | true =>
      exact reachable_iff.mpr
        ⟨[true], [], Relation.ReflTransGen.single (step_iff.mpr ⟨some true, none, by simp [A],
          by simp⟩)⟩
  have htrim : A.IsTrim := by
    rw [isTrim_iff]
    refine ⟨hreach, fun q ↦ ?_⟩
    cases q with
    | false => exact useful_iff.mpr ⟨[], false, rfl, .refl⟩
    | true =>
      exact useful_iff.mpr
        ⟨[false], false, rfl, Relation.ReflTransGen.single
          (step_iff.mpr ⟨some false, none, by simp [A], by simp⟩)⟩
  have hacc_even : ∀ (q : Bool) (w : List Bool),
      A.Reaches (q, w) (false, []) ↔ (q = false ↔ Even w.length) := by
    intro q w
    induction w generalizing q with
    | nil =>
      constructor
      · intro hr
        rcases Relation.ReflTransGen.cases_head hr with heq | ⟨_, hstep, _⟩
        · rcases Prod.mk.inj heq with ⟨rfl, _⟩; simp
        · have hlt := hdet.step_length_lt hstep; simp at hlt
      · intro h
        have hq : q = false := h.mpr (by simp)
        subst hq; exact .refl
    | cons x xs ih =>
      constructor
      · intro hr
        rcases Relation.ReflTransGen.cases_head hr with heq | ⟨⟨q₁, w₁⟩, hstep, hrest⟩
        · cases (Prod.mk.inj heq).2
        · rcases step_iff.mp hstep with ⟨o₁, o₂, hm, hw⟩
          cases o₁ with
          | none => cases o₂ <;> simp [A] at hm
          | some a =>
            cases o₂ with
            | some _ => simp [A] at hm
            | none =>
              simp only [A, Set.mem_singleton_iff] at hm
              subst hm
              simp only [Option.toList_some, Option.toList_none, List.append_nil,
                List.singleton_append, List.cons.injEq] at hw
              rcases hw with ⟨_, rfl⟩
              have hih := (ih (!q)).mp hrest
              simp only [List.length_cons, Nat.even_add_one]
              cases q <;> simp_all
      · intro h
        have hstep : A.Step (q, x :: xs) (!q, xs) :=
          step_iff.mpr ⟨some x, none, by simp [A], by simp⟩
        have hrest : A.Reaches (!q, xs) (false, []) := by
          rw [ih]
          simp only [List.length_cons, Nat.even_add_one] at h
          cases q <;> simp_all
        exact Relation.ReflTransGen.head hstep hrest
  refine ⟨A, htrim, hreach, isReversibleComplete_iff.mpr ⟨hrev, hcomp⟩,
    isReversibleOneLimited_iff.mpr ⟨hrev, h1lim⟩,
    ⟨false, some true, none, true, by simp [A]⟩, ?_, ?_, ?_⟩
  · exact mem_accepts_iff.mpr ⟨false, rfl, .refl⟩
  · intro h
    rcases mem_accepts_iff.mp h with ⟨qf, hqf, hr⟩
    have hqf' : qf = false := hqf
    subst hqf'
    have hev := ((hacc_even false [true]).mp hr).mp rfl
    simp at hev
  · refine mem_accepts_iff.mpr ⟨false, rfl, (hacc_even false [true, false]).mpr ?_⟩
    simp

end Papers.arxiv_2507_15317
