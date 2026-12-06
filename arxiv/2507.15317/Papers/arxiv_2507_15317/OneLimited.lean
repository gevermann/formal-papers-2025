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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2507_15317.BasicProperties

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic

/-!
# Section 3 (Part 1): State Classification of 1-Limited Reversible 2-Head Automata

This module formalizes the state-classification characterizations of 1-limited reversible 2-head
automata from Section 3 of Benedek Nagy and Walaa Yasin, "On some Classes of Reversible 2-head
Automata" (`arXiv:2507.15317`):

* **Table 1 & Theorem 5** (`main.tex:287–320`): Classification of states of
  a trim, nontrivial 1-limited reversible 2-head automaton into at most 7 disjoint classes,
  together with compiling counterexamples (`theorem5_initial_accepting_counterexample`,
  `theorem5_trivial_automaton_counterexample`) showing that when `q₀ ∈ F` the initial state may
  lie in `Q_{∅,→}` or `Q_{∅,←}` and that the trivial 1-state automaton lies in `Q_{∅,∅}`.
* **Theorem 6** (`main.tex:327–337`): Necessary and sufficient characterization of reversibility
  for 1-limited 2-head automata via state head-classification and per-letter forward/backward
  uniqueness.
* **Palindromes** (`main.tex:58, 468`): The language of palindromes over any finite alphabet
  belongs to `2rev1LIN`.
-/

public section

namespace Papers.arxiv_2507_15317

open TwoHeadAutomaton

/-! ### State Classification (Table 1 and Theorems 5–6) -/

/-- Which head moves in a 1-limited transition: `left` (`→`, first head) or `right` (`←`, second
head) (`main.tex:288–298`). -/
inductive HeadDir : Type
  /-- First (left-to-right) head `→`. -/
  | left
  /-- Second (right-to-left) head `←`. -/
  | right
deriving DecidableEq, Repr

/-- `HeadDir` is finite (cardinality 2). -/
instance instFintypeHeadDir : Fintype HeadDir where
  elems := {.left, .right}
  complete x := by cases x <;> simp

/-- A Table 1 state class `(inDir, outDir) ∈ {∅, →, ←} × {∅, →, ←}` (`main.tex:287–298`). -/
abbrev StateClass := Option HeadDir × Option HeadDir

section StateClassification

variable {V Q : Type*}

/-- State `q` has an incoming transition using the first (left) head. -/
def HasIncomingLeft (A : TwoHeadAutomaton V Q) (q : Q) : Prop :=
  ∃ (p : Q) (a : V), q ∈ A.step p (some a) none

/-- State `q` has an incoming transition using the second (right) head. -/
def HasIncomingRight (A : TwoHeadAutomaton V Q) (q : Q) : Prop :=
  ∃ (p : Q) (b : V), q ∈ A.step p none (some b)

/-- State `q` has an outgoing transition using the first (left) head. -/
def HasOutgoingLeft (A : TwoHeadAutomaton V Q) (q : Q) : Prop :=
  ∃ (a : V) (r : Q), r ∈ A.step q (some a) none

/-- State `q` has an outgoing transition using the second (right) head. -/
def HasOutgoingRight (A : TwoHeadAutomaton V Q) (q : Q) : Prop :=
  ∃ (b : V) (r : Q), r ∈ A.step q none (some b)

/-- Incoming head direction of state `q` (`none` = `∅`, `some .left` = `→`,
`some .right` = `←`). -/
noncomputable def inHeadDir (A : TwoHeadAutomaton V Q) (q : Q) : Option HeadDir := by
  classical
  exact if HasIncomingLeft A q then some .left
    else if HasIncomingRight A q then some .right
    else none

/-- Outgoing head direction of state `q` (`none` = `∅`, `some .left` = `→`,
`some .right` = `←`). -/
noncomputable def outHeadDir (A : TwoHeadAutomaton V Q) (q : Q) : Option HeadDir := by
  classical
  exact if HasOutgoingLeft A q then some .left
    else if HasOutgoingRight A q then some .right
    else none

/-- Table 1 state class `(inHeadDir A q, outHeadDir A q)` of state `q`. -/
noncomputable def stateClass (A : TwoHeadAutomaton V Q) (q : Q) : StateClass :=
  (inHeadDir A q, outHeadDir A q)

/-- Characterization of `HasIncomingLeft`. -/
lemma hasIncomingLeft_iff {A : TwoHeadAutomaton V Q} {q : Q} :
    HasIncomingLeft A q ↔ ∃ (p : Q) (a : V), q ∈ A.step p (some a) none := by
  rfl

/-- Characterization of `HasIncomingRight`. -/
lemma hasIncomingRight_iff {A : TwoHeadAutomaton V Q} {q : Q} :
    HasIncomingRight A q ↔ ∃ (p : Q) (b : V), q ∈ A.step p none (some b) := by
  rfl

/-- Characterization of `HasOutgoingLeft`. -/
lemma hasOutgoingLeft_iff {A : TwoHeadAutomaton V Q} {q : Q} :
    HasOutgoingLeft A q ↔ ∃ (a : V) (r : Q), r ∈ A.step q (some a) none := by
  rfl

/-- Characterization of `HasOutgoingRight`. -/
lemma hasOutgoingRight_iff {A : TwoHeadAutomaton V Q} {q : Q} :
    HasOutgoingRight A q ↔ ∃ (b : V) (r : Q), r ∈ A.step q none (some b) := by
  rfl

/-- Unfolding formula for `inHeadDir`. -/
lemma inHeadDir_def (A : TwoHeadAutomaton V Q) (q : Q)
    [Decidable (HasIncomingLeft A q)] [Decidable (HasIncomingRight A q)] :
    inHeadDir A q =
      if HasIncomingLeft A q then some .left
      else if HasIncomingRight A q then some .right
      else none := by
  classical
  let _ := A
  simp only [inHeadDir]
  split_ifs <;> simp_all

/-- Unfolding formula for `outHeadDir`. -/
lemma outHeadDir_def (A : TwoHeadAutomaton V Q) (q : Q)
    [Decidable (HasOutgoingLeft A q)] [Decidable (HasOutgoingRight A q)] :
    outHeadDir A q =
      if HasOutgoingLeft A q then some .left
      else if HasOutgoingRight A q then some .right
      else none := by
  classical
  let _ := A
  simp only [outHeadDir]
  split_ifs <;> simp_all

/-- Unfolding formula for `stateClass`. -/
lemma stateClass_eq (A : TwoHeadAutomaton V Q) (q : Q) :
    stateClass A q = (inHeadDir A q, outHeadDir A q) := by rfl

/-- In a deterministic 2-head automaton, no state has both left and right outgoing 1-limited
transitions. -/
lemma not_outgoing_both_of_isDeterministic {A : TwoHeadAutomaton V Q}
    (hdet : A.IsDeterministic) (q : Q) :
    ¬ (HasOutgoingLeft A q ∧ HasOutgoingRight A q) := by
  rintro ⟨⟨a, r₁, hr₁⟩, ⟨b, r₂, hr₂⟩⟩
  have hdisj := (isDeterministic_iff_labelsDisjoint A).mp hdet |>.2
    q r₁ r₂ (some a) none none (some b) hr₁ hr₂ (by simp)
  rcases labelsDisjoint_iff.mp hdisj with ⟨_, _, _, hy, _⟩ | ⟨_, _, hx, _, _⟩
  · cases hy
  · cases hx

/-- In a backward deterministic 2-head automaton, no state has both left and right incoming
1-limited transitions. -/
lemma not_incoming_both_of_isBackwardDeterministic {A : TwoHeadAutomaton V Q}
    (hbwd : A.IsBackwardDeterministic) (q : Q) :
    ¬ (HasIncomingLeft A q ∧ HasIncomingRight A q) := by
  rintro ⟨⟨p₁, a, hp₁⟩, ⟨p₂, b, hp₂⟩⟩
  have hdisj := (isBackwardDeterministic_iff_labelsDisjoint A).mp hbwd
    p₁ p₂ q (some a) none none (some b) hp₁ hp₂ (by simp)
  rcases labelsDisjoint_iff.mp hdisj with ⟨_, _, _, hy, _⟩ | ⟨_, _, hx, _, _⟩
  · cases hy
  · cases hx

/-- For any 2-head automaton, a left-head transition `q' ∈ δ(q, (a, λ))` fixes
`outHeadDir A q = some .left` and `inHeadDir A q' = some .left`. -/
lemma headDir_of_step_left {A : TwoHeadAutomaton V Q}
    {q q' : Q} {a : V} (hmem : q' ∈ A.step q (some a) none) :
    outHeadDir A q = some .left ∧ inHeadDir A q' = some .left := by
  classical
  have hout : HasOutgoingLeft A q := ⟨a, q', hmem⟩
  have hin : HasIncomingLeft A q' := ⟨q, a, hmem⟩
  simp [outHeadDir, inHeadDir, hout, hin]

/-- For a reversible 2-head automaton, a right-head transition `q' ∈ δ(q, (λ, b))` fixes
`outHeadDir A q = some .right` and `inHeadDir A q' = some .right`. -/
lemma headDir_of_step_right {A : TwoHeadAutomaton V Q} (hrev : A.IsReversible)
    {q q' : Q} {b : V} (hmem : q' ∈ A.step q none (some b)) :
    outHeadDir A q = some .right ∧ inHeadDir A q' = some .right := by
  classical
  have hout : HasOutgoingRight A q := ⟨b, q', hmem⟩
  have hin : HasIncomingRight A q' := ⟨q, b, hmem⟩
  have hnl : ¬ HasOutgoingLeft A q := fun hl ↦
    not_outgoing_both_of_isDeterministic hrev.isDeterministic q ⟨hl, hout⟩
  have hni : ¬ HasIncomingLeft A q' := fun hl ↦
    not_incoming_both_of_isBackwardDeterministic hrev.isBackwardDeterministic q' ⟨hl, hin⟩
  simp [outHeadDir, inHeadDir, hout, hin, hnl, hni]

/-- If `q ≠ A.start` is reachable in a 1-limited reversible automaton, then
`inHeadDir A q ≠ none`. -/
lemma inHeadDir_ne_none_of_reachable_ne_start {A : TwoHeadAutomaton V Q}
    (h1rev : A.IsReversibleOneLimited) {q : Q} (hr : A.Reachable q) (hne : q ≠ A.start) :
    inHeadDir A q ≠ none := by
  have hgr := reachable_iff_graphReaches.mp hr
  rcases Relation.ReflTransGen.cases_tail hgr with heq | ⟨p, _, hedge⟩
  · exact False.elim (hne heq)
  · rcases graphEdge_iff.mp hedge with ⟨a, b, hmem⟩
    rcases h1rev.isOneLimited.left_or_right hmem with ⟨x, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
    · rw [(headDir_of_step_left hmem).2]
      exact Option.some_ne_none _
    · rw [(headDir_of_step_right h1rev.isReversible hmem).2]
      exact Option.some_ne_none _

/-- If `q ∉ A.accept` is useful in a 1-limited reversible automaton, then
`outHeadDir A q ≠ none`. -/
lemma outHeadDir_ne_none_of_useful_not_accept {A : TwoHeadAutomaton V Q}
    (h1rev : A.IsReversibleOneLimited) {q : Q} (hu : A.Useful q) (hna : q ∉ A.accept) :
    outHeadDir A q ≠ none := by
  rcases useful_iff.mp hu with ⟨w, qf, hqf, hreach⟩
  rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨c, hstep, _⟩
  · rcases Prod.mk.inj heq with ⟨rfl, _⟩
    exact False.elim (hna hqf)
  · rcases step_iff.mp hstep with ⟨a, b, hmem, _⟩
    dsimp only at hmem
    rcases h1rev.isOneLimited.left_or_right hmem with ⟨x, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
    · rw [(headDir_of_step_left hmem).1]
      exact Option.some_ne_none _
    · rw [(headDir_of_step_right h1rev.isReversible hmem).1]
      exact Option.some_ne_none _

/-- If `A` accepts some nonempty word, then `outHeadDir A A.start ≠ none`. -/
lemma outHeadDir_start_ne_none_of_accepts_nonempty_word {A : TwoHeadAutomaton V Q}
    (h1rev : A.IsReversibleOneLimited) {w : List V} (hw : w ∈ A.accepts) (hne : w ≠ []) :
    outHeadDir A A.start ≠ none := by
  rcases mem_accepts_iff.mp hw with ⟨qf, _, hreach⟩
  rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨c, hstep, _⟩
  · exact False.elim (hne (Prod.mk.inj heq).2)
  · rcases step_iff.mp hstep with ⟨a, b, hmem, _⟩
    dsimp only at hmem
    rcases h1rev.isOneLimited.left_or_right hmem with ⟨x, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
    · rw [(headDir_of_step_left hmem).1]
      exact Option.some_ne_none _
    · rw [(headDir_of_step_right h1rev.isReversible hmem).1]
      exact Option.some_ne_none _

/-- **Theorem 5** (`main.tex:300–320`, repaired for `q₀ ∈ F` and excluding
the trivial 1-state automaton per Table 1):
Let `M` be a trim 1-limited reversible 2-head automaton accepting at least one nonempty word. Then:
1. Its states partition into at most 7 nonempty disjoint Table-1 classes
   (`(Set.range (stateClass M)).ncard ≤ 7`).
2. `q₀` belongs to one of the 6 classes with nonempty outgoing head
   (`(stateClass M M.start).2 ≠ none`).
3. Every non-initial accepting state `q ∈ F \ {q₀}` belongs to one of the 6 classes with nonempty
   incoming head (`(stateClass M q).1 ≠ none`).
4. Every ordinary state `q ∉ F ∪ {q₀}` belongs to one of the 4 interior classes
   (`(stateClass M q).1 ≠ none ∧ (stateClass M q).2 ≠ none`).
5. Every transition respects the class directions: from second index `ℓ`, all transitions enter
   states with first index `ℓ`. -/
theorem theorem_state_classification {A : TwoHeadAutomaton V Q}
    (h1rev : A.IsReversibleOneLimited) (htrim : A.IsTrim)
    (hnonempty : ∃ w ∈ A.accepts, w ≠ []) :
    (Set.range (stateClass A)).ncard ≤ 7 ∧
    (stateClass A A.start).2 ≠ none ∧
    (∀ q ∈ A.accept, q ≠ A.start → (stateClass A q).1 ≠ none) ∧
    (∀ q : Q, q ∉ A.accept → q ≠ A.start →
      (stateClass A q).1 ≠ none ∧ (stateClass A q).2 ≠ none) ∧
    (∀ q q' a, q' ∈ A.step q (some a) none →
      (stateClass A q).2 = some .left ∧ (stateClass A q').1 = some .left) ∧
    (∀ q q' b, q' ∈ A.step q none (some b) →
      (stateClass A q).2 = some .right ∧ (stateClass A q').1 = some .right) := by
  classical
  rcases hnonempty with ⟨w₀, hw₀, hw₀ne⟩
  rcases isTrim_iff.mp htrim with ⟨hreach, huseful⟩
  have hreach' := allStatesReachable_iff.mp hreach
  have hout_start : outHeadDir A A.start ≠ none :=
    outHeadDir_start_ne_none_of_accepts_nonempty_word h1rev hw₀ hw₀ne
  have hin_ne : ∀ q : Q, q ≠ A.start → inHeadDir A q ≠ none := fun q hne ↦
    inHeadDir_ne_none_of_reachable_ne_start h1rev (hreach' q) hne
  have hout_ord : ∀ q : Q, q ∉ A.accept → outHeadDir A q ≠ none := fun q hna ↦
    outHeadDir_ne_none_of_useful_not_accept h1rev (huseful q) hna
  refine ⟨?_, hout_start, fun q _ hne ↦ hin_ne q hne,
    fun q hna hne ↦ ⟨hin_ne q hne, hout_ord q hna⟩,
    fun _ _ _ h ↦ headDir_of_step_left h,
    fun _ _ _ h ↦ headDir_of_step_right h1rev.isReversible h⟩
  let forbidden : StateClass :=
    if outHeadDir A A.start = some .left then (none, some .right) else (none, some .left)
  have hsub : Set.range (stateClass A) ⊆
      ((Finset.univ.erase (none, none)).erase forbidden : Set StateClass) := by
    rintro c ⟨q, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hforb
      by_cases hq : q = A.start
      · subst hq
        simp only [stateClass, forbidden] at hforb
        split_ifs at hforb with hs
        · have := (Prod.mk.inj hforb).2
          rw [hs] at this
          cases this
        · have := (Prod.mk.inj hforb).2
          exact hs this
      · have hne_none := hin_ne q hq
        simp only [stateClass, forbidden] at hforb
        split_ifs at hforb <;> exact hne_none (Prod.mk.inj hforb).1
    · intro hnn
      by_cases hq : q = A.start
      · subst hq
        exact hout_start (Prod.mk.inj hnn).2
      · exact hin_ne q hq (Prod.mk.inj hnn).1
  have hcard_le : (Set.range (stateClass A)).ncard ≤
      ((Finset.univ.erase ((none, none) : StateClass)).erase forbidden).card := by
    calc (Set.range (stateClass A)).ncard
        ≤ (((Finset.univ.erase ((none, none) : StateClass)).erase forbidden :
            Finset StateClass) : Set StateClass).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((Finset.univ.erase ((none, none) : StateClass)).erase forbidden).card :=
          Set.ncard_coe_finset _
  have hcard_eq : ((Finset.univ.erase ((none, none) : StateClass)).erase forbidden).card = 7 := by
    have hne_f : forbidden ≠ ((none, none) : StateClass) := by
      simp only [forbidden]
      split_ifs <;> simp
    have hmem_f : forbidden ∈ Finset.univ.erase ((none, none) : StateClass) :=
      Finset.mem_erase.mpr ⟨hne_f, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem_f, Finset.card_erase_of_mem (Finset.mem_univ _)]
    have huniv : (Finset.univ : Finset StateClass).card = 9 := by
      simp [Fintype.card_prod, Fintype.card_option]
      rfl
    omega
  omega

/-- Counterexample showing that in Theorem 5 (`main.tex:304`), an accepting state `q ∈ F` that
coincides with the initial state `q₀` may belong to `Q_{∅, →}` (not in the 6-class list given for
accepting states), even for a trim nontrivial R1-2H automaton accepting `{λ, a}`. -/
theorem theorem5_initial_accepting_counterexample :
    ∃ A : TwoHeadAutomaton Bool Bool,
      A.IsTrim ∧ A.IsReversibleOneLimited ∧
      (∃ w ∈ A.accepts, w ≠ []) ∧
      A.start ∈ A.accept ∧
      stateClass A A.start = (none, some .left) := by
  let A : TwoHeadAutomaton Bool Bool :=
    { start := false
      step := fun q a b ↦ if q = false ∧ a = some false ∧ b = none then {true} else ∅
      accept := Set.univ }
  have hdet : A.IsDeterministic := by
    rw [isDeterministic_iff_labelsDisjoint, isLambdaFree_iff]
    refine ⟨fun q ↦ by simp [A], fun q q₁ q₂ a b c d h₁ h₂ hne ↦ ?_⟩
    exfalso
    simp only [A] at h₁ h₂
    split_ifs at h₁ with h1
    · split_ifs at h₂ with h2
      · rcases h1 with ⟨_, rfl, rfl⟩
        rcases h2 with ⟨_, rfl, rfl⟩
        simp only [Set.mem_singleton_iff] at h₁ h₂
        exact hne (by rw [h₁, h₂])
      · exact h₂
    · exact h₁
  have hbwd : A.IsBackwardDeterministic := by
    rw [isBackwardDeterministic_iff_labelsDisjoint]
    intro q₁ q₁' q₂ a b c d h₁ h₂ hne
    exfalso
    simp only [A] at h₁ h₂
    split_ifs at h₁ with h1
    · split_ifs at h₂ with h2
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        rcases h2 with ⟨rfl, rfl, rfl⟩
        exact hne rfl
      · exact h₂
    · exact h₁
  have h1 : A.IsOneLimited := by
    rw [isOneLimited_iff]
    intro q a b ⟨q', hm⟩
    simp only [A] at hm
    split_ifs at hm with h
    · rcases h with ⟨_, rfl, rfl⟩
      simp
    · exact False.elim hm
  refine ⟨A, ?_, isReversibleOneLimited_iff.mpr ⟨isReversible_iff.mpr ⟨hdet, hbwd⟩, h1⟩,
    ?_, trivial, ?_⟩
  · rw [isTrim_iff, allStatesReachable_iff]
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · cases q
      · exact reachable_iff.mpr ⟨[], [], .refl⟩
      · exact reachable_iff.mpr ⟨[false], [], Relation.ReflTransGen.single
          (step_iff.mpr ⟨some false, none, by simp [A], rfl⟩)⟩
    · exact useful_iff.mpr ⟨[], q, trivial, .refl⟩
  · exact ⟨[false], mem_accepts_iff.mpr ⟨true, trivial, Relation.ReflTransGen.single
      (step_iff.mpr ⟨some false, none, by simp [A], rfl⟩)⟩, by simp⟩
  · classical
    have hniL : ¬ HasIncomingLeft A false := by
      rintro ⟨p, a, hm⟩
      simp only [A] at hm
      split_ifs at hm with h
      · exact Bool.false_ne_true hm
      · exact hm
    have hniR : ¬ HasIncomingRight A false := by
      rintro ⟨p, b, hm⟩
      simp [A] at hm
    have hoL : HasOutgoingLeft A false := ⟨false, true, by simp [A]⟩
    change (inHeadDir A false, outHeadDir A false) = (none, some .left)
    simp only [inHeadDir, outHeadDir, hniL, hniR, hoL, ↓reduceIte]

/-- Counterexample showing why Table 1 (`main.tex:288`) excludes the trivial 1-state automaton
without transitions: it is trim, R1-2H, and accepts the nonempty language `{λ}`, yet its only
state lies in `Q_{∅, ∅}`. -/
theorem theorem5_trivial_automaton_counterexample :
    ∃ A : TwoHeadAutomaton Bool Unit,
      A.IsTrim ∧ A.IsReversibleOneLimited ∧
      (A.accepts : Set (List Bool)).Nonempty ∧
      stateClass A A.start = (none, none) := by
  let A : TwoHeadAutomaton Bool Unit :=
    { start := ()
      step := fun _ _ _ ↦ ∅
      accept := {()} }
  have hdet : A.IsDeterministic := by
    rw [isDeterministic_iff_labelsDisjoint, isLambdaFree_iff]
    exact ⟨fun _ ↦ rfl, fun _ _ _ _ _ _ _ h ↦ False.elim h⟩
  have hbwd : A.IsBackwardDeterministic := by
    rw [isBackwardDeterministic_iff_labelsDisjoint]
    exact fun _ _ _ _ _ _ _ h ↦ False.elim h
  have h1 : A.IsOneLimited := by
    rw [isOneLimited_iff]
    exact fun _ _ _ ⟨_, h⟩ ↦ False.elim h
  refine ⟨A, ?_, isReversibleOneLimited_iff.mpr ⟨isReversible_iff.mpr ⟨hdet, hbwd⟩, h1⟩,
    ⟨[], mem_accepts_iff.mpr ⟨(), rfl, .refl⟩⟩, ?_⟩
  · rw [isTrim_iff, allStatesReachable_iff]
    exact ⟨fun q ↦ by cases q; exact reachable_iff.mpr ⟨[], [], .refl⟩,
      fun q ↦ by cases q; exact useful_iff.mpr ⟨[], (), rfl, .refl⟩⟩
  · classical
    have h1' : ¬ HasIncomingLeft A () := fun ⟨_, _, h⟩ ↦ h
    have h2' : ¬ HasIncomingRight A () := fun ⟨_, _, h⟩ ↦ h
    have h3' : ¬ HasOutgoingLeft A () := fun ⟨_, _, h⟩ ↦ h
    have h4' : ¬ HasOutgoingRight A () := fun ⟨_, _, h⟩ ↦ h
    change (inHeadDir A (), outHeadDir A ()) = (none, none)
    simp only [inHeadDir, outHeadDir, h1', h2', h3', h4', ↓reduceIte]

/-- **Theorem 6** (`main.tex:327–337`):
A 1-limited 2-head automaton `M` is reversible if and only if its states admit a head-direction
classification `cls : Q → StateClass` respecting all transitions, with at most one outgoing
transition per `(state, letter)` on the allowed outgoing head, and at most one incoming transition
per `(state, letter)` on the allowed incoming head. -/
theorem isReversible_of_isOneLimited_iff {A : TwoHeadAutomaton V Q}
    (h1 : A.IsOneLimited) :
    A.IsReversible ↔
      ∃ cls : Q → StateClass,
        (∀ q q' a, q' ∈ A.step q (some a) none →
          (cls q).2 = some .left ∧ (cls q').1 = some .left) ∧
        (∀ q q' b, q' ∈ A.step q none (some b) →
          (cls q).2 = some .right ∧ (cls q').1 = some .right) ∧
        (∀ q, (cls q).2 = some .left → ∀ a, (A.step q (some a) none).Subsingleton) ∧
        (∀ q, (cls q).2 = some .right → ∀ b, (A.step q none (some b)).Subsingleton) ∧
        (∀ q, (cls q).1 = some .left → ∀ a, {p | q ∈ A.step p (some a) none}.Subsingleton) ∧
        (∀ q, (cls q).1 = some .right → ∀ b, {p | q ∈ A.step p none (some b)}.Subsingleton) := by
  constructor
  · intro hrev
    refine ⟨stateClass A, fun _ _ _ h ↦ headDir_of_step_left h,
      fun _ _ _ h ↦ headDir_of_step_right hrev h, ?_, ?_, ?_, ?_⟩
    · intro q _ a q₁ h₁ q₂ h₂
      exact ((isDeterministic_iff A).mp hrev.isDeterministic).2.1 q (some a) none
        (Or.inl (Option.some_ne_none _)) h₁ h₂
    · intro q _ b q₁ h₁ q₂ h₂
      exact ((isDeterministic_iff A).mp hrev.isDeterministic).2.1 q none (some b)
        (Or.inr (Option.some_ne_none _)) h₁ h₂
    · intro q _ a p₁ hp₁ p₂ hp₂
      by_contra hne
      have hdisj := (isBackwardDeterministic_iff_labelsDisjoint A).mp
        hrev.isBackwardDeterministic p₁ p₂ q (some a) none (some a) none hp₁ hp₂
        (fun h ↦ hne (Prod.mk.inj h).1)
      exact not_labelsDisjoint_self (some a) none hdisj
    · intro q _ b p₁ hp₁ p₂ hp₂
      by_contra hne
      have hdisj := (isBackwardDeterministic_iff_labelsDisjoint A).mp
        hrev.isBackwardDeterministic p₁ p₂ q none (some b) none (some b) hp₁ hp₂
        (fun h ↦ hne (Prod.mk.inj h).1)
      exact not_labelsDisjoint_self none (some b) hdisj
  · rintro ⟨cls, hL, hR, hdetL, hdetR, hbwdL, hbwdR⟩
    have hdet : A.IsDeterministic := by
      rw [isDeterministic_iff_labelsDisjoint]
      refine ⟨h1.isLambdaFree, fun q q₁ q₂ a b c d hm₁ hm₂ hne ↦ ?_⟩
      rcases h1.left_or_right hm₁ with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;>
        rcases h1.left_or_right hm₂ with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
      · by_cases hxy : x = y
        · subst hxy
          have hq := hdetL q (hL q q₁ x hm₁).1 x hm₁ hm₂
          exact False.elim (hne (by rw [hq]))
        · exact labelsDisjoint_iff.mpr (Or.inl ⟨x, y, rfl, rfl, hxy⟩)
      · have h1' := (hL q q₁ x hm₁).1
        have h2' := (hR q q₂ y hm₂).1
        rw [h1'] at h2'
        cases h2'
      · have h1' := (hR q q₁ x hm₁).1
        have h2' := (hL q q₂ y hm₂).1
        rw [h1'] at h2'
        cases h2'
      · by_cases hxy : x = y
        · subst hxy
          have hq := hdetR q (hR q q₁ x hm₁).1 x hm₁ hm₂
          exact False.elim (hne (by rw [hq]))
        · exact labelsDisjoint_iff.mpr (Or.inr ⟨x, y, rfl, rfl, hxy⟩)
    have hbwd : A.IsBackwardDeterministic := by
      rw [isBackwardDeterministic_iff_labelsDisjoint]
      intro q₁ q₁' q₂ a b c d hm₁ hm₂ hne
      rcases h1.left_or_right hm₁ with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;>
        rcases h1.left_or_right hm₂ with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
      · by_cases hxy : x = y
        · subst hxy
          have hq := hbwdL q₂ (hL q₁ q₂ x hm₁).2 x hm₁ hm₂
          exact False.elim (hne (by rw [hq]))
        · exact labelsDisjoint_iff.mpr (Or.inl ⟨x, y, rfl, rfl, hxy⟩)
      · have h1' := (hL q₁ q₂ x hm₁).2
        have h2' := (hR q₁' q₂ y hm₂).2
        rw [h1'] at h2'
        cases h2'
      · have h1' := (hR q₁ q₂ x hm₁).2
        have h2' := (hL q₁' q₂ y hm₂).2
        rw [h1'] at h2'
        cases h2'
      · by_cases hxy : x = y
        · subst hxy
          have hq := hbwdR q₂ (hR q₁ q₂ x hm₁).2 x hm₁ hm₂
          exact False.elim (hne (by rw [hq]))
        · exact labelsDisjoint_iff.mpr (Or.inr ⟨x, y, rfl, rfl, hxy⟩)
    exact isReversible_iff.mpr ⟨hdet, hbwd⟩

/-! ### Palindromes Are in `2rev1LIN` (`main.tex:58, 468`) -/

/-- The language of palindromes over any finite alphabet `V` belongs to `2rev1LIN`
(`main.tex:58, 468`): state `none` reads any `a ∈ V` with head 1 to `some (e a)`, and `some (e a)`
reads `a` with head 2 back to `none`, with all states accepting. -/
theorem palindromes_mem_twoRev1LIN [Finite V] : palindromes V ∈ twoRev1LIN V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Q := Option (Fin (Fintype.card V))
  let A : TwoHeadAutomaton V Q :=
    { start := none
      step := fun q o₁ o₂ ↦
        match q, o₁, o₂ with
        | none, some a, none => {some (e a)}
        | some i, none, some b => if i = e b then {none} else ∅
        | _, _, _ => ∅
      accept := Set.univ }
  have h1 : A.IsOneLimited := by
    rw [isOneLimited_iff]
    intro q o₁ o₂ ⟨q', hm⟩
    cases q <;> cases o₁ <;> cases o₂ <;> simp [A] at hm ⊢
  have hrev : A.IsReversible := by
    rw [isReversible_of_isOneLimited_iff h1]
    refine ⟨fun q ↦ match q with
        | none => (some .right, some .left)
        | some _ => (some .left, some .right),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q q' a hm
      cases q with
      | none =>
        simp only [A, Set.mem_singleton_iff] at hm
        subst hm; simp
      | some _ => exact False.elim hm
    · intro q q' b hm
      cases q with
      | none => simp [A] at hm
      | some i =>
        simp only [A] at hm
        split_ifs at hm with h
        · simp only [Set.mem_singleton_iff] at hm
          subst hm; simp
        · exact False.elim hm
    · intro q hq a q₁ h₁ q₂ h₂
      cases q <;> simp [A] at hq h₁ h₂
      exact h₁.trans h₂.symm
    · intro q hq b q₁ h₁ q₂ h₂
      cases q with
      | none => simp at hq
      | some i =>
        simp only [A] at h₁ h₂
        split_ifs at h₁ h₂ with h
        · simp only [Set.mem_singleton_iff] at h₁ h₂
          exact h₁.trans h₂.symm
        · exact False.elim h₁
    · intro q hq a p₁ h₁ p₂ h₂
      cases q with
      | none => simp at hq
      | some c =>
        cases p₁ <;> cases p₂ <;> simp [A] at h₁ h₂ ⊢
    · intro q hq b p₁ h₁ p₂ h₂
      cases q with
      | some _ => simp at hq
      | none =>
        cases p₁ with
        | none => simp [A] at h₁
        | some i₁ =>
          cases p₂ with
          | none => simp [A] at h₂
          | some i₂ =>
            simp only [Set.mem_ofPred_eq, A] at h₁ h₂
            split_ifs at h₁ with h1'
            · split_ifs at h₂ with h2'
              · exact congrArg some (h1'.trans h2'.symm)
              · exact False.elim h₂
            · exact False.elim h₁
  rw [mem_twoRev1LIN_iff]
  refine ⟨Q, inferInstance, A, isReversibleOneLimited_iff.mpr ⟨hrev, h1⟩, ?_⟩
  ext w
  rw [mem_accepts_iff, mem_palindromes_iff]
  constructor
  · rintro ⟨qf, _, hreach⟩
    have haux : ∀ q w, A.Reaches (q, w) (qf, []) →
        (q = none → w = w.reverse) ∧
        (∀ a : V, q = some (e a) → a :: w = (a :: w).reverse) := by
      intro q w hr
      generalize hc₁ : (q, w) = c₁ at hr
      induction hr using Relation.ReflTransGen.head_induction_on generalizing q w with
      | refl =>
        rcases Prod.mk.inj hc₁ with ⟨_, rfl⟩
        exact ⟨fun _ ↦ rfl, fun a _ ↦ rfl⟩
      | @head u v hstep _ ih =>
        cases hc₁
        rcases ih (q := v.1) (w := v.2) rfl with ⟨ihN, ihS⟩
        rcases step_iff.mp hstep with ⟨o₁, o₂, hm, hw⟩
        dsimp only at hm hw
        cases q with
        | none =>
          cases o₁ <;> cases o₂ <;> simp only [A, Set.mem_empty_iff_false,
            Set.mem_singleton_iff] at hm
          rename_i a
          have hv : a :: v.2 = (a :: v.2).reverse := ihS a hm
          refine ⟨fun _ ↦ ?_, fun _ h ↦ by cases h⟩
          simpa [hw] using hv
        | some i =>
          cases o₁ <;> cases o₂ <;> simp only [A, Set.mem_empty_iff_false] at hm
          rename_i b
          split_ifs at hm with hib
          · simp only [Set.mem_singleton_iff] at hm
            have hv : v.2 = v.2.reverse := ihN hm
            refine ⟨fun h ↦ (by cases h), fun a ha ↦ ?_⟩
            have hea : e a = e b := (Option.some.inj ha).symm.trans hib
            have hab : a = b := e.injective hea
            subst hab
            simp only [hw, Option.toList_none, Option.toList_some, List.nil_append,
              List.reverse_cons, List.reverse_append, List.reverse_nil, List.cons_append]
            rw [← hv]
          · exact False.elim hm
    exact (haux none w hreach).1 rfl
  · intro hpal
    suffices h : ∀ n : ℕ, ∀ w : List V, w.length ≤ n → w = w.reverse →
        ∃ qf : Q, A.Reaches (none, w) (qf, []) by
      rcases h w.length w le_rfl hpal with ⟨qf, hq⟩
      exact ⟨qf, trivial, hq⟩
    intro n
    induction n with
    | zero =>
      intro w hlen _
      have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hw
      exact ⟨none, .refl⟩
    | succ m ih =>
      intro w hlen hpal
      cases w with
      | nil => exact ⟨none, .refl⟩
      | cons a rest =>
        cases rest with
        | nil =>
          exact ⟨some (e a), Relation.ReflTransGen.single
            (step_iff.mpr ⟨some a, none, by simp [A], by simp⟩)⟩
        | cons x xs =>
          have hne : x :: xs ≠ [] := List.cons_ne_nil _ _
          have hsplit : x :: xs = (x :: xs).dropLast ++ [(x :: xs).getLast hne] :=
            (List.dropLast_append_getLast hne).symm
          set mid := (x :: xs).dropLast
          set last := (x :: xs).getLast hne
          have hpal' : a :: (mid ++ [last]) = (a :: (mid ++ [last])).reverse := by
            rwa [hsplit] at hpal
          simp only [List.reverse_cons, List.reverse_append, List.reverse_nil,
            List.nil_append, List.cons_append, List.cons.injEq] at hpal'
          rcases hpal' with ⟨hal, hmid_eq⟩
          have hlast_eq : last = a := hal.symm
          rw [hlast_eq] at hmid_eq hsplit
          have hmid_pal : mid = mid.reverse := List.append_cancel_right hmid_eq
          have hmid_len : mid.length ≤ m := by
            have hl1 : (x :: xs).length = mid.length + 1 := by
              have := congrArg List.length hsplit
              simpa using this
            simp only [List.length_cons] at hlen hl1
            omega
          rcases ih mid hmid_len hmid_pal with ⟨qf, hqf⟩
          have hs1 : A.Step (none, a :: (mid ++ [a])) (some (e a), mid ++ [a]) :=
            step_iff.mpr ⟨some a, none, by simp [A], by simp⟩
          have hs2 : A.Step (some (e a), mid ++ [a]) (none, mid) :=
            step_iff.mpr ⟨none, some a, by simp [A], by simp⟩
          rw [hsplit]
          exact ⟨qf, Relation.ReflTransGen.head hs1 (Relation.ReflTransGen.head hs2 hqf)⟩

end StateClassification

end Papers.arxiv_2507_15317
