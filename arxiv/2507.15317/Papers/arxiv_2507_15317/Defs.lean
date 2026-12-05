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

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.Language
public import Mathlib.Logic.Relation

import Mathlib.Data.List.Basic

/-!
# Core Definitions for Reversible 2-Head Automata

This module defines non-deterministic, deterministic (D-2H), backward deterministic, reversible
(R-2H), 1-limited (R1-2H), and complete (RC-2H) 2-head finite automata, their accepted language
families (`2detLIN`, `2revLIN`, `2rev1LIN`, `2CrevLIN`), linear and left deterministic linear
grammars (`LIN`, `LDLL`), and the benchmark languages studied in Benedek Nagy and Walaa Yasin,
"On some Classes of Reversible 2-head Automata" (`arXiv:2507.15317`).

## Main definitions

* `TwoHeadAutomaton`: 2-head finite automaton `(Q, q₀, V, δ, F)` reading an input word from both
  ends (Definition 1, `main.tex:105–112`).
* `Config`: full tape configuration recording the already-read prefix, current state, unread middle
  word, and already-read suffix.
* `TwoHeadAutomaton.Step` / `TwoHeadAutomaton.ConfigStep`: single computation step on `(q, w)`
  and on full configurations.
* `TwoHeadAutomaton.IsDeterministic`, `IsBackwardDeterministic`, `IsReversible`, `IsOneLimited`,
  `IsComplete`: Definitions 2, 3, 4, 6, and 7 (`main.tex:123–125, 149–151, 187–189, 274–281,
  360–364`).
* `twoDetLIN`, `twoRevLIN`, `twoRev1LIN`, `twoCrevLIN`: the language classes accepted by finite
  D-2H, R-2H, R1-2H, and RC-2H automata.
* `IsLinearGrammar`, `IsLeftDeterministicLinear`, `linLang`, `ldll`: linear and left deterministic
  linear grammars and languages on Mathlib's `ContextFreeGrammar` (Definition 5,
  `main.tex:256–260`).
* `langAB`, `langWcbn`, `langBA`, `langABAC`, `langBinarySep`, `palindromes`: the benchmark
  languages used for hierarchy separations.
-/

public section

namespace Papers.arxiv_2507_15317

/-! ### 2-Head Finite Automata -/

/-- A non-deterministic 2-head finite automaton `(Q, q₀, V, δ, F)` reading an input word from
both ends simultaneously (`main.tex:105–112`, Definition 1). Here `none : Option V` represents
`λ` (the head stays stationary) and `some a : Option V` represents reading letter `a ∈ V`. -/
@[ext]
structure TwoHeadAutomaton (V Q : Type*) where
  /-- Initial state `q₀ ∈ Q`. -/
  start : Q
  /-- Transition function `δ : Q × (V ∪ {λ}) × (V ∪ {λ}) → 2^Q`. -/
  step : Q → Option V → Option V → Set Q
  /-- Set of accepting (final) states `F ⊆ Q`. -/
  accept : Set Q

/-- Full tape configuration `(u, q, w, v)` of a 2-head automaton: `u` has been read from the left
by head 1, `q` is the current state, `w` is the remaining unread input, and `v` has been read
from the right by head 2 (so the full input word is `u ++ w ++ v`). -/
@[ext]
structure Config (V Q : Type*) where
  /-- Prefix already read by the first (left-to-right) head. -/
  leftRead : List V
  /-- Current control state. -/
  state : Q
  /-- Remaining unread middle portion of the input word. -/
  unread : List V
  /-- Suffix already read by the second (right-to-left) head. -/
  rightRead : List V

namespace TwoHeadAutomaton

variable {V Q : Type*}

/-- One-step computation relation `(q, w) ⇒ (q', w')` on state-word pairs (`main.tex:117`):
`(q, a w' b) ⇒ (p, w')` when `p ∈ δ(q, (a, b))`. -/
def Step (A : TwoHeadAutomaton V Q) (c₁ c₂ : Q × List V) : Prop :=
  ∃ a b : Option V, c₂.1 ∈ A.step c₁.1 a b ∧ c₁.2 = a.toList ++ c₂.2 ++ b.toList

/-- Reflexive-transitive closure `(q, w) ⇒* (q', w')` of the computation step relation. -/
abbrev Reaches (A : TwoHeadAutomaton V Q) : Q × List V → Q × List V → Prop :=
  Relation.ReflTransGen A.Step

/-- One-step computation relation on full tape configurations `(u, q, w, v)` recording which
head read which symbol (`main.tex:117, 150`). -/
def ConfigStep (A : TwoHeadAutomaton V Q) (c₁ c₂ : Config V Q) : Prop :=
  ∃ a b : Option V,
    c₂.state ∈ A.step c₁.state a b ∧
    c₁.unread = a.toList ++ c₂.unread ++ b.toList ∧
    c₂.leftRead = c₁.leftRead ++ a.toList ∧
    c₂.rightRead = b.toList ++ c₁.rightRead

/-- Reflexive-transitive closure of `ConfigStep`. -/
abbrev ConfigReaches (A : TwoHeadAutomaton V Q) : Config V Q → Config V Q → Prop :=
  Relation.ReflTransGen A.ConfigStep

/-- The language `L(A)` accepted by a 2-head finite automaton (`main.tex:117`):
`w ∈ L(A)` iff `(q₀, w) ⇒* (q, λ)` for some `q ∈ F`. -/
def accepts (A : TwoHeadAutomaton V Q) : Language V :=
  { w : List V | ∃ q ∈ A.accept, A.Reaches (A.start, w) (q, []) }

/-- A state `q` is reachable in `A` if some computation from `(q₀, w)` visits `q`
(`main.tex:120`). -/
def Reachable (A : TwoHeadAutomaton V Q) (q : Q) : Prop :=
  ∃ w w' : List V, A.Reaches (A.start, w) (q, w')

/-- Standing reachability condition (`main.tex:120, 147`): every state of `A` is reachable
from `q₀`. -/
def AllStatesReachable (A : TwoHeadAutomaton V Q) : Prop :=
  ∀ q : Q, A.Reachable q

/-- A state `q` is useful (co-reachable) if some computation from `(q, w)` reaches an accepting
configuration `(q_f, [])` (`main.tex:308`). -/
def Useful (A : TwoHeadAutomaton V Q) (q : Q) : Prop :=
  ∃ w : List V, ∃ qf ∈ A.accept, A.Reaches (q, w) (qf, [])

/-- An automaton is trim if every state is both reachable and useful (`main.tex:308`). -/
def IsTrim (A : TwoHeadAutomaton V Q) : Prop :=
  A.AllStatesReachable ∧ ∀ q : Q, A.Useful q

/-- One-step transition edge in the state graph of `A` (ignoring the tape content). -/
def GraphEdge (A : TwoHeadAutomaton V Q) (p q : Q) : Prop :=
  ∃ a b : Option V, q ∈ A.step p a b

/-- Reachability in the transition graph of `A`. -/
abbrev GraphReaches (A : TwoHeadAutomaton V Q) : Q → Q → Prop :=
  Relation.ReflTransGen A.GraphEdge

/-- A 2-head automaton is `λ`-free if it has no `(λ, λ)`-transitions (`main.tex:121`). -/
def IsLambdaFree (A : TwoHeadAutomaton V Q) : Prop :=
  ∀ q : Q, A.step q none none = ∅

/-- A 2-head finite automaton is deterministic (D-2H) if for every configuration, at most one
transition step can occur and every transition step consumes at least one input letter
(`main.tex:123–125`, Definition 2). -/
def IsDeterministic (A : TwoHeadAutomaton V Q) : Prop :=
  (∀ c₁ c₂, A.ConfigStep c₁ c₂ → c₁.unread ≠ c₂.unread) ∧
  (∀ c c₁ c₂, A.ConfigStep c c₁ → A.ConfigStep c c₂ → c₁ = c₂)

/-- A 2-head finite automaton is backward deterministic if every full configuration `(u, q', w', v)`
(recording the already-read prefix and suffix) has at most one predecessor configuration
(`main.tex:149–151`, Definition 3). -/
def IsBackwardDeterministic (A : TwoHeadAutomaton V Q) : Prop :=
  ∀ c c₁ c₂, A.ConfigStep c₁ c → A.ConfigStep c₂ c → c₁ = c₂

/-- A 2-head finite automaton is reversible (R-2H) if it is both deterministic and backward
deterministic (`main.tex:187–189`, Definition 4). -/
def IsReversible (A : TwoHeadAutomaton V Q) : Prop :=
  A.IsDeterministic ∧ A.IsBackwardDeterministic

/-- A 2-head finite automaton is 1-limited if every transition reads exactly one symbol (either
`(a, λ)` or `(λ, b)` for `a, b ∈ V`) (`main.tex:274–282`, Definition 6). -/
def IsOneLimited (A : TwoHeadAutomaton V Q) : Prop :=
  ∀ q : Q, ∀ a b : Option V, (A.step q a b).Nonempty → a.isSome ≠ b.isSome

/-- A 1-limited reversible 2-head finite automaton (R1-2H) (`main.tex:279`). -/
def IsReversibleOneLimited (A : TwoHeadAutomaton V Q) : Prop :=
  A.IsReversible ∧ A.IsOneLimited

/-- A deterministic 2-head finite automaton is complete if from every configuration with a
nonempty unread word, there is a valid transition step (hence a unique one)
(`main.tex:360–364`, Definition 7). -/
def IsComplete (A : TwoHeadAutomaton V Q) : Prop :=
  A.IsDeterministic ∧ ∀ c : Config V Q, c.unread ≠ [] → ∃ c', A.ConfigStep c c'

/-- A complete reversible 2-head finite automaton (RC-2H) (`main.tex:363`). -/
def IsReversibleComplete (A : TwoHeadAutomaton V Q) : Prop :=
  A.IsReversible ∧ A.IsComplete

/-- Swap the roles of the first and second heads in a 2-head automaton:
`δ'(q, (a, b)) = δ(q, (b, a))` (`main.tex:177–179`, Lemma 1). -/
@[expose, simps]
def swapHeads (A : TwoHeadAutomaton V Q) : TwoHeadAutomaton V Q where
  start := A.start
  step q a b := A.step q b a
  accept := A.accept

/-- Complement the accepting state set of a 2-head automaton: `F' = Q \ F`
(`main.tex:439`, Theorem 10). -/
@[expose, simps]
def compl (A : TwoHeadAutomaton V Q) : TwoHeadAutomaton V Q where
  start := A.start
  step := A.step
  accept := A.acceptᶜ

/-! ### Semantic Interface Lemmas -/

/-- Characterization of `Step`. -/
lemma step_iff {A : TwoHeadAutomaton V Q} {c₁ c₂ : Q × List V} :
    A.Step c₁ c₂ ↔
      ∃ a b : Option V, c₂.1 ∈ A.step c₁.1 a b ∧ c₁.2 = a.toList ++ c₂.2 ++ b.toList :=
  Iff.rfl

/-- Constructor for `Step`. -/
lemma step_mk {A : TwoHeadAutomaton V Q} {q q' : Q} {a b : Option V} {w' : List V}
    (h : q' ∈ A.step q a b) : A.Step (q, a.toList ++ w' ++ b.toList) (q', w') :=
  ⟨a, b, h, rfl⟩

/-- Characterization of `ConfigStep`. -/
lemma configStep_iff {A : TwoHeadAutomaton V Q} {c₁ c₂ : Config V Q} :
    A.ConfigStep c₁ c₂ ↔
      ∃ a b : Option V,
        c₂.state ∈ A.step c₁.state a b ∧
        c₁.unread = a.toList ++ c₂.unread ++ b.toList ∧
        c₂.leftRead = c₁.leftRead ++ a.toList ∧
        c₂.rightRead = b.toList ++ c₁.rightRead :=
  Iff.rfl

/-- Constructor for `ConfigStep`. -/
lemma configStep_mk {A : TwoHeadAutomaton V Q} {u w' v : List V} {q q' : Q} {a b : Option V}
    (h : q' ∈ A.step q a b) :
    A.ConfigStep ⟨u, q, a.toList ++ w' ++ b.toList, v⟩
      ⟨u ++ a.toList, q', w', b.toList ++ v⟩ :=
  ⟨a, b, h, rfl, rfl, rfl⟩

/-- Membership in `A.accepts`. -/
lemma mem_accepts_iff {A : TwoHeadAutomaton V Q} {w : List V} :
    w ∈ A.accepts ↔ ∃ q ∈ A.accept, A.Reaches (A.start, w) (q, []) :=
  Iff.rfl

/-- Characterization of `Reachable`. -/
lemma reachable_iff {A : TwoHeadAutomaton V Q} {q : Q} :
    A.Reachable q ↔ ∃ w w' : List V, A.Reaches (A.start, w) (q, w') :=
  Iff.rfl

/-- Characterization of `AllStatesReachable`. -/
lemma allStatesReachable_iff {A : TwoHeadAutomaton V Q} :
    A.AllStatesReachable ↔ ∀ q : Q, A.Reachable q :=
  Iff.rfl

/-- Characterization of `Useful`. -/
lemma useful_iff {A : TwoHeadAutomaton V Q} {q : Q} :
    A.Useful q ↔ ∃ w : List V, ∃ qf ∈ A.accept, A.Reaches (q, w) (qf, []) :=
  Iff.rfl

/-- Characterization of `IsTrim`. -/
lemma isTrim_iff {A : TwoHeadAutomaton V Q} :
    A.IsTrim ↔ A.AllStatesReachable ∧ ∀ q : Q, A.Useful q :=
  Iff.rfl

/-- Characterization of `GraphEdge`. -/
lemma graphEdge_iff {A : TwoHeadAutomaton V Q} {p q : Q} :
    A.GraphEdge p q ↔ ∃ a b : Option V, q ∈ A.step p a b :=
  Iff.rfl

/-- Characterization of `IsLambdaFree`. -/
lemma isLambdaFree_iff {A : TwoHeadAutomaton V Q} :
    A.IsLambdaFree ↔ ∀ q : Q, A.step q none none = ∅ :=
  Iff.rfl

/-- Characterization of `IsDeterministic`. -/
lemma isDeterministic_iff_configStep {A : TwoHeadAutomaton V Q} :
    A.IsDeterministic ↔
      (∀ c₁ c₂, A.ConfigStep c₁ c₂ → c₁.unread ≠ c₂.unread) ∧
      (∀ c c₁ c₂, A.ConfigStep c c₁ → A.ConfigStep c c₂ → c₁ = c₂) :=
  Iff.rfl

/-- Every step of a deterministic automaton changes the unread word. -/
lemma IsDeterministic.unread_ne {A : TwoHeadAutomaton V Q} (h : A.IsDeterministic)
    {c₁ c₂ : Config V Q} (hs : A.ConfigStep c₁ c₂) : c₁.unread ≠ c₂.unread :=
  h.1 c₁ c₂ hs

/-- Determinism of `ConfigStep`. -/
lemma IsDeterministic.configStep_unique {A : TwoHeadAutomaton V Q} (h : A.IsDeterministic)
    {c c₁ c₂ : Config V Q} (h₁ : A.ConfigStep c c₁) (h₂ : A.ConfigStep c c₂) : c₁ = c₂ :=
  h.2 c c₁ c₂ h₁ h₂

/-- Characterization of `IsBackwardDeterministic`. -/
lemma isBackwardDeterministic_iff_configStep {A : TwoHeadAutomaton V Q} :
    A.IsBackwardDeterministic ↔ ∀ c c₁ c₂, A.ConfigStep c₁ c → A.ConfigStep c₂ c → c₁ = c₂ :=
  Iff.rfl

/-- Backward determinism of `ConfigStep`. -/
lemma IsBackwardDeterministic.configStep_unique {A : TwoHeadAutomaton V Q}
    (h : A.IsBackwardDeterministic) {c c₁ c₂ : Config V Q}
    (h₁ : A.ConfigStep c₁ c) (h₂ : A.ConfigStep c₂ c) : c₁ = c₂ :=
  h c c₁ c₂ h₁ h₂

/-- Characterization of `IsReversible`. -/
lemma isReversible_iff {A : TwoHeadAutomaton V Q} :
    A.IsReversible ↔ A.IsDeterministic ∧ A.IsBackwardDeterministic :=
  Iff.rfl

/-- Forward determinism of a reversible automaton. -/
lemma IsReversible.isDeterministic {A : TwoHeadAutomaton V Q} (h : A.IsReversible) :
    A.IsDeterministic :=
  h.1

/-- Backward determinism of a reversible automaton. -/
lemma IsReversible.isBackwardDeterministic {A : TwoHeadAutomaton V Q} (h : A.IsReversible) :
    A.IsBackwardDeterministic :=
  h.2

/-- Characterization of `IsOneLimited`. -/
lemma isOneLimited_iff {A : TwoHeadAutomaton V Q} :
    A.IsOneLimited ↔ ∀ q : Q, ∀ a b : Option V, (A.step q a b).Nonempty → a.isSome ≠ b.isSome :=
  Iff.rfl

/-- Characterization of `IsReversibleOneLimited`. -/
lemma isReversibleOneLimited_iff {A : TwoHeadAutomaton V Q} :
    A.IsReversibleOneLimited ↔ A.IsReversible ∧ A.IsOneLimited :=
  Iff.rfl

/-- Reversibility of an R1-2H automaton. -/
lemma IsReversibleOneLimited.isReversible {A : TwoHeadAutomaton V Q}
    (h : A.IsReversibleOneLimited) : A.IsReversible :=
  h.1

/-- One-limitedness of an R1-2H automaton. -/
lemma IsReversibleOneLimited.isOneLimited {A : TwoHeadAutomaton V Q}
    (h : A.IsReversibleOneLimited) : A.IsOneLimited :=
  h.2

/-- Characterization of `IsComplete`. -/
lemma isComplete_iff {A : TwoHeadAutomaton V Q} :
    A.IsComplete ↔ A.IsDeterministic ∧ ∀ c : Config V Q, c.unread ≠ [] → ∃ c', A.ConfigStep c c' :=
  Iff.rfl

/-- Determinism of a complete automaton. -/
lemma IsComplete.isDeterministic {A : TwoHeadAutomaton V Q} (h : A.IsComplete) :
    A.IsDeterministic :=
  h.1

/-- Every nonempty configuration in a complete automaton has a successor `ConfigStep`. -/
lemma IsComplete.exists_configStep {A : TwoHeadAutomaton V Q} (h : A.IsComplete)
    (c : Config V Q) (hw : c.unread ≠ []) : ∃ c', A.ConfigStep c c' :=
  h.2 c hw

/-- Every nonempty state-word pair in a complete automaton has a successor `Step`. -/
lemma IsComplete.exists_step {A : TwoHeadAutomaton V Q} (h : A.IsComplete)
    (q : Q) {w : List V} (hw : w ≠ []) : ∃ q' w', A.Step (q, w) (q', w') := by
  rcases h.2 ⟨[], q, w, []⟩ hw with ⟨c', hcs⟩
  rcases hcs with ⟨a, b, hmem, hu, _, _⟩
  exact ⟨c'.state, c'.unread, a, b, hmem, hu⟩

/-- Characterization of `IsReversibleComplete`. -/
lemma isReversibleComplete_iff {A : TwoHeadAutomaton V Q} :
    A.IsReversibleComplete ↔ A.IsReversible ∧ A.IsComplete :=
  Iff.rfl

/-- Reversibility of an RC-2H automaton. -/
lemma IsReversibleComplete.isReversible {A : TwoHeadAutomaton V Q} (h : A.IsReversibleComplete) :
    A.IsReversible :=
  h.1

/-- Completeness of an RC-2H automaton. -/
lemma IsReversibleComplete.isComplete {A : TwoHeadAutomaton V Q} (h : A.IsReversibleComplete) :
    A.IsComplete :=
  h.2

/-- `Option.toList` has length at most 1, so reversing it is the identity. -/
@[simp]
lemma option_toList_reverse (o : Option V) : o.toList.reverse = o.toList := by
  cases o <;> rfl

/-- Equality of `Option.toList` implies equality of options. -/
lemma option_toList_injective : Function.Injective (Option.toList (α := V)) := by
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Length of `Option.toList` is positive iff the option is `some`. -/
lemma option_toList_ne_nil_iff {o : Option V} : o.toList ≠ [] ↔ o.isSome = true := by
  cases o <;> simp

/-- A `ConfigStep` preserves the full input word `leftRead ++ unread ++ rightRead`. -/
lemma ConfigStep.input_eq {A : TwoHeadAutomaton V Q} {c₁ c₂ : Config V Q}
    (h : A.ConfigStep c₁ c₂) :
    c₂.leftRead ++ c₂.unread ++ c₂.rightRead = c₁.leftRead ++ c₁.unread ++ c₁.rightRead := by
  rcases h with ⟨a, b, _, hu, hl, hr⟩
  rw [hl, hr, hu]
  simp [List.append_assoc]

/-- `ConfigReaches` preserves the full input word `leftRead ++ unread ++ rightRead`. -/
lemma ConfigReaches.input_eq {A : TwoHeadAutomaton V Q} {c₁ c₂ : Config V Q}
    (h : A.ConfigReaches c₁ c₂) :
    c₂.leftRead ++ c₂.unread ++ c₂.rightRead = c₁.leftRead ++ c₁.unread ++ c₁.rightRead := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact hstep.input_eq.trans ih

/-- A `ConfigStep` projects to a `Step` on `(state, unread)`. -/
lemma ConfigStep.toStep {A : TwoHeadAutomaton V Q} {c₁ c₂ : Config V Q}
    (h : A.ConfigStep c₁ c₂) : A.Step (c₁.state, c₁.unread) (c₂.state, c₂.unread) := by
  rcases h with ⟨a, b, hmem, hu, _, _⟩
  exact ⟨a, b, hmem, hu⟩

/-- `ConfigReaches` projects to `Reaches` on `(state, unread)`. -/
lemma ConfigReaches.toReaches {A : TwoHeadAutomaton V Q} {c₁ c₂ : Config V Q}
    (h : A.ConfigReaches c₁ c₂) : A.Reaches (c₁.state, c₁.unread) (c₂.state, c₂.unread) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.toStep

/-- A `Step` lifts to a `ConfigStep` for any already-read prefix `u` and suffix `v`. -/
lemma Step.lift_config {A : TwoHeadAutomaton V Q} {q₁ q₂ : Q} {w₁ w₂ : List V}
    (h : A.Step (q₁, w₁) (q₂, w₂)) (u v : List V) :
    ∃ u' v', A.ConfigStep ⟨u, q₁, w₁, v⟩ ⟨u', q₂, w₂, v'⟩ := by
  rcases h with ⟨a, b, hmem, hw⟩
  exact ⟨u ++ a.toList, b.toList ++ v, a, b, hmem, hw, rfl, rfl⟩

/-- `Reaches` lifts to `ConfigReaches` for any already-read prefix `u` and suffix `v`. -/
lemma Reaches.lift_config {A : TwoHeadAutomaton V Q} {q₁ q₂ : Q} {w₁ w₂ : List V}
    (h : A.Reaches (q₁, w₁) (q₂, w₂)) (u v : List V) :
    ∃ u' v', A.ConfigReaches ⟨u, q₁, w₁, v⟩ ⟨u', q₂, w₂, v'⟩ := by
  generalize hc₂ : (q₂, w₂) = c₂ at h
  induction h generalizing q₂ w₂ with
  | refl =>
    cases hc₂
    exact ⟨u, v, .refl⟩
  | @tail d₂ d₃ _ hstep ih =>
    cases hc₂
    rcases ih (q₂ := d₂.1) (w₂ := d₂.2) rfl with ⟨u₂, v₂, hcr⟩
    rcases hstep.lift_config u₂ v₂ with ⟨u₃, v₃, hcs⟩
    exact ⟨u₃, v₃, hcr.tail hcs⟩

/-- Context-independence of `Step`: replacing the unread interior preserves a step. -/
lemma Step.frame_middle {A : TwoHeadAutomaton V Q} {q₁ q₂ : Q} {w₁ w₂ m : List V}
    (h : A.Step (q₁, w₁) (q₂, w₂)) :
    ∃ u v, w₁ = u ++ w₂ ++ v ∧ A.Step (q₁, u ++ m ++ v) (q₂, m) := by
  rcases h with ⟨a, b, hmem, hw⟩
  exact ⟨a.toList, b.toList, hw, a, b, hmem, rfl⟩

/-- Framing a multi-step computation `Reaches`: if `(q₁, w₁) ⇒* (q₂, w₂)`, then there exist
`u, v` with `w₁ = u ++ w₂ ++ v` such that `(q₁, u ++ m ++ v) ⇒* (q₂, m)` for every middle word
`m`. -/
lemma Reaches.exists_frame {A : TwoHeadAutomaton V Q} {q₁ q₂ : Q} {w₁ w₂ : List V}
    (h : A.Reaches (q₁, w₁) (q₂, w₂)) :
    ∃ u v : List V, w₁ = u ++ w₂ ++ v ∧ ∀ m : List V, A.Reaches (q₁, u ++ m ++ v) (q₂, m) := by
  generalize hc₂ : (q₂, w₂) = c₂ at h
  induction h generalizing q₂ w₂ with
  | refl =>
    cases hc₂
    exact ⟨[], [], by simp, fun m ↦ by simpa using Relation.ReflTransGen.refl⟩
  | @tail d₂ d₃ _ hstep ih =>
    cases hc₂
    rcases ih (q₂ := d₂.1) (w₂ := d₂.2) rfl with ⟨u₁, v₁, hw₁, hrun₁⟩
    rcases hstep with ⟨a, b, hmem, hw₂⟩
    refine ⟨u₁ ++ a.toList, b.toList ++ v₁, ?_, fun m ↦ ?_⟩
    · rw [hw₁, hw₂]
      simp [List.append_assoc]
    · have h1 := hrun₁ (a.toList ++ m ++ b.toList)
      have h2 : A.Step (d₂.1, a.toList ++ m ++ b.toList) (q₂, m) := ⟨a, b, hmem, rfl⟩
      have heq : (u₁ ++ a.toList) ++ m ++ (b.toList ++ v₁) =
          u₁ ++ (a.toList ++ m ++ b.toList) ++ v₁ := by
        simp [List.append_assoc]
      rw [heq]
      exact h1.tail h2

/-- A computation `ConfigReaches c₁ c₂` reads exact prefix `p` and suffix `s` with
`c₂.leftRead = c₁.leftRead ++ p`, `c₂.rightRead = s ++ c₁.rightRead`,
`c₁.unread = p ++ c₂.unread ++ s`, and works for any middle word `m`. -/
lemma ConfigReaches.exists_read_parts {A : TwoHeadAutomaton V Q} {c₁ c₂ : Config V Q}
    (h : A.ConfigReaches c₁ c₂) :
    ∃ p s : List V,
      c₂.leftRead = c₁.leftRead ++ p ∧
      c₂.rightRead = s ++ c₁.rightRead ∧
      c₁.unread = p ++ c₂.unread ++ s ∧
      ∀ m : List V, A.Reaches (c₁.state, p ++ m ++ s) (c₂.state, m) := by
  induction h with
  | refl =>
    exact ⟨[], [], by simp, by simp, by simp, fun m ↦ by simpa using Relation.ReflTransGen.refl⟩
  | @tail d₂ d₃ _ hstep ih =>
    rcases ih with ⟨p, s, hl, hr, hu, hrun⟩
    rcases hstep with ⟨a, b, hmem, hu₂, hl₂, hr₂⟩
    refine ⟨p ++ a.toList, b.toList ++ s, ?_, ?_, ?_, fun m ↦ ?_⟩
    · rw [hl₂, hl, List.append_assoc]
    · rw [hr₂, hr, List.append_assoc]
    · rw [hu, hu₂]
      simp [List.append_assoc]
    · have h1 := hrun (a.toList ++ m ++ b.toList)
      have h2 : A.Step (d₂.state, a.toList ++ m ++ b.toList) (d₃.state, m) := ⟨a, b, hmem, rfl⟩
      have heq : (p ++ a.toList) ++ m ++ (b.toList ++ s) =
          p ++ (a.toList ++ m ++ b.toList) ++ s := by
        simp [List.append_assoc]
      rw [heq]
      exact h1.tail h2

/-- A transition-graph path `GraphReaches p q` is realized by some input word `w` with
`Reaches (p, w) (q, [])`. -/
lemma GraphReaches.exists_word_reaches {A : TwoHeadAutomaton V Q} {p q : Q}
    (h : A.GraphReaches p q) : ∃ w : List V, A.Reaches (p, w) (q, []) := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | @tail r s _ hedge ih =>
    rcases ih with ⟨w, hw⟩
    rcases hedge with ⟨a, b, hmem⟩
    rcases hw.exists_frame with ⟨u, v, _, hframe⟩
    refine ⟨u ++ (a.toList ++ b.toList) ++ v, ?_⟩
    have h1 := hframe (a.toList ++ b.toList)
    have h2 : A.Step (r, a.toList ++ b.toList) (s, []) := ⟨a, b, hmem, by simp⟩
    exact h1.tail h2

/-- Conversely, `Reaches (p, w) (q, w')` induces `GraphReaches p q`. -/
lemma Reaches.toGraphReaches {A : TwoHeadAutomaton V Q} {p q : Q} {w w' : List V}
    (h : A.Reaches (p, w) (q, w')) : A.GraphReaches p q := by
  generalize hc₂ : (q, w') = c₂ at h
  induction h generalizing q w' with
  | refl =>
    cases hc₂
    exact .refl
  | @tail d₂ d₃ _ hstep ih =>
    cases hc₂
    rcases hstep with ⟨a, b, hmem, _⟩
    exact (ih (q := d₂.1) (w' := d₂.2) rfl).tail ⟨a, b, hmem⟩

/-- Reachability via configurations is equivalent to reachability in the state transition graph. -/
lemma reachable_iff_graphReaches {A : TwoHeadAutomaton V Q} {q : Q} :
    A.Reachable q ↔ A.GraphReaches A.start q := by
  constructor
  · rintro ⟨w, w', h⟩
    exact h.toGraphReaches
  · intro h
    rcases h.exists_word_reaches with ⟨w, hw⟩
    exact ⟨w, [], hw⟩

/-- `swapHeads` is an involution. -/
@[simp]
lemma swapHeads_swapHeads (A : TwoHeadAutomaton V Q) : A.swapHeads.swapHeads = A := by
  ext <;> rfl

/-- `compl` is an involution. -/
@[simp]
lemma compl_compl (A : TwoHeadAutomaton V Q) : A.compl.compl = A := by
  ext <;> simp [compl]

/-- Full-configuration reversal involution `(u, q, w, v) ↦ (v.reverse, q, w.reverse, u.reverse)`
used to conjugate `A.ConfigStep` and `A.swapHeads.ConfigStep`. -/
@[expose, simps]
def reverseConfig (c : Config V Q) : Config V Q where
  leftRead := c.rightRead.reverse
  state := c.state
  unread := c.unread.reverse
  rightRead := c.leftRead.reverse

/-- `reverseConfig` is an involution. -/
@[simp]
lemma reverseConfig_reverseConfig (c : Config V Q) : reverseConfig (reverseConfig c) = c := by
  ext <;> simp [reverseConfig]

/-- `reverseConfig` is injective. -/
lemma reverseConfig_injective : Function.Injective (reverseConfig (V := V) (Q := Q)) :=
  Function.LeftInverse.injective reverseConfig_reverseConfig

/-- `ConfigStep` in `A.swapHeads` corresponds to `ConfigStep` in `A` via `reverseConfig`. -/
lemma configStep_swapHeads_iff {A : TwoHeadAutomaton V Q} {c₁ c₂ : Config V Q} :
    A.swapHeads.ConfigStep c₁ c₂ ↔ A.ConfigStep (reverseConfig c₁) (reverseConfig c₂) := by
  constructor
  · rintro ⟨a, b, hmem, hu, hl, hr⟩
    refine ⟨b, a, hmem, ?_, ?_, ?_⟩
    · simp only [reverseConfig_unread, hu, List.reverse_append, option_toList_reverse,
        List.append_assoc]
    · simp only [reverseConfig_leftRead, hr, List.reverse_append, option_toList_reverse]
    · simp only [reverseConfig_rightRead, hl, List.reverse_append, option_toList_reverse]
  · rintro ⟨b, a, hmem, hu, hl, hr⟩
    refine ⟨a, b, hmem, ?_, ?_, ?_⟩
    · have h := congrArg List.reverse hu
      simpa [reverseConfig, List.reverse_append, List.append_assoc] using h
    · have h := congrArg List.reverse hr
      simpa [reverseConfig, List.reverse_append] using h
    · have h := congrArg List.reverse hl
      simpa [reverseConfig, List.reverse_append] using h

/-- `Step` in `A.swapHeads` corresponds to reversing the words in `A.Step`. -/
lemma step_swapHeads_iff {A : TwoHeadAutomaton V Q} {q₁ q₂ : Q} {w₁ w₂ : List V} :
    A.swapHeads.Step (q₁, w₁) (q₂, w₂) ↔ A.Step (q₁, w₁.reverse) (q₂, w₂.reverse) := by
  constructor
  · rintro ⟨a, b, hmem, hw⟩
    refine ⟨b, a, hmem, ?_⟩
    dsimp only at hw ⊢
    rw [hw]
    simp [List.reverse_append, List.append_assoc]
  · rintro ⟨b, a, hmem, hw⟩
    refine ⟨a, b, hmem, ?_⟩
    dsimp only at hw ⊢
    have h := congrArg List.reverse hw
    simpa [List.reverse_append, List.append_assoc] using h

/-- In a `λ`-free automaton, every `ConfigStep` strictly shortens the unread word. -/
lemma ConfigStep.unread_length_lt {A : TwoHeadAutomaton V Q} (hfree : A.IsLambdaFree)
    {c₁ c₂ : Config V Q} (h : A.ConfigStep c₁ c₂) : c₂.unread.length < c₁.unread.length := by
  rcases h with ⟨a, b, hmem, hu, _, _⟩
  cases a <;> cases b
  · exfalso
    rw [hfree] at hmem
    exact hmem
  · simp [hu]
  · simp [hu]
  · simp [hu]
    omega

/-- In a deterministic automaton, there are no `(λ, λ)`-transitions. -/
lemma IsDeterministic.isLambdaFree {A : TwoHeadAutomaton V Q} (hdet : A.IsDeterministic) :
    A.IsLambdaFree := by
  intro q
  ext q'
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  have hstep : A.ConfigStep ⟨[], q, [], []⟩ ⟨[], q', [], []⟩ :=
    ⟨none, none, hmem, rfl, rfl, rfl⟩
  exact hdet.1 _ _ hstep rfl

/-- In a 1-limited automaton, there are no `(λ, λ)`-transitions. -/
lemma IsOneLimited.isLambdaFree {A : TwoHeadAutomaton V Q} (h1 : A.IsOneLimited) :
    A.IsLambdaFree := by
  intro q
  ext q'
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  exact (h1 q none none ⟨q', hmem⟩) rfl

/-- In a 1-limited automaton, there are no `(a, b)`-transitions with both `a, b ∈ V`. -/
lemma IsOneLimited.step_some_some_eq_empty {A : TwoHeadAutomaton V Q} (h1 : A.IsOneLimited)
    (q : Q) (a b : V) : A.step q (some a) (some b) = ∅ := by
  ext q'
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  exact (h1 q (some a) (some b) ⟨q', hmem⟩) rfl

/-- In a 1-limited automaton, every nonempty transition reads either left-only or right-only. -/
lemma IsOneLimited.left_or_right {A : TwoHeadAutomaton V Q} (h1 : A.IsOneLimited)
    {q q' : Q} {a b : Option V} (hmem : q' ∈ A.step q a b) :
    (∃ x : V, a = some x ∧ b = none) ∨ (∃ y : V, a = none ∧ b = some y) := by
  cases a with
  | none =>
    cases b with
    | none => exact False.elim ((h1 q none none ⟨q', hmem⟩) rfl)
    | some y => exact Or.inr ⟨y, rfl, rfl⟩
  | some x =>
    cases b with
    | none => exact Or.inl ⟨x, rfl, rfl⟩
    | some y => exact False.elim ((h1 q (some x) (some y) ⟨q', hmem⟩) rfl)

/-- In a `λ`-free automaton, `A.IsOneLimited` is equivalent to having no `(some a, some b)`
transitions (`main.tex:282`). -/
lemma isOneLimited_iff_of_isLambdaFree {A : TwoHeadAutomaton V Q} (hfree : A.IsLambdaFree) :
    A.IsOneLimited ↔ ∀ q a b, A.step q (some a) (some b) = ∅ := by
  constructor
  · intro h1 q a b
    exact h1.step_some_some_eq_empty q a b
  · intro h q a b ⟨q', hmem⟩
    cases a <;> cases b
    · rw [hfree] at hmem
      exact False.elim hmem
    · simp
    · simp
    · rw [h] at hmem
      exact False.elim hmem

/-- Every step in a deterministic automaton strictly decreases the length of the unread word. -/
lemma IsDeterministic.step_length_lt {A : TwoHeadAutomaton V Q} (hdet : A.IsDeterministic)
    {q₁ q₂ : Q} {w₁ w₂ : List V} (h : A.Step (q₁, w₁) (q₂, w₂)) : w₂.length < w₁.length := by
  rcases h.lift_config [] [] with ⟨_, _, hcs⟩
  exact hcs.unread_length_lt hdet.isLambdaFree

/-- If `(q, [])` has a `Step` in a `λ`-free automaton, contradiction. -/
lemma IsLambdaFree.not_step_nil {A : TwoHeadAutomaton V Q} (hfree : A.IsLambdaFree)
    (q q' : Q) (w' : List V) : ¬ A.Step (q, []) (q', w') := by
  intro h
  rcases h.lift_config [] [] with ⟨_, _, hcs⟩
  have hlt := hcs.unread_length_lt hfree
  simp at hlt

/-- In a `λ`-free automaton, `(q, []) ⇒* (q', w')` implies `q' = q` and `w' = []`. -/
lemma IsLambdaFree.reaches_nil_iff {A : TwoHeadAutomaton V Q} (hfree : A.IsLambdaFree)
    {q q' : Q} {w' : List V} : A.Reaches (q, []) (q', w') ↔ q' = q ∧ w' = [] := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with heq | ⟨c, hstep, _⟩
    · cases heq
      exact ⟨rfl, rfl⟩
    · exact False.elim (hfree.not_step_nil q c.1 c.2 hstep)
  · rintro ⟨rfl, rfl⟩
    exact .refl

/-- In a deterministic automaton, `ConfigStep` is deterministic, so `ConfigReaches` to an empty
unread word uniquely determines the final configuration. -/
lemma IsDeterministic.configReaches_empty_unique {A : TwoHeadAutomaton V Q}
    (hdet : A.IsDeterministic) {c c₁ c₂ : Config V Q}
    (h₁ : A.ConfigReaches c c₁) (h₂ : A.ConfigReaches c c₂)
    (he₁ : c₁.unread = []) (he₂ : c₂.unread = []) : c₁ = c₂ := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl =>
    cases h₂ using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ =>
      exfalso
      have hlt := hstep.unread_length_lt hdet.isLambdaFree
      rw [he₁] at hlt
      simp at hlt
  | @head x y hxy _ ih =>
    cases h₂ using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exfalso
      have hlt := hxy.unread_length_lt hdet.isLambdaFree
      rw [he₂] at hlt
      simp at hlt
    | head hxz hz =>
      have hyz : y = _ := hdet.2 x y _ hxy hxz
      subst hyz
      exact ih hz

/-- In a deterministic automaton, `Reaches (q, w) (q₁, [])` and `Reaches (q, w) (q₂, [])` imply
`q₁ = q₂`. -/
lemma IsDeterministic.reaches_empty_unique {A : TwoHeadAutomaton V Q}
    (hdet : A.IsDeterministic) {q q₁ q₂ : Q} {w : List V}
    (h₁ : A.Reaches (q, w) (q₁, [])) (h₂ : A.Reaches (q, w) (q₂, [])) : q₁ = q₂ := by
  rcases h₁.lift_config [] [] with ⟨u₁, v₁, hc₁⟩
  rcases h₂.lift_config [] [] with ⟨u₂, v₂, hc₂⟩
  have heq := hdet.configReaches_empty_unique hc₁ hc₂ rfl rfl
  exact congrArg Config.state heq

end TwoHeadAutomaton

/-! ### Language Families Accepted by 2-Head Finite Automata -/

/-- `2detLIN`: languages over `V` accepted by finite deterministic 2-head automata (D-2H)
(`main.tex:141–142`). -/
def twoDetLIN (V : Type*) : Set (Language V) :=
  { L | ∃ (Q : Type) (_ : Finite Q) (A : TwoHeadAutomaton V Q),
      A.IsDeterministic ∧ A.accepts = L }

/-- `2revLIN`: languages over `V` accepted by finite reversible 2-head automata (R-2H)
(`main.tex:187–189, 234`). -/
def twoRevLIN (V : Type*) : Set (Language V) :=
  { L | ∃ (Q : Type) (_ : Finite Q) (A : TwoHeadAutomaton V Q),
      A.IsReversible ∧ A.accepts = L }

/-- `2rev1LIN`: languages over `V` accepted by finite 1-limited reversible 2-head automata (R1-2H)
(`main.tex:279–280`). -/
def twoRev1LIN (V : Type*) : Set (Language V) :=
  { L | ∃ (Q : Type) (_ : Finite Q) (A : TwoHeadAutomaton V Q),
      A.IsReversibleOneLimited ∧ A.accepts = L }

/-- `2CrevLIN`: languages over `V` accepted by finite complete reversible 2-head automata (RC-2H)
(`main.tex:363`). -/
def twoCrevLIN (V : Type*) : Set (Language V) :=
  { L | ∃ (Q : Type) (_ : Finite Q) (A : TwoHeadAutomaton V Q),
      A.IsReversibleComplete ∧ A.accepts = L }

/-- Membership in `twoDetLIN`. -/
lemma mem_twoDetLIN_iff {V : Type*} {L : Language V} :
    L ∈ twoDetLIN V ↔
      ∃ (Q : Type) (_ : Finite Q) (A : TwoHeadAutomaton V Q),
        A.IsDeterministic ∧ A.accepts = L :=
  Iff.rfl

/-- Membership in `twoRevLIN`. -/
lemma mem_twoRevLIN_iff {V : Type*} {L : Language V} :
    L ∈ twoRevLIN V ↔
      ∃ (Q : Type) (_ : Finite Q) (A : TwoHeadAutomaton V Q),
        A.IsReversible ∧ A.accepts = L :=
  Iff.rfl

/-- Membership in `twoRev1LIN`. -/
lemma mem_twoRev1LIN_iff {V : Type*} {L : Language V} :
    L ∈ twoRev1LIN V ↔
      ∃ (Q : Type) (_ : Finite Q) (A : TwoHeadAutomaton V Q),
        A.IsReversibleOneLimited ∧ A.accepts = L :=
  Iff.rfl

/-- Membership in `twoCrevLIN`. -/
lemma mem_twoCrevLIN_iff {V : Type*} {L : Language V} :
    L ∈ twoCrevLIN V ↔
      ∃ (Q : Type) (_ : Finite Q) (A : TwoHeadAutomaton V Q),
        A.IsReversibleComplete ∧ A.accepts = L :=
  Iff.rfl

/-! ### Linear and Left Deterministic Linear Grammars (`ContextFreeGrammar`) -/

/-- A context-free grammar is linear if every production rule `A → u` has right-hand side in
`V* ∪ V* N V*` (`main.tex:99`). -/
def IsLinearGrammar {V : Type*} (g : ContextFreeGrammar V) : Prop :=
  ∀ r ∈ g.rules,
    (∃ u : List V, r.output = u.map Symbol.terminal) ∨
    (∃ (u v : List V) (T' : g.NT),
      r.output = u.map Symbol.terminal ++ [Symbol.nonterminal T'] ++ v.map Symbol.terminal)

/-- A left deterministic linear grammar (LDLG) is a linear context-free grammar where every rule
has the form `T → a T' u` or `T → λ`, and `(T, a)` uniquely determines `(T', u)`
(`main.tex:256–260`, Definition 5). -/
def IsLeftDeterministicLinear {V : Type*} (g : ContextFreeGrammar V) : Prop :=
  (∀ r ∈ g.rules,
    r.output = [] ∨
    ∃ (a : V) (T' : g.NT) (u : List V),
      r.output = Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal) ∧
  (∀ (T T' T'' : g.NT) (a : V) (u v : List V),
    ⟨T, Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩ ∈ g.rules →
    ⟨T, Symbol.terminal a :: Symbol.nonterminal T'' :: v.map Symbol.terminal⟩ ∈ g.rules →
    T' = T'' ∧ u = v)

/-- Characterization of `IsLinearGrammar`. -/
lemma isLinearGrammar_iff {V : Type*} {g : ContextFreeGrammar V} :
    IsLinearGrammar g ↔
      ∀ r ∈ g.rules,
        (∃ u : List V, r.output = u.map Symbol.terminal) ∨
        (∃ (u v : List V) (T' : g.NT),
          r.output =
            u.map Symbol.terminal ++ [Symbol.nonterminal T'] ++ v.map Symbol.terminal) :=
  Iff.rfl

/-- Characterization of `IsLeftDeterministicLinear`. -/
lemma isLeftDeterministicLinear_iff {V : Type*} {g : ContextFreeGrammar V} :
    IsLeftDeterministicLinear g ↔
      (∀ r ∈ g.rules,
        r.output = [] ∨
        ∃ (a : V) (T' : g.NT) (u : List V),
          r.output = Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal) ∧
      (∀ (T T' T'' : g.NT) (a : V) (u v : List V),
        ⟨T, Symbol.terminal a :: Symbol.nonterminal T' :: u.map Symbol.terminal⟩ ∈ g.rules →
        ⟨T, Symbol.terminal a :: Symbol.nonterminal T'' :: v.map Symbol.terminal⟩ ∈ g.rules →
        T' = T'' ∧ u = v) :=
  Iff.rfl

/-- Every LDLG is a linear context-free grammar. -/
lemma IsLeftDeterministicLinear.isLinearGrammar {V : Type*} {g : ContextFreeGrammar V}
    (hg : IsLeftDeterministicLinear g) : IsLinearGrammar g := by
  intro r hr
  rcases hg.1 r hr with hnil | ⟨a, T', u, hout⟩
  · left
    exact ⟨[], by simpa using hnil⟩
  · right
    exact ⟨[a], u, T', by simpa using hout⟩

/-- `LIN`: the class of linear context-free languages over `V` (`main.tex:99`). -/
def linLang (V : Type*) : Set (Language V) :=
  { L | ∃ g : ContextFreeGrammar V, IsLinearGrammar g ∧ g.language = L }

/-- `LDLL`: the class of left deterministic linear languages over `V` (`main.tex:262–263`). -/
def ldll (V : Type*) : Set (Language V) :=
  { L | ∃ g : ContextFreeGrammar V, IsLeftDeterministicLinear g ∧ g.language = L }

/-- Membership in `linLang`. -/
lemma mem_linLang_iff {V : Type*} {L : Language V} :
    L ∈ linLang V ↔ ∃ g : ContextFreeGrammar V, IsLinearGrammar g ∧ g.language = L :=
  Iff.rfl

/-- Membership in `ldll`. -/
lemma mem_ldll_iff {V : Type*} {L : Language V} :
    L ∈ ldll V ↔ ∃ g : ContextFreeGrammar V, IsLeftDeterministicLinear g ∧ g.language = L :=
  Iff.rfl

/-! ### Benchmark Languages -/

/-- Count of occurrences of letter `b` in word `w` (without requiring `[DecidableEq V]`). -/
noncomputable def letterCount {V : Type*} (b : V) (w : List V) : ℕ := by
  classical exact w.count b

/-- `letterCount` of the empty word is `0`. -/
@[simp]
lemma letterCount_nil {V : Type*} (b : V) : letterCount b [] = 0 := by
  classical simp [letterCount]

/-- `letterCount` distributes over `List.append`. -/
@[simp]
lemma letterCount_append {V : Type*} (b : V) (u v : List V) :
    letterCount b (u ++ v) = letterCount b u + letterCount b v := by
  classical simp [letterCount, List.count_append]

/-- `letterCount` of `b :: w` is `letterCount b w + 1`. -/
@[simp]
lemma letterCount_cons_self {V : Type*} (b : V) (w : List V) :
    letterCount b (b :: w) = letterCount b w + 1 := by
  classical simp [letterCount]

/-- `letterCount` of `x :: w` for `x ≠ b` equals `letterCount b w`. -/
lemma letterCount_cons_ne {V : Type*} {x b : V} (h : x ≠ b) (w : List V) :
    letterCount b (x :: w) = letterCount b w := by
  classical simp [letterCount, h]

/-- `letterCount` of `List.replicate n b` is `n`. -/
@[simp]
lemma letterCount_replicate_self {V : Type*} (b : V) (n : ℕ) :
    letterCount b (List.replicate n b) = n := by
  classical simp [letterCount]

/-- `letterCount` of `List.replicate n x` for `x ≠ b` is `0`. -/
lemma letterCount_replicate_ne {V : Type*} {x b : V} (h : x ≠ b) (n : ℕ) :
    letterCount b (List.replicate n x) = 0 := by
  classical simp [letterCount, List.count_replicate, h]

/-- `L_{ab} = { a^n b^m | n, m ≥ 0 }` (`main.tex:205, 463`). -/
def langAB {V : Type*} (a b : V) : Language V :=
  { w | ∃ n m : ℕ, w = List.replicate n a ++ List.replicate m b }

/-- Membership in `langAB`. -/
lemma mem_langAB_iff {V : Type*} {a b : V} {w : List V} :
    w ∈ langAB a b ↔ ∃ n m : ℕ, w = List.replicate n a ++ List.replicate m b :=
  Iff.rfl

/-- `L_{wcb^n} = { w c b^n | w ∈ {a, b}^*, |w|_b = n }` (`main.tex:342`). -/
def langWcbn {V : Type*} (a b c : V) : Language V :=
  { x | ∃ w : List V, (∀ y ∈ w, y = a ∨ y = b) ∧
      x = w ++ [c] ++ List.replicate (letterCount b w) b }

/-- Membership in `langWcbn`. -/
lemma mem_langWcbn_iff {V : Type*} {a b c : V} {x : List V} :
    x ∈ langWcbn a b c ↔
      ∃ w : List V, (∀ y ∈ w, y = a ∨ y = b) ∧
        x = w ++ [c] ++ List.replicate (letterCount b w) b :=
  Iff.rfl

/-- `L_{ba} = { b^n a^n, b^{n+1} a^n | n ≥ 0 }` (`main.tex:417`). -/
def langBA {V : Type*} (a b : V) : Language V :=
  { w | ∃ n : ℕ,
      w = List.replicate n b ++ List.replicate n a ∨
      w = List.replicate (n + 1) b ++ List.replicate n a }

/-- Membership in `langBA`. -/
lemma mem_langBA_iff {V : Type*} {a b : V} {w : List V} :
    w ∈ langBA a b ↔
      ∃ n : ℕ,
        w = List.replicate n b ++ List.replicate n a ∨
        w = List.replicate (n + 1) b ++ List.replicate n a :=
  Iff.rfl

/-- `L_{ab+ac} = { a^n b^n | n ≥ 1 } ∪ { a^n c^n | n ≥ 1 }` (Figure 1, `main.tex:501`). -/
def langABAC {V : Type*} (a b c : V) : Language V :=
  { w | ∃ n : ℕ, 1 ≤ n ∧
      (w = List.replicate n a ++ List.replicate n b ∨
       w = List.replicate n a ++ List.replicate n c) }

/-- Membership in `langABAC`. -/
lemma mem_langABAC_iff {V : Type*} {a b c : V} {w : List V} :
    w ∈ langABAC a b c ↔
      ∃ n : ℕ, 1 ≤ n ∧
        (w = List.replicate n a ++ List.replicate n b ∨
         w = List.replicate n a ++ List.replicate n c) :=
  Iff.rfl

/-- Binary-alphabet witness language `{ a^n b^n a | n ≥ 1 } ∪ { a^n b^{2n} b | n ≥ 1 }` separating
`LDLL` from `2detLIN` over any alphabet with at least two letters (`main.tex:457–459`). -/
def langBinarySep {V : Type*} (a b : V) : Language V :=
  { w | ∃ n : ℕ, 1 ≤ n ∧
      (w = List.replicate n a ++ List.replicate n b ++ [a] ∨
       w = List.replicate n a ++ List.replicate (2 * n) b ++ [b]) }

/-- Membership in `langBinarySep`. -/
lemma mem_langBinarySep_iff {V : Type*} {a b : V} {w : List V} :
    w ∈ langBinarySep a b ↔
      ∃ n : ℕ, 1 ≤ n ∧
        (w = List.replicate n a ++ List.replicate n b ++ [a] ∨
         w = List.replicate n a ++ List.replicate (2 * n) b ++ [b]) :=
  Iff.rfl

/-- The language of palindromes `{ w ∈ V^* | w = w^R }` (`main.tex:58, 468`). -/
def palindromes (V : Type*) : Language V :=
  { w | w = w.reverse }

/-- Membership in `palindromes`. -/
lemma mem_palindromes_iff {V : Type*} {w : List V} :
    w ∈ palindromes V ↔ w = w.reverse :=
  Iff.rfl

end Papers.arxiv_2507_15317
