module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Giuseppa Castiglione,
   Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi,
   "Universally Wheeler Languages", arXiv:2504.19537, https://arxiv.org/abs/2504.19537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Order.RelClasses

/-!
# Core Definitions for Universally Wheeler Languages

This module defines the automata-theoretic and language-theoretic carriers for
`arXiv:2504.19537` ("Universally Wheeler Languages" by Becker, Castiglione, D'Agostino,
Policriti, Prezza, Restivo, and Riccardi):

* Partial deterministic finite automata (`PDFA`), runs, reaching languages `I_q`,
  incoming labels `λ(q)`, completeness, trimmedness, minimality, and product automata `D²`.
* The canonical minimum complete DFA `D^c_L` (`minCompleteDFA`) and minimum trimmed DFA
  `D_L` (`minTrimmedDFA`) constructed directly on Mathlib's Myhill–Nerode left quotients.
* The co-lexicographical order `colexLt` / `colexLe` on `List α` for any `LinearOrder α`.
* Wheeler DFAs (`PDFA.IsWheelerDFA`), Wheeler languages `W(≤)` (`IsWheelerLanguage`),
  existentially Wheeler languages `EW` (`IsExistentiallyWheeler`), universally Wheeler
  languages `UW` (`IsUniversallyWheeler`), and intertwining relations `⋈_≤` and `⋈`.
* Definite (`IsDefinite`), reverse definite (`IsReverseDefinite`), and strictly locally
  testable (`IsStrictlyLocallyTestable`) languages.
* Witness tables `P[p, q]` (`PDFA.pTable`), approximated tables `P_{λ'}[p, q]`
  (`PDFA.pTableApprox`), and the directed graph `G = (V, E)` for deciding `UW`.

## Main definitions

* `Papers.arxiv_2504_19537.PDFA`
* `Papers.arxiv_2504_19537.minCompleteDFA`, `Papers.arxiv_2504_19537.minTrimmedDFA`
* `Papers.arxiv_2504_19537.colexLt`, `Papers.arxiv_2504_19537.colexLe`
* `Papers.arxiv_2504_19537.IsWheelerLanguage`, `Papers.arxiv_2504_19537.IsExistentiallyWheeler`,
  `Papers.arxiv_2504_19537.IsUniversallyWheeler`
* `Papers.arxiv_2504_19537.IsDefinite`, `Papers.arxiv_2504_19537.IsReverseDefinite`,
  `Papers.arxiv_2504_19537.IsStrictlyLocallyTestable`
* `Papers.arxiv_2504_19537.PDFA.pTable`, `Papers.arxiv_2504_19537.PDFA.pTableApprox`
-/

public section

namespace Papers.arxiv_2504_19537

open scoped Computability

universe u v w

/-! ### Partial deterministic finite automata -/

/-- A (possibly partial) deterministic finite automaton over alphabet `α` with state type `Q`.
The optional initial state `start = none` accommodates the empty trimmed automaton recognizing `∅`,
so that every regular language (including `∅`) has a canonical minimum trimmed DFA. -/
@[ext]
structure PDFA (α : Type u) (Q : Type v) where
  /-- Optional initial state (`none` for the empty trimmed automaton). -/
  start : Option Q
  /-- Partial transition function `δ : Q → α → Option Q`. -/
  step : Q → α → Option Q
  /-- Set of accepting (final) states. -/
  accept : Set Q

namespace PDFA

variable {α : Type u} {Q : Type v} {Q' : Type w}

/-- Extend the partial transition function `δ` to words starting from a state `q`. -/
@[expose]
def evalFrom (M : PDFA α Q) : Q → List α → Option Q
  | q, [] => some q
  | q, a :: l => (M.step q a).bind (fun q' => M.evalFrom q' l)

@[simp]
theorem evalFrom_nil (M : PDFA α Q) (q : Q) : M.evalFrom q [] = some q := rfl

@[simp]
theorem evalFrom_cons (M : PDFA α Q) (q : Q) (a : α) (l : List α) :
    M.evalFrom q (a :: l) = (M.step q a).bind (fun q' => M.evalFrom q' l) := rfl

theorem evalFrom_singleton (M : PDFA α Q) (q : Q) (a : α) : M.evalFrom q [a] = M.step q a := by
  cases h : M.step q a <;> simp [evalFrom, h]

theorem evalFrom_append (M : PDFA α Q) (q : Q) (x y : List α) :
    M.evalFrom q (x ++ y) = (M.evalFrom q x).bind (fun q' => M.evalFrom q' y) := by
  induction x generalizing q with
  | nil => simp
  | cons a x ih =>
    simp only [List.cons_append, evalFrom_cons]
    cases h : M.step q a with
    | none => simp
    | some q₁ => exact ih q₁

theorem evalFrom_append_eq_some (M : PDFA α Q) {q q'' : Q} {x y : List α} :
    M.evalFrom q (x ++ y) = some q'' ↔
      ∃ q', M.evalFrom q x = some q' ∧ M.evalFrom q' y = some q'' := by
  rw [evalFrom_append, Option.bind_eq_some_iff]

theorem evalFrom_concat_eq_some (M : PDFA α Q) {q q'' : Q} {x : List α} {a : α} :
    M.evalFrom q (x ++ [a]) = some q'' ↔
      ∃ q', M.evalFrom q x = some q' ∧ M.step q' a = some q'' := by
  simp [evalFrom_append_eq_some]

/-- Evaluate `M` from its initial state on a word `l`. -/
@[expose]
def eval (M : PDFA α Q) (l : List α) : Option Q :=
  M.start.bind (fun s => M.evalFrom s l)

theorem eval_nil (M : PDFA α Q) : M.eval [] = M.start := by
  cases h : M.start <;> simp [eval, h]

theorem eval_append (M : PDFA α Q) (x y : List α) :
    M.eval (x ++ y) = (M.eval x).bind (fun q => M.evalFrom q y) := by
  unfold eval
  cases h : M.start with
  | none => simp
  | some s => exact M.evalFrom_append s x y

theorem eval_append_eq_some (M : PDFA α Q) {q'' : Q} {x y : List α} :
    M.eval (x ++ y) = some q'' ↔ ∃ q', M.eval x = some q' ∧ M.evalFrom q' y = some q'' := by
  rw [eval_append, Option.bind_eq_some_iff]

theorem eval_concat_eq_some (M : PDFA α Q) {q'' : Q} {x : List α} {a : α} :
    M.eval (x ++ [a]) = some q'' ↔ ∃ q', M.eval x = some q' ∧ M.step q' a = some q'' := by
  simp [eval_append_eq_some]

theorem eval_eq_some_iff (M : PDFA α Q) {q : Q} {l : List α} :
    M.eval l = some q ↔ ∃ s, M.start = some s ∧ M.evalFrom s l = some q :=
  Option.bind_eq_some_iff

/-- The set `I_q` of all words reaching state `q` from the initial state. -/
def reaching (M : PDFA α Q) (q : Q) : Set (List α) :=
  {l | M.eval l = some q}

@[simp]
theorem mem_reaching (M : PDFA α Q) {q : Q} {l : List α} :
    l ∈ M.reaching q ↔ M.eval l = some q := Iff.rfl

theorem reaching_disjoint (M : PDFA α Q) {p q : Q} (h : p ≠ q) :
    Disjoint (M.reaching p) (M.reaching q) := by
  rw [Set.disjoint_left]
  intro l hp hq
  exact h (Option.some.inj (hp.symm.trans hq))

/-- The language accepted starting from a state `q`. -/
def acceptsFrom (M : PDFA α Q) (q : Q) : Language α :=
  {l | ∃ q', M.evalFrom q l = some q' ∧ q' ∈ M.accept}

theorem mem_acceptsFrom (M : PDFA α Q) {q : Q} {l : List α} :
    l ∈ M.acceptsFrom q ↔ ∃ q', M.evalFrom q l = some q' ∧ q' ∈ M.accept := Iff.rfl

theorem nil_mem_acceptsFrom (M : PDFA α Q) {q : Q} :
    [] ∈ M.acceptsFrom q ↔ q ∈ M.accept := by
  rw [mem_acceptsFrom]
  simp

/-- The language `L(M)` recognized by the partial DFA `M`. -/
def accepts (M : PDFA α Q) : Language α :=
  {l | ∃ q, M.eval l = some q ∧ q ∈ M.accept}

theorem mem_accepts (M : PDFA α Q) {l : List α} :
    l ∈ M.accepts ↔ ∃ q, M.eval l = some q ∧ q ∈ M.accept := Iff.rfl

theorem mem_accepts_of_eval_eq_some (M : PDFA α Q) {x y : List α} {q : Q}
    (h : M.eval x = some q) : x ++ y ∈ M.accepts ↔ y ∈ M.acceptsFrom q := by
  simp only [mem_accepts, mem_acceptsFrom, eval_append, h, Option.bind_some]

theorem leftQuotient_accepts_of_eval (M : PDFA α Q) {x : List α} {q : Q}
    (h : M.eval x = some q) : M.accepts.leftQuotient x = M.acceptsFrom q := by
  ext y
  exact (Language.mem_leftQuotient x y).trans (M.mem_accepts_of_eval_eq_some h)

/-- The set `λ(q)` of labels of transitions entering state `q`. -/
def incomingLabels (M : PDFA α Q) (q : Q) : Set α :=
  {a | ∃ p, M.step p a = some q}

theorem mem_incomingLabels (M : PDFA α Q) {q : Q} {a : α} :
    a ∈ M.incomingLabels q ↔ ∃ p, M.step p a = some q := Iff.rfl

/-- A partial DFA is complete if it has a start state and every transition is defined. -/
structure IsComplete (M : PDFA α Q) : Prop where
  /-- The start state is defined. -/
  start_isSome : M.start.isSome
  /-- Every transition is defined. -/
  step_isSome : ∀ q a, (M.step q a).isSome

/-- A partial DFA is trimmed if every state is reachable from the initial state and can reach
at least one accepting state. -/
structure IsTrimmed (M : PDFA α Q) : Prop where
  /-- Every state is reachable from the initial state. -/
  reachable : ∀ q : Q, (M.reaching q).Nonempty
  /-- Every state can reach at least one accepting state. -/
  coreachable : ∀ q : Q, ∃ w, w ∈ M.acceptsFrom q

/-- A partial DFA is minimum trimmed if it is trimmed and distinct states have distinct right
languages (`acceptsFrom`). -/
structure IsMinimalTrimmed (M : PDFA α Q) : Prop where
  /-- The automaton is trimmed. -/
  isTrimmed : M.IsTrimmed
  /-- Distinct states accept distinct right languages. -/
  injective_acceptsFrom : ∀ p q : Q, M.acceptsFrom p = M.acceptsFrom q → p = q

/-- View a total Mathlib `DFA` as a complete `PDFA`. -/
@[expose]
def ofDFA (D : DFA α Q) : PDFA α Q where
  start := some D.start
  step q a := some (D.step q a)
  accept := D.accept

theorem evalFrom_ofDFA (D : DFA α Q) (q : Q) (l : List α) :
    (ofDFA D).evalFrom q l = some (D.evalFrom q l) := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => exact ih (D.step q a)

theorem eval_ofDFA (D : DFA α Q) (l : List α) :
    (ofDFA D).eval l = some (D.eval l) :=
  evalFrom_ofDFA D D.start l

theorem accepts_ofDFA (D : DFA α Q) : (ofDFA D).accepts = D.accepts := by
  ext l
  rw [mem_accepts, eval_ofDFA, DFA.mem_accepts]
  simp [ofDFA]

theorem isComplete_ofDFA (D : DFA α Q) : (ofDFA D).IsComplete :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Complete any `PDFA α Q` into a total Mathlib `DFA α (Option Q)` by adding a sink `none`. -/
@[expose]
def toDFA (M : PDFA α Q) : DFA α (Option Q) where
  start := M.start
  step
    | none, _ => none
    | some q, a => M.step q a
  accept := {o | ∃ q, o = some q ∧ q ∈ M.accept}

theorem evalFrom_toDFA_none (M : PDFA α Q) (l : List α) :
    M.toDFA.evalFrom none l = none := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem evalFrom_toDFA_some (M : PDFA α Q) (q : Q) (l : List α) :
    M.toDFA.evalFrom (some q) l = M.evalFrom q l := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih =>
    rw [DFA.evalFrom_cons, evalFrom_cons]
    have hstep : M.toDFA.step (some q) a = M.step q a := rfl
    rw [hstep]
    cases h : M.step q a with
    | none => simpa using M.evalFrom_toDFA_none l
    | some q' => exact ih q'

theorem eval_toDFA (M : PDFA α Q) (l : List α) : M.toDFA.eval l = M.eval l := by
  change M.toDFA.evalFrom M.start l = M.start.bind (fun s => M.evalFrom s l)
  cases h : M.start with
  | none => exact M.evalFrom_toDFA_none l
  | some s => exact M.evalFrom_toDFA_some s l

theorem accepts_toDFA (M : PDFA α Q) : M.toDFA.accepts = M.accepts := by
  ext l
  rw [DFA.mem_accepts, mem_accepts, eval_toDFA]
  rfl

/-- Reindex a `PDFA` along a bijection on states. -/
@[expose, simps]
def reindex (M : PDFA α Q) (e : Q ≃ Q') : PDFA α Q' where
  start := M.start.map e
  step q' a := (M.step (e.symm q') a).map e
  accept := e '' M.accept

theorem evalFrom_reindex (M : PDFA α Q) (e : Q ≃ Q') (q : Q) (l : List α) :
    (M.reindex e).evalFrom (e q) l = (M.evalFrom q l).map e := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih =>
    rw [evalFrom_cons, evalFrom_cons]
    have hstep : (M.reindex e).step (e q) a = (M.step q a).map e := by
      simp [reindex]
    rw [hstep]
    cases h : M.step q a with
    | none => simp
    | some q₁ => simpa using ih q₁

theorem eval_reindex (M : PDFA α Q) (e : Q ≃ Q') (l : List α) :
    (M.reindex e).eval l = (M.eval l).map e := by
  change (M.start.map e).bind (fun s => (M.reindex e).evalFrom s l) =
    (M.start.bind (fun s => M.evalFrom s l)).map e
  cases h : M.start with
  | none => rfl
  | some s => simpa using M.evalFrom_reindex e s l

theorem accepts_reindex (M : PDFA α Q) (e : Q ≃ Q') :
    (M.reindex e).accepts = M.accepts := by
  ext l
  rw [mem_accepts, mem_accepts, eval_reindex]
  constructor
  · rintro ⟨q', hq', hacc⟩
    rw [Option.map_eq_some_iff] at hq'
    rcases hq' with ⟨q, hq, rfl⟩
    rcases hacc with ⟨q₁, hq₁, heq⟩
    exact ⟨q, hq, (e.injective heq) ▸ hq₁⟩
  · rintro ⟨q, hq, hacc⟩
    exact ⟨e q, by simp [hq], ⟨q, hacc, rfl⟩⟩

theorem isRegular_accepts (M : PDFA α Q) [Finite Q] : M.accepts.IsRegular := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  rw [← M.accepts_reindex e, ← (M.reindex e).accepts_toDFA]
  exact ⟨Option (Fin (Fintype.card Q)), inferInstance, (M.reindex e).toDFA, rfl⟩

/-- The product automaton `D²` of `M` with itself (`main.tex:246`). -/
@[expose]
def prod (M : PDFA α Q) : PDFA α (Q × Q) where
  start := M.start.map (fun s => (s, s))
  step pq a := (M.step pq.1 a).bind (fun p' => (M.step pq.2 a).map (fun q' => (p', q')))
  accept := M.accept ×ˢ M.accept

theorem evalFrom_prod (M : PDFA α Q) (p q : Q) (l : List α) :
    M.prod.evalFrom (p, q) l =
      (M.evalFrom p l).bind (fun p' => (M.evalFrom q l).map (fun q' => (p', q'))) := by
  induction l generalizing p q with
  | nil => simp [evalFrom]
  | cons a l ih =>
    rw [evalFrom_cons, evalFrom_cons, evalFrom_cons]
    have hstep : M.prod.step (p, q) a =
        (M.step p a).bind (fun p' => (M.step q a).map (fun q' => (p', q'))) := rfl
    rw [hstep]
    cases hp : M.step p a with
    | none => simp
    | some p₁ =>
      cases hq : M.step q a with
      | none => simp
      | some q₁ => simpa using ih p₁ q₁

theorem evalFrom_prod_eq_some (M : PDFA α Q) {p q p' q' : Q} {l : List α} :
    M.prod.evalFrom (p, q) l = some (p', q') ↔
      M.evalFrom p l = some p' ∧ M.evalFrom q l = some q' := by
  rw [evalFrom_prod, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨p₁, hp, hq⟩
    rw [Option.map_eq_some_iff] at hq
    rcases hq with ⟨q₁, hq, heq⟩
    cases heq
    exact ⟨hp, hq⟩
  · rintro ⟨hp, hq⟩
    exact ⟨p', hp, by simp [hq]⟩

/-- An isomorphism between two partial DFAs over the same alphabet. -/
structure Iso (M₁ : PDFA α Q) (M₂ : PDFA α Q') where
  /-- Bijection on states. -/
  toEquiv : Q ≃ Q'
  /-- Preservation of the optional initial state. -/
  map_start : M₁.start.map toEquiv = M₂.start
  /-- Preservation of partial transitions. -/
  map_step : ∀ q a, (M₁.step q a).map toEquiv = M₂.step (toEquiv q) a
  /-- Preservation of accepting states. -/
  map_accept : ∀ q, q ∈ M₁.accept ↔ toEquiv q ∈ M₂.accept

theorem Iso.map_evalFrom {M₁ : PDFA α Q} {M₂ : PDFA α Q'} (e : Iso M₁ M₂) (q : Q) (l : List α) :
    (M₁.evalFrom q l).map e.toEquiv = M₂.evalFrom (e.toEquiv q) l := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih =>
    simp only [evalFrom_cons]
    have hs := e.map_step q a
    cases h : M₁.step q a with
    | none =>
      rw [h] at hs
      simp [← hs]
    | some q₁ =>
      rw [h] at hs
      simp [← hs, ih q₁]

theorem Iso.map_eval {M₁ : PDFA α Q} {M₂ : PDFA α Q'} (e : Iso M₁ M₂) (l : List α) :
    (M₁.eval l).map e.toEquiv = M₂.eval l := by
  unfold eval
  have hs := e.map_start
  cases h : M₁.start with
  | none =>
    rw [h] at hs
    simp [← hs]
  | some s =>
    rw [h] at hs
    simp [← hs, e.map_evalFrom s l]

theorem Iso.reaching_eq {M₁ : PDFA α Q} {M₂ : PDFA α Q'} (e : Iso M₁ M₂) (q : Q) :
    M₂.reaching (e.toEquiv q) = M₁.reaching q := by
  ext l
  simp only [mem_reaching, ← e.map_eval, Option.map_eq_some_iff]
  constructor
  · rintro ⟨q₁, h₁, h₂⟩
    exact (e.toEquiv.injective h₂) ▸ h₁
  · intro h
    exact ⟨q, h, rfl⟩

theorem Iso.accepts_eq {M₁ : PDFA α Q} {M₂ : PDFA α Q'} (e : Iso M₁ M₂) :
    M₁.accepts = M₂.accepts := by
  ext l
  simp only [mem_accepts, ← e.map_eval, Option.map_eq_some_iff]
  constructor
  · rintro ⟨q, hq, hacc⟩
    exact ⟨e.toEquiv q, ⟨q, hq, rfl⟩, (e.map_accept q).mp hacc⟩
  · rintro ⟨q', ⟨q, hq, rfl⟩, hacc⟩
    exact ⟨q, hq, (e.map_accept q).mpr hacc⟩

/-- The number of defined transitions of a finite `PDFA`. -/
noncomputable def numEdges (M : PDFA α Q) [Fintype Q] [Fintype α] : ℕ := by
  classical
  exact (Finset.univ.filter fun qa : Q × α => (M.step qa.1 qa.2).isSome).card

theorem numEdges_eq_ncard (M : PDFA α Q) [Fintype Q] [Fintype α] :
    M.numEdges = ({qa : Q × α | (M.step qa.1 qa.2).isSome} : Set (Q × α)).ncard := by
  classical
  unfold numEdges
  rw [← Set.ncard_coe_finset]
  congr 1
  ext qa
  simp

end PDFA

/-! ### Prefixes and canonical minimum DFAs `D^c_L` and `D_L` -/

/-- The set `Pref(L)` of all prefixes of words in `L`. -/
def prefixes {α : Type u} (L : Language α) : Set (List α) :=
  {x | ∃ y, x ++ y ∈ L}

theorem mem_prefixes {α : Type u} {L : Language α} {x : List α} :
    x ∈ prefixes L ↔ ∃ y, x ++ y ∈ L := Iff.rfl

theorem mem_prefixes_iff_exists_mem_leftQuotient {α : Type u} {L : Language α} {x : List α} :
    x ∈ prefixes L ↔ ∃ y, y ∈ L.leftQuotient x := by
  simp only [prefixes, Set.mem_ofPred_eq, Language.mem_leftQuotient]

theorem prefixes_closed {α : Type u} {L : Language α} {x y : List α}
    (h : x ++ y ∈ prefixes L) : x ∈ prefixes L := by
  rcases h with ⟨z, hz⟩
  exact ⟨y ++ z, by simpa [List.append_assoc] using hz⟩

theorem mem_prefixes_of_mem {α : Type u} {L : Language α} {x : List α} (hx : x ∈ L) :
    x ∈ prefixes L :=
  ⟨[], by simpa using hx⟩

theorem nil_mem_prefixes_iff {α : Type u} {L : Language α} :
    [] ∈ prefixes L ↔ ∃ x, x ∈ L := by
  simp [prefixes]

theorem eval_isSome_mem_prefixes {α : Type u} {Q : Type v} {M : PDFA α Q}
    (hT : M.IsTrimmed) {l : List α} {q : Q} (h : M.eval l = some q) :
    l ∈ prefixes M.accepts := by
  obtain ⟨y, hy⟩ := hT.coreachable q
  exact ⟨y, (M.mem_accepts_of_eval_eq_some h).mpr hy⟩

theorem mem_prefixes_eval_isSome {α : Type u} {Q : Type v} {M : PDFA α Q}
    {l : List α} (h : l ∈ prefixes M.accepts) : (M.eval l).isSome := by
  rcases h with ⟨y, q, hq, _⟩
  rw [M.eval_append_eq_some] at hq
  rcases hq with ⟨q', hq', _⟩
  simp [hq']

/-- The state type of the minimum complete DFA `D^c_L`: left quotients of `L`. -/
abbrev MinCompleteState {α : Type u} (L : Language α) :=
  Set.range L.leftQuotient

/-- The canonical minimum complete DFA `D^c_L` recognizing `L` (`main.tex:157-162`). -/
@[expose]
def minCompleteDFA {α : Type u} (L : Language α) : PDFA α (MinCompleteState L) :=
  PDFA.ofDFA L.toDFA

theorem accepts_minCompleteDFA {α : Type u} (L : Language α) :
    (minCompleteDFA L).accepts = L := by
  rw [minCompleteDFA, PDFA.accepts_ofDFA, Language.accepts_toDFA]

theorem eval_minCompleteDFA_val {α : Type u} (L : Language α) (l : List α) :
    ∃ q, (minCompleteDFA L).eval l = some q ∧ q.val = L.leftQuotient l := by
  refine ⟨L.toDFA.eval l, PDFA.eval_ofDFA L.toDFA l, ?_⟩
  induction l using List.reverseRecOn with
  | nil => simp [DFA.eval, Language.start_toDFA, Language.leftQuotient_nil]
  | append_singleton l a ih =>
    rw [DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_singleton, Language.step_toDFA,
      ← DFA.eval, ih, ← Language.leftQuotient_append]

/-- The state type of the minimum trimmed DFA `D_L`: nonempty left quotients of `L`,
corresponding to Myhill–Nerode classes of words in `Pref(L)`. -/
abbrev MinTrimmedState {α : Type u} (L : Language α) :=
  {q : Set.range L.leftQuotient // ∃ w, w ∈ q.val}

/-- The canonical minimum trimmed DFA `D_L` recognizing `L` (`main.tex:163-164`). -/
noncomputable def minTrimmedDFA {α : Type u} (L : Language α) : PDFA α (MinTrimmedState L) := by
  classical
  exact
    { start :=
        if h : ∃ w, w ∈ L then
          some ⟨⟨L, ⟨[], L.leftQuotient_nil⟩⟩, h⟩
        else none
      step := fun q a =>
        let K := q.val.val.leftQuotient [a]
        if h : ∃ w, w ∈ K then
          some ⟨⟨K, by
            rcases q.val.property with ⟨x, hx⟩
            exact ⟨x ++ [a], by rw [Language.leftQuotient_append, hx]⟩⟩, h⟩
        else none
      accept := {q | [] ∈ q.val.val} }

theorem evalFrom_minTrimmedDFA_eq_some {α : Type u} (L : Language α)
    (q q' : MinTrimmedState L) (l : List α) :
    (minTrimmedDFA L).evalFrom q l = some q' ↔
      q'.val.val = q.val.val.leftQuotient l := by
  classical
  induction l generalizing q with
  | nil =>
    simp only [PDFA.evalFrom_nil, Option.some.injEq, Language.leftQuotient_nil]
    constructor
    · rintro rfl; rfl
    · intro h; exact Subtype.ext (Subtype.ext h.symm)
  | cons a l ih =>
    simp only [PDFA.evalFrom_cons]
    have hstep :
        (minTrimmedDFA L).step q a =
          if h : ∃ w, w ∈ q.val.val.leftQuotient [a] then
            some ⟨⟨q.val.val.leftQuotient [a], by
              rcases q.val.property with ⟨x, hx⟩
              exact ⟨x ++ [a], by rw [Language.leftQuotient_append, hx]⟩⟩, h⟩
          else none := by
      simp [minTrimmedDFA]
    rw [hstep]
    split_ifs with hne
    · simp only [Option.bind_some, ih]
      rw [← Language.leftQuotient_append, List.singleton_append]
    · simp only [Option.bind_none, reduceCtorEq, false_iff]
      intro hq'
      apply hne
      obtain ⟨y, hy⟩ := q'.property
      rw [hq', Language.mem_leftQuotient] at hy
      exact ⟨l ++ y, (Language.mem_leftQuotient [a] (l ++ y)).mpr (by simpa using hy)⟩

theorem eval_minTrimmedDFA_eq_some {α : Type u} (L : Language α)
    (q : MinTrimmedState L) (l : List α) :
    (minTrimmedDFA L).eval l = some q ↔ q.val.val = L.leftQuotient l := by
  classical
  unfold PDFA.eval
  have hstart :
      (minTrimmedDFA L).start =
        if h : ∃ w, w ∈ L then
          some ⟨⟨L, ⟨[], L.leftQuotient_nil⟩⟩, h⟩
        else none := by
    simp [minTrimmedDFA]
  rw [hstart]
  split_ifs with hne
  · simp [evalFrom_minTrimmedDFA_eq_some]
  · simp only [Option.bind_none, reduceCtorEq, false_iff]
    intro hq
    apply hne
    obtain ⟨y, hy⟩ := q.property
    rw [hq, Language.mem_leftQuotient] at hy
    exact ⟨l ++ y, hy⟩

theorem eval_minTrimmedDFA_isSome_iff {α : Type u} (L : Language α) (l : List α) :
    ((minTrimmedDFA L).eval l).isSome ↔ l ∈ prefixes L := by
  rw [Option.isSome_iff_exists, mem_prefixes_iff_exists_mem_leftQuotient]
  constructor
  · rintro ⟨q, hq⟩
    rw [eval_minTrimmedDFA_eq_some] at hq
    exact hq ▸ q.property
  · intro hne
    exact ⟨⟨⟨L.leftQuotient l, ⟨l, rfl⟩⟩, hne⟩, (eval_minTrimmedDFA_eq_some L _ l).mpr rfl⟩

theorem mem_accept_minTrimmedDFA {α : Type u} (L : Language α) (q : MinTrimmedState L) :
    q ∈ (minTrimmedDFA L).accept ↔ [] ∈ q.val.val := by
  simp [minTrimmedDFA]

theorem acceptsFrom_minTrimmedDFA {α : Type u} (L : Language α) (q : MinTrimmedState L) :
    (minTrimmedDFA L).acceptsFrom q = q.val.val := by
  ext l
  simp only [PDFA.mem_acceptsFrom, evalFrom_minTrimmedDFA_eq_some, mem_accept_minTrimmedDFA]
  constructor
  · rintro ⟨q', hq', hmem⟩
    rw [hq', Language.mem_leftQuotient, List.append_nil] at hmem
    exact hmem
  · intro hl
    have hmem0 : [] ∈ q.val.val.leftQuotient l :=
      (Language.mem_leftQuotient l []).mpr (by simpa using hl)
    refine ⟨⟨⟨q.val.val.leftQuotient l, ?_⟩, ⟨[], hmem0⟩⟩, rfl, hmem0⟩
    rcases q.val.property with ⟨x, hx⟩
    exact ⟨x ++ l, by rw [Language.leftQuotient_append, hx]⟩

theorem accepts_minTrimmedDFA {α : Type u} (L : Language α) :
    (minTrimmedDFA L).accepts = L := by
  ext l
  simp only [PDFA.mem_accepts, eval_minTrimmedDFA_eq_some, mem_accept_minTrimmedDFA]
  constructor
  · rintro ⟨q, hq, hmem⟩
    rw [hq, Language.mem_leftQuotient, List.append_nil] at hmem
    exact hmem
  · intro hl
    have hmem0 : [] ∈ L.leftQuotient l :=
      (Language.mem_leftQuotient l []).mpr (by simpa using hl)
    exact ⟨⟨⟨L.leftQuotient l, ⟨l, rfl⟩⟩, ⟨[], hmem0⟩⟩, rfl, hmem0⟩

theorem isTrimmed_minTrimmedDFA {α : Type u} (L : Language α) :
    (minTrimmedDFA L).IsTrimmed :=
  ⟨fun q => by
      rcases q.val.property with ⟨l, hl⟩
      exact ⟨l, (eval_minTrimmedDFA_eq_some L q l).mpr hl.symm⟩,
   fun q => by
      rw [acceptsFrom_minTrimmedDFA]
      exact q.property⟩

theorem isMinimalTrimmed_minTrimmedDFA {α : Type u} (L : Language α) :
    (minTrimmedDFA L).IsMinimalTrimmed := by
  refine ⟨isTrimmed_minTrimmedDFA L, fun p q hpq => ?_⟩
  rw [acceptsFrom_minTrimmedDFA, acceptsFrom_minTrimmedDFA] at hpq
  exact Subtype.ext (Subtype.ext hpq)

theorem finite_minTrimmedState_of_isRegular {α : Type u} {L : Language α} (hL : L.IsRegular) :
    Finite (MinTrimmedState L) := by
  have : Finite (Set.range L.leftQuotient) := hL.finite_range_leftQuotient.to_subtype
  infer_instance

/-- Every minimum trimmed DFA recognizing `L` is canonically isomorphic to `minTrimmedDFA L`. -/
noncomputable def isoMinTrimmedDFA {α : Type u} {Q : Type v} (M : PDFA α Q)
    (hM : M.IsMinimalTrimmed) : PDFA.Iso M (minTrimmedDFA M.accepts) := by
  classical
  let toFun : Q → MinTrimmedState M.accepts := fun q =>
    ⟨⟨M.acceptsFrom q, by
        obtain ⟨x, hx⟩ := hM.isTrimmed.reachable q
        exact ⟨x, M.leftQuotient_accepts_of_eval hx⟩⟩,
      hM.isTrimmed.coreachable q⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · intro p q hpq
      apply hM.injective_acceptsFrom p q
      exact congrArg (fun x => x.val.val) hpq
    · intro r
      obtain ⟨l, hl⟩ := (isTrimmed_minTrimmedDFA M.accepts).reachable r
      rw [PDFA.mem_reaching, eval_minTrimmedDFA_eq_some] at hl
      have hlpref : l ∈ prefixes M.accepts := by
        rw [mem_prefixes_iff_exists_mem_leftQuotient, ← hl]
        exact r.property
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (mem_prefixes_eval_isSome hlpref)
      refine ⟨q, Subtype.ext (Subtype.ext ?_)⟩
      change M.acceptsFrom q = r.val.val
      rw [hl, M.leftQuotient_accepts_of_eval hq]
  let e : Q ≃ MinTrimmedState M.accepts := Equiv.ofBijective toFun hbij
  refine ⟨e, ?_, ?_, ?_⟩
  · cases hs : M.start with
    | none =>
      have hempty : ¬ ∃ l, l ∈ M.accepts := by
        rintro ⟨l, q, hq, _⟩
        simp [PDFA.eval, hs] at hq
      simp [minTrimmedDFA, hempty]
    | some s =>
      have hs_eval : M.eval [] = some s := by simp [PDFA.eval, hs]
      have hne : ∃ l, l ∈ M.accepts := by
        obtain ⟨y, hy⟩ := hM.isTrimmed.coreachable s
        exact ⟨y, (M.mem_accepts_of_eval_eq_some hs_eval).mpr hy⟩
      simp only [Option.map_some, minTrimmedDFA, hne, ↓reduceDIte, Option.some.injEq]
      apply Subtype.ext
      apply Subtype.ext
      change M.acceptsFrom s = M.accepts
      rw [← M.leftQuotient_accepts_of_eval hs_eval, Language.leftQuotient_nil]
  · intro q a
    obtain ⟨x, hx⟩ := hM.isTrimmed.reachable q
    rw [PDFA.mem_reaching] at hx
    cases hqa : M.step q a with
    | none =>
      have hne : ¬ ∃ y, y ∈ (M.acceptsFrom q).leftQuotient [a] := by
        rintro ⟨y, hy⟩
        rw [Language.mem_leftQuotient, PDFA.mem_acceptsFrom] at hy
        rcases hy with ⟨q', hq', _⟩
        simp [hqa] at hq'
      simp only [Option.map_none]
      change none =
        if h : ∃ y, y ∈ (M.acceptsFrom q).leftQuotient [a] then _ else _
      exact (dite_eq_right_iff.mpr fun h => absurd h hne).symm
    | some q' =>
      have hq' : M.eval (x ++ [a]) = some q' :=
        M.eval_concat_eq_some.mpr ⟨q, hx, hqa⟩
      have hK : (M.acceptsFrom q).leftQuotient [a] = M.acceptsFrom q' := by
        rw [← M.leftQuotient_accepts_of_eval hx, ← Language.leftQuotient_append,
          M.leftQuotient_accepts_of_eval hq']
      have hne : ∃ y, y ∈ (M.acceptsFrom q).leftQuotient [a] := by
        rw [hK]; exact hM.isTrimmed.coreachable q'
      simp only [Option.map_some]
      change some (e q') =
        if h : ∃ y, y ∈ (M.acceptsFrom q).leftQuotient [a] then _ else _
      rw [dite_eq_left hne]
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      exact hK.symm
  · intro q
    rw [mem_accept_minTrimmedDFA]
    change q ∈ M.accept ↔ [] ∈ M.acceptsFrom q
    exact M.nil_mem_acceptsFrom.symm

/-! ### Co-lexicographical order on strings -/

/-- Strict co-lexicographical order `x ≺ y` on strings with respect to a total order `le` on `α`:
defined as lexicographical order on reversed strings (`main.tex:168`). -/
@[expose]
def colexLt {α : Type u} (le : LinearOrder α) (x y : List α) : Prop :=
  @List.Lex α le.lt x.reverse y.reverse

theorem colexLt_iff_lex_reverse {α : Type u} (le : LinearOrder α) (x y : List α) :
    colexLt le x y ↔ @List.Lex α le.lt x.reverse y.reverse := Iff.rfl

/-- Weak co-lexicographical order `x ⪯ y` on strings (`main.tex:168`). -/
@[expose]
def colexLe {α : Type u} (le : LinearOrder α) (x y : List α) : Prop :=
  x = y ∨ colexLt le x y

theorem colexLt_irrefl {α : Type u} (le : LinearOrder α) (x : List α) : ¬ colexLt le x x := by
  let _ : LinearOrder α := le
  have : Std.Irrefl (fun a b : α => a < b) := ⟨lt_irrefl⟩
  exact irrefl x.reverse

private theorem list_lex_trans {α : Type u} (le : LinearOrder α) {x y z : List α}
    (h1 : @List.Lex α le.lt x y) (h2 : @List.Lex α le.lt y z) : @List.Lex α le.lt x z := by
  let _ : LinearOrder α := le
  induction h1 generalizing z with
  | nil =>
    cases h2 with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | rel hab =>
    cases h2 with
    | rel hbc => exact List.Lex.rel (lt_trans hab hbc)
    | cons _ => exact List.Lex.rel hab
  | cons _ ih =>
    cases h2 with
    | rel hbc => exact List.Lex.rel hbc
    | cons h2' => exact List.Lex.cons (ih h2')

theorem colexLt_trans {α : Type u} (le : LinearOrder α) {x y z : List α}
    (h1 : colexLt le x y) (h2 : colexLt le y z) : colexLt le x z :=
  list_lex_trans le h1 h2

theorem colexLt_asymm {α : Type u} (le : LinearOrder α) {x y : List α}
    (h : colexLt le x y) : ¬ colexLt le y x :=
  fun h' => colexLt_irrefl le x (colexLt_trans le h h')

theorem colexLt_trichotomous {α : Type u} (le : LinearOrder α) (x y : List α) :
    colexLt le x y ∨ x = y ∨ colexLt le y x := by
  let _ : LinearOrder α := le
  have : Std.Trichotomous (fun a b : α => a < b) :=
    ⟨fun a b h1 h2 => (lt_trichotomy a b).resolve_left h1 |>.resolve_right h2⟩
  rcases trichotomous (r := List.Lex le.lt) x.reverse y.reverse with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.reverse_injective h))
  · exact Or.inr (Or.inr h)

theorem colexLe_refl {α : Type u} (le : LinearOrder α) (x : List α) : colexLe le x x :=
  Or.inl rfl

theorem colexLe_antisymm {α : Type u} (le : LinearOrder α) {x y : List α}
    (h1 : colexLe le x y) (h2 : colexLe le y x) : x = y := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · exact absurd h2 (colexLt_asymm le h1)

theorem colexLe_trans {α : Type u} (le : LinearOrder α) {x y z : List α}
    (h1 : colexLe le x y) (h2 : colexLe le y z) : colexLe le x z := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (colexLt_trans le h1 h2)

theorem colexLe_total {α : Type u} (le : LinearOrder α) (x y : List α) :
    colexLe le x y ∨ colexLe le y x := by
  rcases colexLt_trichotomous le x y with h | rfl | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr h)

theorem colexLt_iff_colexLe_not_colexLe {α : Type u} (le : LinearOrder α) (x y : List α) :
    colexLt le x y ↔ colexLe le x y ∧ ¬ colexLe le y x := by
  constructor
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (rfl | h')
    · exact colexLt_irrefl le _ h
    · exact colexLt_asymm le h h'
  · rintro ⟨rfl | h, hnot⟩
    · exact absurd (Or.inl rfl) hnot
    · exact h

theorem colexLt_nil_of_ne_nil {α : Type u} (le : LinearOrder α) {y : List α} (hy : y ≠ []) :
    colexLt le [] y := by
  unfold colexLt
  cases h : y.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp h) hy
  | cons b bs => exact List.Lex.nil

theorem not_colexLt_nil {α : Type u} (le : LinearOrder α) (x : List α) :
    ¬ colexLt le x [] := by
  intro h
  change @List.Lex α le.lt x.reverse [] at h
  generalize hu : x.reverse = u at h
  cases h

theorem colexLt_append_right_iff {α : Type u} (le : LinearOrder α) (x y z : List α) :
    colexLt le (x ++ z) (y ++ z) ↔ colexLt le x y := by
  let _ : LinearOrder α := le
  unfold colexLt
  rw [List.reverse_append, List.reverse_append]
  induction z.reverse with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append]
    constructor
    · intro h
      cases h with
      | rel hlt => exact absurd hlt (lt_irrefl c)
      | cons h' => exact ih.mp h'
    · intro h
      exact List.Lex.cons (ih.mpr h)

theorem colexLe_append_right_iff {α : Type u} (le : LinearOrder α) (x y z : List α) :
    colexLe le (x ++ z) (y ++ z) ↔ colexLe le x y := by
  simp [colexLe, colexLt_append_right_iff]

theorem colexLt_concat_of_lt {α : Type u} (le : LinearOrder α) (x y : List α) {a b : α}
    (hab : le.lt a b) : colexLt le (x ++ [a]) (y ++ [b]) := by
  unfold colexLt
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
  exact List.Lex.rel hab

theorem colexLt_of_suffix_of_ne {α : Type u} (le : LinearOrder α) {x y : List α}
    (hsuf : x <:+ y) (hne : x ≠ y) : colexLt le x y := by
  rcases hsuf with ⟨p, rfl⟩
  have hp : p ≠ [] := fun h => hne (by simp [h])
  have := (colexLt_append_right_iff le [] p x).mpr (colexLt_nil_of_ne_nil le hp)
  simpa using this

private theorem list_lex_iff_prefix_or_diff {α : Type u} (le : LinearOrder α) (x y : List α) :
    @List.Lex α le.lt x y ↔
      (x <+: y ∧ x ≠ y) ∨
        ∃ p x' y' a b, x = p ++ a :: x' ∧ y = p ++ b :: y' ∧ le.lt a b := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      constructor
      · intro h; cases h
      · rintro (⟨_, hne⟩ | ⟨p, _, _, a, _, h, _, _⟩)
        · exact absurd rfl hne
        · cases p <;> simp at h
    | cons b bs =>
      constructor
      · intro _; exact Or.inl ⟨List.nil_prefix, by simp⟩
      · intro _; exact List.Lex.nil
  | cons a xs ih =>
    cases y with
    | nil =>
      constructor
      · intro h; cases h
      · rintro (⟨hp, _⟩ | ⟨p, _, _, _, b, _, hy, _⟩)
        · cases hp with | intro t ht => simp at ht
        · cases p <;> simp at hy
    | cons b ys =>
      constructor
      · intro h
        cases h with
        | rel hab => exact Or.inr ⟨[], xs, ys, a, b, rfl, rfl, hab⟩
        | cons hxy =>
          rcases (ih ys).mp hxy with ⟨hpref, hne⟩ | ⟨p, x', y', c, d, hx, hy, hcd⟩
          · exact Or.inl
              ⟨List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, fun h => hne (List.cons.inj h).2⟩
          · exact Or.inr ⟨a :: p, x', y', c, d, by simp [hx], by simp [hy], hcd⟩
      · rintro (⟨hpref, hne⟩ | ⟨p, x', y', c, d, hx, hy, hcd⟩)
        · rcases List.cons_prefix_cons.mp hpref with ⟨rfl, hpref'⟩
          exact List.Lex.cons ((ih ys).mpr (Or.inl ⟨hpref', fun h => hne (by simp [h])⟩))
        · cases p with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hx hy
            rcases hx with ⟨rfl, rfl⟩
            rcases hy with ⟨rfl, rfl⟩
            exact List.Lex.rel hcd
          | cons e ps =>
            simp only [List.cons_append, List.cons.injEq] at hx hy
            rcases hx with ⟨rfl, rfl⟩
            rcases hy with ⟨rfl, rfl⟩
            exact List.Lex.cons
              ((ih (ps ++ d :: y')).mpr (Or.inr ⟨ps, x', y', c, d, rfl, rfl, hcd⟩))

/-- Characterization of `colexLt` matching `main.tex:168`: either `x` is a proper suffix of `y`,
or `x = x' a z` and `y = y' b z` with `a ≺ b`. -/
theorem colexLt_iff_suffix_or_diff {α : Type u} (le : LinearOrder α) (x y : List α) :
    colexLt le x y ↔
      (x <:+ y ∧ x ≠ y) ∨
        ∃ x' y' z a b, x = x' ++ a :: z ∧ y = y' ++ b :: z ∧ le.lt a b := by
  rw [colexLt, list_lex_iff_prefix_or_diff]
  constructor
  · rintro (⟨hp, hne⟩ | ⟨p, x', y', a, b, hx, hy, hab⟩)
    · refine Or.inl ⟨?_, fun h => hne (by simp [h])⟩
      rw [← List.reverse_prefix]
      exact hp
    · refine Or.inr ⟨x'.reverse, y'.reverse, p.reverse, a, b, ?_, ?_, hab⟩
      · have := congrArg List.reverse hx
        simpa [List.reverse_append, List.append_assoc] using this
      · have := congrArg List.reverse hy
        simpa [List.reverse_append, List.append_assoc] using this
  · rintro (⟨hs, hne⟩ | ⟨x', y', z, a, b, hx, hy, hab⟩)
    · refine Or.inl ⟨?_, fun h => hne (List.reverse_injective h)⟩
      exact List.reverse_prefix.mpr hs
    · refine Or.inr ⟨z.reverse, x'.reverse, y'.reverse, a, b, ?_, ?_, hab⟩
      · rw [hx]; simp [List.reverse_append, List.append_assoc]
      · rw [hy]; simp [List.reverse_append, List.append_assoc]

/-- Characterization of `colexLe` matching `main.tex:168`: either `x` is a suffix of `y`,
or `x = x' a z` and `y = y' b z` with `a ≺ b`. -/
theorem colexLe_iff_suffix_or_diff {α : Type u} (le : LinearOrder α) (x y : List α) :
    colexLe le x y ↔
      x <:+ y ∨ ∃ x' y' z a b, x = x' ++ a :: z ∧ y = y' ++ b :: z ∧ le.lt a b := by
  rw [colexLe, colexLt_iff_suffix_or_diff]
  constructor
  · rintro (rfl | ⟨hs, _⟩ | h)
    · exact Or.inl (List.suffix_refl x)
    · exact Or.inl hs
    · exact Or.inr h
  · rintro (hs | h)
    · by_cases heq : x = y
      · exact Or.inl heq
      · exact Or.inr (Or.inl ⟨hs, heq⟩)
    · exact Or.inr (Or.inr h)

/-- Every type admits a linear order (via the well-ordering theorem). -/
theorem exists_linearOrder (α : Type u) : Nonempty (LinearOrder α) := by
  classical
  exact ⟨linearOrderOfSTO WellOrderingRel⟩

/-- If two words are suffix-incomparable, they have a rightmost differing position. -/
theorem exists_rightmost_diff_of_not_suffix {α : Type u} {x y : List α}
    (h1 : ¬ x <:+ y) (h2 : ¬ y <:+ x) :
    ∃ x' y' z a b, x = x' ++ a :: z ∧ y = y' ++ b :: z ∧ a ≠ b := by
  obtain ⟨le⟩ := exists_linearOrder α
  let _ : LinearOrder α := le
  rcases colexLt_trichotomous le x y with hlt | rfl | hgt
  · rcases (colexLt_iff_suffix_or_diff le x y).mp hlt with ⟨hs, _⟩ | ⟨x', y', z, a, b, hx, hy, hab⟩
    · exact absurd hs h1
    · exact ⟨x', y', z, a, b, hx, hy, ne_of_lt hab⟩
  · exact absurd (List.suffix_refl x) h1
  · rcases (colexLt_iff_suffix_or_diff le y x).mp hgt with ⟨hs, _⟩ | ⟨y', x', z, b, a, hy, hx, hba⟩
    · exact absurd hs h2
    · exact ⟨x', y', z, a, b, hx, hy, ne_of_gt hba⟩

/-- Any two distinct letters can be ordered `a ≺ b` by some linear order on `α`. -/
theorem exists_linearOrder_lt {α : Type u} {a b : α} (hab : a ≠ b) :
    ∃ le : LinearOrder α, le.lt a b := by
  obtain ⟨le0⟩ := exists_linearOrder α
  let _ : LinearOrder α := le0
  by_cases h : le0.lt a b
  · exact ⟨le0, h⟩
  · refine ⟨@OrderDual.instLinearOrder α le0, ?_⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hlt h
    · exact absurd rfl hab
    · exact hgt

/-! ### Wheeler automata, Wheeler languages, `EW`, `UW`, and intertwining -/

namespace PDFA

variable {α : Type u} {Q : Type v} {Q' : Type w}

/-- `ord` is a Wheeler state order on `M` with respect to alphabet order `le`
(Definition 1, `main.tex:176-185`). -/
structure IsWheelerOrder (M : PDFA α Q) (le : LinearOrder α) (ord : LinearOrder Q) : Prop where
  /-- The automaton is trimmed. -/
  isTrimmed : M.IsTrimmed
  /-- The initial state has no incoming transitions. -/
  start_no_incoming : ∀ s, M.start = some s → ∀ p a, M.step p a ≠ some s
  /-- The initial state is minimum in `ord`. -/
  start_min : ∀ s, M.start = some s → ∀ q, ord.le s q
  /-- Wheeler axiom (W1): smaller transition labels target smaller states. -/
  w1 : ∀ p q p' q' a b, M.step p a = some p' → M.step q b = some q' →
    le.lt a b → ord.lt p' q'
  /-- Wheeler axiom (W2): equal transition labels preserve state order on distinct targets. -/
  w2 : ∀ p q p' q' a, M.step p a = some p' → M.step q a = some q' →
    ord.lt p q → p' ≠ q' → ord.lt p' q'

/-- A partial DFA `M` is a Wheeler DFA (WDFA) w.r.t. `le` if it admits a Wheeler state order
(Definition 1, `main.tex:176-185`). -/
def IsWheelerDFA (M : PDFA α Q) (le : LinearOrder α) : Prop :=
  ∃ ord : LinearOrder Q, M.IsWheelerOrder le ord

theorem isWheelerDFA_iff (M : PDFA α Q) (le : LinearOrder α) :
    M.IsWheelerDFA le ↔ ∃ ord : LinearOrder Q, M.IsWheelerOrder le ord := Iff.rfl

/-- Two states `p, q` are intertwined with respect to alphabet order `le` (`p ⋈_≤ q`,
Definition 3, `main.tex:238-244`). -/
def IntertwinedAt (M : PDFA α Q) (le : LinearOrder α) (p q : Q) : Prop :=
  ∃ x ∈ M.reaching p, ∃ x' ∈ M.reaching p, ∃ y ∈ M.reaching q, ∃ y' ∈ M.reaching q,
    colexLt le x y ∧ colexLt le y' x'

theorem intertwinedAt_iff (M : PDFA α Q) (le : LinearOrder α) (p q : Q) :
    M.IntertwinedAt le p q ↔
      ∃ x ∈ M.reaching p, ∃ x' ∈ M.reaching p, ∃ y ∈ M.reaching q, ∃ y' ∈ M.reaching q,
        colexLt le x y ∧ colexLt le y' x' := Iff.rfl

/-- Two states `p, q` are intertwined (`p ⋈ q`) if they are intertwined for some total order
on the alphabet (Definition 3, `main.tex:238-244`). -/
def Intertwined (M : PDFA α Q) (p q : Q) : Prop :=
  ∃ le : LinearOrder α, M.IntertwinedAt le p q

theorem intertwined_iff (M : PDFA α Q) (p q : Q) :
    M.Intertwined p q ↔ ∃ le : LinearOrder α, M.IntertwinedAt le p q := Iff.rfl

theorem IntertwinedAt.symm {M : PDFA α Q} {le : LinearOrder α} {p q : Q}
    (h : M.IntertwinedAt le p q) : M.IntertwinedAt le q p := by
  rcases h with ⟨x, hx, x', hx', y, hy, y', hy', h1, h2⟩
  exact ⟨y', hy', y, hy, x', hx', x, hx, h2, h1⟩

theorem Intertwined.symm {M : PDFA α Q} {p q : Q} (h : M.Intertwined p q) :
    M.Intertwined q p := by
  rcases h with ⟨le, hle⟩
  exact ⟨le, hle.symm⟩

theorem IntertwinedAt.step {M : PDFA α Q} {le : LinearOrder α} {p q p' q' : Q} {z : List α}
    (h : M.IntertwinedAt le p q) (hp : M.evalFrom p z = some p') (hq : M.evalFrom q z = some q') :
    M.IntertwinedAt le p' q' := by
  rcases h with ⟨x, hx, x', hx', y, hy, y', hy', h1, h2⟩
  refine ⟨x ++ z, M.eval_append_eq_some.mpr ⟨p, hx, hp⟩,
    x' ++ z, M.eval_append_eq_some.mpr ⟨p, hx', hp⟩,
    y ++ z, M.eval_append_eq_some.mpr ⟨q, hy, hq⟩,
    y' ++ z, M.eval_append_eq_some.mpr ⟨q, hy', hq⟩,
    (colexLt_append_right_iff le x y z).mpr h1,
    (colexLt_append_right_iff le y' x' z).mpr h2⟩

theorem Intertwined.step {M : PDFA α Q} {p q p' q' : Q} {z : List α}
    (h : M.Intertwined p q) (hp : M.evalFrom p z = some p') (hq : M.evalFrom q z = some q') :
    M.Intertwined p' q' := by
  rcases h with ⟨le, hle⟩
  exact ⟨le, hle.step hp hq⟩

theorem Iso.intertwinedAt_iff {M₁ : PDFA α Q} {M₂ : PDFA α Q'} (e : Iso M₁ M₂)
    (le : LinearOrder α) (p q : Q) :
    M₂.IntertwinedAt le (e.toEquiv p) (e.toEquiv q) ↔ M₁.IntertwinedAt le p q := by
  unfold IntertwinedAt
  simp only [e.reaching_eq]

theorem Iso.intertwined_iff {M₁ : PDFA α Q} {M₂ : PDFA α Q'} (e : Iso M₁ M₂) (p q : Q) :
    M₂.Intertwined (e.toEquiv p) (e.toEquiv q) ↔ M₁.Intertwined p q := by
  simp [Intertwined, e.intertwinedAt_iff]

/-- A partial DFA is input-consistent if every state other than the start state has at most
one incoming label (and in fact exactly one when trimmed, `main.tex:187-188`). -/
def IsInputConsistent (M : PDFA α Q) : Prop :=
  ∀ q : Q, M.start ≠ some q → (M.incomingLabels q).Subsingleton

theorem isInputConsistent_iff (M : PDFA α Q) :
    M.IsInputConsistent ↔ ∀ q : Q, M.start ≠ some q → (M.incomingLabels q).Subsingleton := Iff.rfl

/-- Canonical Wheeler partial order `≤_D` on a DFA (`main.tex:220-221`). -/
def wheelerPartialLe (M : PDFA α Q) (le : LinearOrder α) (p q : Q) : Prop :=
  p = q ∨ ∀ x ∈ M.reaching p, ∀ y ∈ M.reaching q, colexLt le x y

theorem wheelerPartialLe_iff (M : PDFA α Q) (le : LinearOrder α) (p q : Q) :
    M.wheelerPartialLe le p q ↔
      p = q ∨ ∀ x ∈ M.reaching p, ∀ y ∈ M.reaching q, colexLt le x y := Iff.rfl

end PDFA

/-- A language `L` is Wheeler w.r.t. alphabet order `le` (`L ∈ W(≤)`) if there exists a finite
WDFA recognizing `L` (Definition 2, `main.tex:229-234`). -/
def IsWheelerLanguage {α : Type u} (le : LinearOrder α) (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : PDFA α Q), M.IsWheelerDFA le ∧ M.accepts = L

theorem isWheelerLanguage_iff {α : Type u} (le : LinearOrder α) (L : Language α) :
    IsWheelerLanguage le L ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : PDFA α Q), M.IsWheelerDFA le ∧ M.accepts = L := Iff.rfl

theorem IsWheelerLanguage.isRegular {α : Type u} {le : LinearOrder α} {L : Language α}
    (h : IsWheelerLanguage le L) : L.IsRegular := by
  rcases h with ⟨Q, _, M, _, rfl⟩
  exact M.isRegular_accepts

/-- A language `L` is Existentially Wheeler (`L ∈ EW`) if it is Wheeler for some alphabet order
(`main.tex:266-273`). -/
def IsExistentiallyWheeler {α : Type u} (L : Language α) : Prop :=
  ∃ le : LinearOrder α, IsWheelerLanguage le L

theorem isExistentiallyWheeler_iff {α : Type u} (L : Language α) :
    IsExistentiallyWheeler L ↔ ∃ le : LinearOrder α, IsWheelerLanguage le L := Iff.rfl

/-- A language `L` is Universally Wheeler (`L ∈ UW`) if it is regular and Wheeler for every
total order on the alphabet (`main.tex:266-273`). -/
def IsUniversallyWheeler {α : Type u} (L : Language α) : Prop :=
  L.IsRegular ∧ ∀ le : LinearOrder α, IsWheelerLanguage le L

theorem isUniversallyWheeler_iff {α : Type u} (L : Language α) :
    IsUniversallyWheeler L ↔ L.IsRegular ∧ ∀ le : LinearOrder α, IsWheelerLanguage le L := Iff.rfl

theorem IsUniversallyWheeler.isRegular {α : Type u} {L : Language α}
    (h : IsUniversallyWheeler L) : L.IsRegular := h.1

theorem IsUniversallyWheeler.isExistentiallyWheeler {α : Type u} {L : Language α}
    (h : IsUniversallyWheeler L) : IsExistentiallyWheeler L := by
  obtain ⟨le⟩ := exists_linearOrder α
  exact ⟨le, h.2 le⟩

theorem isWheelerLanguage_empty {α : Type u} (le : LinearOrder α) :
    IsWheelerLanguage le (0 : Language α) := by
  refine ⟨Empty, inferInstance, ⟨none, Empty.elim, ∅⟩, ⟨inferInstance, ?_⟩, ?_⟩
  · refine ⟨⟨fun q => q.elim, fun q => q.elim⟩, fun s hs => by simp at hs,
      fun s hs => by simp at hs, fun p => p.elim, fun p => p.elim⟩
  · ext l
    simp only [PDFA.mem_accepts, PDFA.eval, Option.bind_none, reduceCtorEq, false_and, exists_false]
    exact ⟨False.elim, fun h => h⟩

theorem isUniversallyWheeler_empty {α : Type u} :
    IsUniversallyWheeler (0 : Language α) := by
  obtain ⟨le⟩ := exists_linearOrder α
  exact ⟨(isWheelerLanguage_empty le).isRegular, isWheelerLanguage_empty⟩

/-! ### Definite, reverse definite, and strictly locally testable languages -/

/-- A language `L` is definite (`L ∈ DEF`) if `L = F ∪ Σ* G` for finite sets `F, G ⊆ Σ*`
(`main.tex:291-292`). -/
def IsDefinite {α : Type u} (L : Language α) : Prop :=
  ∃ F G : Language α, (F : Set (List α)).Finite ∧ (G : Set (List α)).Finite ∧
    L = F + (⊤ : Language α) * G

theorem isDefinite_iff {α : Type u} (L : Language α) :
    IsDefinite L ↔ ∃ F G : Language α, (F : Set (List α)).Finite ∧ (G : Set (List α)).Finite ∧
      L = F + (⊤ : Language α) * G := Iff.rfl

/-- A language `L` is reverse definite (`L ∈ RDEF`) if `L = F ∪ G Σ*` for finite sets
`F, G ⊆ Σ*` (`main.tex:293`). -/
def IsReverseDefinite {α : Type u} (L : Language α) : Prop :=
  ∃ F G : Language α, (F : Set (List α)).Finite ∧ (G : Set (List α)).Finite ∧
    L = F + G * (⊤ : Language α)

theorem isReverseDefinite_iff {α : Type u} (L : Language α) :
    IsReverseDefinite L ↔
      ∃ F G : Language α, (F : Set (List α)).Finite ∧ (G : Set (List α)).Finite ∧
        L = F + G * (⊤ : Language α) := Iff.rfl

/-- A language `L` is strictly locally testable (`L ∈ SLT`) if there are finite sets
`H, K, W, F ⊆ Σ*` such that `L = F ∪ ((H Σ* ∩ Σ* K) \ Σ* W Σ*)` (`main.tex:294-296`). -/
def IsStrictlyLocallyTestable {α : Type u} (L : Language α) : Prop :=
  ∃ H K W F : Language α,
    (H : Set (List α)).Finite ∧ (K : Set (List α)).Finite ∧
    (W : Set (List α)).Finite ∧ (F : Set (List α)).Finite ∧
    L = F + (((H * (⊤ : Language α)) ⊓ ((⊤ : Language α) * K)) \
      ((⊤ : Language α) * W * (⊤ : Language α)))

theorem isStrictlyLocallyTestable_iff {α : Type u} (L : Language α) :
    IsStrictlyLocallyTestable L ↔
      ∃ H K W F : Language α,
        (H : Set (List α)).Finite ∧ (K : Set (List α)).Finite ∧
        (W : Set (List α)).Finite ∧ (F : Set (List α)).Finite ∧
        L = F + (((H * (⊤ : Language α)) ⊓ ((⊤ : Language α) * K)) \
          ((⊤ : Language α) * W * (⊤ : Language α))) := Iff.rfl

theorem IsDefinite.isStrictlyLocallyTestable {α : Type u} {L : Language α} (h : IsDefinite L) :
    IsStrictlyLocallyTestable L := by
  rcases h with ⟨F, G, hF, hG, rfl⟩
  refine ⟨1, G, 0, F, Set.finite_singleton [], hG, Set.finite_empty, hF, ?_⟩
  rw [one_mul, mul_zero, zero_mul, inf_of_le_right le_top]
  change F + ⊤ * G = F + (⊤ * G) \ ⊥
  rw [sdiff_bot]

theorem IsReverseDefinite.isStrictlyLocallyTestable {α : Type u} {L : Language α}
    (h : IsReverseDefinite L) : IsStrictlyLocallyTestable L := by
  rcases h with ⟨F, G, hF, hG, rfl⟩
  refine ⟨G, 1, 0, F, hG, Set.finite_singleton [], Set.finite_empty, hF, ?_⟩
  rw [mul_one, mul_zero, zero_mul, inf_of_le_left le_top]
  change F + G * ⊤ = F + (G * ⊤) \ ⊥
  rw [sdiff_bot]

theorem isDefinite_of_finite {α : Type u} {L : Language α} (h : (L : Set (List α)).Finite) :
    IsDefinite L := by
  refine ⟨L, 0, h, Set.finite_empty, ?_⟩
  simp

theorem isReverseDefinite_of_finite {α : Type u} {L : Language α} (h : (L : Set (List α)).Finite) :
    IsReverseDefinite L := by
  refine ⟨L, 0, h, Set.finite_empty, ?_⟩
  simp

/-! ### Witness table `P[p, q]`, approximated table `P_{λ'}[p, q]`, and graph `G = (V, E)` -/

/-- Elements of the witness table `P[p, q]` (`main.tex:441-446`): ordered letter pairs `(a, b)`
with `a ≠ b`, together with suffix markers `(⊣, ⊣)` (`leftSuffix`) and `(⊢, ⊢)` (`rightSuffix`). -/
inductive WitnessPair (α : Type u) : Type u where
  | letters (a b : α) : WitnessPair α
  | leftSuffix : WitnessPair α
  | rightSuffix : WitnessPair α
  deriving DecidableEq

namespace PDFA

variable {α : Type u} {Q : Type v}

/-- The suffix relation on states `p ⊣ q`: there exist `x ∈ I_p` and `y ∈ I_q` with `x` a suffix
of `y` (`main.tex:439-440`). -/
def StateSuffix (M : PDFA α Q) (p q : Q) : Prop :=
  ∃ x ∈ M.reaching p, ∃ y ∈ M.reaching q, x <:+ y

theorem stateSuffix_iff (M : PDFA α Q) (p q : Q) :
    M.StateSuffix p q ↔ ∃ x ∈ M.reaching p, ∃ y ∈ M.reaching q, x <:+ y := Iff.rfl

/-- The witness table `P[p, q]` (`main.tex:441-446`). -/
def pTable (M : PDFA α Q) (p q : Q) : Set (WitnessPair α) :=
  {x |
    match x with
    | .letters a b =>
      a ≠ b ∧ ∃ u v z : List α, u ++ a :: z ∈ M.reaching p ∧ v ++ b :: z ∈ M.reaching q
    | .leftSuffix => M.StateSuffix p q
    | .rightSuffix => M.StateSuffix q p}

theorem mem_pTable_letters_iff (M : PDFA α Q) (p q : Q) (a b : α) :
    WitnessPair.letters a b ∈ M.pTable p q ↔
      a ≠ b ∧ ∃ u v z : List α, u ++ a :: z ∈ M.reaching p ∧ v ++ b :: z ∈ M.reaching q := Iff.rfl

theorem mem_pTable_leftSuffix_iff (M : PDFA α Q) (p q : Q) :
    WitnessPair.leftSuffix ∈ M.pTable p q ↔ M.StateSuffix p q := Iff.rfl

theorem mem_pTable_rightSuffix_iff (M : PDFA α Q) (p q : Q) :
    WitnessPair.rightSuffix ∈ M.pTable p q ↔ M.StateSuffix q p := Iff.rfl

/-- The approximated witness table `P_{λ'}[p, q]` given a subset selection `λ' : Q → Set α`
(`main.tex:474-480`). -/
def pTableApprox (M : PDFA α Q) (lam' : Q → Set α) (p q : Q) : Set (WitnessPair α) :=
  {x |
    match x with
    | .letters a b =>
      a ≠ b ∧ ∃ p' q' : Q, ∃ z : List α,
        a ∈ lam' p' ∧ b ∈ lam' q' ∧ M.evalFrom p' z = some p ∧ M.evalFrom q' z = some q
    | .leftSuffix => M.StateSuffix p q
    | .rightSuffix => M.StateSuffix q p}

theorem mem_pTableApprox_letters_iff (M : PDFA α Q) (lam' : Q → Set α) (p q : Q) (a b : α) :
    WitnessPair.letters a b ∈ M.pTableApprox lam' p q ↔
      a ≠ b ∧ ∃ p' q' : Q, ∃ z : List α,
        a ∈ lam' p' ∧ b ∈ lam' q' ∧ M.evalFrom p' z = some p ∧ M.evalFrom q' z = some q := Iff.rfl

theorem mem_pTableApprox_leftSuffix_iff (M : PDFA α Q) (lam' : Q → Set α) (p q : Q) :
    WitnessPair.leftSuffix ∈ M.pTableApprox lam' p q ↔ M.StateSuffix p q := Iff.rfl

theorem mem_pTableApprox_rightSuffix_iff (M : PDFA α Q) (lam' : Q → Set α) (p q : Q) :
    WitnessPair.rightSuffix ∈ M.pTableApprox lam' p q ↔ M.StateSuffix q p := Iff.rfl

/-- Vertex set `V = {(p, q) ∈ Q² | p ≠ q ∧ p ⋈ q}` of the graph in Definition 6
(`main.tex:423-425`). -/
def uwGraphVerts (M : PDFA α Q) : Set (Q × Q) :=
  {pq | pq.1 ≠ pq.2 ∧ M.Intertwined pq.1 pq.2}

theorem mem_uwGraphVerts_iff (M : PDFA α Q) (pq : Q × Q) :
    pq ∈ M.uwGraphVerts ↔ pq.1 ≠ pq.2 ∧ M.Intertwined pq.1 pq.2 := Iff.rfl

/-- Directed edge relation `E` of the graph `G = (V, E)` in Definition 6 (`main.tex:424, 544`):
edges of `D²` induced on `V`. -/
def uwGraphEdge (M : PDFA α Q) (u v : Q × Q) : Prop :=
  u ∈ M.uwGraphVerts ∧ v ∈ M.uwGraphVerts ∧
    ∃ a : α, M.step u.1 a = some v.1 ∧ M.step u.2 a = some v.2

theorem uwGraphEdge_iff (M : PDFA α Q) (u v : Q × Q) :
    M.uwGraphEdge u v ↔ u ∈ M.uwGraphVerts ∧ v ∈ M.uwGraphVerts ∧
      ∃ a : α, M.step u.1 a = some v.1 ∧ M.step u.2 a = some v.2 := Iff.rfl

/-- Directed acyclicity of `G = (V, E)`: no vertex `u ∈ V` has a nonempty directed cycle in
`G = (V, E)`. -/
def uwGraphAcyclic (M : PDFA α Q) : Prop :=
  ∀ u : Q × Q, ¬ Relation.TransGen M.uwGraphEdge u u

theorem uwGraphAcyclic_iff (M : PDFA α Q) :
    M.uwGraphAcyclic ↔ ∀ u : Q × Q, ¬ Relation.TransGen M.uwGraphEdge u u := Iff.rfl

end PDFA

end Papers.arxiv_2504_19537
