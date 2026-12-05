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

public import Mathlib.Computability.DFA
public import Papers.arxiv_2509_05762.Defs

/-!
# Partial Deterministic Finite Automata, Congruences, and State Merging

This module provides the partial DFA carrier, its language-preserving bridge to `Mathlib`'s
`DFA` and `Cslib.Automata.Acceptor`, deterministic congruences (`PartialDFA.Congruence`),
quotients (`PartialDFA.quotient`), and the state-merging operator (`PartialDFA.merge`) used in
Algorithm 1 (RPNI) and Algorithm 2 (OPNI) of *Scalable Learning of One-Counter Automata via
State-Merging Algorithms* (`arXiv:2509.05762`, Section 2.1, `main.tex:252-261, 333-339`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2509_05762

open Cslib.Automata

/-- A partial deterministic finite automaton `(Q, α, δ, q_0, F)` whose transition function
`step : Q → α → Option Q` may be undefined on unused transitions. This is the exact DFA carrier
manipulated by the prefix tree acceptor and state-merging loop of RPNI
(Section 2.1, `main.tex:333-339`) and by `ConstructOCA` (Section 3, `main.tex:449-454`). -/
@[ext]
structure PartialDFA (α : Type*) (Q : Type*) where
  /-- Partial transition function `δ : Q × α ⇀ Q`. -/
  step : Q → α → Option Q
  /-- Initial state `q_0`. -/
  start : Q
  /-- Set of accepting (final) states `F ⊆ Q`. -/
  accept : Set Q

namespace PartialDFA

variable {α Q Q₁ Q₂ : Type*}

/-- Evaluate a partial DFA from a given state `q` on a word `w`, returning `none` if the run
encounters an undefined transition. -/
def evalFrom? (D : PartialDFA α Q) : Q → List α → Option Q
  | q, [] => some q
  | q, a :: w => (D.step q a).bind fun q' ↦ D.evalFrom? q' w

/-- Evaluate a partial DFA from its initial state on a word `w`. -/
def eval? (D : PartialDFA α Q) (w : List α) : Option Q :=
  D.evalFrom? D.start w

@[simp]
theorem evalFrom?_nil (D : PartialDFA α Q) (q : Q) : D.evalFrom? q [] = some q := by rfl

@[simp]
theorem evalFrom?_cons (D : PartialDFA α Q) (q : Q) (a : α) (w : List α) :
    D.evalFrom? q (a :: w) = (D.step q a).bind fun q' ↦ D.evalFrom? q' w := by rfl

@[simp]
theorem eval?_nil (D : PartialDFA α Q) : D.eval? [] = some D.start := by rfl

/-- Evaluating a partial DFA on a concatenated word `u ++ v` chains evaluation from `u` to `v`. -/
theorem evalFrom?_append (D : PartialDFA α Q) (q : Q) (u v : List α) :
    D.evalFrom? q (u ++ v) = (D.evalFrom? q u).bind fun q' ↦ D.evalFrom? q' v := by
  induction u generalizing q with
  | nil => simp [evalFrom?]
  | cons a u ih =>
      simp only [List.cons_append, evalFrom?_cons]
      cases h : D.step q a with
      | none => rfl
      | some q' => exact ih q'

/-- Evaluating `D` from its start state on `u ++ v` chains `eval? u` with `evalFrom? _ v`. -/
theorem eval?_append (D : PartialDFA α Q) (u v : List α) :
    D.eval? (u ++ v) = (D.eval? u).bind fun q' ↦ D.evalFrom? q' v :=
  D.evalFrom?_append D.start u v

/-- Evaluating `D` on `u ++ [a]` applies `D.step` to the state reached on `u`. -/
theorem eval?_append_singleton (D : PartialDFA α Q) (u : List α) (a : α) :
    D.eval? (u ++ [a]) = (D.eval? u).bind fun q' ↦ D.step q' a := by
  rw [eval?_append]
  cases D.eval? u with
  | none => rfl
  | some q' =>
      simp only [Option.bind_some, evalFrom?_cons]
      cases D.step q' a <;> rfl

/-- Acceptance predicate of a partial DFA: `w` has a defined run ending in `D.accept`. -/
def Accepts (D : PartialDFA α Q) (w : List α) : Prop :=
  ∃ q ∈ D.accept, D.eval? w = some q

/-- Characterization of partial DFA acceptance in terms of `eval?`. -/
theorem accepts_iff (D : PartialDFA α Q) (w : List α) :
    D.Accepts w ↔ ∃ q ∈ D.accept, D.eval? w = some q := by rfl

instance instAcceptorPartialDFA : Acceptor (PartialDFA α Q) α where
  Accepts := PartialDFA.Accepts

/-- Membership in the accepted language of a partial DFA. -/
theorem mem_language_iff (D : PartialDFA α Q) (w : List α) :
    w ∈ Acceptor.language D ↔ ∃ q ∈ D.accept, D.eval? w = some q := by rfl

/-- Totalize a partial DFA into a `Mathlib` `DFA` by adding a non-accepting sink state `none`. -/
def toDFA (D : PartialDFA α Q) : DFA α (Option Q) where
  step
    | none, _ => none
    | some q, a => D.step q a
  start := some D.start
  accept := some '' D.accept

/-- The added sink state `none` of `D.toDFA` is absorbing. -/
theorem evalFrom_toDFA_none (D : PartialDFA α Q) (w : List α) :
    D.toDFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

/-- Evaluating `D.toDFA` from `some q` coincides with `D.evalFrom? q`. -/
theorem evalFrom_toDFA_some (D : PartialDFA α Q) (q : Q) (w : List α) :
    D.toDFA.evalFrom (some q) w = D.evalFrom? q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      simp only [DFA.evalFrom_cons, evalFrom?_cons]
      change D.toDFA.evalFrom (D.step q a) w = _
      cases h : D.step q a with
      | none => exact D.evalFrom_toDFA_none w
      | some q' => exact ih q'

/-- Evaluating `D.toDFA` from its initial state coincides with `D.eval?`. -/
theorem eval_toDFA (D : PartialDFA α Q) (w : List α) :
    D.toDFA.eval w = D.eval? w :=
  D.evalFrom_toDFA_some D.start w

/-- Totalizing a partial DFA into a `Mathlib` `DFA` preserves its recognized language. -/
theorem accepts_toDFA (D : PartialDFA α Q) :
    D.toDFA.accepts = Acceptor.language D := by
  ext w
  rw [DFA.mem_accepts, D.eval_toDFA, mem_language_iff]
  change D.eval? w ∈ some '' D.accept ↔ _
  constructor
  · rintro ⟨q, hq, heq⟩
    exact ⟨q, hq, heq.symm⟩
  · rintro ⟨q, hq, heq⟩
    exact ⟨q, hq, heq.symm⟩

/-- View a total `Mathlib` `DFA` as a `PartialDFA`. -/
def ofDFA (M : DFA α Q) : PartialDFA α Q where
  step q a := some (M.step q a)
  start := M.start
  accept := M.accept

/-- Evaluating `ofDFA M` always succeeds and returns `some (M.evalFrom q w)`. -/
theorem evalFrom?_ofDFA (M : DFA α Q) (q : Q) (w : List α) :
    (ofDFA M).evalFrom? q w = some (M.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

/-- Viewing a `Mathlib` `DFA` as a `PartialDFA` preserves its recognized language. -/
theorem language_ofDFA (M : DFA α Q) :
    Acceptor.language (ofDFA M) = M.accepts := by
  ext w
  rw [mem_language_iff, DFA.mem_accepts]
  change (∃ q ∈ M.accept, (ofDFA M).evalFrom? M.start w = some q) ↔ M.eval w ∈ M.accept
  rw [evalFrom?_ofDFA]
  simp [DFA.eval]

/-- A partial DFA `D` is consistent with a sample set `S` if it accepts all words in `S.pos`
and rejects all words in `S.neg` (Section 2.1, `main.tex:305-306`). -/
def ConsistentWith (D : PartialDFA α Q) (S : SampleSet α) : Prop :=
  (∀ w ∈ S.pos, D.Accepts w) ∧ (∀ w ∈ S.neg, ¬ D.Accepts w)

/-- Characterization of consistency of a partial DFA with a sample set. -/
theorem consistentWith_iff (D : PartialDFA α Q) (S : SampleSet α) :
    D.ConsistentWith S ↔ (∀ w ∈ S.pos, D.Accepts w) ∧ (∀ w ∈ S.neg, ¬ D.Accepts w) := by rfl

/-- A homomorphism between partial DFAs preserving start state, defined transitions, and
accepting states. -/
structure Hom (D₁ : PartialDFA α Q₁) (D₂ : PartialDFA α Q₂) where
  /-- Underlying map on states. -/
  toFun : Q₁ → Q₂
  /-- Preservation of the initial state. -/
  map_start : toFun D₁.start = D₂.start
  /-- Preservation of defined transitions. -/
  map_step : ∀ {q : Q₁} {a : α} {q' : Q₁},
    D₁.step q a = some q' → D₂.step (toFun q) a = some (toFun q')
  /-- Preservation of accepting states. -/
  map_accept : ∀ {q : Q₁}, q ∈ D₁.accept → toFun q ∈ D₂.accept

/-- A partial DFA homomorphism maps defined runs from `q` to defined runs from `f.toFun q`. -/
theorem Hom.map_evalFrom? {D₁ : PartialDFA α Q₁} {D₂ : PartialDFA α Q₂}
    (f : Hom D₁ D₂) {q : Q₁} {w : List α} {q' : Q₁}
    (h : D₁.evalFrom? q w = some q') :
    D₂.evalFrom? (f.toFun q) w = some (f.toFun q') := by
  induction w generalizing q with
  | nil =>
      injection h with hq
      subst hq
      rfl
  | cons a w ih =>
      simp only [evalFrom?_cons] at h ⊢
      cases hs : D₁.step q a with
      | none => simp [hs] at h
      | some r =>
          simp only [hs, Option.bind_some] at h
          rw [f.map_step hs]
          exact ih h

/-- A partial DFA homomorphism maps defined runs from `start` to defined runs from `start`. -/
theorem Hom.map_eval? {D₁ : PartialDFA α Q₁} {D₂ : PartialDFA α Q₂}
    (f : Hom D₁ D₂) {w : List α} {q' : Q₁}
    (h : D₁.eval? w = some q') :
    D₂.eval? w = some (f.toFun q') := by
  rw [eval?, ← f.map_start]
  exact f.map_evalFrom? h

/-- A partial DFA homomorphism preserves word acceptance. -/
theorem Hom.map_accepts {D₁ : PartialDFA α Q₁} {D₂ : PartialDFA α Q₂}
    (f : Hom D₁ D₂) {w : List α} (h : D₁.Accepts w) :
    D₂.Accepts w := by
  obtain ⟨q, hq, hev⟩ := h
  exact ⟨f.toFun q, f.map_accept hq, f.map_eval? hev⟩

/-- A partial DFA homomorphism is a quotient homomorphism if it is surjective on states and
lifts all transitions and accepting states of the target automaton. -/
structure IsQuotientHom {D₁ : PartialDFA α Q₁} {D₂ : PartialDFA α Q₂}
    (f : Hom D₁ D₂) : Prop where
  /-- Surjectivity on states. -/
  surjective : Function.Surjective f.toFun
  /-- Every target transition lifts to a source transition. -/
  lift_step : ∀ {q : Q₂} {a : α} {q' : Q₂},
    D₂.step q a = some q' →
      ∃ p p' : Q₁, f.toFun p = q ∧ f.toFun p' = q' ∧ D₁.step p a = some p'
  /-- Every target accepting state lifts to a source accepting state. -/
  lift_accept : ∀ {q : Q₂}, q ∈ D₂.accept → ∃ p ∈ D₁.accept, f.toFun p = q

/-- A deterministic congruence (right congruence for partial transitions) on a partial DFA `D`:
an equivalence relation on states closed under common defined successors. -/
@[ext]
structure Congruence (D : PartialDFA α Q) where
  /-- Underlying equivalence relation on `Q`. -/
  r : Q → Q → Prop
  /-- Proof that `r` is an equivalence relation. -/
  iseqv : Equivalence r
  /-- Closure under deterministic folding of common successors. -/
  step_compat : ∀ {p₁ p₂ : Q} {a : α} {r₁ r₂ : Q},
    r p₁ p₂ → D.step p₁ a = some r₁ → D.step p₂ a = some r₂ → r r₁ r₂

namespace Congruence

/-- View a deterministic congruence as a `Setoid`. -/
def toSetoid {D : PartialDFA α Q} (c : Congruence D) : Setoid Q :=
  ⟨c.r, c.iseqv⟩

/-- The trivial equality congruence on a partial DFA. -/
def eq (D : PartialDFA α Q) : Congruence D where
  r := (· = ·)
  iseqv := eq_equivalence
  step_compat h h₁ h₂ := by
    subst h
    rw [h₁] at h₂
    exact Option.some.inj h₂

/-- Inductive closure of a congruence `c` together with a merged pair `(q₁, q₂)` under
equivalence and recursive deterministic folding (Section 2.1, `main.tex:339`). -/
inductive MergeRel {D : PartialDFA α Q} (c : Congruence D) (q₁ q₂ : Q) : Q → Q → Prop
  /-- Inclusion of the base congruence `c`. -/
  | of_base {x y : Q} : c.r x y → MergeRel c q₁ q₂ x y
  /-- Seed identification of `q₁` and `q₂`. -/
  | pair : MergeRel c q₁ q₂ q₁ q₂
  /-- Symmetry closure. -/
  | symm {x y : Q} : MergeRel c q₁ q₂ x y → MergeRel c q₁ q₂ y x
  /-- Transitivity closure. -/
  | trans {x y z : Q} :
      MergeRel c q₁ q₂ x y → MergeRel c q₁ q₂ y z → MergeRel c q₁ q₂ x z
  /-- Recursive deterministic folding of common successors. -/
  | fold {p₁ p₂ : Q} {a : α} {r₁ r₂ : Q} :
      MergeRel c q₁ q₂ p₁ p₂ → D.step p₁ a = some r₁ → D.step p₂ a = some r₂ →
        MergeRel c q₁ q₂ r₁ r₂

/-- The smallest deterministic congruence refining `c` and identifying `q₁` with `q₂`. -/
def merge {D : PartialDFA α Q} (c : Congruence D) (q₁ q₂ : Q) : Congruence D where
  r := MergeRel c q₁ q₂
  iseqv :=
    { refl := fun x => MergeRel.of_base (c.iseqv.refl x)
      symm := MergeRel.symm
      trans := MergeRel.trans }
  step_compat := MergeRel.fold

/-- `c.merge q₁ q₂` refines `c`. -/
theorem le_merge {D : PartialDFA α Q} (c : Congruence D) (q₁ q₂ : Q) {x y : Q}
    (h : c.r x y) : (c.merge q₁ q₂).r x y :=
  MergeRel.of_base h

/-- `c.merge q₁ q₂` relates `q₁` and `q₂`. -/
theorem merge_rel_pair {D : PartialDFA α Q} (c : Congruence D) (q₁ q₂ : Q) :
    (c.merge q₁ q₂).r q₁ q₂ :=
  MergeRel.pair

/-- Minimality of `c.merge q₁ q₂` among deterministic congruences refining `c` and relating
`q₁` with `q₂`. -/
theorem merge_minimal {D : PartialDFA α Q} {c c' : Congruence D} {q₁ q₂ : Q}
    (hsub : ∀ {x y}, c.r x y → c'.r x y) (hpair : c'.r q₁ q₂)
    {x y : Q} (h : (c.merge q₁ q₂).r x y) : c'.r x y := by
  induction h with
  | of_base hxy => exact hsub hxy
  | pair => exact hpair
  | symm _ ih => exact c'.iseqv.symm ih
  | trans _ _ ih₁ ih₂ => exact c'.iseqv.trans ih₁ ih₂
  | fold _ h₁ h₂ ih => exact c'.step_compat ih h₁ h₂

end Congruence

/-- The quotient partial DFA `D / c` modulo a deterministic congruence `c`. -/
noncomputable def quotient (D : PartialDFA α Q) (c : Congruence D) :
    PartialDFA α (Quotient c.toSetoid) where
  step q a := by
    classical
    exact if h : ∃ p p', Quotient.mk c.toSetoid p = q ∧ D.step p a = some p'
      then some (Quotient.mk c.toSetoid h.choose_spec.choose)
      else none
  start := Quotient.mk c.toSetoid D.start
  accept := { q | ∃ p ∈ D.accept, Quotient.mk c.toSetoid p = q }

/-- Exact transition lifting characterization for the quotient partial DFA `D.quotient c`. -/
theorem quotient_step_eq_some_iff (D : PartialDFA α Q) (c : Congruence D)
    (q : Quotient c.toSetoid) (a : α) (q' : Quotient c.toSetoid) :
    (D.quotient c).step q a = some q' ↔
      ∃ p p' : Q, Quotient.mk c.toSetoid p = q ∧ Quotient.mk c.toSetoid p' = q' ∧
        D.step p a = some p' := by
  classical
  change (if h : ∃ p p', Quotient.mk c.toSetoid p = q ∧ D.step p a = some p'
      then some (Quotient.mk c.toSetoid h.choose_spec.choose)
      else none) = some q' ↔ _
  constructor
  · intro hstep
    split_ifs at hstep with hex
    · injection hstep with hq'
      exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.1, hq',
        hex.choose_spec.choose_spec.2⟩
  · rintro ⟨p, p', hp, hp', hstep⟩
    have hex : ∃ p p', Quotient.mk c.toSetoid p = q ∧ D.step p a = some p' :=
      ⟨p, p', hp, hstep⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    have hrel_p : c.r hex.choose p :=
      Quotient.exact (s := c.toSetoid) (hex.choose_spec.choose_spec.1.trans hp.symm)
    have hrel_p' : c.r hex.choose_spec.choose p' :=
      c.step_compat hrel_p hex.choose_spec.choose_spec.2 hstep
    exact (Quotient.sound (s := c.toSetoid) hrel_p').trans hp'

/-- Quotient transitions preserve source transitions on representatives. -/
theorem quotient_step_mk (D : PartialDFA α Q) (c : Congruence D) {p p' : Q} {a : α}
    (h : D.step p a = some p') :
    (D.quotient c).step (Quotient.mk c.toSetoid p) a = some (Quotient.mk c.toSetoid p') :=
  (D.quotient_step_eq_some_iff c _ a _).mpr ⟨p, p', rfl, rfl, h⟩

/-- Two states are equal in the equality-congruence quotient iff they are equal. -/
theorem eq_of_quotient_eq {D : PartialDFA α Q} {p q : Q}
    (h : Quotient.mk (Congruence.eq D).toSetoid p = Quotient.mk (Congruence.eq D).toSetoid q) :
    p = q :=
  Quotient.exact (s := (Congruence.eq D).toSetoid) h

/-- The initial state of `D.quotient c` is the equivalence class of `D.start`. -/
@[simp]
theorem quotient_start (D : PartialDFA α Q) (c : Congruence D) :
    (D.quotient c).start = Quotient.mk c.toSetoid D.start := by rfl

/-- Acceptance condition for states in `D.quotient c`. -/
theorem mem_quotient_accept_iff (D : PartialDFA α Q) (c : Congruence D)
    (q : Quotient c.toSetoid) :
    q ∈ (D.quotient c).accept ↔ ∃ p ∈ D.accept, Quotient.mk c.toSetoid p = q := by rfl

/-- The canonical quotient homomorphism from `D` to `D.quotient c`. -/
noncomputable def quotientHom (D : PartialDFA α Q) (c : Congruence D) :
    Hom D (D.quotient c) where
  toFun := Quotient.mk c.toSetoid
  map_start := rfl
  map_step h := D.quotient_step_mk c h
  map_accept h := ⟨_, h, rfl⟩

/-- `quotientHom` sends a state `q` to its congruence class `⟦q⟧`. -/
@[simp]
theorem quotientHom_toFun (D : PartialDFA α Q) (c : Congruence D) (q : Q) :
    (D.quotientHom c).toFun q = Quotient.mk c.toSetoid q := by rfl

/-- The canonical projection `quotientHom` is a quotient homomorphism. -/
theorem quotientHom_isQuotientHom (D : PartialDFA α Q) (c : Congruence D) :
    IsQuotientHom (D.quotientHom c) where
  surjective := Quotient.mk_surjective
  lift_step h := (D.quotient_step_eq_some_iff c _ _ _).mp h
  lift_accept h := h

/-- Coarsening a congruence yields a homomorphism between the quotient automata. -/
noncomputable def quotientMapOfLe (D : PartialDFA α Q) {c₁ c₂ : Congruence D}
    (hle : ∀ {x y : Q}, c₁.r x y → c₂.r x y) :
    Hom (D.quotient c₁) (D.quotient c₂) where
  toFun := Quotient.lift (Quotient.mk c₂.toSetoid) fun _ _ h =>
    Quotient.sound (s := c₂.toSetoid) (hle h)
  map_start := rfl
  map_step {q a q'} h := by
    obtain ⟨p, p', hp, hp', hstep⟩ := (D.quotient_step_eq_some_iff c₁ q a q').mp h
    subst hp; subst hp'
    exact D.quotient_step_mk c₂ hstep
  map_accept {q} h := by
    obtain ⟨p, hp, hq⟩ := h
    subst hq
    exact ⟨p, hp, rfl⟩

/-- Coarsening a congruence can only enlarge the accepted language. -/
theorem quotient_accepts_mono (D : PartialDFA α Q) {c₁ c₂ : Congruence D}
    (hle : ∀ {x y : Q}, c₁.r x y → c₂.r x y) {w : List α}
    (h : (D.quotient c₁).Accepts w) :
    (D.quotient c₂).Accepts w :=
  (D.quotientMapOfLe hle).map_accepts h

/-- The `Merge(D; q₁, q₂)` state-merging operator on a partial DFA (Section 2.1, `main.tex:339`):
quotient `D` by the smallest deterministic congruence identifying `q₁` and `q₂`. -/
noncomputable def merge (D : PartialDFA α Q) (q₁ q₂ : Q) :
    PartialDFA α (Quotient ((Congruence.eq D).merge q₁ q₂).toSetoid) :=
  D.quotient ((Congruence.eq D).merge q₁ q₂)

/-- Merging `⟦q₁⟧` and `⟦q₂⟧` in `D.quotient c` is canonically isomorphic to taking the quotient
of `D` by `c.merge q₁ q₂` (Third Isomorphism Theorem for partial DFAs). -/
noncomputable def quotientMergeEquiv (D : PartialDFA α Q) (c : Congruence D) (q₁ q₂ : Q) :
    Quotient (c.merge q₁ q₂).toSetoid ≃
      Quotient ((Congruence.eq (D.quotient c)).merge
        (Quotient.mk c.toSetoid q₁) (Quotient.mk c.toSetoid q₂)).toSetoid := by
  let c₂ : Congruence (D.quotient c) :=
    (Congruence.eq (D.quotient c)).merge
      (Quotient.mk c.toSetoid q₁) (Quotient.mk c.toSetoid q₂)
  let hpull : Congruence D :=
    { r := fun x y => c₂.r (Quotient.mk c.toSetoid x) (Quotient.mk c.toSetoid y)
      iseqv :=
        { refl := fun x => c₂.iseqv.refl _
          symm := fun h => c₂.iseqv.symm h
          trans := fun h₁ h₂ => c₂.iseqv.trans h₁ h₂ }
      step_compat := fun h h₁ h₂ =>
        c₂.step_compat h (D.quotient_step_mk c h₁) (D.quotient_step_mk c h₂) }
  have hfwd : ∀ x y : Q, (c.merge q₁ q₂).r x y → hpull.r x y := by
    intro x y h
    exact Congruence.merge_minimal
      (c' := hpull)
      (fun hxy => Congruence.le_merge (Congruence.eq (D.quotient c)) _ _
        (Quotient.sound (s := c.toSetoid) hxy))
      (Congruence.merge_rel_pair (Congruence.eq (D.quotient c)) _ _) h
  let cpush : Congruence (D.quotient c) :=
    { r := Quotient.lift₂ (fun x y => (c.merge q₁ q₂).r x y) fun a₁ b₁ a₂ b₂ ha hb => by
        exact propext
          ⟨fun h => (c.merge q₁ q₂).iseqv.trans
              ((c.merge q₁ q₂).iseqv.symm (c.le_merge q₁ q₂ ha))
              ((c.merge q₁ q₂).iseqv.trans h (c.le_merge q₁ q₂ hb)),
           fun h => (c.merge q₁ q₂).iseqv.trans (c.le_merge q₁ q₂ ha)
              ((c.merge q₁ q₂).iseqv.trans h
                ((c.merge q₁ q₂).iseqv.symm (c.le_merge q₁ q₂ hb)))⟩
      iseqv :=
        { refl := fun q => Quotient.inductionOn q fun x => (c.merge q₁ q₂).iseqv.refl x
          symm := fun {x y} => Quotient.inductionOn₂ x y fun _ _ h => (c.merge q₁ q₂).iseqv.symm h
          trans := fun {x y z} => Quotient.inductionOn₃ x y z fun _ _ _ h₁ h₂ =>
            (c.merge q₁ q₂).iseqv.trans h₁ h₂ }
      step_compat := fun {u₁ u₂ a v₁ v₂} hu hs₁ hs₂ => by
        obtain ⟨p₁, r₁, hp₁, hr₁, hstep₁⟩ := (D.quotient_step_eq_some_iff c u₁ a v₁).mp hs₁
        obtain ⟨p₂, r₂, hp₂, hr₂, hstep₂⟩ := (D.quotient_step_eq_some_iff c u₂ a v₂).mp hs₂
        subst hp₁; subst hr₁; subst hp₂; subst hr₂
        exact (c.merge q₁ q₂).step_compat hu hstep₁ hstep₂ }
  have hbwd : ∀ u v : Quotient c.toSetoid, c₂.r u v → cpush.r u v := by
    intro u v h
    exact Congruence.merge_minimal
      (c := Congruence.eq (D.quotient c))
      (c' := cpush)
      (fun {x y} heq => by
        change x = y at heq
        subst heq
        exact cpush.iseqv.refl x)
      (c.merge_rel_pair q₁ q₂) h
  exact
    { toFun := Quotient.lift (fun x => Quotient.mk c₂.toSetoid (Quotient.mk c.toSetoid x))
        fun x y h => Quotient.sound (s := c₂.toSetoid) (hfwd x y h)
      invFun := Quotient.lift
        (Quotient.lift (Quotient.mk (c.merge q₁ q₂).toSetoid)
          fun x y h => Quotient.sound (s := (c.merge q₁ q₂).toSetoid) (c.le_merge q₁ q₂ h))
        fun u v h => by
          induction u using Quotient.inductionOn with
          | h x =>
            induction v using Quotient.inductionOn with
            | h y => exact Quotient.sound (s := (c.merge q₁ q₂).toSetoid) (hbwd _ _ h)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun u => Quotient.inductionOn u fun _ => rfl }

/-- `quotientMergeEquiv` preserves the initial state. -/
theorem quotientMergeEquiv_start (D : PartialDFA α Q) (c : Congruence D) (q₁ q₂ : Q) :
    D.quotientMergeEquiv c q₁ q₂ (D.quotient (c.merge q₁ q₂)).start =
      ((D.quotient c).merge (Quotient.mk c.toSetoid q₁) (Quotient.mk c.toSetoid q₂)).start := by
  rfl

/-- `quotientMergeEquiv` commutes with partial transitions. -/
theorem quotientMergeEquiv_step (D : PartialDFA α Q) (c : Congruence D) (q₁ q₂ : Q)
    (u : Quotient (c.merge q₁ q₂).toSetoid) (a : α) :
    ((D.quotient c).merge (Quotient.mk c.toSetoid q₁) (Quotient.mk c.toSetoid q₂)).step
        (D.quotientMergeEquiv c q₁ q₂ u) a =
      ((D.quotient (c.merge q₁ q₂)).step u a).map (D.quotientMergeEquiv c q₁ q₂) := by
  let e := D.quotientMergeEquiv c q₁ q₂
  let M := (D.quotient c).merge (Quotient.mk c.toSetoid q₁) (Quotient.mk c.toSetoid q₂)
  cases h : (D.quotient (c.merge q₁ q₂)).step u a with
  | some v =>
      obtain ⟨p, p', hp, hp', hstep⟩ := (D.quotient_step_eq_some_iff (c.merge q₁ q₂) u a v).mp h
      subst hp; subst hp'
      exact (D.quotient c).quotient_step_mk _ (D.quotient_step_mk c hstep)
  | none =>
      cases hm : M.step (e u) a with
      | none => rfl
      | some w =>
          obtain ⟨r, r', hr, _, hstep_q⟩ := (D.quotient c).quotient_step_eq_some_iff _ (e u) a w
            |>.mp hm
          obtain ⟨p, p', hp, _, hstep_p⟩ := (D.quotient_step_eq_some_iff c r a r').mp hstep_q
          subst hp
          have hu_eq : Quotient.mk (c.merge q₁ q₂).toSetoid p = u := by
            have h1 : e (Quotient.mk (c.merge q₁ q₂).toSetoid p) = e u := hr
            exact e.injective h1
          have hsome : (D.quotient (c.merge q₁ q₂)).step u a =
              some (Quotient.mk (c.merge q₁ q₂).toSetoid p') := by
            rw [← hu_eq]
            exact D.quotient_step_mk (c.merge q₁ q₂) hstep_p
          rw [hsome] at h
          cases h

/-- `quotientMergeEquiv` preserves accepting states. -/
theorem quotientMergeEquiv_accept (D : PartialDFA α Q) (c : Congruence D) (q₁ q₂ : Q)
    (u : Quotient (c.merge q₁ q₂).toSetoid) :
    D.quotientMergeEquiv c q₁ q₂ u ∈
        ((D.quotient c).merge (Quotient.mk c.toSetoid q₁) (Quotient.mk c.toSetoid q₂)).accept ↔
      u ∈ (D.quotient (c.merge q₁ q₂)).accept := by
  let e := D.quotientMergeEquiv c q₁ q₂
  constructor
  · rintro ⟨r, ⟨p, hp, hpr⟩, hru⟩
    subst hpr
    exact ⟨p, hp, e.injective hru⟩
  · rintro ⟨p, hp, hpu⟩
    subst hpu
    exact ⟨Quotient.mk c.toSetoid p, ⟨p, hp, rfl⟩, rfl⟩

end PartialDFA

end Papers.arxiv_2509_05762
