module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Esposito, Francesco P. Rossi, Marco
   Bernardo, Francesco Fabris, Hubert Garavel, "Formal Modeling and Verification of the Algorand
   Consensus Protocol in CADP", arXiv:2508.19452, https://arxiv.org/abs/2508.19452. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.HasTau
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.List.Forall2

/-!
# Probabilistic Process Calculus (`sec:process_calculus`)

Formalization of the probabilistic process calculus introduced in Section 3.2
(`sec:process_calculus`, `main.tex:1346-1390`) of *Formal Modeling and Verification of the Algorand
Consensus Protocol in CADP* (`arXiv:2508.19452`).

## Main definitions

- `Papers.arxiv_2508_19452.ExtAct`: extended action set `A_τ = A ∪ {τ}` used by action prefixes.
- `Papers.arxiv_2508_19452.Label`: transition labels of the operational LTS (`tau`, observable
  actions `obs a`, and explicit probabilistic choice labels `prob p` matching the LNT/CADP encoding
  of Section 4.2).
- `Papers.arxiv_2508_19452.Proc`: process grammar with termination `0`, action prefix `a . P`,
  nondeterministic choice `P + Q`, probabilistic choice `[p] P ⊕ [1 - p] Q`, CSP-style parallel
  composition `P ‖_L Q`, restriction `P \ L`, hiding `P / L`, and recursive process constants.
- `Papers.arxiv_2508_19452.Proc.bigChoice` and `Papers.arxiv_2508_19452.Proc.bigPar`: finite
  nondeterministic sum and iterated synchronized parallel composition.
- `Papers.arxiv_2508_19452.Proc.Tr` and `Papers.arxiv_2508_19452.Proc.lts`: structural
  operational semantics as a `Cslib.LTS`.

## Main results

- Exact transition inversion lemmas for every process algebra combinator, including
  `Proc.bigChoice_tr_iff`, `Proc.bigPar_tr_sync_iff`, and `Proc.bigPar_tr_unsync_iff`.
- `Proc.probChoice_weights_sum_one`: the branch weights of every probabilistic choice sum to `1`.
-/

public section

namespace Papers.arxiv_2508_19452

universe u v

/-- Extended action set `A_τ = A ∪ {τ}` for action prefixes (`main.tex:1355-1356`). -/
inductive ExtAct (A : Type u) : Type u where
  /-- The distinguished unobservable action `τ`. -/
  | tau : ExtAct A
  /-- An observable action label in `A`. -/
  | act : A → ExtAct A
  deriving DecidableEq

/-- Transition labels of the operational `Cslib.LTS` for the probabilistic process calculus.
Observable actions carry `obs a`, silent actions carry `tau`, and probabilistic branch resolutions
carry their exact rational weight `prob p` (matching the CADP/LNT encoding of `P_B`, `P_IN`, and
`P_OUT` in `main.tex:1723-1875`). -/
inductive Label (A : Type u) : Type u where
  /-- Unobservable internal transition `τ`. -/
  | tau : Label A
  /-- Observable action transition `a ∈ A`. -/
  | obs : A → Label A
  /-- Probabilistic choice branch transition with weight `p ∈ (0, 1)`. -/
  | prob : ℚ → Label A
  deriving DecidableEq

/-- `Label A` equips the LTS with the canonical silent label `τ`. -/
instance instHasTauLabel {A : Type u} : Cslib.HasTau (Label A) where
  τ := Label.tau

/-- Coerce an extended action in `A_τ` to an LTS transition label. -/
@[expose]
def ExtAct.toLabel {A : Type u} : ExtAct A → Label A
  | .tau => .tau
  | .act a => .obs a

@[simp]
theorem ExtAct.toLabel_tau {A : Type u} : (ExtAct.tau : ExtAct A).toLabel = Label.tau := rfl

@[simp]
theorem ExtAct.toLabel_act {A : Type u} (a : A) : (ExtAct.act a).toLabel = Label.obs a := rfl

/-- Predicate characterizing whether a transition label synchronizes on an action set `L ⊆ A`.
Silent transitions `τ` and probabilistic choices never belong to `L`. -/
def Label.InSyncSet {A : Type u} (L : Set A) : Label A → Prop
  | .obs a => a ∈ L
  | .tau => False
  | .prob _ => False

@[simp]
theorem Label.inSyncSet_obs {A : Type u} (L : Set A) (a : A) :
    (Label.obs a).InSyncSet L ↔ a ∈ L := Iff.rfl

theorem Label.not_inSyncSet_obs {A : Type u} {L : Set A} {a : A} (h : a ∉ L) :
    ¬ (Label.obs a).InSyncSet L := h

@[simp]
theorem Label.not_inSyncSet_tau {A : Type u} (L : Set A) : ¬ (Label.tau : Label A).InSyncSet L :=
  id

@[simp]
theorem Label.not_inSyncSet_prob {A : Type u} (L : Set A) (p : ℚ) :
    ¬ (Label.prob p : Label A).InSyncSet L := id

/-- A rational probability `p` strictly between `0` and `1` (`main.tex:1372-1373`). -/
@[ext]
structure UnitProb where
  /-- Rational probability value. -/
  val : ℚ
  /-- Strict positivity `0 < p`. -/
  pos : 0 < val
  /-- Strict upper bound `p < 1` (ensuring `0 < 1 - p`). -/
  lt_one : val < 1
  deriving DecidableEq

/-- The complementary probability `1 - p` for `p ∈ (0, 1)`. -/
def UnitProb.compl (p : UnitProb) : UnitProb where
  val := 1 - p.val
  pos := sub_pos.mpr p.lt_one
  lt_one := sub_lt_self 1 p.pos

@[simp]
theorem UnitProb.compl_val (p : UnitProb) : p.compl.val = 1 - p.val := by rfl

/-- The weights of a probabilistic choice `[p] P ⊕ [1 - p] Q` sum to `1`. -/
theorem UnitProb.add_compl_val (p : UnitProb) : p.val + p.compl.val = 1 := by
  simp only [compl_val]
  exact add_sub_cancel p.val 1

/-- Process terms of the probabilistic process calculus (`main.tex:1358-1359`), extended with
recursive process constants `const`. -/
inductive Proc (A : Type u) (Const : Type v) : Type (max u v) where
  /-- Terminated process `0`. -/
  | nil : Proc A Const
  /-- Action prefix `a . P` for `a ∈ A_τ`. -/
  | prefix : ExtAct A → Proc A Const → Proc A Const
  /-- Nondeterministic choice `P + Q`. -/
  | choice : Proc A Const → Proc A Const → Proc A Const
  /-- Probabilistic choice `[p] P ⊕ [1 - p] Q` with `p ∈ (0, 1)`. -/
  | probChoice : UnitProb → Proc A Const → Proc A Const → Proc A Const
  /-- CSP-style parallel composition `P ‖_L Q` synchronizing on `L ⊆ A`. -/
  | par : Set A → Proc A Const → Proc A Const → Proc A Const
  /-- Restriction `P \ L` preventing all actions in `L ⊆ A`. -/
  | restrict : Set A → Proc A Const → Proc A Const
  /-- Hiding `P / L` turning all actions in `L ⊆ A` into `τ`. -/
  | hide : Set A → Proc A Const → Proc A Const
  /-- Recursive process constant defined by an environment `defs : Const → Proc A Const`. -/
  | const : Const → Proc A Const

namespace Proc

/-- Observable action prefix `a . P` for `a ∈ A`. -/
@[expose]
def actPrefix {A : Type u} {Const : Type v} (a : A) (P : Proc A Const) : Proc A Const :=
  .prefix (.act a) P

/-- Silent action prefix `τ . P`. -/
@[expose]
def tauPrefix {A : Type u} {Const : Type v} (P : Proc A Const) : Proc A Const :=
  .prefix .tau P

/-- Finite nondeterministic sum `∑_{i} P_i` (`main.tex:1369-1370`). -/
@[expose]
def bigChoice {A : Type u} {Const : Type v} : List (Proc A Const) → Proc A Const
  | [] => .nil
  | [p] => p
  | p :: ps => .choice p (bigChoice ps)

/-- Iterated CSP-style parallel composition `‖_L P_i` (`main.tex:1377-1378`). -/
@[expose]
def bigPar {A : Type u} {Const : Type v} (L : Set A) : List (Proc A Const) → Proc A Const
  | [] => .nil
  | [p] => p
  | p :: ps => .par L p (bigPar L ps)

@[simp]
theorem bigChoice_nil {A : Type u} {Const : Type v} :
    (bigChoice ([] : List (Proc A Const))) = .nil := rfl

@[simp]
theorem bigChoice_singleton {A : Type u} {Const : Type v} (p : Proc A Const) :
    bigChoice [p] = p := rfl

@[simp]
theorem bigChoice_cons_cons {A : Type u} {Const : Type v}
    (p q : Proc A Const) (ps : List (Proc A Const)) :
    bigChoice (p :: q :: ps) = .choice p (bigChoice (q :: ps)) := rfl

@[simp]
theorem bigPar_nil {A : Type u} {Const : Type v} (L : Set A) :
    (bigPar L ([] : List (Proc A Const))) = .nil := rfl

@[simp]
theorem bigPar_singleton {A : Type u} {Const : Type v} (L : Set A) (p : Proc A Const) :
    bigPar L [p] = p := rfl

@[simp]
theorem bigPar_cons_cons {A : Type u} {Const : Type v} (L : Set A)
    (p q : Proc A Const) (ps : List (Proc A Const)) :
    bigPar L (p :: q :: ps) = .par L p (bigPar L (q :: ps)) := rfl

/-- Structural operational semantics of `Proc A Const` given constant definitions `defs`. -/
inductive Tr {A : Type u} {Const : Type v} (defs : Const → Proc A Const) :
    Proc A Const → Label A → Proc A Const → Prop where
  | prefix (a : ExtAct A) (P : Proc A Const) :
      Tr defs (.prefix a P) a.toLabel P
  | choiceL {P P' Q : Proc A Const} {μ : Label A} :
      Tr defs P μ P' → Tr defs (.choice P Q) μ P'
  | choiceR {P Q Q' : Proc A Const} {μ : Label A} :
      Tr defs Q μ Q' → Tr defs (.choice P Q) μ Q'
  | probL (p : UnitProb) (P Q : Proc A Const) :
      Tr defs (.probChoice p P Q) (.prob p.val) P
  | probR (p : UnitProb) (P Q : Proc A Const) :
      Tr defs (.probChoice p P Q) (.prob p.compl.val) Q
  | parL {L : Set A} {P P' Q : Proc A Const} {μ : Label A} :
      ¬ μ.InSyncSet L → Tr defs P μ P' → Tr defs (.par L P Q) μ (.par L P' Q)
  | parR {L : Set A} {P Q Q' : Proc A Const} {μ : Label A} :
      ¬ μ.InSyncSet L → Tr defs Q μ Q' → Tr defs (.par L P Q) μ (.par L P Q')
  | parSync {L : Set A} {P P' Q Q' : Proc A Const} {a : A} :
      a ∈ L → Tr defs P (.obs a) P' → Tr defs Q (.obs a) Q' →
      Tr defs (.par L P Q) (.obs a) (.par L P' Q')
  | restrict {L : Set A} {P P' : Proc A Const} {μ : Label A} :
      ¬ μ.InSyncSet L → Tr defs P μ P' → Tr defs (.restrict L P) μ (.restrict L P')
  | hideKeep {L : Set A} {P P' : Proc A Const} {μ : Label A} :
      ¬ μ.InSyncSet L → Tr defs P μ P' → Tr defs (.hide L P) μ (.hide L P')
  | hideTau {L : Set A} {P P' : Proc A Const} {a : A} :
      a ∈ L → Tr defs P (.obs a) P' → Tr defs (.hide L P) .tau (.hide L P')
  | const {k : Const} {μ : Label A} {P' : Proc A Const} :
      Tr defs (defs k) μ P' → Tr defs (.const k) μ P'

/-- The canonical `Cslib.LTS` generated by `Proc.Tr defs`. -/
def lts {A : Type u} {Const : Type v} (defs : Const → Proc A Const) :
    Cslib.LTS (Proc A Const) (Label A) where
  Tr := Tr defs

@[simp]
theorem lts_tr_iff {A : Type u} {Const : Type v} (defs : Const → Proc A Const)
    (P Q : Proc A Const) (μ : Label A) :
    (lts defs).Tr P μ Q ↔ Tr defs P μ Q := Iff.rfl

section Inversion

variable {A : Type u} {Const : Type v} {defs : Const → Proc A Const}

/-- The terminated process `0` has no outgoing transitions. -/
theorem not_tr_nil {μ : Label A} {P' : Proc A Const} : ¬ Tr defs .nil μ P' := by
  intro h
  cases h

/-- Exact inversion for action prefix `a . P`. -/
theorem prefix_tr_iff {a : ExtAct A} {P Q : Proc A Const} {μ : Label A} :
    Tr defs (.prefix a P) μ Q ↔ μ = a.toLabel ∧ Q = P := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .prefix _ _

/-- Exact inversion for observable action prefix `a . P`. -/
theorem actPrefix_tr_iff {a : A} {P Q : Proc A Const} {μ : Label A} :
    Tr defs (actPrefix a P) μ Q ↔ μ = .obs a ∧ Q = P :=
  prefix_tr_iff

/-- Exact inversion for silent action prefix `τ . P`. -/
theorem tauPrefix_tr_iff {P Q : Proc A Const} {μ : Label A} :
    Tr defs (tauPrefix P) μ Q ↔ μ = .tau ∧ Q = P :=
  prefix_tr_iff

/-- Exact inversion for nondeterministic choice `P + Q`. -/
theorem choice_tr_iff {P Q R : Proc A Const} {μ : Label A} :
    Tr defs (.choice P Q) μ R ↔ Tr defs P μ R ∨ Tr defs Q μ R := by
  constructor
  · intro h
    cases h with
    | choiceL hP => exact Or.inl hP
    | choiceR hQ => exact Or.inr hQ
  · rintro (hP | hQ)
    · exact .choiceL hP
    · exact .choiceR hQ

/-- Exact inversion for probabilistic choice `[p] P ⊕ [1 - p] Q`. -/
theorem probChoice_tr_iff {p : UnitProb} {P Q R : Proc A Const} {μ : Label A} :
    Tr defs (.probChoice p P Q) μ R ↔
      (μ = .prob p.val ∧ R = P) ∨ (μ = .prob p.compl.val ∧ R = Q) := by
  constructor
  · intro h
    cases h with
    | probL => exact Or.inl ⟨rfl, rfl⟩
    | probR => exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .probL _ _ _
    · exact .probR _ _ _

/-- Exact inversion for synchronized actions in `P ‖_L Q`. -/
theorem par_tr_sync_iff {L : Set A} {P Q R : Proc A Const} {a : A} (ha : a ∈ L) :
    Tr defs (.par L P Q) (.obs a) R ↔
      ∃ P' Q', Tr defs P (.obs a) P' ∧ Tr defs Q (.obs a) Q' ∧ R = .par L P' Q' := by
  constructor
  · intro h
    cases h with
    | parL hnot _ => exact False.elim (hnot ha)
    | parR hnot _ => exact False.elim (hnot ha)
    | parSync _ hP hQ => exact ⟨_, _, hP, hQ, rfl⟩
  · rintro ⟨P', Q', hP, hQ, rfl⟩
    exact .parSync ha hP hQ

/-- Exact inversion for unsynchronized actions in `P ‖_L Q`. -/
theorem par_tr_unsync_iff {L : Set A} {P Q R : Proc A Const} {μ : Label A}
    (hnot : ¬ μ.InSyncSet L) :
    Tr defs (.par L P Q) μ R ↔
      (∃ P', Tr defs P μ P' ∧ R = .par L P' Q) ∨
      (∃ Q', Tr defs Q μ Q' ∧ R = .par L P Q') := by
  constructor
  · intro h
    cases h with
    | parL _ hP => exact Or.inl ⟨_, hP, rfl⟩
    | parR _ hQ => exact Or.inr ⟨_, hQ, rfl⟩
    | parSync ha _ _ => exact False.elim (hnot ha)
  · rintro (⟨P', hP, rfl⟩ | ⟨Q', hQ, rfl⟩)
    · exact .parL hnot hP
    · exact .parR hnot hQ

/-- Exact inversion for restriction `P \ L`. -/
theorem restrict_tr_iff {L : Set A} {P R : Proc A Const} {μ : Label A} :
    Tr defs (.restrict L P) μ R ↔
      ¬ μ.InSyncSet L ∧ ∃ P', Tr defs P μ P' ∧ R = .restrict L P' := by
  constructor
  · intro h
    cases h with
    | restrict hnot hP => exact ⟨hnot, _, hP, rfl⟩
  · rintro ⟨hnot, P', hP, rfl⟩
    exact .restrict hnot hP

/-- Exact inversion for hiding `P / L` on observable or probabilistic labels. -/
theorem hide_tr_ne_tau_iff {L : Set A} {P R : Proc A Const} {μ : Label A} (hμ : μ ≠ .tau) :
    Tr defs (.hide L P) μ R ↔
      ¬ μ.InSyncSet L ∧ ∃ P', Tr defs P μ P' ∧ R = .hide L P' := by
  constructor
  · intro h
    cases h with
    | hideKeep hnot hP => exact ⟨hnot, _, hP, rfl⟩
    | hideTau => exact False.elim (hμ rfl)
  · rintro ⟨hnot, P', hP, rfl⟩
    exact .hideKeep hnot hP

/-- Exact inversion for hiding `P / L` on `τ`. -/
theorem hide_tr_tau_iff {L : Set A} {P R : Proc A Const} :
    Tr defs (.hide L P) .tau R ↔
      ∃ P', (Tr defs P .tau P' ∨ ∃ a ∈ L, Tr defs P (.obs a) P') ∧ R = .hide L P' := by
  constructor
  · intro h
    cases h with
    | hideKeep _ hP => exact ⟨_, Or.inl hP, rfl⟩
    | hideTau ha hP => exact ⟨_, Or.inr ⟨_, ha, hP⟩, rfl⟩
  · rintro ⟨P', hP | ⟨a, ha, hP⟩, rfl⟩
    · exact .hideKeep (Label.not_inSyncSet_tau L) hP
    · exact .hideTau ha hP

/-- Exact inversion for recursive process constant `const k`. -/
theorem const_tr_iff {k : Const} {R : Proc A Const} {μ : Label A} :
    Tr defs (.const k) μ R ↔ Tr defs (defs k) μ R := by
  constructor
  · intro h
    cases h with
    | const hP => exact hP
  · exact .const

/-- Exact inversion for finite nondeterministic sum `bigChoice ps`. -/
theorem bigChoice_tr_iff {ps : List (Proc A Const)} {R : Proc A Const} {μ : Label A} :
    Tr defs (bigChoice ps) μ R ↔ ∃ p ∈ ps, Tr defs p μ R := by
  induction ps with
  | nil =>
    simp only [bigChoice_nil, List.not_mem_nil, false_and, exists_false, iff_false]
    exact not_tr_nil
  | cons p qs ih =>
    cases qs with
    | nil =>
      simp only [bigChoice_singleton, List.mem_singleton, exists_eq_left]
    | cons q qs' =>
      rw [bigChoice_cons_cons, choice_tr_iff, ih]
      simp only [List.mem_cons, exists_eq_or_imp]

/-- Exact inversion for synchronized actions on nonempty `bigPar L ps`. -/
theorem bigPar_tr_sync_iff {L : Set A} {ps : List (Proc A Const)} (hne : ps ≠ [])
    {R : Proc A Const} {a : A} (ha : a ∈ L) :
    Tr defs (bigPar L ps) (.obs a) R ↔
      ∃ qs : List (Proc A Const),
        List.Forall₂ (fun p q ↦ Tr defs p (.obs a) q) ps qs ∧ R = bigPar L qs := by
  induction ps generalizing R with
  | nil => exact False.elim (hne rfl)
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp only [bigPar_singleton]
      constructor
      · intro hp
        exact ⟨[R], List.Forall₂.cons hp .nil, rfl⟩
      · rintro ⟨qs, hfa, rfl⟩
        cases hfa with
        | cons hp hnil =>
          cases hnil
          exact hp
    | cons q ps' =>
      rw [bigPar_cons_cons, par_tr_sync_iff ha]
      constructor
      · rintro ⟨p', r', hp', hr', rfl⟩
        obtain ⟨qs, hfa, rfl⟩ := (ih (List.cons_ne_nil q ps')).mp hr'
        cases qs with
        | nil => cases hfa
        | cons q' qs' =>
          exact ⟨p' :: q' :: qs', List.Forall₂.cons hp' hfa, rfl⟩
      · rintro ⟨qs, hfa, rfl⟩
        cases hfa with
        | cons hp' hrest =>
          cases hrest with
          | cons hq' htail =>
            refine ⟨_, bigPar L (_ :: _), hp', ?_, rfl⟩
            exact (ih (List.cons_ne_nil q ps')).mpr ⟨_ :: _, List.Forall₂.cons hq' htail, rfl⟩

/-- Exact inversion for unsynchronized actions on `bigPar L ps`. -/
theorem bigPar_tr_unsync_iff {L : Set A} {ps : List (Proc A Const)} {R : Proc A Const}
    {μ : Label A} (hnot : ¬ μ.InSyncSet L) :
    Tr defs (bigPar L ps) μ R ↔
      ∃ (i : ℕ) (hi : i < ps.length) (p' : Proc A Const),
        Tr defs ps[i] μ p' ∧ R = bigPar L (ps.set i p') := by
  induction ps generalizing R with
  | nil =>
    simp only [bigPar_nil, List.length_nil, Nat.not_lt_zero, IsEmpty.exists_iff, exists_false,
      iff_false]
    exact not_tr_nil
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp only [bigPar_singleton, List.length_singleton]
      constructor
      · intro hp
        exact ⟨0, Nat.zero_lt_one, R, hp, rfl⟩
      · rintro ⟨i, hi, p', hp', rfl⟩
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        exact hp'
    | cons q ps' =>
      rw [bigPar_cons_cons, par_tr_unsync_iff hnot]
      constructor
      · rintro (⟨p', hp', rfl⟩ | ⟨r', hr', rfl⟩)
        · exact ⟨0, Nat.zero_lt_succ _, p', hp', rfl⟩
        · obtain ⟨j, hj, q', hq', rfl⟩ := ih.mp hr'
          refine ⟨j + 1, Nat.succ_lt_succ hj, q', hq', ?_⟩
          cases hset : (q :: ps').set j q' with
          | nil =>
            have := congrArg List.length hset
            simp only [List.length_set, List.length_cons, List.length_nil] at this
            omega
          | cons q0 qs0 =>
            simp only [List.set_cons_succ, hset, bigPar_cons_cons]
      · rintro ⟨i, hi, p', hp', rfl⟩
        cases i with
        | zero =>
          exact Or.inl ⟨p', hp', rfl⟩
        | succ j =>
          have hj : j < (q :: ps').length := Nat.lt_of_succ_lt_succ hi
          right
          refine ⟨bigPar L ((q :: ps').set j p'), ih.mpr ⟨j, hj, p', hp', rfl⟩, ?_⟩
          cases hset : (q :: ps').set j p' with
          | nil =>
            have := congrArg List.length hset
            simp only [List.length_set, List.length_cons, List.length_nil] at this
            omega
          | cons q0 qs0 =>
            simp only [List.set_cons_succ, hset, bigPar_cons_cons]

end Inversion

end Proc

end Papers.arxiv_2508_19452
