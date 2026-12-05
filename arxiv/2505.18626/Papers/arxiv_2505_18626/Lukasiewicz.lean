module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A note on Automatic Baire
   property", arXiv:2505.18626, https://arxiv.org/abs/2505.18626. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18626.Takeuti
public import CslibFrontier.Computability.Automata.DPDA.Basic

import Cslib.Computability.Languages.Language
import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Łukasiewicz Language `V_3` and Deterministic One-Counter Automata

This module formalizes the alphabets `{a, b}`, `{a, b, c}`, the Łukasiewicz language
`V_3 = a ∪ b · V_3^3`, its unary-stack `Cslib.Automata.DPDA` (`docaV3DPDA`), and the real-time
deterministic one-counter Büchi ω-automata recognizing `V_3 · {a, b}^ω`, `F_2`, and `F_1` from
Section 4 (`main.tex:359-415`) of Ludwig Staiger, *A note on Automatic Baire property*
(`arXiv:2505.18626`).

## Main definitions

* `Papers.arxiv_2505_18626.BinAlpha`, `TriAlpha`, `binToTri`: the alphabets `{a, b}` and
  `{a, b, c}` and the canonical embedding `{a, b} ↪ {a, b, c}`.
* `Papers.arxiv_2505_18626.Lukasiewicz3`, `lukasiewicz3`: the prefix-free Łukasiewicz language
  `V_3 = a ∪ b · V_3^3`.
* `Papers.arxiv_2505_18626.v3Counter`, `docaV3DPDA`: counter transition function and unary-stack
  `Cslib.Automata.DPDA` accepting `V_3` by empty storage.
* `Papers.arxiv_2505_18626.DeterministicOneCounterOmegaAutomaton`, `docaV3Omega`, `docaF2`,
  `docaF1`: real-time deterministic one-counter Büchi ω-automata for `V_3 · {a, b}^ω`, `F_2`, `F_1`.
* `Papers.arxiv_2505_18626.exampleClosedF2`, `exampleOpenF1`, `abOmega`.

## Main results

* `Papers.arxiv_2505_18626.lukasiewicz3_prefixFree`, `lukasiewicz3_eq_fixedPoint`,
  `lukasiewicz3_unique_fixedPoint`.
* `Papers.arxiv_2505_18626.docaV3DPDA_emptyStack_iff`.
* `Papers.arxiv_2505_18626.docaV3Omega_language`, `docaF2_language`, `docaF1_language`.
-/

public section

namespace Papers.arxiv_2505_18626

open Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Filter Set

/-! ### Alphabets `{a, b}` and `{a, b, c}` and the Łukasiewicz language `V_3` -/

/-- The two-letter alphabet `{a, b}` used in Section 4 (`main.tex:359`). -/
inductive BinAlpha : Type
  | a
  | b
  deriving DecidableEq

/-- `Fintype` instance for `BinAlpha`. -/
instance : Fintype BinAlpha where
  elems := {.a, .b}
  complete x := by cases x <;> simp

/-- `Nontrivial` instance for `BinAlpha`. -/
instance : Nontrivial BinAlpha := ⟨⟨.a, .b, by decide⟩⟩

/-- `|BinAlpha| = 2`. -/
@[simp]
theorem card_binAlpha : Fintype.card BinAlpha = 2 := by decide

/-- The three-letter alphabet `{a, b, c}` used in Section 4 (`main.tex:364`). -/
inductive TriAlpha : Type
  | a
  | b
  | c
  deriving DecidableEq

/-- `Fintype` instance for `TriAlpha`. -/
instance : Fintype TriAlpha where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

/-- `Nontrivial` instance for `TriAlpha`. -/
instance : Nontrivial TriAlpha := ⟨⟨.a, .b, by decide⟩⟩

/-- `|TriAlpha| = 3`. -/
@[simp]
theorem card_triAlpha : Fintype.card TriAlpha = 3 := by decide

/-- Canonical embedding `{a, b} ↪ {a, b, c}`. -/
def binToTri : BinAlpha → TriAlpha
  | .a => .a
  | .b => .b

/-- `binToTri .a = .a`. -/
@[simp]
theorem binToTri_a : binToTri .a = .a := by rfl

/-- `binToTri .b = .b`. -/
@[simp]
theorem binToTri_b : binToTri .b = .b := by rfl

/-- `binToTri` never takes the value `.c`. -/
theorem binToTri_ne_c (x : BinAlpha) : binToTri x ≠ TriAlpha.c := by
  cases x <;> decide

/-- `binToTri` is injective. -/
theorem binToTri_injective : Function.Injective binToTri := by
  intro x y h
  cases x <;> cases y <;> simp at h ⊢

/-- The Łukasiewicz language `V_3 ⊆ {a, b}*` defined inductively by `V_3 = a ∪ b · V_3^3`
(repaired from the missing exponent in `main.tex:360`; cf. `eq.V3` and Staiger 2005). -/
inductive Lukasiewicz3 : List BinAlpha → Prop
  | base : Lukasiewicz3 [.a]
  | step {u v w : List BinAlpha} :
      Lukasiewicz3 u → Lukasiewicz3 v → Lukasiewicz3 w →
      Lukasiewicz3 (.b :: (u ++ v ++ w))

/-- `V_3` as a `Language BinAlpha`. -/
def lukasiewicz3 : Language BinAlpha :=
  { w : List BinAlpha | Lukasiewicz3 w }

/-- Membership in `lukasiewicz3`. -/
theorem mem_lukasiewicz3_iff {w : List BinAlpha} :
    w ∈ lukasiewicz3 ↔ Lukasiewicz3 w :=
  Iff.rfl

/-- Every word in `V_3` is nonempty. -/
theorem Lukasiewicz3.ne_nil {w : List BinAlpha} (hw : Lukasiewicz3 w) : w ≠ [] := by
  cases hw <;> simp

/-- Unique decomposition / prefix-freeness property of `V_3`: if `u, v ∈ V_3` and `u ++ r = v ++ s`,
then `u = v` and `r = s`. -/
theorem Lukasiewicz3.append_eq_append {u v r s : List BinAlpha}
    (hu : Lukasiewicz3 u) (hv : Lukasiewicz3 v) (heq : u ++ r = v ++ s) :
    u = v ∧ r = s := by
  induction hu generalizing v r s with
  | base =>
    cases hv with
    | base =>
      simp only [List.singleton_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, heq⟩
    | step => simp at heq
  | step hu₁ hu₂ hu₃ ih₁ ih₂ ih₃ =>
    cases hv with
    | base => simp at heq
    | step hv₁ hv₂ hv₃ =>
      simp only [List.cons_append, List.cons.injEq, true_and, List.append_assoc] at heq
      obtain ⟨rfl, h1⟩ := ih₁ hv₁ heq
      obtain ⟨rfl, h2⟩ := ih₂ hv₂ h1
      obtain ⟨rfl, h3⟩ := ih₃ hv₃ h2
      exact ⟨rfl, h3⟩

/-- `V_3` is prefix-free (`main.tex:367`). -/
theorem lukasiewicz3_prefixFree : IsPrefixFree lukasiewicz3 := by
  rw [isPrefixFree_iff]
  intro u hu v hv ⟨t, ht⟩
  have h := Lukasiewicz3.append_eq_append (mem_lukasiewicz3_iff.mp hu)
    (mem_lukasiewicz3_iff.mp hv) (ht.trans (List.append_nil v).symm)
  exact h.1

/-- `V_3` satisfies the Łukasiewicz fixed-point equation `V_3 = {a} + {b} * V_3^3`. -/
theorem lukasiewicz3_eq_fixedPoint :
    lukasiewicz3 =
      ({[.a]} : Language BinAlpha) +
        ({[.b]} : Language BinAlpha) * lukasiewicz3 * lukasiewicz3 * lukasiewicz3 := by
  ext w
  rw [mem_lukasiewicz3_iff, Language.mem_add]
  simp only [Language.mem_mul, Language.mem_singleton, mem_lukasiewicz3_iff]
  constructor
  · intro hw
    cases hw with
    | base => exact Or.inl rfl
    | @step u₁ u₂ u₃ h₁ h₂ h₃ =>
      right
      refine ⟨[.b] ++ u₁ ++ u₂, ⟨[.b] ++ u₁, ⟨[.b], rfl, u₁, h₁, rfl⟩, u₂, h₂, rfl⟩,
        u₃, h₃, ?_⟩
      simp [List.append_assoc]
  · rintro (rfl | ⟨_, ⟨_, ⟨_, rfl, u₁, h₁, rfl⟩, u₂, h₂, rfl⟩, u₃, h₃, rfl⟩)
    · exact Lukasiewicz3.base
    · simpa [List.append_assoc] using Lukasiewicz3.step h₁ h₂ h₃

/-- `V_3` is the unique language satisfying `L = {a} + {b} * L^3`. -/
theorem lukasiewicz3_unique_fixedPoint {L : Language BinAlpha}
    (hL : L = ({[.a]} : Language BinAlpha) +
      ({[.b]} : Language BinAlpha) * L * L * L) : L = lukasiewicz3 := by
  ext w
  suffices ∀ n (w : List BinAlpha), w.length ≤ n → (w ∈ L ↔ w ∈ lukasiewicz3) from
    this w.length w le_rfl
  intro n
  induction n with
  | zero =>
    intro w hlen
    have rfl_nil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst rfl_nil
    constructor
    · intro h
      rw [hL] at h
      simp only [Language.mem_add, Language.mem_mul, Language.mem_singleton] at h
      rcases h with h1 | ⟨_, ⟨_, ⟨_, rfl, _, _, rfl⟩, _, _, rfl⟩, _, _, hEq⟩
      · simp at h1
      · simp at hEq
    · intro h
      exact (Lukasiewicz3.ne_nil (mem_lukasiewicz3_iff.mp h) rfl).elim
  | succ n ih =>
    intro w hlen
    rw [hL, lukasiewicz3_eq_fixedPoint]
    simp only [Language.mem_add, Language.mem_mul, Language.mem_singleton]
    constructor
    · rintro (rfl | ⟨_, ⟨_, ⟨_, rfl, u₁, h₁, rfl⟩, u₂, h₂, rfl⟩, u₃, h₃, rfl⟩)
      · exact Or.inl rfl
      · right
        simp only [List.length_append, List.length_singleton] at hlen
        refine ⟨[.b] ++ u₁ ++ u₂,
          ⟨[.b] ++ u₁, ⟨[.b], rfl, u₁, (ih u₁ (by omega)).mp h₁, rfl⟩,
            u₂, (ih u₂ (by omega)).mp h₂, rfl⟩,
          u₃, (ih u₃ (by omega)).mp h₃, rfl⟩
    · rintro (rfl | ⟨_, ⟨_, ⟨_, rfl, u₁, h₁, rfl⟩, u₂, h₂, rfl⟩, u₃, h₃, rfl⟩)
      · exact Or.inl rfl
      · right
        simp only [List.length_append, List.length_singleton] at hlen
        refine ⟨[.b] ++ u₁ ++ u₂,
          ⟨[.b] ++ u₁, ⟨[.b], rfl, u₁, (ih u₁ (by omega)).mpr h₁, rfl⟩,
            u₂, (ih u₂ (by omega)).mpr h₂, rfl⟩,
          u₃, (ih u₃ (by omega)).mpr h₃, rfl⟩

/-! ### Deterministic one-counter automata for `V_3`, `V_3 · {a,b}^ω`, `F_2`, and `F_1` -/

/-- Counter transition function for `V_3` (returns `none` after reaching `0` with unread input). -/
def v3Counter : ℕ → List BinAlpha → Option ℕ
  | n, [] => some n
  | 0, _ :: _ => none
  | k + 1, .a :: rest => v3Counter k rest
  | k + 1, .b :: rest => v3Counter (k + 3) rest

/-- `v3Counter` on the empty word returns the current counter. -/
@[simp]
theorem v3Counter_nil (n : ℕ) : v3Counter n [] = some n := by rfl

/-- `v3Counter` from counter `0` on a nonempty word returns `none`. -/
@[simp]
theorem v3Counter_zero_cons (x : BinAlpha) (rest : List BinAlpha) :
    v3Counter 0 (x :: rest) = none := by rfl

/-- `v3Counter` on `.a :: rest` from a positive counter decrements by `1`. -/
@[simp]
theorem v3Counter_succ_a (k : ℕ) (rest : List BinAlpha) :
    v3Counter (k + 1) (.a :: rest) = v3Counter k rest := by rfl

/-- `v3Counter` on `.b :: rest` from a positive counter adds `2`. -/
@[simp]
theorem v3Counter_succ_b (k : ℕ) (rest : List BinAlpha) :
    v3Counter (k + 1) (.b :: rest) = v3Counter (k + 3) rest := by rfl

/-- Appending one symbol to a word with positive counter updates `v3Counter` in one step. -/
theorem v3Counter_append_singleton {k₀ m : ℕ} {w : List BinAlpha} (x : BinAlpha)
    (hw : v3Counter k₀ w = some (m + 1)) :
    v3Counter k₀ (w ++ [x]) = some (match x with | .a => m | .b => m + 3) := by
  induction w generalizing k₀ with
  | nil =>
    have hk : k₀ = m + 1 := Option.some.inj hw
    subst hk
    cases x <;> rfl
  | cons y rest ihy =>
    cases k₀ with
    | zero => simp at hw
    | succ k' =>
      cases y with
      | a => exact ihy hw
      | b => exact ihy hw

/-- Reading a word `u ∈ V_3` from counter `k + 1` decrements the counter by `1`. -/
theorem v3Counter_append_of_lukasiewicz3 {u : List BinAlpha} (hu : Lukasiewicz3 u) :
    ∀ (k : ℕ) (rest : List BinAlpha), v3Counter (k + 1) (u ++ rest) = v3Counter k rest := by
  induction hu with
  | base =>
    intro k rest
    rfl
  | step hu₁ hu₂ hu₃ ih₁ ih₂ ih₃ =>
    intro k rest
    simp only [List.cons_append, List.append_assoc, v3Counter_succ_b]
    rw [ih₁ (k + 2), ih₂ (k + 1), ih₃ k]

/-- Characterization of `v3Counter k w = some 0`: `w` is a concatenation of `k` words in `V_3`. -/
private lemma v3Counter_eq_some_zero_iff :
    ∀ (n : ℕ) (w : List BinAlpha), w.length ≤ n → ∀ (k : ℕ),
      v3Counter k w = some 0 ↔
        ∃ us : List (List BinAlpha),
          us.length = k ∧ (∀ u ∈ us, Lukasiewicz3 u) ∧ us.flatten = w := by
  intro n
  induction n with
  | zero =>
    intro w hlen k
    have rfl_nil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst rfl_nil
    constructor
    · intro h
      have hk : k = 0 := by simpa using h
      subst hk
      exact ⟨[], rfl, by simp, rfl⟩
    · rintro ⟨us, rfl, hus, hflat⟩
      cases us with
      | nil => rfl
      | cons u rest =>
        simp only [List.flatten_cons, List.append_eq_nil_iff] at hflat
        exact (Lukasiewicz3.ne_nil (hus u (List.mem_cons_self ..)) hflat.1).elim
  | succ n ih =>
    intro w hlen k
    constructor
    · intro h
      cases w with
      | nil =>
        have hk : k = 0 := by simpa using h
        subst hk
        exact ⟨[], rfl, by simp, rfl⟩
      | cons x rest =>
        cases k with
        | zero => simp at h
        | succ k' =>
          cases x with
          | a =>
            have hrest : v3Counter k' rest = some 0 := h
            obtain ⟨us, hus_len, hus_v3, hus_flat⟩ :=
              (ih rest (by simpa using hlen) k').mp hrest
            refine ⟨[.a] :: us, by simp [hus_len], ?_, by simp [hus_flat]⟩
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact Lukasiewicz3.base
            · exact hus_v3 u hu'
          | b =>
            have hrest : v3Counter (k' + 3) rest = some 0 := h
            obtain ⟨us, hus_len, hus_v3, hus_flat⟩ :=
              (ih rest (by simpa using hlen) (k' + 3)).mp hrest
            rcases us with _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, us'⟩⟩⟩
            · simp at hus_len
            · simp at hus_len
            · simp at hus_len
            · refine ⟨(.b :: (u₁ ++ u₂ ++ u₃)) :: us', ?_, ?_, ?_⟩
              · simp at hus_len ⊢; omega
              · intro u hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact Lukasiewicz3.step (hus_v3 u₁ (by simp)) (hus_v3 u₂ (by simp))
                    (hus_v3 u₃ (by simp))
                · exact hus_v3 u (by simp [hu'])
              · simp [← hus_flat, List.append_assoc]
    · rintro ⟨us, rfl, hus, rfl⟩
      clear hlen ih
      induction us with
      | nil => rfl
      | cons u rest ihu =>
        simp only [List.length_cons, List.flatten_cons]
        rw [v3Counter_append_of_lukasiewicz3 (hus u (List.mem_cons_self ..))]
        exact ihu (fun v hv ↦ hus v (List.mem_cons_of_mem u hv))

/-- `v3Counter 1 w = some 0` iff `w ∈ V_3`. -/
theorem v3Counter_one_eq_some_zero_iff (w : List BinAlpha) :
    v3Counter 1 w = some 0 ↔ w ∈ lukasiewicz3 := by
  rw [v3Counter_eq_some_zero_iff w.length w le_rfl 1, mem_lukasiewicz3_iff]
  constructor
  · rintro ⟨us, hlen, hus, rfl⟩
    rcases us with _ | ⟨u, _ | ⟨_, _⟩⟩
    · simp at hlen
    · simpa using hus u (List.mem_cons_self ..)
    · simp at hlen
  · intro hw
    exact ⟨[w], rfl, by simpa using hw, by simp⟩

/-- Unary-stack `Cslib.Automata.DPDA` (deterministic one-counter automaton using empty-storage
acceptance) recognizing `V_3` (`main.tex:360-362`). -/
def docaV3DPDA : Cslib.Automata.DPDA Unit BinAlpha Unit where
  start := ()
  bottom := ()
  accept := {()}
  transition
    | (), (), some .a => some ⟨(), []⟩
    | (), (), some .b => some ⟨(), [(), (), ()]⟩
    | (), (), none => none
  epsilon_exclusive := by intro q γ sym h; simp at h

/-- Empty-storage acceptance of `docaV3DPDA` recognizes `V_3` exactly. -/
theorem docaV3DPDA_emptyStack_iff (w : List BinAlpha) :
    Relation.ReflTransGen docaV3DPDA.Step (docaV3DPDA.initial w) ⟨(), [], []⟩ ↔
      w ∈ lukasiewicz3 := by
  have hnil_iff : ∀ k : ℕ,
      Relation.ReflTransGen docaV3DPDA.Step ⟨(), [], List.replicate k ()⟩ ⟨(), [], []⟩ ↔
        v3Counter k [] = some 0 := by
    intro k
    cases k with
    | zero =>
      simp [Relation.ReflTransGen.refl]
    | succ k' =>
      simp only [v3Counter_nil, Option.some.injEq, Nat.succ_ne_zero, iff_false]
      intro h
      cases h using Relation.ReflTransGen.head_induction_on with
      | head hstep _ =>
        simp [DPDA.Step, DPDA.step?, docaV3DPDA, List.replicate_succ] at hstep
  have hgen : ∀ (n : ℕ) (w : List BinAlpha), w.length ≤ n → ∀ (k : ℕ),
      Relation.ReflTransGen docaV3DPDA.Step ⟨(), w, List.replicate k ()⟩ ⟨(), [], []⟩ ↔
        v3Counter k w = some 0 := by
    intro n
    induction n with
    | zero =>
      intro w hlen k
      have rfl_nil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst rfl_nil
      exact hnil_iff k
    | succ n ih =>
      intro w hlen k
      cases w with
      | nil => exact hnil_iff k
      | cons x rest =>
        cases k with
        | zero =>
          simp only [v3Counter_zero_cons, reduceCtorEq, iff_false]
          intro h
          cases h using Relation.ReflTransGen.head_induction_on with
          | head hstep _ => simp [DPDA.Step, DPDA.step?] at hstep
        | succ k' =>
          cases x with
          | a =>
            have hstep1 : docaV3DPDA.Step ⟨(), .a :: rest, List.replicate (k' + 1) ()⟩
                ⟨(), rest, List.replicate k' ()⟩ := by
              simp [DPDA.Step, DPDA.step?, docaV3DPDA, List.replicate_succ]
            constructor
            · intro h
              cases h using Relation.ReflTransGen.head_induction_on with
              | head hstep htail =>
                have heq := DPDA.step_deterministic hstep hstep1
                subst heq
                exact (ih rest (by simpa using hlen) k').mp htail
            · intro h
              exact Relation.ReflTransGen.head hstep1 ((ih rest (by simpa using hlen) k').mpr h)
          | b =>
            have hstep1 : docaV3DPDA.Step ⟨(), .b :: rest, List.replicate (k' + 1) ()⟩
                ⟨(), rest, List.replicate (k' + 3) ()⟩ := by
              simp [DPDA.Step, DPDA.step?, docaV3DPDA, List.replicate_succ]
            constructor
            · intro h
              cases h using Relation.ReflTransGen.head_induction_on with
              | head hstep htail =>
                have heq := DPDA.step_deterministic hstep hstep1
                subst heq
                exact (ih rest (by simpa using hlen) (k' + 3)).mp htail
            · intro h
              exact Relation.ReflTransGen.head hstep1
                ((ih rest (by simpa using hlen) (k' + 3)).mpr h)
  rw [← v3Counter_one_eq_some_zero_iff]
  exact hgen w.length w le_rfl 1

/-- Counter update operations of a deterministic one-counter automaton. -/
inductive CounterOp : Type
  | dec
  | nop
  | add (k : ℕ)
  deriving DecidableEq

/-- Apply a counter operation to a natural-number counter value. -/
def CounterOp.apply : CounterOp → ℕ → ℕ
  | .dec, c => c - 1
  | .nop, c => c
  | .add k, c => c + k

/-- A real-time deterministic one-counter Büchi ω-automaton (`tcs/EH93`, `handbook/St97`). -/
structure DeterministicOneCounterOmegaAutomaton (State Symbol : Type*) where
  /-- Initial control state. -/
  start : State
  /-- Initial counter value. -/
  initCounter : ℕ
  /-- Transition function depending on `(state, counter == 0, symbol)`. -/
  transition : State → Bool → Symbol → State × CounterOp
  /-- Zero-counter safety: never decrement when the counter is zero. -/
  zero_safe : ∀ q sym, (transition q true sym).2 ≠ CounterOp.dec
  /-- Büchi accepting control states (visited infinitely often). -/
  accept : Set State

namespace DeterministicOneCounterOmegaAutomaton

/-- Configuration `(state, counter)` reached after reading `n` symbols of `ξ`. -/
def runConfig {State Symbol : Type*}
    (M : DeterministicOneCounterOmegaAutomaton State Symbol) (ξ : ωSequence Symbol) :
    ℕ → State × ℕ
  | 0 => (M.start, M.initCounter)
  | n + 1 =>
    let cfg := M.runConfig ξ n
    let step := M.transition cfg.1 (cfg.2 == 0) (ξ n)
    (step.1, step.2.apply cfg.2)

/-- Büchi acceptance condition for a deterministic one-counter ω-automaton. -/
def Accepts {State Symbol : Type*}
    (M : DeterministicOneCounterOmegaAutomaton State Symbol) (ξ : ωSequence Symbol) : Prop :=
  ∃ᶠ n in atTop, (M.runConfig ξ n).1 ∈ M.accept

/-- The ω-language accepted by a deterministic one-counter ω-automaton. -/
def omegaLanguage {State Symbol : Type*}
    (M : DeterministicOneCounterOmegaAutomaton State Symbol) : ωLanguage Symbol :=
  ωLanguage.ofSet { ξ : ωSequence Symbol | M.Accepts ξ }

end DeterministicOneCounterOmegaAutomaton

/-- Two-state deterministic one-counter ω-automaton recognizing `V_3 · {a, b}^ω`
(`main.tex:363`). -/
def docaV3Omega : DeterministicOneCounterOmegaAutomaton Bool BinAlpha where
  start := false
  initCounter := 1
  transition
    | false, false, .a => (false, .dec)
    | false, false, .b => (false, .add 2)
    | false, true, _ => (true, .nop)
    | true, _, _ => (true, .nop)
  zero_safe := by intro q sym; cases q <;> cases sym <;> simp
  accept := {true}

/-- Two-state deterministic one-counter ω-automaton recognizing
`F_2 = {a, b}^ω \ V_3 · {a, b}^ω` (`main.tex:363-364, 403-407`). -/
def docaF2 : DeterministicOneCounterOmegaAutomaton Bool BinAlpha where
  start := false
  initCounter := 1
  transition := docaV3Omega.transition
  zero_safe := docaV3Omega.zero_safe
  accept := {false}

/-- Three-state deterministic one-counter ω-automaton recognizing
`F_1 = V_3 · c · {a, b, c}^ω` (`main.tex:364-365, 380-385`). -/
def docaF1 : DeterministicOneCounterOmegaAutomaton (Fin 3) TriAlpha where
  start := 0
  initCounter := 1
  transition
    | 0, false, .a => (0, .dec)
    | 0, false, .b => (0, .add 2)
    | 0, false, .c => (2, .nop)
    | 0, true, .c => (1, .nop)
    | 0, true, .a => (2, .nop)
    | 0, true, .b => (2, .nop)
    | 1, _, _ => (1, .nop)
    | 2, _, _ => (2, .nop)
  zero_safe := by intro q sym; fin_cases q <;> cases sym <;> simp
  accept := {1}

/-- Relating `v3Counter` to `docaV3Omega.runConfig` while the counter has not previously hit
zero. -/
private lemma docaV3Omega_runConfig_eq_counter (ξ : ωSequence BinAlpha) :
    ∀ n, (∀ m < n, v3Counter 1 (ξ.take m) ≠ some 0) →
      ∃ c, v3Counter 1 (ξ.take n) = some c ∧ docaV3Omega.runConfig ξ n = (false, c) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨1, rfl, rfl⟩
  | succ n ih =>
    intro hne
    obtain ⟨c, hvc, hcfg⟩ := ih (fun m hm ↦ hne m (Nat.lt_succ_of_lt hm))
    have hc_ne : c ≠ 0 := fun h0 ↦ hne n (Nat.lt_succ_self n) (h0 ▸ hvc)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc_ne
    rw [ωSequence.take_succ']
    cases hx : ξ n with
    | a =>
      refine ⟨k, v3Counter_append_singleton .a hvc, ?_⟩
      rw [DeterministicOneCounterOmegaAutomaton.runConfig, hcfg, hx]
      simp [docaV3Omega, CounterOp.apply]
    | b =>
      refine ⟨k + 3, v3Counter_append_singleton .b hvc, ?_⟩
      rw [DeterministicOneCounterOmegaAutomaton.runConfig, hcfg, hx]
      simp [docaV3Omega, CounterOp.apply]

/-- Once `docaV3Omega` enters state `true`, it remains in state `true` forever. -/
private lemma docaV3Omega_stay_true (ξ : ωSequence BinAlpha) {n : ℕ}
    (hn : (docaV3Omega.runConfig ξ n).1 = true) :
    ∀ k, (docaV3Omega.runConfig ξ (n + k)).1 = true := by
  intro k
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [← Nat.add_assoc, DeterministicOneCounterOmegaAutomaton.runConfig]
    change (docaV3Omega.transition (docaV3Omega.runConfig ξ (n + k)).1 _ _).1 = true
    rw [ih]
    rfl

/-- `docaV3Omega` accepts `V_3 · {a, b}^ω` (`main.tex:363`). -/
theorem docaV3Omega_language :
    docaV3Omega.omegaLanguage = lukasiewicz3 * (⊤ : ωLanguage BinAlpha) := by
  apply ωLanguage.mem_ext
  intro ξ
  rw [ωLanguage.mem_hmul]
  change (∃ᶠ n in atTop, (docaV3Omega.runConfig ξ n).1 ∈ ({true} : Set Bool)) ↔ _
  simp only [mem_singleton_iff, ωLanguage.mem_top, true_and]
  constructor
  · intro hinf
    by_contra hnot
    have hall : ∀ m, v3Counter 1 (ξ.take m) ≠ some 0 := by
      intro m hm
      have hw : ξ.take m ∈ lukasiewicz3 := (v3Counter_one_eq_some_zero_iff _).mp hm
      exact hnot ⟨ξ.take m, hw, ξ.drop m, ωSequence.append_take_drop m ξ⟩
    obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hinf 0
    obtain ⟨c, -, hcfg⟩ := docaV3Omega_runConfig_eq_counter ξ n (fun m _ ↦ hall m)
    rw [hcfg] at hn
    simp at hn
  · rintro ⟨w, hw, η, rfl⟩
    have hex : ∃ n, v3Counter 1 ((w ++ω η).take n) = some 0 := by
      refine ⟨w.length, ?_⟩
      have htake : (w ++ω η).take w.length = w := by
        simpa using ωSequence.take_append_of_le_length w.length w η le_rfl
      rw [htake]
      exact (v3Counter_one_eq_some_zero_iff w).mpr hw
    classical
    let n₀ := Nat.find hex
    have hn₀ : v3Counter 1 ((w ++ω η).take n₀) = some 0 := Nat.find_spec hex
    have hmin : ∀ m < n₀, v3Counter 1 ((w ++ω η).take m) ≠ some 0 := fun m hm ↦ Nat.find_min hex hm
    obtain ⟨c, hvc, hcfg⟩ := docaV3Omega_runConfig_eq_counter (w ++ω η) n₀ hmin
    have hc0 : c = 0 := Option.some.inj (hvc.symm.trans hn₀)
    subst hc0
    have htrue : (docaV3Omega.runConfig (w ++ω η) (n₀ + 1)).1 = true := by
      rw [DeterministicOneCounterOmegaAutomaton.runConfig, hcfg]
      simp [docaV3Omega]
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨n₀ + 1 + N, by omega, ?_⟩
    exact docaV3Omega_stay_true (w ++ω η) htrue N

/-- The closed ω-language `F_2 := {a, b}^ω \ V_3 · {a, b}^ω` of Example 2 (`ex.closed`). -/
def exampleClosedF2 : ωLanguage BinAlpha :=
  (lukasiewicz3 * (⊤ : ωLanguage BinAlpha))ᶜ

/-- Definitional equation for `exampleClosedF2`. -/
theorem exampleClosedF2_eq :
    exampleClosedF2 = (lukasiewicz3 * (⊤ : ωLanguage BinAlpha))ᶜ := by rfl

/-- `docaF2` accepts `F_2 = {a, b}^ω \ V_3 · {a, b}^ω` (`main.tex:363-364`). -/
theorem docaF2_language : docaF2.omegaLanguage = exampleClosedF2 := by
  apply ωLanguage.mem_ext
  intro ξ
  have hv3 := congrArg (fun L : ωLanguage BinAlpha ↦ ξ ∈ L) docaV3Omega_language
  rw [exampleClosedF2_eq, ωLanguage.mem_compl, ← iff_of_eq hv3]
  have hrun_eq : ∀ n, docaF2.runConfig ξ n = docaV3Omega.runConfig ξ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [DeterministicOneCounterOmegaAutomaton.runConfig,
        DeterministicOneCounterOmegaAutomaton.runConfig, ih]
      rfl
  change (∃ᶠ n in atTop, (docaF2.runConfig ξ n).1 ∈ ({false} : Set Bool)) ↔
    ¬ ∃ᶠ n in atTop, (docaV3Omega.runConfig ξ n).1 ∈ ({true} : Set Bool)
  simp only [hrun_eq, mem_singleton_iff]
  constructor
  · intro hinfF hinfT
    obtain ⟨n, -, hn⟩ := Filter.frequently_atTop.mp hinfT 0
    obtain ⟨m, hmn, hm⟩ := Filter.frequently_atTop.mp hinfF n
    have hstay := docaV3Omega_stay_true ξ hn (m - n)
    rw [Nat.add_sub_of_le hmn] at hstay
    rw [hstay] at hm
    simp at hm
  · intro hnotT
    rw [Filter.frequently_atTop] at hnotT ⊢
    push Not at hnotT
    obtain ⟨N, hN⟩ := hnotT
    intro M
    refine ⟨max N M, le_max_right _ _, ?_⟩
    cases h : (docaV3Omega.runConfig ξ (max N M)).1
    · rfl
    · exact (hN (max N M) (le_max_left _ _) h).elim

/-- The open ω-language `F_1 := V_3 · c · {a, b, c}^ω` of Example 1 (`ex.open`). -/
def exampleOpenF1 : ωLanguage TriAlpha :=
  ((lukasiewicz3.map binToTri) * ({[TriAlpha.c]} : Language TriAlpha)) * (⊤ : ωLanguage TriAlpha)

/-- Definitional equation for `exampleOpenF1`. -/
theorem exampleOpenF1_eq :
    exampleOpenF1 =
      ((lukasiewicz3.map binToTri) * ({[TriAlpha.c]} : Language TriAlpha)) *
        (⊤ : ωLanguage TriAlpha) := by rfl

/-- The closed set `{a, b}^ω ⊆ {a, b, c}^ω` of ω-words avoiding the letter `c`. -/
def abOmega : ωLanguage TriAlpha :=
  ωLanguage.ofSet { ξ : ωSequence TriAlpha | ∀ n, ξ n ≠ TriAlpha.c }

/-- Membership in `abOmega`. -/
theorem mem_abOmega_iff {ξ : ωSequence TriAlpha} :
    ξ ∈ abOmega ↔ ∀ n, ξ n ≠ TriAlpha.c :=
  Iff.rfl

/-- `docaF1` accepts `F_1 = V_3 · c · {a, b, c}^ω` (`main.tex:364-365, 380-385`). -/
theorem docaF1_language : docaF1.omegaLanguage = exampleOpenF1 := by
  have hstay1 : ∀ (ξ : ωSequence TriAlpha) {n : ℕ}, (docaF1.runConfig ξ n).1 = 1 →
      ∀ k, (docaF1.runConfig ξ (n + k)).1 = 1 := by
    intro ξ n hn k
    induction k with
    | zero => exact hn
    | succ k ih =>
      rw [← Nat.add_assoc, DeterministicOneCounterOmegaAutomaton.runConfig]
      change (docaF1.transition (docaF1.runConfig ξ (n + k)).1 _ _).1 = 1
      rw [ih]
      rfl
  have hstay2 : ∀ (ξ : ωSequence TriAlpha) {n : ℕ}, (docaF1.runConfig ξ n).1 = 2 →
      ∀ k, (docaF1.runConfig ξ (n + k)).1 = 2 := by
    intro ξ n hn k
    induction k with
    | zero => exact hn
    | succ k ih =>
      rw [← Nat.add_assoc, DeterministicOneCounterOmegaAutomaton.runConfig]
      change (docaF1.transition (docaF1.runConfig ξ (n + k)).1 _ _).1 = 2
      rw [ih]
      rfl
  have hprefix_track : ∀ (ξ : ωSequence TriAlpha) (n : ℕ) (w : List BinAlpha),
      w.map binToTri = ξ.take n →
      (∀ m < n, v3Counter 1 (w.take m) ≠ some 0) →
      ∃ c, v3Counter 1 w = some c ∧ docaF1.runConfig ξ n = (0, c) := by
    intro ξ n
    induction n with
    | zero =>
      intro w hw _
      have hw0 : w = [] := by
        have := congrArg List.length hw
        simpa using this
      subst hw0
      exact ⟨1, rfl, rfl⟩
    | succ n ih =>
      intro w hw hmin
      have hwlen : w.length = n + 1 := by
        have := congrArg List.length hw
        simpa using this
      let w0 := w.take n
      let x := w[n]'(by omega)
      have hw_split : w = w0 ++ [x] := by
        apply List.ext_getElem
        · simp [w0, hwlen]
        · intro i hi1 hi2
          by_cases hi : i < n
          · rw [List.getElem_append_left (by simp [w0, hwlen]; omega)]
            simp [w0]
          · have hin : i = n := by omega
            subst hin
            rw [List.getElem_append_right (by simp [w0, hwlen])]
            simp [w0, hwlen, x]
      have hw0_map : w0.map binToTri = ξ.take n := by
        rw [hw_split, List.map_append, List.map_singleton, ωSequence.take_succ'] at hw
        exact List.append_inj_left' hw rfl
      have hxn : binToTri x = ξ n := by
        rw [hw_split, List.map_append, List.map_singleton, ωSequence.take_succ'] at hw
        have := List.append_inj_right' hw rfl
        simpa using this
      have hmin0 : ∀ m < n, v3Counter 1 (w0.take m) ≠ some 0 := by
        intro m hm
        have htake_eq : w0.take m = w.take m := by
          simp [w0, List.take_take, Nat.min_eq_left (le_of_lt hm)]
        rw [htake_eq]
        exact hmin m (Nat.lt_succ_of_lt hm)
      obtain ⟨c, hvc, hcfg⟩ := ih w0 hw0_map hmin0
      have hc_ne : c ≠ 0 := by
        intro h0
        have htake_n : w.take n = w0 := rfl
        exact hmin n (Nat.lt_succ_self n) (htake_n.symm ▸ h0 ▸ hvc)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc_ne
      rw [hw_split]
      cases hx : x with
      | a =>
        rw [hx] at hxn
        refine ⟨k, v3Counter_append_singleton .a hvc, ?_⟩
        rw [DeterministicOneCounterOmegaAutomaton.runConfig, hcfg, ← hxn, binToTri_a]
        simp [docaF1, CounterOp.apply]
      | b =>
        rw [hx] at hxn
        refine ⟨k + 3, v3Counter_append_singleton .b hvc, ?_⟩
        rw [DeterministicOneCounterOmegaAutomaton.runConfig, hcfg, ← hxn, binToTri_b]
        simp [docaF1, CounterOp.apply]
  apply ωLanguage.mem_ext
  intro ξ
  rw [exampleOpenF1_eq, ωLanguage.mem_hmul]
  change (∃ᶠ n in atTop, (docaF1.runConfig ξ n).1 ∈ ({1} : Set (Fin 3))) ↔ _
  simp only [mem_singleton_iff, ωLanguage.mem_top, true_and, Language.mem_mul,
    Language.mem_singleton]
  constructor
  · intro hinf
    obtain ⟨N, -, hN⟩ := Filter.frequently_atTop.mp hinf 0
    have hex1 : ∃ n, (docaF1.runConfig ξ n).1 = 1 := ⟨N, hN⟩
    classical
    have hn₁ : (docaF1.runConfig ξ (Nat.find hex1)).1 = 1 := Nat.find_spec hex1
    have hmin1 : ∀ m < Nat.find hex1, (docaF1.runConfig ξ m).1 ≠ 1 :=
      fun m hm ↦ Nat.find_min hex1 hm
    generalize Nat.find hex1 = n₁ at hn₁ hmin1
    have hn₁_pos : 0 < n₁ := by
      by_contra h0
      have heq0 : n₁ = 0 := by omega
      rw [heq0] at hn₁
      simp [DeterministicOneCounterOmegaAutomaton.runConfig, docaF1] at hn₁
    obtain ⟨n₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn₁_pos)
    have hprev : docaF1.runConfig ξ n₀ = (0, 0) ∧ ξ n₀ = .c := by
      have hne1 : (docaF1.runConfig ξ n₀).1 ≠ 1 := hmin1 n₀ (Nat.lt_succ_self n₀)
      have hstep := hn₁
      rw [DeterministicOneCounterOmegaAutomaton.runConfig] at hstep
      rcases hcfg : docaF1.runConfig ξ n₀ with ⟨q, c⟩
      rw [hcfg] at hstep hne1
      fin_cases q
      · cases hc : (c == 0)
        · cases hx : ξ n₀ <;> simp [docaF1, hc, hx] at hstep
        · have hc0 : c = 0 := beq_iff_eq.mp hc
          cases hx : ξ n₀ <;> simp [docaF1, hc, hx] at hstep
          exact ⟨by simp [hc0], rfl⟩
      · exact (hne1 rfl).elim
      · cases hc : (c == 0) <;> cases hx : ξ n₀ <;> simp [docaF1, hc, hx] at hstep
    have hprev0 : ∀ m ≤ n₀, (docaF1.runConfig ξ m).1 = 0 := by
      intro m hm
      rcases hq : (docaF1.runConfig ξ m).1 with ⟨val, hval⟩
      match val, hval with
      | 0, _ => rfl
      | 1, _ =>
        exact (hmin1 m (Nat.lt_succ_of_le hm) (Fin.ext (by simpa using congrArg Fin.val hq))).elim
      | 2, _ =>
        have h2 := hstay2 ξ (Fin.ext (by simpa using congrArg Fin.val hq)) (n₀ - m)
        rw [Nat.add_sub_of_le hm, hprev.1] at h2
        simp at h2
    have hno_c : ∀ m < n₀, ξ m ≠ .c ∧ (docaF1.runConfig ξ m).2 ≠ 0 := by
      intro m hm
      have hm0 : (docaF1.runConfig ξ m).1 = 0 := hprev0 m (le_of_lt hm)
      have hm1 : (docaF1.runConfig ξ (m + 1)).1 = 0 := hprev0 (m + 1) hm
      rw [DeterministicOneCounterOmegaAutomaton.runConfig] at hm1
      rw [hm0] at hm1
      cases hc : ((docaF1.runConfig ξ m).2 == 0)
      · have hcne : (docaF1.runConfig ξ m).2 ≠ 0 := by simpa using hc
        cases hx : ξ m <;> (rw [hc, hx] at hm1; simp [docaF1] at hm1)
        · exact ⟨by decide, hcne⟩
        · exact ⟨by decide, hcne⟩
      · cases hx : ξ m <;> (rw [hc, hx] at hm1; simp [docaF1] at hm1)
    let toBin : TriAlpha → BinAlpha
      | .a => .a
      | .b => .b
      | .c => .a
    let w : List BinAlpha := (ξ.take n₀).map toBin
    have hw_map : w.map binToTri = ξ.take n₀ := by
      apply List.ext_getElem
      · simp [w]
      · intro i hi1 hi2
        have hilt : i < n₀ := by simpa using hi2
        simp only [w, List.getElem_map, ωSequence.take_get]
        cases hx : ξ i
        · rfl
        · rfl
        · exact ((hno_c i hilt).1 hx).elim
    have hmin_v3 : ∀ m < n₀, v3Counter 1 (w.take m) ≠ some 0 := by
      intro m hm hv0
      have hexm : ∃ k ≤ m, v3Counter 1 (w.take k) = some 0 := ⟨m, le_rfl, hv0⟩
      let k₀ := Nat.find hexm
      have hk₀_le : k₀ ≤ m := (Nat.find_spec hexm).1
      have hk₀_v : v3Counter 1 (w.take k₀) = some 0 := (Nat.find_spec hexm).2
      have hk₀_min : ∀ j < k₀, v3Counter 1 ((w.take k₀).take j) ≠ some 0 := by
        intro j hj
        rw [List.take_take, Nat.min_eq_left (le_of_lt hj)]
        intro hj0
        exact Nat.find_min hexm hj ⟨le_trans (le_of_lt hj) hk₀_le, hj0⟩
      have hk₀_map : (w.take k₀).map binToTri = ξ.take k₀ := by
        rw [List.map_take, hw_map, ωSequence.take_take,
          Nat.min_eq_right (le_trans hk₀_le (le_of_lt hm))]
      obtain ⟨c, hvc, hcfg⟩ := hprefix_track ξ k₀ (w.take k₀) hk₀_map hk₀_min
      have hc0 : c = 0 := Option.some.inj (hvc.symm.trans hk₀_v)
      rw [hc0] at hcfg
      exact (hno_c k₀ (lt_of_le_of_lt hk₀_le hm)).2 (by rw [hcfg])
    obtain ⟨c, hvc, hcfg⟩ := hprefix_track ξ n₀ w hw_map hmin_v3
    have hc0 : c = 0 := by
      have := hcfg.symm.trans hprev.1
      simpa using this
    have hw_v3 : w ∈ lukasiewicz3 := (v3Counter_one_eq_some_zero_iff w).mp (hc0 ▸ hvc)
    refine ⟨w.map binToTri ++ [.c], ⟨w.map binToTri, ⟨w, hw_v3, rfl⟩, [.c], rfl, rfl⟩,
      ξ.drop (n₀ + 1), ?_⟩
    rw [hw_map, ← hprev.2, ← ωSequence.take_succ', ωSequence.append_take_drop]
  · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, _, rfl, rfl⟩, η, rfl⟩
    have hw_map : w.map binToTri = ((w.map binToTri ++ [TriAlpha.c]) ++ω η).take w.length := by
      have hle : w.length ≤ (w.map binToTri ++ [TriAlpha.c]).length := by simp
      rw [ωSequence.take_append_of_le_length _ _ η hle,
        show w.length = (w.map binToTri).length by simp, List.take_left]
    have hmin_v3 : ∀ m < w.length, v3Counter 1 (w.take m) ≠ some 0 := by
      intro m hm hv0
      have hpref : w.take m ∈ lukasiewicz3 := (v3Counter_one_eq_some_zero_iff _).mp hv0
      have heq := (isPrefixFree_iff.mp lukasiewicz3_prefixFree) (w.take m) hpref w hw
        (List.take_prefix m w)
      have := congrArg List.length heq
      simp only [List.length_take, Nat.min_eq_left (le_of_lt hm)] at this
      omega
    obtain ⟨c, hvc, hcfg⟩ :=
      hprefix_track ((w.map binToTri ++ [TriAlpha.c]) ++ω η) w.length w hw_map hmin_v3
    have hc0 : c = 0 := Option.some.inj (hvc.symm.trans ((v3Counter_one_eq_some_zero_iff w).mpr hw))
    subst hc0
    have hgetc : ((w.map binToTri ++ [TriAlpha.c]) ++ω η) w.length = .c := by
      have hlt : w.length < (w.map binToTri ++ [TriAlpha.c]).length := by simp
      rw [ωSequence.get_append_left _ _ _ hlt,
        List.getElem_append_right (by simp)]
      simp
    have hstate1 :
        (docaF1.runConfig ((w.map binToTri ++ [TriAlpha.c]) ++ω η) (w.length + 1)).1 = 1 := by
      rw [DeterministicOneCounterOmegaAutomaton.runConfig, hcfg, hgetc]
      simp [docaF1]
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨w.length + 1 + N, by omega, ?_⟩
    exact hstay1 ((w.map binToTri ++ [TriAlpha.c]) ++ω η) hstate1 N

end Papers.arxiv_2505_18626
