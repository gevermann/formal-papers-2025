module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H A Verrill, "Note on the negative base xor
   sequence $n\oplus_{-b}(-n)$", arXiv:2506.09509 (v1), https://arxiv.org/abs/2506.09509v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.MealyTransducer

/-!
# Deterministic Finite-State Transducers (Mealy Machines)

This module imports deterministic Mealy transducers (`Computability.MealyTransducer`), sequential
word transducers (`Computability.SequentialTransducer`), and their word transduction semantics from
`PaperLib.Computability.Automata.MealyTransducer`, and provides alphabet-restricted invariant
and simulation lemmas in `Papers.arxiv_2506_09509`, matching Section 2 of H. A. Verrill,
*Note on the negative base xor sequence $n\oplus_{-b}(-n)$* (`arXiv:2506.09509v1`).

Following the paper's convention for Arabic place-value expansions read from least-significant to
most-significant digit, input and output words are represented as `List`s ordered from the
$0$-th (least significant) position upward.

## Main declarations

- `Computability.MealyTransducer`, `Computability.SequentialTransducer` (from
  `PaperLib.Computability.Automata.MealyTransducer`): deterministic Mealy and sequential
  transducers $(Q, \Sigma, \delta, q_0, \Delta, \lambda)$.
- `Papers.arxiv_2506_09509.mem_transduceFrom_of_inv_on`,
  `Papers.arxiv_2506_09509.mem_transduce_of_inv_on`:
  invariant-guarded output membership on words over an alphabet predicate `P : α → Prop`.
- `Papers.arxiv_2506_09509.transduceFrom_eq_of_sim_inv_on`,
  `Papers.arxiv_2506_09509.transduce_eq_of_sim_inv_on`,
  `Papers.arxiv_2506_09509.transduce_eq_of_sim_on`:
  state-quotient simulation lemmas showing that any state map preserving an invariant and commuting
  with `start`, `step`, and `output` on an alphabet subset preserves word transductions.

## Source correspondence

- `\label{eqn:defofmealy}` (`ms.tex`):
  `Computability.MealyTransducer`, `Computability.SequentialTransducer`, and
  `Computability.MealyTransducer.transduce`.
-/

public section

namespace Papers.arxiv_2506_09509

open PaperLib.Computability

section AlphabetRestricted

variable {Q Q₁ Q₂ α Δ : Type*}

/-- Alphabet-guarded invariant output membership for `MealyTransducer.transduceFrom`. -/
theorem mem_transduceFrom_of_inv_on (T : MealyTransducer Q α Δ)
    (Inv : Q → Prop) (P : α → Prop) (R : Δ → Prop)
    (hstep : ∀ q a, Inv q → P a → Inv (T.step q a))
    (hout : ∀ q a, Inv q → P a → R (T.output q a))
    (q : Q) (hq : Inv q) (w : List α) (hw : ∀ a ∈ w, P a) :
    ∀ y ∈ T.transduceFrom q w, R y := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    have ha : P a := hw a List.mem_cons_self
    intro y hy
    rw [MealyTransducer.transduceFrom_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hout q a hq ha
    · exact ih (T.step q a) (hstep q a hq ha) (fun x hx => hw x (List.mem_cons_of_mem a hx)) y hy

/-- Alphabet-guarded invariant output membership for `MealyTransducer.transduce`. -/
theorem mem_transduce_of_inv_on (T : MealyTransducer Q α Δ)
    (Inv : Q → Prop) (P : α → Prop) (R : Δ → Prop)
    (hstart : Inv T.start)
    (hstep : ∀ q a, Inv q → P a → Inv (T.step q a))
    (hout : ∀ q a, Inv q → P a → R (T.output q a))
    (w : List α) (hw : ∀ a ∈ w, P a) :
    ∀ y ∈ T.transduce w, R y :=
  mem_transduceFrom_of_inv_on T Inv P R hstep hout T.start hstart w hw

/-- Alphabet-guarded state simulation from arbitrary states. -/
theorem transduceFrom_eq_of_sim_inv_on
    {T₁ : MealyTransducer Q₁ α Δ} {T₂ : MealyTransducer Q₂ α Δ}
    (Inv : Q₁ → Prop) (π : Q₁ → Q₂) (P : α → Prop)
    (hinv : ∀ q a, Inv q → P a → Inv (T₁.step q a))
    (hstep : ∀ q a, Inv q → P a → π (T₁.step q a) = T₂.step (π q) a)
    (hout : ∀ q a, Inv q → P a → T₁.output q a = T₂.output (π q) a)
    (q : Q₁) (hq : Inv q) (w : List α) (hw : ∀ a ∈ w, P a) :
    T₁.transduceFrom q w = T₂.transduceFrom (π q) w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    have ha : P a := hw a List.mem_cons_self
    rw [MealyTransducer.transduceFrom_cons, MealyTransducer.transduceFrom_cons, hout q a hq ha,
      ih (T₁.step q a) (hinv q a hq ha) (fun x hx => hw x (List.mem_cons_of_mem a hx)),
      hstep q a hq ha]

/-- Alphabet-guarded state simulation from initial states. -/
theorem transduce_eq_of_sim_inv_on
    {T₁ : MealyTransducer Q₁ α Δ} {T₂ : MealyTransducer Q₂ α Δ}
    (Inv : Q₁ → Prop) (π : Q₁ → Q₂) (P : α → Prop)
    (hstart_inv : Inv T₁.start)
    (hstart : π T₁.start = T₂.start)
    (hinv : ∀ q a, Inv q → P a → Inv (T₁.step q a))
    (hstep : ∀ q a, Inv q → P a → π (T₁.step q a) = T₂.step (π q) a)
    (hout : ∀ q a, Inv q → P a → T₁.output q a = T₂.output (π q) a)
    (w : List α) (hw : ∀ a ∈ w, P a) :
    T₁.transduce w = T₂.transduce w := by
  rw [MealyTransducer.transduce_def,
    transduceFrom_eq_of_sim_inv_on Inv π P hinv hstep hout T₁.start hstart_inv w hw,
    hstart, ← MealyTransducer.transduce_def]

/-- Alphabet-guarded state-quotient simulation from initial states. -/
theorem transduce_eq_of_sim_on
    {T₁ : MealyTransducer Q₁ α Δ} {T₂ : MealyTransducer Q₂ α Δ}
    (π : Q₁ → Q₂) (P : α → Prop)
    (hstart : π T₁.start = T₂.start)
    (hstep : ∀ q a, P a → π (T₁.step q a) = T₂.step (π q) a)
    (hout : ∀ q a, P a → T₁.output q a = T₂.output (π q) a)
    (w : List α) (hw : ∀ a ∈ w, P a) :
    T₁.transduce w = T₂.transduce w :=
  transduce_eq_of_sim_inv_on (fun _ => True) π P trivial hstart (fun _ _ _ _ => trivial)
    (fun q a _ ha => hstep q a ha) (fun q a _ ha => hout q a ha) w hw

end AlphabetRestricted

end Papers.arxiv_2506_09509
