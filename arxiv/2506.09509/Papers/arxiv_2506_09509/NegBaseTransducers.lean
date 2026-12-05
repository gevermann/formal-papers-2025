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

public import Papers.arxiv_2506_09509.Digits
public import Papers.arxiv_2506_09509.Transducer

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transducers for Base-$(-b)$ Conversion and $n \oplus_{-b} (-n)$

This module formalizes the base-$b$-to-base-$(-b)$ transducers, their six-state synchronized
product, the three-state collapsed transducer of Lemma 1, and its corollary in Section 3 of
H. A. Verrill, *Note on the negative base xor sequence $n\oplus_{-b}(-n)$* (`arXiv:2506.09509v1`).

## Main declarations

- `Papers.arxiv_2506_09509.NegBaseState`: the four parity-carry states (`even0`, `odd0`,
  `even1`, `odd1`) used to convert base-$b$ expansions of $n$ into base-$(-b)$ expansions of
  $n$ and $-n$.
- `Papers.arxiv_2506_09509.toNegBaseTransducer`,
  `Papers.arxiv_2506_09509.negToNegBaseTransducer`:
  four-state transducers converting the base-$b$ expansion of $n$ to the base-$(-b)$ expansions of
  $n$ and $-n$, together with `ofDigits_toNegBase_transduce` and
  `ofDigits_negToNegBase_transduce`.
- `Papers.arxiv_2506_09509.NegXor6State`, `Papers.arxiv_2506_09509.negBaseXor6Transducer`:
  six-state product transducer computing $n \oplus_{-b} (-n)$ directly from base-$b$ digits.
- `Papers.arxiv_2506_09509.NegXor3State`, `Papers.arxiv_2506_09509.negBaseXor3Transducer`:
  three-state collapsed transducer of Lemma 1 computing $n \oplus_{-b} (-n)$
  (`ofDigits_negBaseXor3_transduce`), and its corollary that every base-$b$ digit of
  $n \oplus_{-b} (-n)$ is $0$ or $1$ (`baseDigit_negBaseXor_neg_eq_zero_or_one`).

## Source correspondence

- `\label{eqn:convnto-b}` (`ms.tex`): `toNegBaseTransducer`,
  `ofDigits_toNegBase_transduce`.
- `\label{eqn:conv-nto-b}` (`ms.tex`): `negToNegBaseTransducer`,
  `ofDigits_negToNegBase_transduce`.
- `\label{fig}` (`ms.tex`): `negBaseXor6Transducer`,
  `negBaseXor6Transducer_transduce_eq_prodMap`.
- `\label{lem:1}` (`ms.tex`): `negBaseXor3Transducer`,
  `ofDigits_negBaseXor3_transduce`.
- Corollary at `ms.tex`:476-483:
  `baseDigit_negBaseXor_neg_eq_zero_or_one`.
-/

public section

namespace Papers.arxiv_2506_09509

open PaperLib.Computability

/-! ### Four-state base-$b$ to base-$(-b)$ transducers -/

/-- States for base-$b$ to base-$(-b)$ conversion, recording the digit-position parity
(`even` vs `odd`) and the carry (`0` vs `1`). -/
inductive NegBaseState : Type
  /-- Even position with carry $0$. -/
  | even0
  /-- Odd position with carry $0$. -/
  | odd0
  /-- Even position with carry $1$. -/
  | even1
  /-- Odd position with carry $1$. -/
  | odd1
  deriving DecidableEq, Repr

namespace NegBaseState

/-- Sign `+1` at even positions and `-1` at odd positions, matching $(-1)^i$. -/
def paritySign : NegBaseState → ℤ
  | .even0 => 1
  | .odd0 => -1
  | .even1 => 1
  | .odd1 => -1

/-- Signed carry contribution: `+1` at `even1`, `-1` at `odd1`, and `0` otherwise. -/
def carryVal : NegBaseState → ℤ
  | .even0 => 0
  | .odd0 => 0
  | .even1 => 1
  | .odd1 => -1

@[simp]
theorem paritySign_even0 : paritySign .even0 = 1 := by rfl

@[simp]
theorem paritySign_odd0 : paritySign .odd0 = -1 := by rfl

@[simp]
theorem paritySign_even1 : paritySign .even1 = 1 := by rfl

@[simp]
theorem paritySign_odd1 : paritySign .odd1 = -1 := by rfl

@[simp]
theorem carryVal_even0 : carryVal .even0 = 0 := by rfl

@[simp]
theorem carryVal_odd0 : carryVal .odd0 = 0 := by rfl

@[simp]
theorem carryVal_even1 : carryVal .even1 = 1 := by rfl

@[simp]
theorem carryVal_odd1 : carryVal .odd1 = -1 := by rfl

end NegBaseState

/-- Transition function $\delta$ for the base-$b$ to base-$(-b)$ transducer. -/
def negBaseStep (b : ℕ) : NegBaseState → ℕ → NegBaseState
  | .even0, _ => .odd0
  | .odd0, d => if d = 0 then .even0 else .even1
  | .even1, d => if d < b - 1 then .odd0 else .odd1
  | .odd1, _ => .even1

/-- Output digit function $\lambda$ for the base-$b$ to base-$(-b)$ transducer. -/
def negBaseOutput (b : ℕ) : NegBaseState → ℕ → ℕ
  | .even0, d => d
  | .odd0, d => if d = 0 then 0 else b - d
  | .even1, d => if d < b - 1 then d + 1 else 0
  | .odd1, d => b - 1 - d

theorem negBaseStep_def (b : ℕ) (q : NegBaseState) (d : ℕ) :
    negBaseStep b q d = match q with
      | .even0 => .odd0
      | .odd0 => if d = 0 then .even0 else .even1
      | .even1 => if d < b - 1 then .odd0 else .odd1
      | .odd1 => .even1 := by
  cases q <;> rfl

theorem negBaseOutput_def (b : ℕ) (q : NegBaseState) (d : ℕ) :
    negBaseOutput b q d = match q with
      | .even0 => d
      | .odd0 => if d = 0 then 0 else b - d
      | .even1 => if d < b - 1 then d + 1 else 0
      | .odd1 => b - 1 - d := by
  cases q <;> rfl

/-- Four-state transducer converting the base-$b$ expansion of $n$ to the base-$(-b)$
expansion of $n$, starting from `even0`. -/
def toNegBaseTransducer (b : ℕ) : MealyTransducer NegBaseState ℕ ℕ where
  step := negBaseStep b
  start := .even0
  output := negBaseOutput b

/-- Four-state transducer converting the base-$b$ expansion of $n$ to the base-$(-b)$
expansion of $-n$, starting from `odd0`. -/
def negToNegBaseTransducer (b : ℕ) : MealyTransducer NegBaseState ℕ ℕ where
  step := negBaseStep b
  start := .odd0
  output := negBaseOutput b

@[simp]
theorem toNegBaseTransducer_step (b : ℕ) :
    (toNegBaseTransducer b).step = negBaseStep b := by rfl

@[simp]
theorem toNegBaseTransducer_start (b : ℕ) :
    (toNegBaseTransducer b).start = .even0 := by rfl

@[simp]
theorem toNegBaseTransducer_output (b : ℕ) :
    (toNegBaseTransducer b).output = negBaseOutput b := by rfl

@[simp]
theorem negToNegBaseTransducer_step (b : ℕ) :
    (negToNegBaseTransducer b).step = negBaseStep b := by rfl

@[simp]
theorem negToNegBaseTransducer_start (b : ℕ) :
    (negToNegBaseTransducer b).start = .odd0 := by rfl

@[simp]
theorem negToNegBaseTransducer_output (b : ℕ) :
    (negToNegBaseTransducer b).output = negBaseOutput b := by rfl

/-- Every output digit emitted by `negBaseOutput` is strictly less than $b$ when $2 \le b$ and
the input digit satisfies $d < b$. -/
theorem negBaseOutput_lt {b : ℕ} (hb : 2 ≤ b) (q : NegBaseState) {d : ℕ} (hd : d < b) :
    negBaseOutput b q d < b := by
  cases q <;> simp only [negBaseOutput_def] <;> (try split_ifs) <;> omega

private lemma negBase_step_paritySign (b : ℕ) (q : NegBaseState) (d : ℕ) :
    (negBaseStep b q d).paritySign = -q.paritySign := by
  cases q <;> simp only [negBaseStep_def] <;> (try split_ifs) <;> simp

private lemma negBase_step_invariant {b : ℕ} (hb : 2 ≤ b) (q : NegBaseState) {d : ℕ}
    (hd : d < b) :
    (negBaseOutput b q d : ℤ) + (-(b : ℤ)) * (negBaseStep b q d).carryVal =
      q.paritySign * (d : ℤ) + q.carryVal := by
  cases q
  · simp [negBaseOutput_def, negBaseStep_def]
  · simp only [negBaseOutput_def, negBaseStep_def, NegBaseState.paritySign_odd0,
      NegBaseState.carryVal_odd0]
    split_ifs with h0
    · subst h0; simp
    · have hle : d ≤ b := Nat.le_of_lt hd
      simp only [NegBaseState.carryVal_even1]
      omega
  · simp only [negBaseOutput_def, negBaseStep_def, NegBaseState.paritySign_even1,
      NegBaseState.carryVal_even1]
    split_ifs with hlt
    · simp only [NegBaseState.carryVal_odd0]; omega
    · simp only [NegBaseState.carryVal_odd1]; omega
  · simp only [negBaseOutput_def, negBaseStep_def, NegBaseState.paritySign_odd1,
      NegBaseState.carryVal_odd1, NegBaseState.carryVal_even1]
    omega

private lemma ofDigits_int_cons (b : ℤ) (d : ℕ) (tl : List ℕ) :
    Nat.ofDigits b (d :: tl) = (d : ℤ) + b * Nat.ofDigits b tl := by
  rfl

/-- Exact positional-carry invariant for `toNegBaseTransducer` running from any state `q` on a
valid base-$b$ word `w`. -/
theorem ofDigits_toNegBase_transduceFrom {b : ℕ} (hb : 2 ≤ b) (q : NegBaseState)
    (w : List ℕ) (hw : ∀ d ∈ w, d < b) :
    Nat.ofDigits (-(b : ℤ)) ((toNegBaseTransducer b).transduceFrom q w) +
        (-(b : ℤ)) ^ w.length * ((toNegBaseTransducer b).evalStateFrom q w).carryVal =
      q.paritySign * Nat.ofDigits (b : ℤ) w + q.carryVal := by
  induction w generalizing q with
  | nil => simp [Nat.ofDigits]
  | cons d w ih =>
    have hd : d < b := hw d List.mem_cons_self
    have hw' : ∀ x ∈ w, x < b := fun x hx => hw x (List.mem_cons_of_mem d hx)
    simp only [MealyTransducer.transduceFrom_cons, MealyTransducer.evalStateFrom_cons,
      toNegBaseTransducer_step, toNegBaseTransducer_output, ofDigits_int_cons, List.length_cons]
    have h_ih := ih (negBaseStep b q d) hw'
    have hsign := negBase_step_paritySign b q d
    have hstep := negBase_step_invariant hb q hd
    rw [hsign] at h_ih
    calc
      (negBaseOutput b q d : ℤ) +
          -(b : ℤ) * Nat.ofDigits (-(b : ℤ)) ((toNegBaseTransducer b).transduceFrom
            (negBaseStep b q d) w) +
          (-(b : ℤ)) ^ (w.length + 1) *
            ((toNegBaseTransducer b).evalStateFrom (negBaseStep b q d) w).carryVal
        = (negBaseOutput b q d : ℤ) + -(b : ℤ) *
            (Nat.ofDigits (-(b : ℤ)) ((toNegBaseTransducer b).transduceFrom
              (negBaseStep b q d) w) +
            (-(b : ℤ)) ^ w.length *
              ((toNegBaseTransducer b).evalStateFrom (negBaseStep b q d) w).carryVal) := by
          rw [pow_succ']
          ring
      _ = (negBaseOutput b q d : ℤ) + -(b : ℤ) *
            (-q.paritySign * Nat.ofDigits (b : ℤ) w + (negBaseStep b q d).carryVal) := by
          rw [h_ih]
      _ = ((negBaseOutput b q d : ℤ) + -(b : ℤ) * (negBaseStep b q d).carryVal) +
            (b : ℤ) * q.paritySign * Nat.ofDigits (b : ℤ) w := by
          ring
      _ = q.paritySign * ((d : ℤ) + (b : ℤ) * Nat.ofDigits (b : ℤ) w) + q.carryVal := by
          rw [hstep]
          ring

private lemma evalStateFrom_toNegBase_zero_zero {b : ℕ} (hb : 2 ≤ b) (q : NegBaseState) :
    ((toNegBaseTransducer b).evalStateFrom q [0, 0]).carryVal = 0 := by
  cases q <;> simp [negBaseStep_def] <;> split_ifs <;> simp <;> omega

private lemma paddedBaseDigits_eq_append_zero_zero {b : ℕ} (hb : 2 ≤ b) {L n : ℕ}
    (hL : (Nat.digits b n).length + 2 ≤ L) :
    paddedBaseDigits b L n = paddedBaseDigits b (L - 2) n ++ [0, 0] := by
  set L₀ := (Nat.digits b n).length
  have hmax1 : max L L₀ = L := Nat.max_eq_left (by omega)
  have hmax2 : max (L - 2) L₀ = L - 2 := Nat.max_eq_left (by omega)
  have hL2 : L = (L - 2) + 2 := by omega
  have hrange : List.range L = List.range (L - 2) ++ [L - 2, L - 1] := by
    conv_lhs => rw [hL2, List.range_add]
    congr 1
    simp [List.range_succ]
    omega
  have hz1 : baseDigit b n (L - 2) = 0 := by
    refine baseDigit_eq_zero_of_lt ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · exact pow_pos (by omega) _
    · exact (Nat.lt_base_pow_length_digits (by omega)).trans_le
        (Nat.pow_le_pow_right (by omega) (by omega))
  have hz2 : baseDigit b n (L - 1) = 0 := by
    refine baseDigit_eq_zero_of_lt ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · exact pow_pos (by omega) _
    · exact (Nat.lt_base_pow_length_digits (by omega)).trans_le
        (Nat.pow_le_pow_right (by omega) (by omega))
  rw [paddedBaseDigits_def, hmax1, paddedBaseDigits_def, hmax2, hrange, List.map_append]
  simp [hz1, hz2]

/-- Running `toNegBaseTransducer b` on the zero-padded base-$b$ expansion of $n$ (with at least $2$
trailing zeros) yields a base-$(-b)$ expansion evaluating to $n$. -/
theorem ofDigits_toNegBase_transduce {b : ℕ} (hb : 2 ≤ b) (L n : ℕ)
    (hL : (Nat.digits b n).length + 2 ≤ L) :
    Nat.ofDigits (-(b : ℤ)) ((toNegBaseTransducer b).transduce (paddedBaseDigits b L n)) =
      (n : ℤ) := by
  have hw : ∀ d ∈ paddedBaseDigits b L n, d < b :=
    fun d hd => mem_paddedBaseDigits_lt (by omega) L n d hd
  have hinv := ofDigits_toNegBase_transduceFrom hb .even0 (paddedBaseDigits b L n) hw
  have hcarry :
      ((toNegBaseTransducer b).evalState (paddedBaseDigits b L n)).carryVal = 0 := by
    rw [paddedBaseDigits_eq_append_zero_zero hb hL, MealyTransducer.evalState_append]
    exact evalStateFrom_toNegBase_zero_zero hb _
  rw [MealyTransducer.evalState_def, toNegBaseTransducer_start] at hcarry
  rw [hcarry] at hinv
  rw [← toNegBaseTransducer_start b, ← MealyTransducer.transduce_def] at hinv
  have hval : Nat.ofDigits (b : ℤ) (paddedBaseDigits b L n) = (n : ℤ) := by
    rw [← Nat.coe_ofDigits ℤ b (paddedBaseDigits b L n), ofDigits_paddedBaseDigits hb]
  simp only [toNegBaseTransducer_start, NegBaseState.paritySign_even0,
    NegBaseState.carryVal_even0, mul_zero, add_zero, one_mul, hval] at hinv
  exact hinv

private lemma negToNegBase_evalStateFrom_eq (b : ℕ) (q : NegBaseState) (w : List ℕ) :
    (negToNegBaseTransducer b).evalStateFrom q w = (toNegBaseTransducer b).evalStateFrom q w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih => simp [ih]

private lemma negToNegBase_transduceFrom_eq (b : ℕ) (q : NegBaseState) (w : List ℕ) :
    (negToNegBaseTransducer b).transduceFrom q w =
      (toNegBaseTransducer b).transduceFrom q w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih => simp [ih]

/-- Running `negToNegBaseTransducer b` on the zero-padded base-$b$ expansion of $n$ (with at least
$2$ trailing zeros) yields a base-$(-b)$ expansion evaluating to $-n$. -/
theorem ofDigits_negToNegBase_transduce {b : ℕ} (hb : 2 ≤ b) (L n : ℕ)
    (hL : (Nat.digits b n).length + 2 ≤ L) :
    Nat.ofDigits (-(b : ℤ)) ((negToNegBaseTransducer b).transduce (paddedBaseDigits b L n)) =
      -(n : ℤ) := by
  have hw : ∀ d ∈ paddedBaseDigits b L n, d < b :=
    fun d hd => mem_paddedBaseDigits_lt (by omega) L n d hd
  have hinv := ofDigits_toNegBase_transduceFrom hb .odd0 (paddedBaseDigits b L n) hw
  have hcarry :
      ((toNegBaseTransducer b).evalStateFrom .odd0 (paddedBaseDigits b L n)).carryVal = 0 := by
    rw [paddedBaseDigits_eq_append_zero_zero hb hL, MealyTransducer.evalStateFrom_append]
    exact evalStateFrom_toNegBase_zero_zero hb _
  rw [hcarry, ← negToNegBase_transduceFrom_eq, ← negToNegBaseTransducer_start b,
    ← MealyTransducer.transduce_def] at hinv
  have hval : Nat.ofDigits (b : ℤ) (paddedBaseDigits b L n) = (n : ℤ) := by
    rw [← Nat.coe_ofDigits ℤ b (paddedBaseDigits b L n), ofDigits_paddedBaseDigits hb]
  simp only [negToNegBaseTransducer_start, NegBaseState.paritySign_odd0,
    NegBaseState.carryVal_odd0, mul_zero, add_zero, neg_one_mul, hval] at hinv
  exact hinv

/-! ### Six-state synchronized transducer and three-state Lemma 1 transducer -/

/-- The six reachable combined parity-and-carry-pair states for computing $n \oplus_{-b} (-n)$. -/
inductive NegXor6State : Type
  /-- Even position with carries `(0, 0)`. -/
  | even00
  /-- Odd position with carries `(0, 0)`. -/
  | odd00
  /-- Even position with carries `(1, 0)`. -/
  | even10
  /-- Odd position with carries `(1, 1)`. -/
  | odd11
  /-- Odd position with carries `(0, 1)`. -/
  | odd01
  /-- Even position with carries `(1, 1)`. -/
  | even11
  deriving DecidableEq, Repr

/-- Embedding of `NegXor6State` into `NegBaseState × NegBaseState` with opposite parities. -/
def NegXor6State.toProd : NegXor6State → NegBaseState × NegBaseState
  | .even00 => (.even0, .odd0)
  | .odd00 => (.odd0, .even0)
  | .even10 => (.even1, .odd0)
  | .odd11 => (.odd1, .even1)
  | .odd01 => (.odd0, .even1)
  | .even11 => (.even1, .odd1)

/-- Transition function of the six-state combined transducer for $n \oplus_{-b} (-n)$. -/
def negBaseXor6Step (b : ℕ) : NegXor6State → ℕ → NegXor6State
  | .even00, d => if d = 0 then .odd00 else .odd01
  | .odd00, d => if d = 0 then .even00 else .even10
  | .odd01, d => if d = 0 then .even00 else if d < b - 1 then .even10 else .even11
  | .even10, d => if d = 0 then .odd00 else if d < b - 1 then .odd01 else .odd11
  | .even11, d => if d < b - 1 then .odd01 else .odd11
  | .odd11, d => if d < b - 1 then .even10 else .even11

/-- Output function of the six-state combined transducer for $n \oplus_{-b} (-n)$. -/
def negBaseXor6Output (b : ℕ) : NegXor6State → ℕ → ℕ
  | .even00, d => if d = 0 then (0 + 0) % b else (d + (b - d)) % b
  | .odd00, d => if d = 0 then (0 + 0) % b else ((b - d) + d) % b
  | .odd01, d =>
    if d = 0 then (0 + 1) % b
    else if d < b - 1 then ((b - d) + (d + 1)) % b
    else (1 + 0) % b
  | .even10, d =>
    if d = 0 then (1 + 0) % b
    else if d < b - 1 then ((d + 1) + (b - d)) % b
    else (0 + 1) % b
  | .even11, d => if d < b - 1 then ((d + 1) + (b - 1 - d)) % b else (0 + 0) % b
  | .odd11, d => if d < b - 1 then ((b - 1 - d) + (d + 1)) % b else (0 + 0) % b

theorem negBaseXor6Step_def (b : ℕ) (q : NegXor6State) (d : ℕ) :
    negBaseXor6Step b q d = match q with
      | .even00 => if d = 0 then .odd00 else .odd01
      | .odd00 => if d = 0 then .even00 else .even10
      | .odd01 => if d = 0 then .even00 else if d < b - 1 then .even10 else .even11
      | .even10 => if d = 0 then .odd00 else if d < b - 1 then .odd01 else .odd11
      | .even11 => if d < b - 1 then .odd01 else .odd11
      | .odd11 => if d < b - 1 then .even10 else .even11 := by
  cases q <;> rfl

theorem negBaseXor6Output_def (b : ℕ) (q : NegXor6State) (d : ℕ) :
    negBaseXor6Output b q d = match q with
      | .even00 => if d = 0 then (0 + 0) % b else (d + (b - d)) % b
      | .odd00 => if d = 0 then (0 + 0) % b else ((b - d) + d) % b
      | .odd01 =>
        if d = 0 then (0 + 1) % b
        else if d < b - 1 then ((b - d) + (d + 1)) % b
        else (1 + 0) % b
      | .even10 =>
        if d = 0 then (1 + 0) % b
        else if d < b - 1 then ((d + 1) + (b - d)) % b
        else (0 + 1) % b
      | .even11 => if d < b - 1 then ((d + 1) + (b - 1 - d)) % b else (0 + 0) % b
      | .odd11 => if d < b - 1 then ((b - 1 - d) + (d + 1)) % b else (0 + 0) % b := by
  cases q <;> rfl

/-- Six-state combined transducer computing $n \oplus_{-b} (-n)$. -/
def negBaseXor6Transducer (b : ℕ) : MealyTransducer NegXor6State ℕ ℕ where
  step := negBaseXor6Step b
  start := .even00
  output := negBaseXor6Output b

@[simp]
theorem negBaseXor6Transducer_step (b : ℕ) :
    (negBaseXor6Transducer b).step = negBaseXor6Step b := by rfl

@[simp]
theorem negBaseXor6Transducer_start (b : ℕ) :
    (negBaseXor6Transducer b).start = .even00 := by rfl

@[simp]
theorem negBaseXor6Transducer_output (b : ℕ) :
    (negBaseXor6Transducer b).output = negBaseXor6Output b := by rfl

/-- For $2 \le b$ and words of base-$b$ digits `< b`, the six-state transducer
`negBaseXor6Transducer` emits the exact same word as the synchronized product of
`toNegBaseTransducer` and `negToNegBaseTransducer` combined mod $b$ on diagonal pairs. -/
theorem negBaseXor6Transducer_transduce_eq_prodMap {b : ℕ} (hb : 2 ≤ b)
    (w : List ℕ) (hw : ∀ d ∈ w, d < b) :
    (negBaseXor6Transducer b).transduce w =
      (((toNegBaseTransducer b).prodMap (negToNegBaseTransducer b)).mapOutput
        (fun p => (p.1 + p.2) % b)).transduce (w.map fun d => (d, d)) := by
  let P := (((toNegBaseTransducer b).prodMap (negToNegBaseTransducer b)).mapOutput
    (fun p => (p.1 + p.2) % b))
  have hdiag : (negBaseXor6Transducer b).transduce w =
      (⟨fun q d => P.step q (d, d), P.start, fun q d => P.output q (d, d)⟩ :
        MealyTransducer (NegBaseState × NegBaseState) ℕ ℕ).transduce w := by
    refine transduce_eq_of_sim_on NegXor6State.toProd (· < b)
      (by simp [P, NegXor6State.toProd]) ?_ ?_ w hw
    · intro q a ha
      cases q <;> simp only [P, negBaseXor6Transducer_step, negBaseXor6Step_def,
        MealyTransducer.mapOutput_step, MealyTransducer.prodMap_step, toNegBaseTransducer_step,
        negToNegBaseTransducer_step, negBaseStep_def, NegXor6State.toProd] <;> split_ifs <;>
        simp only [Prod.mk.injEq, true_and, and_true] <;> omega
    · intro q a ha
      cases q <;> simp only [P, negBaseXor6Transducer_output, negBaseXor6Output_def,
        MealyTransducer.mapOutput_output, MealyTransducer.prodMap_output,
        toNegBaseTransducer_output, negToNegBaseTransducer_output,
        negBaseOutput_def, NegXor6State.toProd] <;> split_ifs <;>
        simp only [add_zero, zero_add] <;> (congr 1; omega)
  rw [hdiag]
  suffices hgen : ∀ (q : NegBaseState × NegBaseState) (u : List ℕ),
      (⟨fun s d => P.step s (d, d), P.start, fun s d => P.output s (d, d)⟩ :
        MealyTransducer (NegBaseState × NegBaseState) ℕ ℕ).transduceFrom q u =
        P.transduceFrom q (u.map fun d => (d, d)) from
    hgen P.start w
  intro q u
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [List.map_cons, MealyTransducer.transduceFrom_cons]
    exact congrArg (P.output q (a, a) :: ·) (ih (P.step q (a, a)))

/-- The three states of the collapsed transducer computing $n \oplus_{-b} (-n)$:
`s00` (`00`), `s10` (`10`), and `s11` (`11`). -/
inductive NegXor3State : Type
  /-- Both carries equal to `0`. -/
  | s00
  /-- Unequal carries (`1` and `0`, or `0` and `1`). -/
  | s10
  /-- Both carries equal to `1`. -/
  | s11
  deriving DecidableEq, Repr

/-- State-collapse quotient map from `NegXor6State` to `NegXor3State`. -/
def NegXor6State.collapse : NegXor6State → NegXor3State
  | .even00 => .s00
  | .odd00 => .s00
  | .even10 => .s10
  | .odd01 => .s10
  | .even11 => .s11
  | .odd11 => .s11

/-- Transition function of the collapsed three-state transducer for $n \oplus_{-b} (-n)$. -/
def negBaseXor3Step (b : ℕ) : NegXor3State → ℕ → NegXor3State
  | .s00, d => if d = 0 then .s00 else .s10
  | .s10, d => if d = 0 then .s00 else if d < b - 1 then .s10 else .s11
  | .s11, d => if d < b - 1 then .s10 else .s11

/-- Output function of the collapsed three-state transducer for $n \oplus_{-b} (-n)$
(`0` or `1`). -/
def negBaseXor3Output : NegXor3State → ℕ → ℕ
  | .s00, _ => 0
  | .s10, _ => 1
  | .s11, _ => 0

theorem negBaseXor3Step_def (b : ℕ) (q : NegXor3State) (d : ℕ) :
    negBaseXor3Step b q d = match q with
      | .s00 => if d = 0 then .s00 else .s10
      | .s10 => if d = 0 then .s00 else if d < b - 1 then .s10 else .s11
      | .s11 => if d < b - 1 then .s10 else .s11 := by
  cases q <;> rfl

theorem negBaseXor3Output_def (q : NegXor3State) (d : ℕ) :
    negBaseXor3Output q d = match q with
      | .s00 => 0
      | .s10 => 1
      | .s11 => 0 := by
  cases q <;> rfl

/-- Three-state transducer computing the base-$b$ expansion of $n \oplus_{-b} (-n)$ from the
base-$b$ expansion of $n$. -/
def negBaseXor3Transducer (b : ℕ) : MealyTransducer NegXor3State ℕ ℕ where
  step := negBaseXor3Step b
  start := .s00
  output := negBaseXor3Output

@[simp]
theorem negBaseXor3Transducer_step (b : ℕ) :
    (negBaseXor3Transducer b).step = negBaseXor3Step b := by rfl

@[simp]
theorem negBaseXor3Transducer_start (b : ℕ) :
    (negBaseXor3Transducer b).start = .s00 := by rfl

@[simp]
theorem negBaseXor3Transducer_output (b : ℕ) :
    (negBaseXor3Transducer b).output = negBaseXor3Output := by rfl

private lemma negBaseXor6Output_eq_three {b : ℕ} (hb : 2 ≤ b) (q : NegXor6State) {a : ℕ}
    (ha : a < b) :
    negBaseXor6Output b q a = negBaseXor3Output q.collapse a := by
  cases q <;> simp only [negBaseXor6Output_def, negBaseXor3Output_def, NegXor6State.collapse]
  · split_ifs
    · simp
    · rw [show a + (b - a) = b by omega, Nat.mod_self]
  · split_ifs
    · simp
    · rw [show (b - a) + a = b by omega, Nat.mod_self]
  · split_ifs
    · simp [Nat.mod_eq_of_lt hb]
    · rw [show (a + 1) + (b - a) = b + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hb]
    · simp [Nat.mod_eq_of_lt hb]
  · split_ifs
    · rw [show (b - 1 - a) + (a + 1) = b by omega, Nat.mod_self]
    · simp
  · split_ifs
    · simp [Nat.mod_eq_of_lt hb]
    · rw [show (b - a) + (a + 1) = b + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hb]
    · simp [Nat.mod_eq_of_lt hb]
  · split_ifs
    · rw [show (a + 1) + (b - 1 - a) = b by omega, Nat.mod_self]
    · simp

/-- Collapsing the six-state transducer `negBaseXor6Transducer b` along `NegXor6State.collapse`
yields identical outputs to `negBaseXor3Transducer b` on every word with digits `< b`
for $2 \le b$. -/
theorem negBaseXor6Transducer_transduce_eq_three {b : ℕ} (hb : 2 ≤ b)
    (w : List ℕ) (hw : ∀ d ∈ w, d < b) :
    (negBaseXor6Transducer b).transduce w = (negBaseXor3Transducer b).transduce w := by
  refine transduce_eq_of_sim_on NegXor6State.collapse (· < b)
    (by simp [NegXor6State.collapse]) ?_ ?_ w hw
  · intro q a ha
    cases q <;> simp only [negBaseXor6Transducer_step, negBaseXor6Step_def,
      negBaseXor3Transducer_step, negBaseXor3Step_def, NegXor6State.collapse] <;>
      split_ifs <;> rfl
  · intro q a ha
    simpa only [negBaseXor6Transducer_output, negBaseXor3Transducer_output] using
      negBaseXor6Output_eq_three hb q ha

private lemma map_zip_eq_zipWith {α β γ : Type*} (f : α → β → γ) :
    ∀ (l₁ : List α) (l₂ : List β), (l₁.zip l₂).map (fun p => f p.1 p.2) = List.zipWith f l₁ l₂
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l₁, b :: l₂ => congrArg (f a b :: ·) (map_zip_eq_zipWith f l₁ l₂)

/-- For $2 \le b$, running `negBaseXor3Transducer b` on any zero-padded base-$b$ expansion of $n$
of length $L \ge (\mathrm{Nat.digits}\; b\; n).\mathrm{length} + 2$ produces the base-$b$
expansion of $n \oplus_{-b} (-n)$. -/
theorem ofDigits_negBaseXor3_transduce {b : ℕ} (hb : 2 ≤ b) (L n : ℕ)
    (hL : (Nat.digits b n).length + 2 ≤ L) :
    Nat.ofDigits b ((negBaseXor3Transducer b).transduce (paddedBaseDigits b L n)) =
      negBaseXor b n (-n) := by
  let w := paddedBaseDigits b L n
  have hw : ∀ d ∈ w, d < b := fun d hd => mem_paddedBaseDigits_lt (by omega) L n d hd
  have h1 := negBaseXor6Transducer_transduce_eq_prodMap hb w hw
  have h2 := negBaseXor6Transducer_transduce_eq_three hb w hw
  have hfst : (w.map fun d : ℕ => (d, d)).map Prod.fst = w := by simp [Function.comp_def]
  have hsnd : (w.map fun d : ℕ => (d, d)).map Prod.snd = w := by simp [Function.comp_def]
  rw [← h2, h1, MealyTransducer.mapOutput_transduce, MealyTransducer.prodMap_transduce,
    hfst, hsnd]
  rw [map_zip_eq_zipWith (fun x y => (x + y) % b)]
  have hw1 : ∀ d ∈ (toNegBaseTransducer b).transduce w, d < b :=
    mem_transduce_of_inv_on (toNegBaseTransducer b) (fun _ => True) (· < b)
      (· < b) trivial (fun _ _ _ _ => trivial) (fun q _ _ ha => negBaseOutput_lt hb q ha) w hw
  have hw2 : ∀ d ∈ (negToNegBaseTransducer b).transduce w, d < b :=
    mem_transduce_of_inv_on (negToNegBaseTransducer b) (fun _ => True) (· < b)
      (· < b) trivial (fun _ _ _ _ => trivial) (fun q _ _ ha => negBaseOutput_lt hb q ha) w hw
  have hlen :
      ((toNegBaseTransducer b).transduce w).length =
        ((negToNegBaseTransducer b).transduce w).length := by
    simp
  have hz1 : Nat.ofDigits (-(b : ℤ)) ((toNegBaseTransducer b).transduce w) = (n : ℤ) :=
    ofDigits_toNegBase_transduce hb L n hL
  have hz2 : Nat.ofDigits (-(b : ℤ)) ((negToNegBaseTransducer b).transduce w) = -(n : ℤ) :=
    ofDigits_negToNegBase_transduce hb L n hL
  exact (negBaseXor_eq_ofDigits_zipWith hb hlen hw1 hw2 hz1 hz2).symm

/-- Every output emitted by `negBaseXor3Output` is `0` or `1`. -/
theorem negBaseXor3Output_eq_zero_or_one (q : NegXor3State) (d : ℕ) :
    negBaseXor3Output q d = 0 ∨ negBaseXor3Output q d = 1 := by
  cases q <;> simp [negBaseXor3Output_def]

/-- For $2 \le b$ and all $n, i \in \mathbb{N}$, the $i$-th base-$b$ digit of $n \oplus_{-b} (-n)$
is either $0$ or $1$. -/
theorem baseDigit_negBaseXor_neg_eq_zero_or_one {b : ℕ} (hb : 2 ≤ b) (n i : ℕ) :
    baseDigit b (negBaseXor b n (-n)) i = 0 ∨ baseDigit b (negBaseXor b n (-n)) i = 1 := by
  set L := (Nat.digits b n).length + 2
  have hL : (Nat.digits b n).length + 2 ≤ L := le_rfl
  let out := (negBaseXor3Transducer b).transduce (paddedBaseDigits b L n)
  have hout_01 : ∀ y ∈ out, y = 0 ∨ y = 1 :=
    mem_transduce_of_inv_on (negBaseXor3Transducer b) (fun _ => True)
      (fun _ => True) (fun y => y = 0 ∨ y = 1) trivial (fun _ _ _ _ => trivial)
      (fun q a _ _ => negBaseXor3Output_eq_zero_or_one q a)
      (paddedBaseDigits b L n) (fun _ _ => trivial)
  have hout_lt : ∀ y ∈ out, y < b := by
    intro y hy
    rcases hout_01 y hy with rfl | rfl <;> omega
  rw [← ofDigits_negBaseXor3_transduce hb L n hL, baseDigit_ofDigits hb hout_lt i,
    List.getD_eq_getElem?_getD]
  cases h : out[i]? with
  | none => left; rfl
  | some y =>
    simp only [Option.getD_some]
    exact hout_01 y (List.mem_of_getElem? h)

end Papers.arxiv_2506_09509
