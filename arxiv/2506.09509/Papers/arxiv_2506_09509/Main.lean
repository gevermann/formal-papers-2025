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
public import Papers.arxiv_2506_09509.NegBaseTransducers
public import Papers.arxiv_2506_09509.Transducer

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorem: $\overline{\overline{((b+1)n) \ominus_b n}} = n \oplus_{-b} (-n)$ and OEIS A178729

This module formalizes the multiplication-by-$(b+1)$ transducer, the combined subtraction
transducer, the collapsed three-state clamped transducer, the main theorem, and the binary
specialization solving OEIS A178729 from Sections 1 and 3 of H. A. Verrill,
*Note on the negative base xor sequence $n\oplus_{-b}(-n)$* (`arXiv:2506.09509v1`).

## Main declarations

- `Papers.arxiv_2506_09509.mulSuccTransducer`: carry-state transducer computing the base-$b$
  expansion of $(b + 1)n$ from the base-$b$ expansion of $n$ (`ofDigits_mulSucc_transduce`).
- `Papers.arxiv_2506_09509.mulSuccSubTransducer`: combined transducer computing the base-$b$
  expansion of $((b + 1)n) \ominus_b n$ (`ofDigits_mulSuccSub_transduce`).
- `Papers.arxiv_2506_09509.MulSub3State`, `Papers.arxiv_2506_09509.mulSuccSub3Transducer`:
  collapsed three-state transducer computing
  $\overline{\overline{((b + 1)n) \ominus_b n}}$, matching `negBaseXor3Transducer` up to state
  relabeling (`MulSub3State.toNegXor3`).
- `Papers.arxiv_2506_09509.digitClampOne_baseSub_mul_succ_eq_negBaseXor`:
  main identity $\overline{\overline{((b+1)n) \ominus_b n}} = n \oplus_{-b} (-n)$ for all
  $2 \le b$ and $n \in \mathbb{N}$.
- `Papers.arxiv_2506_09509.xor_three_mul_eq_negBaseXor_two`:
  binary specialization $n \oplus (3n) = n \oplus_{-2} (-n)$ for all $n \in \mathbb{N}$.
- `Papers.arxiv_2506_09509.oeis_A178729_first_ten`,
  `Papers.arxiv_2506_09509.oeis_A178729_table_ten_to_fourteen`:
  exact evaluation of the initial terms and table entries from Section 1.

## Source correspondence

- `\label{eqn:t1}` (`ms.tex`): `mulSuccTransducer`,
  `ofDigits_mulSucc_transduce`.
- `\label{eqn:t2}` (`ms.tex`): `mulSuccSubTransducer`,
  `ofDigits_mulSuccSub_transduce`.
- Three-state clamped transducer (`ms.tex`:630-658):
  `MulSub3State`, `mulSuccSub3Transducer`.
- `\label{thm:main}`, `\label{equ:generalresultrestate}`
  (`ms.tex`): `digitClampOne_baseSub_mul_succ_eq_negBaseXor`.
- `\label{equ:originalconjecture}` (`ms.tex`):
  `xor_three_mul_eq_negBaseXor_two`, `oeis_A178729_first_ten`,
  `oeis_A178729_table_ten_to_fourteen`, `negBaseDigits_ten_example`.
-/

public section

namespace Papers.arxiv_2506_09509

open PaperLib.Computability

/-! ### Multiplication by $b + 1$ and digitwise subtraction transducers -/

/-- Carry-transition function $c \mapsto \lfloor (a + c)/b \rfloor + a$ for multiplying by
$b + 1$ in base $b$. -/
def mulSuccStep (b : ℕ) (c a : ℕ) : ℕ :=
  (a + c) / b + a

theorem mulSuccStep_def (b c a : ℕ) : mulSuccStep b c a = (a + c) / b + a := by
  rfl

/-- Output digit function $(a + c) \bmod b$ for multiplying by $b + 1$ in base $b$. -/
def mulSuccOutput (b : ℕ) (c a : ℕ) : ℕ :=
  (a + c) % b

theorem mulSuccOutput_def (b c a : ℕ) : mulSuccOutput b c a = (a + c) % b := by
  rfl

/-- Transducer computing the base-$b$ expansion of $(b + 1)n$ from the base-$b$ expansion
of $n$. -/
def mulSuccTransducer (b : ℕ) : MealyTransducer ℕ ℕ ℕ where
  step := mulSuccStep b
  start := 0
  output := mulSuccOutput b

@[simp]
theorem mulSuccTransducer_step (b : ℕ) : (mulSuccTransducer b).step = mulSuccStep b := by rfl

@[simp]
theorem mulSuccTransducer_start (b : ℕ) : (mulSuccTransducer b).start = 0 := by rfl

@[simp]
theorem mulSuccTransducer_output (b : ℕ) :
    (mulSuccTransducer b).output = mulSuccOutput b := by rfl

/-- The carry invariant `c ≤ b` is preserved by `mulSuccStep b` whenever `a < b` and `2 ≤ b`. -/
theorem mulSucc_step_le {b : ℕ} (hb : 2 ≤ b) {c a : ℕ} (hc : c ≤ b) (ha : a < b) :
    mulSuccStep b c a ≤ b := by
  rw [mulSuccStep_def]
  have hlt : (a + c) / b < 2 := Nat.div_lt_iff_lt_mul (by omega) |>.mpr (by omega)
  omega

/-- Exact positional-carry invariant for `mulSuccTransducer b` running from carry `c` on any
digit word `w`. -/
theorem ofDigits_mulSucc_transduceFrom (b c : ℕ) (w : List ℕ) :
    Nat.ofDigits b ((mulSuccTransducer b).transduceFrom c w) +
        b ^ w.length * (mulSuccTransducer b).evalStateFrom c w =
      (b + 1) * Nat.ofDigits b w + c := by
  induction w generalizing c with
  | nil => simp
  | cons a w ih =>
    simp only [MealyTransducer.transduceFrom_cons, MealyTransducer.evalStateFrom_cons,
      mulSuccTransducer_step, mulSuccTransducer_output, mulSuccStep_def, mulSuccOutput_def,
      Nat.ofDigits_cons, List.length_cons]
    have h_ih := ih ((a + c) / b + a)
    have hmod : (a + c) % b + b * ((a + c) / b) = a + c := Nat.mod_add_div (a + c) b
    calc
      (a + c) % b + b * Nat.ofDigits b ((mulSuccTransducer b).transduceFrom ((a + c) / b + a) w) +
          b ^ (w.length + 1) * (mulSuccTransducer b).evalStateFrom ((a + c) / b + a) w
        = (a + c) % b + b *
            (Nat.ofDigits b ((mulSuccTransducer b).transduceFrom ((a + c) / b + a) w) +
              b ^ w.length * (mulSuccTransducer b).evalStateFrom ((a + c) / b + a) w) := by
          rw [pow_succ']
          ring
      _ = (a + c) % b + b * ((b + 1) * Nat.ofDigits b w + ((a + c) / b + a)) := by
          rw [h_ih]
      _ = ((a + c) % b + b * ((a + c) / b)) + b * a + b * (b + 1) * Nat.ofDigits b w := by
          ring
      _ = (b + 1) * (a + b * Nat.ofDigits b w) + c := by
          rw [hmod]
          ring

/-- Running `mulSuccTransducer b` on a padded base-$b$ expansion of $n$ of length
$L \ge (\mathrm{Nat.digits}\; b\; n).\mathrm{length} + 2$ produces the base-$b$ expansion of
$(b + 1)n$ and terminates in carry state `0`. -/
theorem ofDigits_mulSucc_transduce {b : ℕ} (hb : 2 ≤ b) (L n : ℕ)
    (hL : (Nat.digits b n).length + 2 ≤ L) :
    Nat.ofDigits b ((mulSuccTransducer b).transduce (paddedBaseDigits b L n)) = (b + 1) * n := by
  let w := paddedBaseDigits b L n
  have hinv := ofDigits_mulSucc_transduceFrom b 0 w
  rw [← mulSuccTransducer_start b, ← MealyTransducer.transduce_def,
    ← MealyTransducer.evalState_def, ofDigits_paddedBaseDigits hb] at hinv
  simp only [mulSuccTransducer_start, add_zero] at hinv
  have hlen : (Nat.digits b n).length + 2 ≤ w.length :=
    hL.trans (le_length_paddedBaseDigits b L n)
  have hlt : (b + 1) * n < b ^ w.length := by
    have hb2 : b + 1 < b ^ 2 := by nlinarith
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using pow_pos (by omega : 0 < b) w.length
    · have hn_lt : n < b ^ (Nat.digits b n).length := Nat.lt_base_pow_length_digits (by omega)
      calc
        (b + 1) * n < b ^ 2 * b ^ (Nat.digits b n).length := Nat.mul_lt_mul'' hb2 hn_lt
        _ = b ^ ((Nat.digits b n).length + 2) := by rw [← pow_add, add_comm]
        _ ≤ b ^ w.length := Nat.pow_le_pow_right (by omega) hlen
  have hstate0 : (mulSuccTransducer b).evalState w = 0 := by
    by_contra hne
    have hpos : 1 ≤ (mulSuccTransducer b).evalState w := Nat.pos_of_ne_zero hne
    have hge : b ^ w.length ≤ b ^ w.length * (mulSuccTransducer b).evalState w :=
      Nat.le_mul_of_pos_right _ hpos
    omega
  rw [hstate0, mul_zero, add_zero] at hinv
  exact hinv

/-- Combined transducer computing the base-$b$ expansion of $((b + 1)n) \ominus_b n$ directly from
the base-$b$ expansion of $n$, with output `c % b` in carry state `c`. -/
def mulSuccSubTransducer (b : ℕ) : MealyTransducer ℕ ℕ ℕ where
  step := mulSuccStep b
  start := 0
  output c _ := c % b

@[simp]
theorem mulSuccSubTransducer_step (b : ℕ) :
    (mulSuccSubTransducer b).step = mulSuccStep b := by rfl

@[simp]
theorem mulSuccSubTransducer_start (b : ℕ) :
    (mulSuccSubTransducer b).start = 0 := by rfl

@[simp]
theorem mulSuccSubTransducer_output (b : ℕ) (c a : ℕ) :
    (mulSuccSubTransducer b).output c a = c % b := by rfl

private lemma mod_add_sub_mod_eq_mod {b a c : ℕ} (ha : a < b) :
    ((a + c) % b + b - a) % b = c % b := by
  have hb : 0 < b := Nat.zero_lt_of_lt ha
  set r := c % b
  have hr : r < b := Nat.mod_lt c hb
  have hdiv : c = b * (c / b) + r := (Nat.div_add_mod c b).symm
  have hac : (a + c) % b = (a + r) % b := by
    rw [hdiv, show a + (b * (c / b) + r) = (a + r) + b * (c / b) by ring, Nat.add_mul_mod_self_left]
  rw [hac]
  by_cases hsum : a + r < b
  · rw [Nat.mod_eq_of_lt hsum]
    have hsub : a + r + b - a = r + b * 1 := by omega
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · have hsum' : (a + r) % b = a + r - b := by
      have h1 : a + r = (a + r - b) + b * 1 := by omega
      have hlt : a + r - b < b := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hsum']
    have hsub : a + r - b + b - a = r := by omega
    rw [hsub, Nat.mod_eq_of_lt hr]

private lemma mulSuccSub_transduceFrom_eq_zipWith {b : ℕ} (c : ℕ) (w : List ℕ)
    (hw : ∀ a ∈ w, a < b) :
    (mulSuccSubTransducer b).transduceFrom c w =
      List.zipWith (fun x y => (x + b - y) % b) ((mulSuccTransducer b).transduceFrom c w) w := by
  induction w generalizing c with
  | nil => simp
  | cons a w ih =>
    have ha : a < b := hw a List.mem_cons_self
    have hw' : ∀ x ∈ w, x < b := fun x hx => hw x (List.mem_cons_of_mem a hx)
    simp only [MealyTransducer.transduceFrom_cons, mulSuccSubTransducer_step,
      mulSuccSubTransducer_output, mulSuccTransducer_step, mulSuccTransducer_output,
      mulSuccOutput_def, List.zipWith_cons_cons]
    congr 1
    · exact (mod_add_sub_mod_eq_mod ha).symm
    · exact ih (mulSuccStep b c a) hw'

/-- Running `mulSuccSubTransducer b` on a padded base-$b$ expansion of $n$ of length
$L \ge (\mathrm{Nat.digits}\; b\; n).\mathrm{length} + 2$ produces the base-$b$ expansion of
$((b + 1)n) \ominus_b n$. -/
theorem ofDigits_mulSuccSub_transduce {b : ℕ} (hb : 2 ≤ b) (L n : ℕ)
    (hL : (Nat.digits b n).length + 2 ≤ L) :
    Nat.ofDigits b ((mulSuccSubTransducer b).transduce (paddedBaseDigits b L n)) =
      baseSub b ((b + 1) * n) n := by
  let w := paddedBaseDigits b L n
  have hw : ∀ d ∈ w, d < b := fun d hd => mem_paddedBaseDigits_lt (by omega) L n d hd
  have hzip :
      (mulSuccSubTransducer b).transduce w =
        List.zipWith (fun x y => (x + b - y) % b) ((mulSuccTransducer b).transduce w) w := by
    simpa only [MealyTransducer.transduce_def, mulSuccSubTransducer_start,
      mulSuccTransducer_start] using mulSuccSub_transduceFrom_eq_zipWith 0 w hw
  have hw1 : ∀ d ∈ (mulSuccTransducer b).transduce w, d < b :=
    mem_transduce_of_inv_on (mulSuccTransducer b) (fun _ => True) (· < b) (· < b)
      trivial (fun _ _ _ _ => trivial) (fun c a _ _ => Nat.mod_lt _ (by omega)) w hw
  have hlen : ((mulSuccTransducer b).transduce w).length = w.length := by simp
  rw [hzip, ← baseSub_eq_ofDigits_zipWith hb hlen hw1 hw,
    ofDigits_mulSucc_transduce hb L n hL, ofDigits_paddedBaseDigits hb]

/-! ### Clamping to $\{0, 1\}$, three-state collapse, and main theorem -/

/-- Transducer computing $\overline{\overline{((b + 1)n) \ominus_b n}}$ from the base-$b$
expansion of $n$, clamping each output digit of `mulSuccSubTransducer b` via `min · 1`. -/
def clampedMulSuccSubTransducer (b : ℕ) : MealyTransducer ℕ ℕ ℕ :=
  (mulSuccSubTransducer b).mapOutput (min · 1)

theorem clampedMulSuccSubTransducer_def (b : ℕ) :
    clampedMulSuccSubTransducer b = (mulSuccSubTransducer b).mapOutput (min · 1) := by
  rfl

/-- The three collapsed carry classes (`0`, `0 < c < b`, and `b`) for
$\overline{\overline{((b + 1)n) \ominus_b n}}$. -/
inductive MulSub3State : Type
  /-- Zero carry `c = 0`. -/
  | zero
  /-- Intermediate carry `0 < c < b`. -/
  | mid
  /-- Top carry `c = b`. -/
  | top
  deriving DecidableEq, Repr

/-- Relabeling isomorphism between `MulSub3State` and `NegXor3State`. -/
def MulSub3State.toNegXor3 : MulSub3State → NegXor3State
  | .zero => .s00
  | .mid => .s10
  | .top => .s11

/-- Transition function of the collapsed three-state transducer for
$\overline{\overline{((b + 1)n) \ominus_b n}}$. -/
def mulSuccSub3Step (b : ℕ) : MulSub3State → ℕ → MulSub3State
  | .zero, a => if a = 0 then .zero else .mid
  | .mid, a => if a = 0 then .zero else if a < b - 1 then .mid else .top
  | .top, a => if a < b - 1 then .mid else .top

/-- Output function of the collapsed three-state transducer for
$\overline{\overline{((b + 1)n) \ominus_b n}}$. -/
def mulSuccSub3Output : MulSub3State → ℕ → ℕ
  | .zero, _ => 0
  | .mid, _ => 1
  | .top, _ => 0

theorem mulSuccSub3Step_def (b : ℕ) (q : MulSub3State) (a : ℕ) :
    mulSuccSub3Step b q a = match q with
      | .zero => if a = 0 then .zero else .mid
      | .mid => if a = 0 then .zero else if a < b - 1 then .mid else .top
      | .top => if a < b - 1 then .mid else .top := by
  cases q <;> rfl

theorem mulSuccSub3Output_def (q : MulSub3State) (a : ℕ) :
    mulSuccSub3Output q a = match q with
      | .zero => 0
      | .mid => 1
      | .top => 0 := by
  cases q <;> rfl

/-- Collapsed three-state transducer computing $\overline{\overline{((b + 1)n) \ominus_b n}}$
from the base-$b$ expansion of $n$. -/
def mulSuccSub3Transducer (b : ℕ) : MealyTransducer MulSub3State ℕ ℕ where
  step := mulSuccSub3Step b
  start := .zero
  output := mulSuccSub3Output

@[simp]
theorem mulSuccSub3Transducer_step (b : ℕ) :
    (mulSuccSub3Transducer b).step = mulSuccSub3Step b := by rfl

@[simp]
theorem mulSuccSub3Transducer_start (b : ℕ) :
    (mulSuccSub3Transducer b).start = .zero := by rfl

@[simp]
theorem mulSuccSub3Transducer_output (b : ℕ) :
    (mulSuccSub3Transducer b).output = mulSuccSub3Output := by rfl

/-- Collapse map sending carry state `c ≤ b` to `MulSub3State`. -/
def mulSuccSubCollapse (b c : ℕ) : MulSub3State :=
  if c = 0 then .zero else if c < b then .mid else .top

private lemma clampedMulSuccSub_transduce_eq_three {b : ℕ} (hb : 2 ≤ b)
    (w : List ℕ) (hw : ∀ a ∈ w, a < b) :
    (clampedMulSuccSubTransducer b).transduce w = (mulSuccSub3Transducer b).transduce w := by
  refine transduce_eq_of_sim_inv_on (· ≤ b) (mulSuccSubCollapse b) (· < b)
    (by simp [clampedMulSuccSubTransducer_def])
    (by simp [clampedMulSuccSubTransducer_def, mulSuccSubCollapse])
    (fun c a hc ha => by
      simpa only [clampedMulSuccSubTransducer_def, MealyTransducer.mapOutput_step,
        mulSuccSubTransducer_step] using mulSucc_step_le hb hc ha)
    ?_ ?_ w hw
  · intro c a hc ha
    simp only [clampedMulSuccSubTransducer_def, MealyTransducer.mapOutput_step,
      mulSuccSubTransducer_step, mulSuccStep_def, mulSuccSub3Transducer_step, mulSuccSub3Step_def,
      mulSuccSubCollapse]
    by_cases hc0 : c = 0
    · subst hc0
      have hdiv : (a + 0) / b = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv, zero_add]
      by_cases ha0 : a = 0
      · subst ha0; simp
      · simp [ha0, ha]
    · by_cases hcb : c < b
      · by_cases ha0 : a = 0
        · subst ha0
          simp [hc0, hcb]
        · by_cases halt : a < b - 1
          · by_cases hsum_lt : a + c < b
            · have hdiv : (a + c) / b = 0 := Nat.div_eq_of_lt hsum_lt
              simp [hc0, hcb, ha0, halt, hdiv, ha]
            · have hge : b ≤ a + c := Nat.le_of_not_lt hsum_lt
              have hlt2 : a + c < 2 * b := by omega
              have hdiv1 : 1 ≤ (a + c) / b := Nat.div_pos hge (by omega)
              have hdiv2 : (a + c) / b < 2 := Nat.div_lt_iff_lt_mul (by omega) |>.mpr hlt2
              have hdiv : (a + c) / b = 1 := by omega
              have hltb : 1 + a < b := by omega
              simp [hc0, hcb, ha0, halt, hdiv, hltb]
          · have hge : b ≤ a + c := by omega
            have hlt2 : a + c < 2 * b := by omega
            have hdiv1 : 1 ≤ (a + c) / b := Nat.div_pos hge (by omega)
            have hdiv2 : (a + c) / b < 2 := Nat.div_lt_iff_lt_mul (by omega) |>.mpr hlt2
            have hdiv : (a + c) / b = 1 := by omega
            have hsum : 1 + a = b := by omega
            simp [hc0, hcb, ha0, halt, hdiv, hsum, show ¬ (b = 0) by omega]
      · have hcb_eq : c = b := by omega
        subst hcb_eq
        have hsum : a + c = a + c * 1 := by ring
        have hdiv : (a + c) / c = 1 := by
          rw [hsum, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
        simp only [hc0, ite_false, lt_irrefl, hdiv]
        split_ifs <;> first | rfl | omega
  · intro c a hc ha
    simp only [clampedMulSuccSubTransducer_def, MealyTransducer.mapOutput_output,
      mulSuccSubTransducer_output, mulSuccSub3Transducer_output, mulSuccSub3Output_def,
      mulSuccSubCollapse]
    by_cases hc0 : c = 0
    · subst hc0; simp
    · by_cases hcb : c < b
      · have hmod : c % b = c := Nat.mod_eq_of_lt hcb
        have hmin : min c 1 = 1 := by omega
        simp [hc0, hcb, hmod, hmin]
      · have hcb_eq : c = b := by omega
        subst hcb_eq
        simp [hc0]

private lemma mulSuccSub3_transduce_eq_negBaseXor3 (b : ℕ) (w : List ℕ) :
    (mulSuccSub3Transducer b).transduce w = (negBaseXor3Transducer b).transduce w := by
  refine transduce_eq_of_sim_on MulSub3State.toNegXor3 (fun _ => True)
    (by simp [MulSub3State.toNegXor3]) ?_ ?_ w (fun _ _ => trivial)
  · intro q a _
    cases q <;> simp only [mulSuccSub3Transducer_step, mulSuccSub3Step_def,
      negBaseXor3Transducer_step, negBaseXor3Step_def, MulSub3State.toNegXor3] <;>
      split_ifs <;> rfl
  · intro q a _
    cases q <;> simp [mulSuccSub3Transducer_output, mulSuccSub3Output_def,
      negBaseXor3Transducer_output, negBaseXor3Output_def, MulSub3State.toNegXor3]

/-- For every base $b \ge 2$ and every $n \in \mathbb{N}$,
$$\overline{\overline{((b + 1)n) \ominus_b n}} = n \oplus_{-b} (-n).$$ -/
theorem digitClampOne_baseSub_mul_succ_eq_negBaseXor {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    digitClampOne b (baseSub b ((b + 1) * n) n) = negBaseXor b n (-n) := by
  set L := (Nat.digits b n).length + 2
  have hL : (Nat.digits b n).length + 2 ≤ L := le_rfl
  let w := paddedBaseDigits b L n
  have hw : ∀ d ∈ w, d < b := fun d hd => mem_paddedBaseDigits_lt (by omega) L n d hd
  have hsub_out : ∀ d ∈ (mulSuccSubTransducer b).transduce w, d < b :=
    mem_transduce_of_inv_on (mulSuccSubTransducer b) (fun _ => True) (· < b) (· < b)
      trivial (fun _ _ _ _ => trivial) (fun c _ _ _ => Nat.mod_lt _ (by omega)) w hw
  calc
    digitClampOne b (baseSub b ((b + 1) * n) n)
      = digitClampOne b (Nat.ofDigits b ((mulSuccSubTransducer b).transduce w)) := by
          rw [ofDigits_mulSuccSub_transduce hb L n hL]
    _ = Nat.ofDigits b (((mulSuccSubTransducer b).transduce w).map (min · 1)) :=
          digitClampOne_eq_ofDigits_map hb hsub_out
    _ = Nat.ofDigits b ((clampedMulSuccSubTransducer b).transduce w) := by
          rw [clampedMulSuccSubTransducer_def, MealyTransducer.mapOutput_transduce]
    _ = Nat.ofDigits b ((mulSuccSub3Transducer b).transduce w) := by
          rw [clampedMulSuccSub_transduce_eq_three hb w hw]
    _ = Nat.ofDigits b ((negBaseXor3Transducer b).transduce w) := by
          rw [mulSuccSub3_transduce_eq_negBaseXor3]
    _ = negBaseXor b n (-n) := ofDigits_negBaseXor3_transduce hb L n hL

/-- Specialization at $b = 2$ (OEIS A178729): for every $n \in \mathbb{N}$,
$$n \oplus (3n) = n \oplus_{-2} (-n).$$ -/
theorem xor_three_mul_eq_negBaseXor_two (n : ℕ) :
    Nat.xor n (3 * n) = negBaseXor 2 n (-n) := by
  rw [← digitClampOne_baseSub_two n]
  exact digitClampOne_baseSub_mul_succ_eq_negBaseXor (by omega) n

/-! ### OEIS A178729 examples and guard-overlap witness at $b = 1$ -/

/-- Exact values of $n \oplus_{-2} (-n)$ for $n = 1, \dots, 10$ (OEIS A178729). -/
theorem oeis_A178729_first_ten :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map fun n : ℕ => negBaseXor 2 n (-n)) =
      [2, 4, 10, 8, 10, 20, 18, 16, 18, 20] := by
  simp only [← xor_three_mul_eq_negBaseXor_two]
  decide

/-- Exact values of $n \oplus_{-2} (-n)$ for $n = 10, 11, 12, 13, 14$ from the introduction
table. -/
theorem oeis_A178729_table_ten_to_fourteen :
    ([10, 11, 12, 13, 14].map fun n : ℕ => negBaseXor 2 n (-n)) =
      [20, 42, 40, 42, 36] := by
  simp only [← xor_three_mul_eq_negBaseXor_two]
  decide

/-- Concrete positive and negative base-$(-2)$ expansions for $n = 10$ from the introduction
table: `10 = 11110_{-2}` (`[0, 1, 1, 1, 1]` least-significant first) and `-10 = 1010_{-2}`
(`[0, 1, 0, 1]` least-significant first). -/
theorem negBaseDigits_ten_example :
    negBaseDigits 2 10 = [0, 1, 1, 1, 1] ∧ negBaseDigits 2 (-10) = [0, 1, 0, 1] := by
  have h10 : negBaseDigits 2 10 = [0, 1, 1, 1, 1] := by
    refine ofDigits_neg_inj_of_len_eq (by omega) ?_
      (fun d hd => negBaseDigits_lt_base (by omega) 10 hd) (by decide) ?_
    · rw [negBaseDigits_of_ne_zero (by omega) (by decide)]
      rw [negBaseDigits_of_ne_zero (by omega) (by decide)]
      rw [negBaseDigits_of_ne_zero (by omega) (by decide)]
      rw [negBaseDigits_of_ne_zero (by omega) (by decide)]
      rw [negBaseDigits_of_ne_zero (by omega) (by decide)]
      simp
    · rw [ofDigits_negBaseDigits (by omega)]
      decide
  have hm10 : negBaseDigits 2 (-10) = [0, 1, 0, 1] := by
    refine ofDigits_neg_inj_of_len_eq (by omega) ?_
      (fun d hd => negBaseDigits_lt_base (by omega) (-10) hd) (by decide) ?_
    · rw [negBaseDigits_of_ne_zero (by omega) (by decide)]
      rw [negBaseDigits_of_ne_zero (by omega) (by decide)]
      rw [negBaseDigits_of_ne_zero (by omega) (by decide)]
      rw [negBaseDigits_of_ne_zero (by omega) (by decide)]
      simp
    · rw [ofDigits_negBaseDigits (by omega)]
      decide
  exact ⟨h10, hm10⟩

/-- At $b = 1$, the `0`-guard and `(b - 1)`-guard on transitions out of the middle state `s10`
in `negBaseXor3Step` coincide at `d = 0`, whereas for $2 \le b$ the three guards `d = 0`,
`0 < d < b - 1`, and `d = b - 1` form a disjoint partition of `{d | d < b}`. -/
theorem lem1_guards_overlap_at_one :
    (0 : ℕ) = 1 - 1 ∧
      (∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, d < b →
        (d = 0 ∧ ¬ (0 < d ∧ d < b - 1) ∧ d ≠ b - 1) ∨
        (d ≠ 0 ∧ (0 < d ∧ d < b - 1) ∧ d ≠ b - 1) ∨
        (d ≠ 0 ∧ ¬ (0 < d ∧ d < b - 1) ∧ d = b - 1)) := by
  refine ⟨rfl, fun b hb d hd => ?_⟩
  omega

end Papers.arxiv_2506_09509
