module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A generalization of
   Deterministic Finite Automata related to discharging", arXiv:2506.14072 (v1),
   https://arxiv.org/abs/2506.14072v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14072.ChargeTransition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Four-State Fredholm–Rueppel Discharging DFAO and Its Rational and Integer Sequences

This module formalizes the four-state uniform-half-weight Discharging DFAO related to the
Fredholm–Rueppel characteristic sequence of powers of `2`, together with its rational
reduced-charge sequence `d(n)` and scaled integer sequence `e(n)`, following John M. Campbell
(`arXiv:2506.14072v1`) under standard Lean axioms:

- `fredholmRueppelStep`, `fredholmRueppelDFAO`, `fredholmRueppelDDFAO`, `fredholmRueppelDDFA`: the
  four-state automaton over `Fin 2` with uniform discharging weights `1 / 2` and unit outputs, plus
  intermediate contemporary-charge evaluations on `[1, 0, 1, 0]` and formal reduced transition
  `(7 / 8 : ℚ) • Finsupp.single 2 1`.
- `dWord`, `dSeq`, `eWordScale`, `eWord`, `eSeq`: closed-form formulas across `11s`, `10^ℓ`, and
  `10^ℓ 1 s`, initial prefixes, dyadic recurrences `e(2n) = e(n)`,
  `e(4n + 1) ∈ {e(2n), 2 e(2n + 1) + 1}`, and `e(4n + 3) ∈ {e(2n), e(2n + 1)}` (`n ≥ 1`), and
  asymptotic branch behavior.

## Main declarations

- `Papers.arxiv_2506_14072.fredholmRueppelStep`, `Papers.arxiv_2506_14072.fredholmRueppelDFAO`,
  `Papers.arxiv_2506_14072.fredholmRueppelDDFAO`, `Papers.arxiv_2506_14072.fredholmRueppelDDFA`
- `Papers.arxiv_2506_14072.fredholmRueppelDDFAO_chargeTransition_1010`,
  `Papers.arxiv_2506_14072.fredholmRueppelDDFAO_reducedChargeTransition_1010`
- `Papers.arxiv_2506_14072.dWord`, `Papers.arxiv_2506_14072.dSeq`,
  `Papers.arxiv_2506_14072.eWordScale`, `Papers.arxiv_2506_14072.eWord`,
  `Papers.arxiv_2506_14072.eSeq`
- `Papers.arxiv_2506_14072.eSeq_two_mul`, `Papers.arxiv_2506_14072.eSeq_four_mul_add_one`,
  `Papers.arxiv_2506_14072.eSeq_four_mul_add_three`,
  `Papers.arxiv_2506_14072.eSeq_four_mul_add_three_eq_two_mul_add_one`

## Source correspondence

- `DischargingDFAv193.tex` (`arXiv:2506.14072v1`):
  `\label{extuplecharge}` and `\eqref{displaytuplecharge}` (lines 489–713), formal reduced
  transition example (lines 743–748), and `\label{exeseq}`, `\eqref{drelation1}`,
  `\eqref{drelation3}`, `\eqref{numericaleseq}`, `\eqref{e2nen}`, `\eqref{e4nplus1}`,
  `\eqref{e4np3}` (lines 887–939).

## Formalization Notes

- In `DischargingDFAv193.tex` (`arXiv:2506.14072v1`), lines 935–938 follow `\eqref{e4np3}`
  ($e(4n + 3) \in \{e(2n), e(2n + 1)\}$ for $n \in \mathbb{N}$) with *"and similarly with respect
  to \eqref{e4np3}"* after stating that neither branch of `\eqref{e4nplus1}` holds for all
  sufficiently large $n$. While $e(4n + 3) = e(2n)$ indeed fails for arbitrarily large $n$
  (`not_eventually_eSeq_four_mul_add_three_eq_two_mul`), the second option $e(4n + 3) = e(2n + 1)$
  holds identically for every $n \ge 1$ (`eSeq_four_mul_add_three_eq_two_mul_add_one`).
-/

public section

namespace Papers.arxiv_2506_14072

open TauCeti

/-! ### Four-state Fredholm–Rueppel automaton with uniform discharging weights -/

/-- Transition function on `Fin 4` over `Fin 2` whose state `3` recognizes binary words `10^ℓ`
(`ℓ ≥ 1`, positive powers of `2`) and whose state `2` is an absorbing sink. -/
def fredholmRueppelStep : Fin 4 → Fin 2 → Fin 4
  | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 3 | 1, 1 => 2 | 2, _ => 2 | 3, 0 => 3 | 3, 1 => 2

theorem fredholmRueppelStep_def (q : Fin 4) (a : Fin 2) :
    fredholmRueppelStep q a = match q, a with
      | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 3 | 1, 1 => 2 | 2, _ => 2 | 3, 0 => 3 | 3, 1 => 2 := by
  rfl

@[simp] theorem fredholmRueppelStep_zero_zero : fredholmRueppelStep 0 0 = 2 := by rfl
@[simp] theorem fredholmRueppelStep_zero_one : fredholmRueppelStep 0 1 = 1 := by rfl
@[simp] theorem fredholmRueppelStep_one_zero : fredholmRueppelStep 1 0 = 3 := by rfl
@[simp] theorem fredholmRueppelStep_one_one : fredholmRueppelStep 1 1 = 2 := by rfl
@[simp] theorem fredholmRueppelStep_two (a : Fin 2) : fredholmRueppelStep 2 a = 2 := by
  fin_cases a <;> rfl
@[simp] theorem fredholmRueppelStep_three_zero : fredholmRueppelStep 3 0 = 3 := by rfl
@[simp] theorem fredholmRueppelStep_three_one : fredholmRueppelStep 3 1 = 2 := by rfl

/-- Four-state `DFAO` over `Fin 2` with transition `fredholmRueppelStep`, initial state `0`, and
constant state output `1 : ℚ`. -/
def fredholmRueppelDFAO : DFAO (Fin 2) (Fin 4) ℚ :=
  { step := fredholmRueppelStep, start := 0, output := fun _ ↦ 1 }

theorem fredholmRueppelDFAO_def :
    fredholmRueppelDFAO = { step := fredholmRueppelStep, start := 0, output := fun _ ↦ 1 } := by
  rfl
@[simp] theorem fredholmRueppelDFAO_step : fredholmRueppelDFAO.step = fredholmRueppelStep := by rfl
@[simp] theorem fredholmRueppelDFAO_start : fredholmRueppelDFAO.start = 0 := by rfl
@[simp] theorem fredholmRueppelDFAO_output (q : Fin 4) : fredholmRueppelDFAO.output q = 1 := by rfl

/-- On powers of `2`, `fredholmRueppelDFAO` reaches state `1` at `2 ^ 0` and state `3` at every
positive power `2 ^ ℓ` (`ℓ ≥ 1`). -/
theorem fredholmRueppelDFAO_eval_two_pow (l : ℕ) :
    fredholmRueppelDFAO.eval (binaryExpansionWord (2 ^ l)) = if l = 0 then 1 else 3 := by
  have h3 : ∀ k : ℕ, fredholmRueppelDFAO.evalFrom 3 (List.replicate k 0) = 3 := fun k ↦ by
    induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]
  rw [binaryExpansionWord_two_pow]
  cases l with | zero => simp | succ m => simp [List.replicate_succ, h3 m]

/-- Four-state `DDFAO` equipping `fredholmRueppelDFAO` with uniform discharging weights `1 / 2`. -/
def fredholmRueppelDDFAO : DDFAO (Fin 2) (Fin 4) ℚ :=
  DDFAO.ofErase fredholmRueppelDFAO (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ s ↦ by
      have h : (Finset.univ : Finset (Fin 2)).erase s = {1 - s} := by fin_cases s <;> decide
      rw [h, Finset.sum_singleton]; norm_num)

@[simp] theorem fredholmRueppelDDFAO_toDFAO :
    fredholmRueppelDDFAO.toDFAO = fredholmRueppelDFAO := by simp [fredholmRueppelDDFAO]
theorem fredholmRueppelDDFAO_step : fredholmRueppelDDFAO.step = fredholmRueppelStep := by simp
theorem fredholmRueppelDDFAO_start : fredholmRueppelDDFAO.start = 0 := by simp
theorem fredholmRueppelDDFAO_output (q : Fin 4) : fredholmRueppelDDFAO.output q = 1 := by simp
@[simp] theorem fredholmRueppelDDFAO_nCurrent (q : Fin 4) (s : Fin 2) :
    fredholmRueppelDDFAO.nCurrent q s = 1 / 2 := by simp [fredholmRueppelDDFAO]
@[simp] theorem fredholmRueppelDDFAO_nNotCurrent (q : Fin 4) (s : Fin 2) :
    fredholmRueppelDDFAO.nNotCurrent q s = 1 / 2 := by simp [fredholmRueppelDDFAO]

/-- Underlying `DDFA` of `fredholmRueppelDDFAO`. -/
def fredholmRueppelDDFA : DDFA (Fin 2) (Fin 4) := fredholmRueppelDDFAO.toDDFA ∅

theorem fredholmRueppelDDFA_def : fredholmRueppelDDFA = fredholmRueppelDDFAO.toDDFA ∅ := by rfl
@[simp] theorem fredholmRueppelDDFA_step : fredholmRueppelDDFA.step = fredholmRueppelStep := by
  simp [fredholmRueppelDDFA]
@[simp] theorem fredholmRueppelDDFA_start : fredholmRueppelDDFA.start = 0 := by
  simp [fredholmRueppelDDFA]
@[simp] theorem fredholmRueppelDDFA_nCurrent (q : Fin 4) (s : Fin 2) :
    fredholmRueppelDDFA.nCurrent q s = 1 / 2 := by simp [fredholmRueppelDDFA]
@[simp] theorem fredholmRueppelDDFA_nNotCurrent (q : Fin 4) (s : Fin 2) :
    fredholmRueppelDDFA.nNotCurrent q s = 1 / 2 := by simp [fredholmRueppelDDFA]

private def frChargeStep (qCur : Fin 4) (a : Fin 2) (c : Fin 4 → ℚ) (q' : Fin 4) : ℚ :=
  (if q' = qCur then 0 else c q') + c qCur / 2 *
    ((if fredholmRueppelStep qCur a = q' then 1 else 0) +
      if fredholmRueppelStep qCur (1 - a) = q' then 1 else 0)

private lemma contemporaryChargeStep_eq_frChargeStep (qCur : Fin 4) (a : Fin 2) (c : Fin 4 → ℚ) :
    fredholmRueppelDDFA.contemporaryChargeStep qCur a c = frChargeStep qCur a c := by
  funext q'; rw [DDFA.contemporaryChargeStep_eq_finset, DDFA.chargeStepFin_def]
  have herase : (Finset.univ : Finset (Fin 2)).erase a = {1 - a} := by fin_cases a <;> decide
  rw [fredholmRueppelDDFA_step, herase, Finset.filter_singleton]
  simp only [fredholmRueppelDDFA_nCurrent, fredholmRueppelDDFA_nNotCurrent, frChargeStep]
  split_ifs <;> simp <;> ring

private def frEvalPair (w : List (Fin 2)) : Fin 4 × (Fin 4 → ℚ) :=
  w.foldl (fun p a ↦ (fredholmRueppelStep p.1 a, frChargeStep p.1 a p.2))
    (0, fun q' ↦ if q' = 0 then 1 else 0)

private lemma evalChargePairFrom_init_eq (w : List (Fin 2)) :
    fredholmRueppelDDFA.evalChargePairFrom 0 (initCharge 0) w = frEvalPair w := by
  have hfold : ∀ (q : Fin 4) (c : Fin 4 → ℚ) (u : List (Fin 2)),
      fredholmRueppelDDFA.evalChargePairFrom q c u =
        u.foldl (fun p a ↦ (fredholmRueppelStep p.1 a, frChargeStep p.1 a p.2)) (q, c) := by
    intro q c u; induction u generalizing q c with
    | nil => simp
    | cons a u ih =>
      rw [DDFA.evalChargePairFrom_cons, List.foldl_cons, fredholmRueppelDDFA_step,
        contemporaryChargeStep_eq_frChargeStep, ih]
  rw [show initCharge (0 : Fin 4) = fun q' ↦ if q' = 0 then 1 else 0 from
    funext (initCharge_apply 0), hfold]; rfl

private lemma trace1010_eq (i : ℕ) {q₀ : Fin 4} {f : Fin 4 → ℚ}
    (hq : (frEvalPair ([1, 0, 1, 0].take i)).1 = q₀)
    (hf : ∀ q, (frEvalPair ([1, 0, 1, 0].take i)).2 q = f q) :
    fredholmRueppelDDFAO.evalFrom 0 ([1, 0, 1, 0].take i) = q₀ ∧
      fredholmRueppelDDFAO.contemporaryCharge 0 [1, 0, 1, 0] i = f := by
  rw [← DDFAO.evalFrom_toDDFA _ ∅, DDFAO.contemporaryCharge_def, ← fredholmRueppelDDFA_def,
    DDFA.contemporaryCharge_def, DDFA.chargeDistFrom_def,
    ← DDFA.evalChargePairFrom_fst _ 0 (initCharge 0), evalChargePairFrom_init_eq]
  exact ⟨hq, funext hf⟩

private lemma fredholmRueppelDDFAO_chargeTransition_zero_eq (w : List (Fin 2)) :
    fredholmRueppelDDFAO.chargeTransition 0 w =
      ((frEvalPair w).1, (frEvalPair w).2 (frEvalPair w).1) := by
  rw [DDFAO.chargeTransition_def, ← fredholmRueppelDDFA_def, DDFA.chargeTransition_def,
    DDFA.chargeDistFrom_def, ← DDFA.evalChargePairFrom_fst _ 0 (initCharge 0),
    evalChargePairFrom_init_eq]

/-! ### Step-by-step evaluation on `1010` and formal reduced transition -/

/-- Step `i = 0` on `[1, 0, 1, 0]`: state `0`, contemporary charge `(1, 0, 0, 0)`. -/
theorem fredholmRueppelDDFAO_contemporaryCharge_1010_zero :
    fredholmRueppelDDFAO.evalFrom 0 ([1, 0, 1, 0].take 0) = 0 ∧
      fredholmRueppelDDFAO.contemporaryCharge 0 [1, 0, 1, 0] 0 =
        fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 :=
  trace1010_eq 0 (by decide) fun q ↦ by fin_cases q <;> norm_num [frEvalPair, frChargeStep]

/-- Step `i = 1` on `[1, 0, 1, 0]`: state `1`, contemporary charge `(0, 1 / 2, 1 / 2, 0)`. -/
theorem fredholmRueppelDDFAO_contemporaryCharge_1010_one :
    fredholmRueppelDDFAO.evalFrom 0 ([1, 0, 1, 0].take 1) = 1 ∧
      fredholmRueppelDDFAO.contemporaryCharge 0 [1, 0, 1, 0] 1 =
        fun | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => 0 :=
  trace1010_eq 1 (by decide) fun q ↦ by fin_cases q <;> norm_num [frEvalPair, frChargeStep]

/-- Step `i = 2` on `[1, 0, 1, 0]`: state `3`, contemporary charge `(0, 0, 3 / 4, 1 / 4)`. -/
theorem fredholmRueppelDDFAO_contemporaryCharge_1010_two :
    fredholmRueppelDDFAO.evalFrom 0 ([1, 0, 1, 0].take 2) = 3 ∧
      fredholmRueppelDDFAO.contemporaryCharge 0 [1, 0, 1, 0] 2 =
        fun | 0 => 0 | 1 => 0 | 2 => 3 / 4 | 3 => 1 / 4 :=
  trace1010_eq 2 (by decide) fun q ↦ by fin_cases q <;> norm_num [frEvalPair, frChargeStep]

/-- Step `i = 3` on `[1, 0, 1, 0]`: state `2`, contemporary charge `(0, 0, 7 / 8, 1 / 8)`. -/
theorem fredholmRueppelDDFAO_contemporaryCharge_1010_three :
    fredholmRueppelDDFAO.evalFrom 0 ([1, 0, 1, 0].take 3) = 2 ∧
      fredholmRueppelDDFAO.contemporaryCharge 0 [1, 0, 1, 0] 3 =
        fun | 0 => 0 | 1 => 0 | 2 => 7 / 8 | 3 => 1 / 8 :=
  trace1010_eq 3 (by decide) fun q ↦ by fin_cases q <;> norm_num [frEvalPair, frChargeStep]

/-- Step `i = 4` on `[1, 0, 1, 0]`: state `2`, contemporary charge `(0, 0, 7 / 8, 1 / 8)`. -/
theorem fredholmRueppelDDFAO_contemporaryCharge_1010_four :
    fredholmRueppelDDFAO.evalFrom 0 ([1, 0, 1, 0].take 4) = 2 ∧
      fredholmRueppelDDFAO.contemporaryCharge 0 [1, 0, 1, 0] 4 =
        fun | 0 => 0 | 1 => 0 | 2 => 7 / 8 | 3 => 1 / 8 :=
  trace1010_eq 4 (by decide) fun q ↦ by fin_cases q <;> norm_num [frEvalPair, frChargeStep]

/-- Charge-extended transition evaluation `δ^c(q_0, 1010) = (q_2, 7 / 8)`. -/
theorem fredholmRueppelDDFAO_chargeTransition_1010 :
    fredholmRueppelDDFAO.chargeTransition 0 [1, 0, 1, 0] = (2, 7 / 8) := by
  rw [fredholmRueppelDDFAO_chargeTransition_zero_eq]; norm_num [frEvalPair, frChargeStep]

/-- Formal reduced charge-extended transition evaluation `δ̄^c(q_0, 1010) = (7 / 8) q_2`. -/
theorem fredholmRueppelDDFAO_reducedChargeTransition_1010 :
    fredholmRueppelDDFAO.reducedChargeTransition 0 [1, 0, 1, 0] =
      (7 / 8 : ℚ) • Finsupp.single (2 : Fin 4) 1 := by
  rw [DDFAO.reducedChargeTransition_def, fredholmRueppelDDFAO_chargeTransition_1010]; simp

/-! ### The rational reduced-charge sequence `d(n)` -/

/-- Numerical reduced final charge of `fredholmRueppelDDFAO` from state `0` on `w`. -/
noncomputable def dWord (w : List (Fin 2)) : ℚ :=
  fredholmRueppelDDFAO.reducedOutputRat (fredholmRueppelDDFAO.reducedChargeTransition 0 w)

theorem dWord_def (w : List (Fin 2)) :
    dWord w =
      fredholmRueppelDDFAO.reducedOutputRat (fredholmRueppelDDFAO.reducedChargeTransition 0 w) := by
  rfl

@[simp] theorem dWord_eq_chargeTransition_snd (w : List (Fin 2)) :
    dWord w = (fredholmRueppelDDFAO.chargeTransition 0 w).2 := by
  rw [dWord_def, DDFAO.reducedOutputRat_reducedChargeTransition, fredholmRueppelDDFAO_output,
    one_mul]

/-- Rational sequence `d(n)` of reduced final charges on `binaryExpansionWord n`. -/
noncomputable def dSeq (n : ℕ) : ℚ := dWord (binaryExpansionWord n)

theorem dSeq_def (n : ℕ) : dSeq n = dWord (binaryExpansionWord n) := by rfl

private lemma evalChargePairFrom_two (c : Fin 4 → ℚ) (s : List (Fin 2)) :
    fredholmRueppelDDFA.evalChargePairFrom 2 c s = (2, c) := by
  have hstep : ∀ a : Fin 2, fredholmRueppelDDFA.contemporaryChargeStep 2 a c = c := fun a ↦ by
    funext q'; rw [contemporaryChargeStep_eq_frChargeStep]
    fin_cases a <;> fin_cases q' <;> simp [frChargeStep] <;> ring
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [DDFA.evalChargePairFrom_cons, fredholmRueppelDDFA_step, fredholmRueppelStep_two, hstep, ih]

private lemma evalChargePairFrom_three_replicate_zero (c : Fin 4 → ℚ) (k : ℕ) :
    (fredholmRueppelDDFA.evalChargePairFrom 3 c (List.replicate k 0)).1 = 3 ∧
      (fredholmRueppelDDFA.evalChargePairFrom 3 c (List.replicate k 0)).2 3 = c 3 / 2 ^ k ∧
      (fredholmRueppelDDFA.evalChargePairFrom 3 c (List.replicate k 0)).2 2 =
        c 2 + c 3 * (1 - 1 / 2 ^ k) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, DDFA.evalChargePairFrom_cons, fredholmRueppelDDFA_step,
      fredholmRueppelStep_three_zero]
    obtain ⟨h1, h3, h2⟩ := ih (fredholmRueppelDDFA.contemporaryChargeStep 3 0 c)
    have hc3 : fredholmRueppelDDFA.contemporaryChargeStep 3 0 c 3 = c 3 / 2 := by
      rw [contemporaryChargeStep_eq_frChargeStep]; simp [frChargeStep]
    have hc2 : fredholmRueppelDDFA.contemporaryChargeStep 3 0 c 2 = c 2 + c 3 / 2 := by
      rw [contemporaryChargeStep_eq_frChargeStep]; simp [frChargeStep]
    rw [hc3] at h3; rw [hc2, hc3] at h2
    exact ⟨h1, by rw [h3, pow_succ]; ring, by rw [h2, pow_succ]; ring⟩

private lemma dWord_eq_evalChargePairFrom (w : List (Fin 2)) :
    dWord w = (fredholmRueppelDDFA.evalChargePairFrom 0 (initCharge 0) w).2
      (fredholmRueppelDDFA.evalChargePairFrom 0 (initCharge 0) w).1 := by
  rw [dWord_eq_chargeTransition_snd, DDFAO.chargeTransition_def, ← fredholmRueppelDDFA_def,
    DDFA.chargeTransition_def, DDFA.chargeDistFrom_def, DDFA.evalChargePairFrom_fst]

private lemma evalChargePairFrom_init_10 :
    (fredholmRueppelDDFA.evalChargePairFrom 0 (initCharge 0) [1, 0]).1 = 3 ∧
      (fredholmRueppelDDFA.evalChargePairFrom 0 (initCharge 0) [1, 0]).2 2 = 3 / 4 ∧
      (fredholmRueppelDDFA.evalChargePairFrom 0 (initCharge 0) [1, 0]).2 3 = 1 / 4 := by
  rw [evalChargePairFrom_init_eq]; norm_num [frEvalPair, frChargeStep]

theorem dWord_zero_singleton : dWord [0] = 1 / 2 := by
  rw [dWord_eq_chargeTransition_snd, fredholmRueppelDDFAO_chargeTransition_zero_eq]
  norm_num [frEvalPair, frChargeStep]

@[simp] theorem dSeq_zero : dSeq 0 = 1 / 2 := by
  rw [dSeq_def, binaryExpansionWord_zero, dWord_zero_singleton]

/-- Every word of the form `11s` has reduced final charge `3 / 4`. -/
theorem dWord_one_one_append (s : List (Fin 2)) : dWord ([1, 1] ++ s) = 3 / 4 := by
  rw [dWord_eq_evalChargePairFrom, DDFA.evalChargePairFrom_append]
  have hst : (fredholmRueppelDDFA.evalChargePairFrom 0 (initCharge 0) [1, 1]).1 = 2 := by
    rw [evalChargePairFrom_init_eq]; decide
  have hval : (fredholmRueppelDDFA.evalChargePairFrom 0 (initCharge 0) [1, 1]).2 2 = 3 / 4 := by
    rw [evalChargePairFrom_init_eq]; norm_num [frEvalPair, frChargeStep]
  rw [hst, evalChargePairFrom_two, hval]

/-- Every word `10^ℓ` (`ℓ ≥ 0`) has reduced final charge `1 / 2 ^ (ℓ + 1)`. -/
theorem dWord_one_replicate_zero (l : ℕ) :
    dWord (1 :: List.replicate l 0) = 1 / 2 ^ (l + 1) := by
  cases l with
  | zero =>
    rw [List.replicate_zero, dWord_eq_chargeTransition_snd,
      fredholmRueppelDDFAO_chargeTransition_zero_eq]; norm_num [frEvalPair, frChargeStep]
  | succ m =>
    rw [show (1 : Fin 2) :: List.replicate (m + 1) 0 = [1, 0] ++ List.replicate m 0 by
      rw [List.replicate_succ]; rfl, dWord_eq_evalChargePairFrom, DDFA.evalChargePairFrom_append]
    obtain ⟨hst, _, hc3⟩ := evalChargePairFrom_init_10
    obtain ⟨hfst, hsnd3, _⟩ := evalChargePairFrom_three_replicate_zero
      (fredholmRueppelDDFA.evalChargePairFrom 0 (initCharge 0) [1, 0]).2 m
    rw [hst, hfst, hsnd3, hc3]; ring

/-- Every word `10^ℓ 1 s` with `ℓ ≥ 1` has reduced final charge `1 - 1 / 2 ^ (ℓ + 2)`. -/
theorem dWord_one_replicate_zero_one_append {l : ℕ} (hl : 1 ≤ l) (s : List (Fin 2)) :
    dWord ([1] ++ List.replicate l 0 ++ [1] ++ s) = 1 - 1 / 2 ^ (l + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [show ([1] ++ List.replicate (m + 1) 0 ++ [1] ++ s : List (Fin 2)) =
      ([1, 0] ++ List.replicate m 0) ++ (1 :: s) by simp [List.replicate_succ],
    dWord_eq_evalChargePairFrom, DDFA.evalChargePairFrom_append, DDFA.evalChargePairFrom_append]
  obtain ⟨hst0, hc2, hc3⟩ := evalChargePairFrom_init_10
  obtain ⟨hfstMid, hsnd3, hsnd2⟩ := evalChargePairFrom_three_replicate_zero
    (fredholmRueppelDDFA.evalChargePairFrom 0 (initCharge 0) [1, 0]).2 m
  rw [hst0, hfstMid, DDFA.evalChargePairFrom_cons, fredholmRueppelDDFA_step,
    fredholmRueppelStep_three_one, evalChargePairFrom_two]; dsimp only
  have hc31 : ∀ c : Fin 4 → ℚ,
      fredholmRueppelDDFA.contemporaryChargeStep 3 1 c 2 = c 2 + c 3 / 2 := fun c ↦ by
    rw [contemporaryChargeStep_eq_frChargeStep]; simp [frChargeStep]
  rw [hc31, hsnd2, hsnd3, hc2, hc3]; ring

/-! ### Binary pattern classification and the integer sequence `e(n)` -/

/-- Decomposition of any binary suffix `tail : List (Fin 2)` by its leading-zero count
`l = (tail.takeWhile (· == 0)).length` into `0^ℓ`, `1s` (`ℓ = 0`), or `0^ℓ 1 s` (`ℓ ≥ 1`). -/
theorem binaryTail_trichotomy (tail : List (Fin 2)) :
    let l := (tail.takeWhile (· == 0)).length
    tail = List.replicate l 0 ∨ (l = 0 ∧ ∃ s : List (Fin 2), tail = 1 :: s) ∨
      (1 ≤ l ∧ ∃ s : List (Fin 2), tail = List.replicate l 0 ++ 1 :: s) := by
  induction tail with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    match a with
    | 0 =>
      dsimp only at ih ⊢
      have htw : ((0 : Fin 2) :: rest).takeWhile (· == 0) = 0 :: rest.takeWhile (· == 0) := rfl
      rw [htw, List.length_cons]
      rcases ih with hrep | ⟨_, s, rfl⟩ | ⟨_, s, hs⟩
      · exact Or.inl (by rw [List.replicate_succ, ← hrep])
      · exact Or.inr (Or.inr ⟨by omega, s, by simp⟩)
      · exact Or.inr (Or.inr ⟨by omega, s, by rw [List.replicate_succ, List.cons_append, ← hs]⟩)
    | 1 => exact Or.inr (Or.inl ⟨rfl, rest, rfl⟩)

private lemma binaryTail_dichotomy (tail : List (Fin 2)) :
    (∃ l : ℕ, tail = List.replicate l 0) ∨
      ∃ (l : ℕ) (s : List (Fin 2)), tail = List.replicate l 0 ++ 1 :: s := by
  rcases binaryTail_trichotomy tail with hrep | ⟨_, s, rfl⟩ | ⟨_, s, hs⟩
  · exact Or.inl ⟨_, hrep⟩
  · exact Or.inr ⟨0, s, rfl⟩
  · exact Or.inr ⟨_, s, hs⟩

private lemma binaryExpansionWord_eq_one_cons {n : ℕ} (hn : n ≠ 0) :
    ∃ tail : List (Fin 2), binaryExpansionWord n = 1 :: tail := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk1 : k = 1
    · exact ⟨[], hk1 ▸ binaryExpansionWord_one⟩
    · have hm_ne : k / 2 ≠ 0 := by omega
      obtain ⟨tail, htail⟩ := ih (k / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) hm_ne
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hm : m = 2 * m / 2 := by omega
        rw [← hm] at htail
        exact ⟨tail ++ [0], by rw [binaryExpansionWord_two_mul (hm ▸ hm_ne), htail,
          List.cons_append]⟩
      · have hm : m = (2 * m + 1) / 2 := by omega
        rw [← hm] at htail
        exact ⟨tail ++ [1], by rw [binaryExpansionWord_two_mul_add_one (hm ▸ hm_ne), htail,
          List.cons_append]⟩

private lemma replicate_zero_take_drop (l : ℕ) :
    (List.replicate l (0 : Fin 2)).takeWhile (· == 0) = List.replicate l 0 ∧
      (List.replicate l (0 : Fin 2)).dropWhile (· == 0) = [] := by
  induction l with | zero => exact ⟨rfl, rfl⟩ | succ _ ih => exact ⟨congrArg (0 :: ·) ih.1, ih.2⟩

private lemma replicate_zero_cons_one_take_drop (l : ℕ) (s : List (Fin 2)) :
    ((List.replicate l (0 : Fin 2) ++ 1 :: s).takeWhile (· == 0)).length = l ∧
      (List.replicate l (0 : Fin 2) ++ 1 :: s).dropWhile (· == 0) = 1 :: s := by
  induction l with
  | zero => exact ⟨rfl, rfl⟩
  | succ _ ih =>
    rw [List.replicate_succ, List.cons_append]; exact ⟨congrArg (· + 1) ih.1, ih.2⟩

/-- Power-of-`2` scaling factor converting `dWord w` into an integer (`2` on `0…`, `2 ^ (ℓ + 1)` on
`10^ℓ`, and `2 ^ (ℓ + 2)` on `10^ℓ 1 s`, including `4` on `11s`). -/
def eWordScale : List (Fin 2) → ℕ
  | [] => 1 | 0 :: _ => 2
  | 1 :: tail =>
    let l := (tail.takeWhile (· == 0)).length
    if (tail.dropWhile (· == 0)).isEmpty then 2 ^ (l + 1) else 2 ^ (l + 2)

theorem eWordScale_def (w : List (Fin 2)) :
    eWordScale w = match w with
      | [] => 1 | 0 :: _ => 2
      | 1 :: tail =>
        let l := (tail.takeWhile (· == 0)).length
        if (tail.dropWhile (· == 0)).isEmpty then 2 ^ (l + 1) else 2 ^ (l + 2) := by rfl

@[simp] theorem eWordScale_zero_cons (w : List (Fin 2)) : eWordScale (0 :: w) = 2 := by rfl
theorem eWordScale_one_one_append (s : List (Fin 2)) : eWordScale ([1, 1] ++ s) = 4 := by rfl

@[simp] theorem eWordScale_one_replicate_zero (l : ℕ) :
    eWordScale (1 :: List.replicate l 0) = 2 ^ (l + 1) := by
  rw [eWordScale_def]; dsimp only
  rw [(replicate_zero_take_drop l).1, (replicate_zero_take_drop l).2, List.length_replicate]; rfl

theorem eWordScale_one_replicate_zero_one_append (l : ℕ) (s : List (Fin 2)) :
    eWordScale ([1] ++ List.replicate l 0 ++ [1] ++ s) = 2 ^ (l + 2) := by
  rw [show ([1] ++ List.replicate l 0 ++ [1] ++ s : List (Fin 2)) =
      1 :: (List.replicate l 0 ++ 1 :: s) by simp, eWordScale_def]; dsimp only
  rw [(replicate_zero_cons_one_take_drop l s).1, (replicate_zero_cons_one_take_drop l s).2]; rfl

/-- Scaled integer value `eWord w` obtained from `(eWordScale w : ℚ) * dWord w`. -/
noncomputable def eWord (w : List (Fin 2)) : ℤ := ((eWordScale w : ℚ) * dWord w).num

theorem eWord_def (w : List (Fin 2)) : eWord w = ((eWordScale w : ℚ) * dWord w).num := by rfl

/-- Integer sequence `e(n)` obtained by scaling `dSeq n` by `eWordScale (binaryExpansionWord n)`. -/
noncomputable def eSeq (n : ℕ) : ℤ := eWord (binaryExpansionWord n)

theorem eSeq_def (n : ℕ) : eSeq n = eWord (binaryExpansionWord n) := by rfl

@[simp] theorem eWord_zero_singleton : eWord [0] = 1 := by
  rw [eWord_def, eWordScale_zero_cons, dWord_zero_singleton]; norm_num

/-- Exact `ℚ` scaling identity `(eWordScale w : ℚ) * dWord w = 1` on `10^ℓ`. -/
theorem eWord_one_replicate_zero_rat (l : ℕ) :
    (eWordScale (1 :: List.replicate l 0) : ℚ) * dWord (1 :: List.replicate l 0) = 1 := by
  rw [eWordScale_one_replicate_zero, dWord_one_replicate_zero]
  push_cast; exact mul_one_div_cancel (by positivity)

@[simp] theorem eWord_one_replicate_zero (l : ℕ) : eWord (1 :: List.replicate l 0) = 1 := by
  rw [eWord_def, eWord_one_replicate_zero_rat]; rfl

/-- Exact `ℚ` scaling identity `(eWordScale w : ℚ) * dWord w = 2 ^ (ℓ + 2) - 1` on `10^ℓ 1 s`. -/
theorem eWord_one_replicate_zero_one_append_rat (l : ℕ) (s : List (Fin 2)) :
    (eWordScale ([1] ++ List.replicate l 0 ++ [1] ++ s) : ℚ) *
        dWord ([1] ++ List.replicate l 0 ++ [1] ++ s) = ((2 : ℤ) ^ (l + 2) - 1 : ℤ) := by
  cases l with
  | zero =>
    rw [show ([1] ++ List.replicate 0 0 ++ [1] ++ s : List (Fin 2)) = [1, 1] ++ s from rfl,
      eWordScale_one_one_append, dWord_one_one_append]; norm_num
  | succ m =>
    rw [eWordScale_one_replicate_zero_one_append,
      dWord_one_replicate_zero_one_append (Nat.succ_pos m)]
    push_cast; rw [mul_sub, mul_one, mul_one_div_cancel (by positivity)]

/-- Closed form `e(10^ℓ 1 s) = 2 ^ (ℓ + 2) - 1` for every `ℓ : ℕ`. -/
theorem eWord_one_replicate_zero_one_append (l : ℕ) (s : List (Fin 2)) :
    eWord ([1] ++ List.replicate l 0 ++ [1] ++ s) = 2 ^ (l + 2) - 1 := by
  rw [eWord_def, eWord_one_replicate_zero_one_append_rat, Rat.num_intCast]

private lemma eWord_one_cons_replicate_zero_cons_one (l : ℕ) (s : List (Fin 2)) :
    eWord (1 :: (List.replicate l 0 ++ 1 :: s)) = 2 ^ (l + 2) - 1 := by
  rw [show ((1 : Fin 2) :: (List.replicate l 0 ++ 1 :: s)) =
    [1] ++ List.replicate l 0 ++ [1] ++ s by simp, eWord_one_replicate_zero_one_append]

/-- Closed form `e(11s) = 3` for every binary suffix `s`. -/
theorem eWord_one_one_append (s : List (Fin 2)) : eWord ([1, 1] ++ s) = 3 := by
  simpa using eWord_one_replicate_zero_one_append 0 s

/-- For every `n : ℕ`, `(eSeq n : ℚ) = (eWordScale (binaryExpansionWord n) : ℚ) * dSeq n`. -/
theorem eSeq_cast_rat (n : ℕ) :
    (eSeq n : ℚ) = (eWordScale (binaryExpansionWord n) : ℚ) * dSeq n := by
  rw [eSeq_def, dSeq_def]
  by_cases hn : n = 0
  · subst hn
    rw [binaryExpansionWord_zero, eWord_zero_singleton, eWordScale_zero_cons, dWord_zero_singleton]
    norm_num
  · obtain ⟨tail, htail⟩ := binaryExpansionWord_eq_one_cons hn
    rw [htail]
    rcases binaryTail_dichotomy tail with ⟨l, rfl⟩ | ⟨l, s, rfl⟩
    · rw [eWord_one_replicate_zero, eWord_one_replicate_zero_rat]; norm_num
    · rw [show ((1 : Fin 2) :: (List.replicate l 0 ++ 1 :: s)) =
          [1] ++ List.replicate l 0 ++ [1] ++ s by simp,
        eWord_one_replicate_zero_one_append, eWord_one_replicate_zero_one_append_rat]

@[simp] theorem eSeq_zero : eSeq 0 = 1 := by
  rw [eSeq_def, binaryExpansionWord_zero, eWord_zero_singleton]

@[simp] theorem eSeq_two_pow (l : ℕ) : eSeq (2 ^ l) = 1 := by
  rw [eSeq_def, binaryExpansionWord_two_pow, eWord_one_replicate_zero]

private def binWordFin (n : ℕ) : List (Fin 2) :=
  if n = 0 then [0] else ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse

private def eWordClosed : List (Fin 2) → ℤ
  | [] => 0 | 0 :: _ => 1
  | 1 :: tail =>
    if (tail.dropWhile (· == 0)).isEmpty then 1 else 2 ^ ((tail.takeWhile (· == 0)).length + 2) - 1

private lemma eSeq_eq_eWordClosed (n : ℕ) : eSeq n = eWordClosed (binWordFin n) := by
  rw [show binWordFin n = binaryExpansionWord n from (binaryExpansionWord_def n).symm]
  by_cases hn : n = 0
  · subst hn; rw [eSeq_zero, binaryExpansionWord_zero]; rfl
  · obtain ⟨tail, htail⟩ := binaryExpansionWord_eq_one_cons hn
    rw [eSeq_def, htail]
    rcases binaryTail_dichotomy tail with ⟨l, rfl⟩ | ⟨l, s, rfl⟩
    · rw [eWord_one_replicate_zero, eWordClosed]; simp [(replicate_zero_take_drop l).2]
    · rw [eWord_one_cons_replicate_zero_cons_one, eWordClosed,
        (replicate_zero_cons_one_take_drop l s).1, (replicate_zero_cons_one_take_drop l s).2]; rfl

/-- Explicit verification of the initial 17 entries of `dSeq` (`n = 0, …, 16`). -/
theorem dSeq_prefix :
    (List.range 17).map dSeq =
      [1 / 2, 1 / 2, 1 / 4, 3 / 4, 1 / 8, 7 / 8, 3 / 4, 3 / 4, 1 / 16, 15 / 16, 7 / 8, 7 / 8,
        3 / 4, 3 / 4, 3 / 4, 3 / 4, 1 / 32] := by
  have hpos : ∀ n : ℕ, 0 < eWordScale (binWordFin n) := fun n ↦ by
    rw [show binWordFin n = binaryExpansionWord n from (binaryExpansionWord_def n).symm]
    by_cases hn : n = 0
    · subst hn; simp
    · obtain ⟨tail, htail⟩ := binaryExpansionWord_eq_one_cons hn
      rw [htail, eWordScale_def]; dsimp only; split_ifs <;> positivity
  have hd : dSeq = fun n ↦
      (eWordClosed (binWordFin n) : ℚ) / (eWordScale (binWordFin n) : ℚ) := funext fun n ↦ by
    have hrat := eSeq_cast_rat n
    rw [eSeq_eq_eWordClosed, show binaryExpansionWord n = binWordFin n from
      binaryExpansionWord_def n] at hrat
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos n))) (by rw [mul_comm, ← hrat])
  have hpairs : (List.range 17).map
      (fun n ↦ (eWordClosed (binWordFin n), eWordScale (binWordFin n))) =
      [(1, 2), (1, 2), (1, 4), (3, 4), (1, 8), (7, 8), (3, 4), (3, 4), (1, 16), (15, 16),
        (7, 8), (7, 8), (3, 4), (3, 4), (3, 4), (3, 4), (1, 32)] := by decide
  rw [show (List.range 17).map dSeq =
      ((List.range 17).map (fun n ↦ (eWordClosed (binWordFin n), eWordScale (binWordFin n)))).map
        (fun p : ℤ × ℕ ↦ (p.1 : ℚ) / (p.2 : ℚ)) by rw [hd, List.map_map]; rfl, hpairs]; norm_num

/-- Explicit verification of the initial 19 entries of `eSeq` (`n = 0, …, 18`). -/
theorem eSeq_prefix :
    (List.range 19).map eSeq =
      [1, 1, 1, 3, 1, 7, 3, 3, 1, 15, 7, 7, 3, 3, 3, 3, 1, 31, 15] := by
  rw [show eSeq = fun n ↦ eWordClosed (binWordFin n) from funext eSeq_eq_eWordClosed]; decide

/-! ### Dyadic recurrences and asymptotic branch behavior of `e(n)` -/

private lemma binaryExpansionWord_dyadic_shifts {n : ℕ} (hn : n ≠ 0) {tail : List (Fin 2)}
    (ht : binaryExpansionWord n = 1 :: tail) :
    binaryExpansionWord (2 * n) = 1 :: (tail ++ [0]) ∧
      binaryExpansionWord (2 * n + 1) = 1 :: (tail ++ [1]) ∧
      binaryExpansionWord (4 * n + 1) = 1 :: (tail ++ [0, 1]) ∧
      binaryExpansionWord (4 * n + 3) = 1 :: (tail ++ [1, 1]) := by
  have hw2n : binaryExpansionWord (2 * n) = 1 :: (tail ++ [0]) := by
    rw [binaryExpansionWord_two_mul hn, ht, List.cons_append]
  have hw2n1 : binaryExpansionWord (2 * n + 1) = 1 :: (tail ++ [1]) := by
    rw [binaryExpansionWord_two_mul_add_one hn, ht, List.cons_append]
  refine ⟨hw2n, hw2n1, ?_, ?_⟩
  · rw [show 4 * n + 1 = 2 * (2 * n) + 1 by ring,
      binaryExpansionWord_two_mul_add_one (by omega), hw2n, List.cons_append, List.append_assoc]
    rfl
  · rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by ring,
      binaryExpansionWord_two_mul_add_one (by omega), hw2n1, List.cons_append, List.append_assoc]
    rfl

/-- Even-index invariance `e(2n) = e(n)` for all `n : ℕ`. -/
theorem eSeq_two_mul (n : ℕ) : eSeq (2 * n) = eSeq n := by
  by_cases hn : n = 0
  · simp [hn]
  · obtain ⟨tail, htail⟩ := binaryExpansionWord_eq_one_cons hn
    rw [eSeq_def, eSeq_def, (binaryExpansionWord_dyadic_shifts hn htail).1, htail]
    rcases binaryTail_dichotomy tail with ⟨l, rfl⟩ | ⟨l, s, rfl⟩
    · rw [← List.replicate_succ', eWord_one_replicate_zero, eWord_one_replicate_zero]
    · rw [List.append_assoc, List.cons_append, eWord_one_cons_replicate_zero_cons_one,
        eWord_one_cons_replicate_zero_cons_one]

/-- Mod-`4` residue-`1` alternative `e(4n + 1) ∈ {e(2n), 2 e(2n + 1) + 1}` for all `n : ℕ`. -/
theorem eSeq_four_mul_add_one (n : ℕ) :
    eSeq (4 * n + 1) = eSeq (2 * n) ∨ eSeq (4 * n + 1) = 2 * eSeq (2 * n + 1) + 1 := by
  by_cases hn : n = 0
  · left; simpa [hn] using eSeq_two_pow 0
  · obtain ⟨tail, htail⟩ := binaryExpansionWord_eq_one_cons hn
    obtain ⟨hw2n, hw2n1, hw4n1, _⟩ := binaryExpansionWord_dyadic_shifts hn htail
    rcases binaryTail_dichotomy tail with ⟨l, rfl⟩ | ⟨l, s, rfl⟩
    · right
      have ha : List.replicate l (0 : Fin 2) ++ [0, 1] = List.replicate (l + 1) 0 ++ 1 :: [] := by
        rw [List.replicate_succ']; simp
      rw [eSeq_def, hw4n1, ha, eWord_one_cons_replicate_zero_cons_one, eSeq_def, hw2n1,
        eWord_one_cons_replicate_zero_cons_one]; ring
    · left
      rw [eSeq_def, hw4n1, List.append_assoc, List.cons_append,
        eWord_one_cons_replicate_zero_cons_one, eSeq_def, hw2n, List.append_assoc, List.cons_append,
        eWord_one_cons_replicate_zero_cons_one]

/-- Exact identity `e(4n + 3) = e(2n + 1)` for every `n ≥ 1`. -/
theorem eSeq_four_mul_add_three_eq_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    eSeq (4 * n + 3) = eSeq (2 * n + 1) := by
  have hne : n ≠ 0 := by omega
  obtain ⟨tail, htail⟩ := binaryExpansionWord_eq_one_cons hne
  obtain ⟨_, hw2n1, _, hw4n3⟩ := binaryExpansionWord_dyadic_shifts hne htail
  rw [eSeq_def, hw4n3, eSeq_def, hw2n1]
  rcases binaryTail_dichotomy tail with ⟨l, rfl⟩ | ⟨l, s, rfl⟩
  · rw [eWord_one_cons_replicate_zero_cons_one, eWord_one_cons_replicate_zero_cons_one]
  · rw [List.append_assoc, List.cons_append, eWord_one_cons_replicate_zero_cons_one,
      List.append_assoc, List.cons_append, eWord_one_cons_replicate_zero_cons_one]

/-- Mod-`4` residue-`3` membership `e(4n + 3) ∈ {e(2n), e(2n + 1)}` for every `n ≥ 1`. -/
theorem eSeq_four_mul_add_three {n : ℕ} (hn : 1 ≤ n) :
    eSeq (4 * n + 3) = eSeq (2 * n) ∨ eSeq (4 * n + 3) = eSeq (2 * n + 1) :=
  Or.inr (eSeq_four_mul_add_three_eq_two_mul_add_one hn)

private lemma eight_le_two_pow_add_three (N : ℕ) : (8 : ℤ) ≤ (2 : ℤ) ^ (N + 1 + 2) :=
  le_trans (by norm_num : (8 : ℤ) ≤ (2 : ℤ) ^ 3) (pow_le_pow_right₀ (by norm_num) (by omega))

/-- `e(4n + 1) = e(n)` fails for arbitrarily large `n` (witnessed at `n = 2 ^ N`). -/
theorem not_eventually_eSeq_four_mul_add_one_eq_self :
    ¬ ∃ N : ℕ, ∀ n ≥ N, eSeq (4 * n + 1) = eSeq n := by
  rintro ⟨N, hN⟩
  have heq := hN (2 ^ N) (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨_, _, hw4n1, _⟩ :=
    binaryExpansionWord_dyadic_shifts (by positivity : 2 ^ N ≠ 0) (binaryExpansionWord_two_pow N)
  have ha : List.replicate N (0 : Fin 2) ++ [0, 1] = List.replicate (N + 1) 0 ++ 1 :: [] := by
    rw [List.replicate_succ']; simp
  rw [eSeq_two_pow, eSeq_def, hw4n1, ha, eWord_one_cons_replicate_zero_cons_one] at heq
  have := eight_le_two_pow_add_three N; omega

/-- `e(4n + 1) = e(2n)` fails for arbitrarily large `n`. -/
theorem not_eventually_eSeq_four_mul_add_one_eq_two_mul :
    ¬ ∃ N : ℕ, ∀ n ≥ N, eSeq (4 * n + 1) = eSeq (2 * n) := by
  rintro ⟨N, hN⟩
  exact not_eventually_eSeq_four_mul_add_one_eq_self ⟨N, fun n hn ↦ by rw [hN n hn, eSeq_two_mul]⟩

/-- `e(4n + 1) = 2 e(2n + 1) + 1` fails for arbitrarily large `n` (witnessed at `n = 3 * 2 ^ N`).
-/
theorem not_eventually_eSeq_four_mul_add_one_eq_two_mul_add_one :
    ¬ ∃ N : ℕ, ∀ n ≥ N, eSeq (4 * n + 1) = 2 * eSeq (2 * n + 1) + 1 := by
  rintro ⟨N, hN⟩
  have hwn : ∀ k : ℕ, binaryExpansionWord (3 * 2 ^ k) = 1 :: (1 :: List.replicate k 0) := fun k ↦ by
    induction k with
    | zero =>
      rw [Nat.pow_zero, mul_one, show (3 : ℕ) = 2 * 1 + 1 from rfl,
        binaryExpansionWord_two_mul_add_one one_ne_zero, binaryExpansionWord_one]; rfl
    | succ k ih =>
      rw [show 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) by ring,
        binaryExpansionWord_two_mul (by positivity), ih, List.replicate_succ']; simp
  have hpow : N < 2 ^ N := Nat.lt_two_pow_self
  obtain ⟨_, hw2n1, hw4n1, _⟩ := binaryExpansionWord_dyadic_shifts (by positivity) (hwn N)
  have heq := hN (3 * 2 ^ N) (by omega)
  rw [eSeq_def, hw4n1, show (1 : Fin 2) :: ((1 :: List.replicate N 0) ++ [0, 1]) =
      [1, 1] ++ (List.replicate N 0 ++ [0, 1]) by simp, eWord_one_one_append,
    eSeq_def, hw2n1, show (1 : Fin 2) :: ((1 :: List.replicate N 0) ++ [1]) =
      [1, 1] ++ (List.replicate N 0 ++ [1]) by simp, eWord_one_one_append] at heq
  omega

/-- `e(4n + 3) = e(2n)` fails for arbitrarily large `n` (witnessed at `n = 2 ^ (N + 1)`). -/
theorem not_eventually_eSeq_four_mul_add_three_eq_two_mul :
    ¬ ∃ N : ℕ, ∀ n ≥ N, eSeq (4 * n + 3) = eSeq (2 * n) := by
  rintro ⟨N, hN⟩
  set n := 2 ^ (N + 1)
  have hle : N ≤ n :=
    le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (Nat.le_succ N))
  have heq := hN n hle
  obtain ⟨_, hw2n1, _, _⟩ :=
    binaryExpansionWord_dyadic_shifts (by positivity : n ≠ 0) (binaryExpansionWord_two_pow (N + 1))
  rw [eSeq_four_mul_add_three_eq_two_mul_add_one Nat.one_le_two_pow, eSeq_two_mul, eSeq_two_pow,
    eSeq_def, hw2n1, eWord_one_cons_replicate_zero_cons_one] at heq
  have := eight_le_two_pow_add_three N; omega

end Papers.arxiv_2506_14072
