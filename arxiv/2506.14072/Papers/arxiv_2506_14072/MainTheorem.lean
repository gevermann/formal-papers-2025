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

public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2506_14072.ChargeTransition

import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit-Current Reduction of Discharging Automata and the Thue–Morse Discharging Sequence

This module proves that Discharging Deterministic Finite Automata (with and without output) whose
current-character weights equal `1` and non-current-character weights vanish reduce to ordinary
DFAs/DFAOs under the reduced charge-extended transition function, and formalizes the uniform
half-weight Thue–Morse discharging automaton together with its rational final-charge sequence,
numerator sequence, and exact correspondence with OEIS sequence `A131271` following John M.
Campbell (`arXiv:2506.14072v1`).

## Main declarations

- `Papers.arxiv_2506_14072.DDFA.contemporaryCharge_eq_of_unitCurrent`,
  `Papers.arxiv_2506_14072.DDFA.chargeTransition_eq_of_unitCurrent`,
  `Papers.arxiv_2506_14072.DDFAO.reducedChargeTransition_start_eq_eval`,
  `Papers.arxiv_2506_14072.DDFAO.reducedChargeTransitionRat_start_eq_eval`,
  `Papers.arxiv_2506_14072.unitThueMorseDDFAO`
- `Papers.arxiv_2506_14072.thueMorseDDFA`, `Papers.arxiv_2506_14072.aSeq`,
  `Papers.arxiv_2506_14072.aSeq_rec`, `Papers.arxiv_2506_14072.bSeq`,
  `Papers.arxiv_2506_14072.a131271Triangle`,
  `Papers.arxiv_2506_14072.bSeq_add_one_div_two_eq_a131271Triangle`

## Source correspondence

- `DischargingDFAv193.tex` (`arXiv:2506.14072v1`):
  - `\label{exTMlike}` (lines 176–331): `thueMorseDDFA` and `[1, 0, 1, 0]` trace steps (`i = 0..4`)
  - `\eqref{eqTMlike}`, `\eqref{seqnotinOEIS}`, `\eqref{ancases}`, `\eqref{modifybn}`, and OEIS
    `A131271` (lines 333–385): `aSeq`, `aSeq_prefix`, `aSeq_two_mul`, `aSeq_two_mul_add_one`,
    `aSeq_rec`, `bSeq`, `bSeq_prefix`, `modifiedBSeq`, `modifiedBSeq_prefix`, `a131271Triangle`,
    `aSeq_eq_a131271Triangle`, `bSeq_eq_two_mul_a131271Triangle_sub_one`,
    `bSeq_add_one_div_two_eq_a131271Triangle`, `modifiedBSeq_eq_a131271Triangle_log`
  - `\label{theoremmainformalize}`, `\eqref{20250612153PM1A}`, `\eqref{20250612202PM1A}`,
    `\eqref{fromdefinitioncases2}`, `\eqref{2025061241888888888878P8M8A}`, `\eqref{claimcq0i}`,
    `\eqref{pairwith1}`, `\eqref{pairreducedtogether}` (lines 755–856):
    `DDFA.contemporaryChargeStep_cur_of_ne_eq_zero`, `DDFA.contemporaryChargeStep_cur_of_eq_self`,
    `DDFA.contemporaryChargeStep_next_of_ne_eq_add`, `DDFA.contemporaryChargeStep_other_eq_self`,
    `DDFA.contemporaryCharge_eq_of_unitCurrent`, `DDFA.chargeTransition_eq_of_unitCurrent`,
    `DDFAO.reducedChargeTransition_start_eq_eval`, `DDFAO.reducedChargeTransitionRat_start_eq_eval`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_14072

open TauCeti

universe u v w

/-! ### Reduction of unit-current discharging automata to ordinary DFAs and DFAOs -/

section UnitCurrentReduction

variable {α : Type u} {σ : Type v} {Δ : Type w}

private lemma finsum_set_eq_zero {s : Set α} {f : α → ℚ} (hf : ∀ t ∈ s, f t = 0) :
    (∑ᶠ t ∈ s, f t) = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun t ↦ ?_
  by_cases ht : t ∈ s <;> simp [ht, hf t]
/-- Under unit current weights and zero non-current weights, a non-loop transition
`M.step qCur a ≠ qCur` leaves zero contemporary charge at `qCur`. -/
theorem DDFA.contemporaryChargeStep_cur_of_ne_eq_zero (M : DDFA α σ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0)
    {qCur : σ} {a : α} (hne : M.step qCur a ≠ qCur) (c : σ → ℚ) :
    M.contemporaryChargeStep qCur a c qCur = 0 := by
  have hsum : (∑ᶠ t ∈ {t : α | t ≠ a ∧ M.step qCur t ≠ qCur}, M.nNotCurrent qCur t) = 0 :=
    finsum_set_eq_zero fun t ht ↦ hnot qCur a t ht.1
  rw [M.contemporaryChargeStep_cur_of_ne hne, hcur qCur a, hsum]; ring
/-- Under zero non-current weights, a self-loop transition `M.step qCur a = qCur` preserves the
contemporary charge `c qCur` at `qCur`. -/
theorem DDFA.contemporaryChargeStep_cur_of_eq_self (M : DDFA α σ)
    (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0) {qCur : σ} {a : α}
    (heq : M.step qCur a = qCur) (c : σ → ℚ) :
    M.contemporaryChargeStep qCur a c qCur = c qCur := by
  have hsum : (∑ᶠ t ∈ {t : α | t ≠ a ∧ M.step qCur t ≠ qCur}, M.nNotCurrent qCur t) = 0 :=
    finsum_set_eq_zero fun t ht ↦ hnot qCur a t ht.1
  rw [M.contemporaryChargeStep_cur_of_eq heq, hsum]; ring
/-- Under unit current weights and zero non-current weights, a non-loop transition
`M.step qCur a ≠ qCur` adds the full charge `c qCur` of `qCur` to `c (M.step qCur a)`. -/
theorem DDFA.contemporaryChargeStep_next_of_ne_eq_add (M : DDFA α σ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0)
    {qCur : σ} {a : α} (hne : M.step qCur a ≠ qCur) (c : σ → ℚ) :
    M.contemporaryChargeStep qCur a c (M.step qCur a) = c (M.step qCur a) + c qCur := by
  have hsum :
      (∑ᶠ t ∈ {t : α | t ≠ a ∧ M.step qCur t = M.step qCur a}, M.nNotCurrent qCur t) = 0 :=
    finsum_set_eq_zero fun t ht ↦ hnot qCur a t ht.1
  rw [M.contemporaryChargeStep_next_of_ne hne, hcur qCur a, hsum]; ring
/-- Under zero non-current weights, every state `q'` distinct from both `qCur` and `M.step qCur a`
retains its contemporary charge `c q'` unchanged. -/
theorem DDFA.contemporaryChargeStep_other_eq_self (M : DDFA α σ)
    (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0) {qCur q' : σ} {a : α}
    (hq1 : q' ≠ qCur) (hq2 : q' ≠ M.step qCur a) (c : σ → ℚ) :
    M.contemporaryChargeStep qCur a c q' = c q' := by
  have hsum : (∑ᶠ t ∈ {t : α | M.step qCur t = q'}, M.nNotCurrent qCur t) = 0 :=
    finsum_set_eq_zero fun t ht ↦ hnot qCur a t fun h ↦ hq2 (h ▸ Eq.symm ht)
  rw [M.contemporaryChargeStep_other hq1 hq2, hsum]; ring
/-- Inductive concentration of contemporary charge under unit current weights and zero non-current
weights: at every prefix step `i ≤ w.length`, `M.evalFrom q (w.take i)` carries charge `1` and
every other state carries charge `0`. -/
theorem DDFA.contemporaryCharge_eq_of_unitCurrent (M : DDFA α σ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0)
    (q : σ) (w : List α) {i : ℕ} (hi : i ≤ w.length) :
    M.contemporaryCharge q w i (M.evalFrom q (w.take i)) = 1 ∧
      ∀ q' ≠ M.evalFrom q (w.take i), M.contemporaryCharge q w i q' = 0 := by
  induction i with
  | zero =>
    simp only [List.take_zero, DFA.evalFrom_nil]
    exact ⟨M.contemporaryCharge_zero_self q w, fun _ hne ↦ M.contemporaryCharge_zero_of_ne w hne⟩
  | succ i ih =>
    classical
    have hi_lt : i < w.length := Nat.lt_of_succ_le hi
    obtain ⟨ih1, ih0⟩ := ih (Nat.le_of_lt hi_lt)
    have htake : M.evalFrom q (w.take (i + 1)) = M.step (M.evalFrom q (w.take i)) w[i] := by
      rw [List.take_succ_eq_append_getElem hi_lt, DFA.evalFrom_append_singleton]
    rw [M.contemporaryCharge_succ q w hi_lt, htake]
    set qCur := M.evalFrom q (w.take i); set a := w[i]
    refine ⟨?_, fun q' hq' ↦ ?_⟩
    · by_cases hloop : M.step qCur a = qCur
      · rw [hloop, M.contemporaryChargeStep_cur_of_eq_self hnot hloop, ih1]
      · rw [M.contemporaryChargeStep_next_of_ne_eq_add hcur hnot hloop,
          ih0 (M.step qCur a) hloop, ih1, zero_add]
    · by_cases hqCur : q' = qCur
      · subst hqCur; exact M.contemporaryChargeStep_cur_of_ne_eq_zero hcur hnot (Ne.symm hq') _
      · rw [M.contemporaryChargeStep_other_eq_self hnot hqCur hq']; exact ih0 q' hqCur
/-- Under unit current weights and zero non-current weights, `DDFA.chargeDistFrom q w` concentrates
unit charge `1` at `M.evalFrom q w` and `0` elsewhere. -/
theorem DDFA.chargeDistFrom_eq_of_unitCurrent (M : DDFA α σ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0)
    (q : σ) (w : List α) :
    M.chargeDistFrom q w (M.evalFrom q w) = 1 ∧
      ∀ q' ≠ M.evalFrom q w, M.chargeDistFrom q w q' = 0 := by
  simpa [List.take_length] using
    M.contemporaryCharge_eq_of_unitCurrent hcur hnot q w (le_refl w.length)

/-- Under unit current weights and zero non-current weights, `M.chargeTransition q w` equals
`(M.evalFrom q w, 1)`. -/
theorem DDFA.chargeTransition_eq_of_unitCurrent (M : DDFA α σ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0)
    (q : σ) (w : List α) : M.chargeTransition q w = (M.evalFrom q w, 1) := by
  rw [DDFA.chargeTransition_def, (M.chargeDistFrom_eq_of_unitCurrent hcur hnot q w).1]
/-- Under unit current weights and zero non-current weights, `DDFAO.chargeTransition q w` equals
`(M.evalFrom q w, 1)`. -/
theorem DDFAO.chargeTransition_eq_of_unitCurrent (M : DDFAO α σ Δ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0)
    (q : σ) (w : List α) : M.chargeTransition q w = (M.evalFrom q w, 1) := by
  rw [DDFAO.chargeTransition_def,
    (M.toDDFA ∅).chargeTransition_eq_of_unitCurrent (by simpa using hcur) (by simpa using hnot)
      q w, DDFAO.evalFrom_toDDFA]
/-- Under unit current weights and zero non-current weights, `DDFAO.chargeTransition M.start w`
equals `(M.eval w, 1)`. -/
theorem DDFAO.chargeTransition_start_eq_of_unitCurrent (M : DDFAO α σ Δ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0)
    (w : List α) : M.chargeTransition M.start w = (M.eval w, 1) := by
  rw [M.chargeTransition_eq_of_unitCurrent hcur hnot M.start w, DFAO.eval_eq_evalFrom]

/-- Under unit current weights and zero non-current weights, the formal reduced charge-extended
transition of a `DDFA` from `M.start` coincides with `Finsupp.single (M.eval w) 1`. -/
theorem DDFA.reducedChargeTransition_start_eq_eval (M : DDFA α σ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0)
    (w : List α) : M.reducedChargeTransition M.start w = Finsupp.single (M.eval w) 1 := by
  rw [DDFA.reducedChargeTransition_def, M.chargeTransition_eq_of_unitCurrent hcur hnot M.start w,
    DFA.eval]
/-- Main reduction theorem for `DDFAO`: when every current-character weight is `1` and every
non-current-character weight vanishes, `M.reducedChargeTransition M.start w` equals
`Finsupp.single (M.eval w) 1`. -/
theorem DDFAO.reducedChargeTransition_start_eq_eval (M : DDFAO α σ Δ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0)
    (w : List α) : M.reducedChargeTransition M.start w = Finsupp.single (M.eval w) 1 := by
  rw [DDFAO.reducedChargeTransition_def, M.chargeTransition_start_eq_of_unitCurrent hcur hnot w]
/-- Numerical `ℚ`-state specialization of the `DDFA` unit-current reduction theorem. -/
theorem DDFA.reducedChargeTransitionRat_start_eq_eval (M : DDFA α ℚ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0)
    (w : List α) : M.reducedChargeTransitionRat M.start w = M.eval w := by
  rw [DDFA.reducedChargeTransitionRat_def, M.chargeTransition_eq_of_unitCurrent hcur hnot M.start w,
    mul_one, DFA.eval]
/-- Numerical `ℚ`-state specialization of the `DDFAO` unit-current reduction theorem. -/
theorem DDFAO.reducedChargeTransitionRat_start_eq_eval (M : DDFAO α ℚ Δ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0)
    (w : List α) : M.reducedChargeTransitionRat M.start w = M.eval w := by
  rw [DDFAO.reducedChargeTransitionRat_def,
    M.chargeTransition_start_eq_of_unitCurrent hcur hnot w, mul_one]
/-- Under unit current weights and zero non-current weights, `DDFAO.reducedOutput` recovers the
ordinary DFAO output `Finsupp.single (M.output (M.eval w)) 1`. -/
theorem DDFAO.reducedOutput_reducedChargeTransition_start_eq (M : DDFAO α σ Δ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (hnot : ∀ q s, ∀ t ≠ s, M.nNotCurrent q t = 0)
    (w : List α) :
    M.reducedOutput (M.reducedChargeTransition M.start w) =
      Finsupp.single (M.output (M.eval w)) 1 := by
  rw [DDFAO.reducedOutput_reducedChargeTransition,
    M.chargeTransition_start_eq_of_unitCurrent hcur hnot w]

/-- Over a finite alphabet `α`, unit current weights (`nCurrent = 1`) force all non-current weights
`nNotCurrent q t` (`t ≠ s`) of a `DDFA` to vanish. -/
theorem DDFA.nNotCurrent_eq_zero_of_nCurrent_eq_one [Finite α] (M : DDFA α σ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (q : σ) (s t : α) (ht : t ≠ s) :
    M.nNotCurrent q t = 0 := by
  cases nonempty_fintype α; classical
  have htot := M.total_charge_erase q s; rw [hcur q s] at htot
  have hsum : ∑ x ∈ Finset.univ.erase s, M.nNotCurrent q x = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ M.nNotCurrent_nonneg q x).mp hsum t
    (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩)
/-- Over a finite alphabet `α`, unit current weights (`nCurrent = 1`) force all non-current weights
`nNotCurrent q t` (`t ≠ s`) of a `DDFAO` to vanish. -/
theorem DDFAO.nNotCurrent_eq_zero_of_nCurrent_eq_one [Finite α] (M : DDFAO α σ Δ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (q : σ) (s t : α) (ht : t ≠ s) :
    M.nNotCurrent q t = 0 := by
  simpa using (M.toDDFA ∅).nNotCurrent_eq_zero_of_nCurrent_eq_one (by simpa using hcur) q s t ht
/-- Over a finite alphabet `α`, the `DDFAO` reduction theorem holds assuming `nCurrent = 1` alone.
-/
theorem DDFAO.reducedChargeTransition_start_eq_eval_of_finite [Finite α] (M : DDFAO α σ Δ)
    (hcur : ∀ q s, M.nCurrent q s = 1) (w : List α) :
    M.reducedChargeTransition M.start w = Finsupp.single (M.eval w) 1 :=
  M.reducedChargeTransition_start_eq_eval hcur (M.nNotCurrent_eq_zero_of_nCurrent_eq_one hcur) w

private lemma fin2_sum_erase (s : Fin 2) (f : Fin 2 → ℚ) :
    ∑ t ∈ Finset.univ.erase s, f t = f (s + 1) := by
  rw [show Finset.univ.erase s = {s + 1} by fin_cases s <;> decide, Finset.sum_singleton]
/-- Non-degenerate two-state `DDFAO` over `Fin 2` with unit current weights, zero non-current
weights, and distinct rational state outputs `0` and `1`, witnessing joint satisfiability of the
hypotheses of `DDFAO.reducedChargeTransition_start_eq_eval`. -/
def unitThueMorseDDFAO : DDFAO (Fin 2) (Fin 2) ℚ :=
  (DDFA.ofErase thueMorseDFA (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ s ↦ by rw [fin2_sum_erase]; norm_num)).toDDFAO
    (fun q ↦ (q.val : ℚ))
/-- Definitional unfolding of `unitThueMorseDDFAO`. -/
theorem unitThueMorseDDFAO_def :
    unitThueMorseDDFAO =
      (DDFA.ofErase thueMorseDFA (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ by norm_num)
        (fun _ _ ↦ by norm_num) (fun _ s ↦ by rw [fin2_sum_erase]; norm_num)).toDDFAO
        (fun q ↦ (q.val : ℚ)) := by rfl
@[simp] theorem unitThueMorseDDFAO_nCurrent (q s : Fin 2) :
    unitThueMorseDDFAO.nCurrent q s = 1 := by simp [unitThueMorseDDFAO_def]
@[simp] theorem unitThueMorseDDFAO_nNotCurrent (q s : Fin 2) :
    unitThueMorseDDFAO.nNotCurrent q s = 0 := by simp [unitThueMorseDDFAO_def]
/-- Concrete specialization of `DDFAO.reducedChargeTransition_start_eq_eval` to
`unitThueMorseDDFAO`. -/
theorem unitThueMorseDDFAO_reducedChargeTransition_start (w : List (Fin 2)) :
    unitThueMorseDDFAO.reducedChargeTransition unitThueMorseDDFAO.start w =
      Finsupp.single (unitThueMorseDDFAO.eval w) 1 :=
  unitThueMorseDDFAO.reducedChargeTransition_start_eq_eval unitThueMorseDDFAO_nCurrent
    (fun q _ t _ ↦ unitThueMorseDDFAO_nNotCurrent q t) w

end UnitCurrentReduction

/-! ### Uniform half-weight Thue–Morse DDFA, dyadic recurrence, and OEIS `A131271` -/

/-- The two-state uniform half-weight Discharging Deterministic Finite Automaton built on
`thueMorseDFA` with `nCurrent q s = 1 / 2` and `nNotCurrent q s = 1 / 2` for all `q, s : Fin 2`. -/
def thueMorseDDFA : DDFA (Fin 2) (Fin 2) :=
  DDFA.ofErase thueMorseDFA (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ s ↦ by rw [fin2_sum_erase]; norm_num)

/-- Definitional unfolding of `thueMorseDDFA`. -/
theorem thueMorseDDFA_def :
    thueMorseDDFA =
      DDFA.ofErase thueMorseDFA (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ by norm_num)
        (fun _ _ ↦ by norm_num) (fun _ s ↦ by rw [fin2_sum_erase]; norm_num) := by rfl

@[simp] theorem thueMorseDDFA_toDFA : thueMorseDDFA.toDFA = thueMorseDFA := by
  simp [thueMorseDDFA_def]
theorem thueMorseDDFA_step (q a : Fin 2) : thueMorseDDFA.step q a = q + a := by simp
theorem thueMorseDDFA_start : thueMorseDDFA.start = 0 := by simp
@[simp] theorem thueMorseDDFA_nCurrent (q s : Fin 2) : thueMorseDDFA.nCurrent q s = 1 / 2 := by
  simp [thueMorseDDFA_def]
@[simp] theorem thueMorseDDFA_nNotCurrent (q s : Fin 2) :
    thueMorseDDFA.nNotCurrent q s = 1 / 2 := by simp [thueMorseDDFA_def]

private lemma fin2_add_one_ne_self (q : Fin 2) : q + 1 ≠ q := by fin_cases q <;> decide
private lemma fin2_erase_filter_card (q a q' : Fin 2) :
    ((Finset.univ.erase a).filter (fun t ↦ q + t = q')).card =
      if q + a = q' then 0 else 1 := by fin_cases q <;> fin_cases a <;> fin_cases q' <;> decide

private def tmStep (q : Fin 2) (c : Fin 2 → ℚ) (q' : Fin 2) : ℚ :=
  (if q' = q then 0 else c q') + c q / 2

private lemma thueMorseDDFA_contemporaryChargeStep_apply (q a : Fin 2) (c : Fin 2 → ℚ)
    (q' : Fin 2) : thueMorseDDFA.contemporaryChargeStep q a c q' = tmStep q c q' := by
  rw [thueMorseDDFA.contemporaryChargeStep_eq_finset, DDFA.chargeStepFin_def]
  simp only [thueMorseDDFA_step, thueMorseDDFA_nCurrent, thueMorseDDFA_nNotCurrent,
    Finset.sum_const, fin2_erase_filter_card, nsmul_eq_mul, tmStep]
  split_ifs <;> ring

private def tmPair (w : List (Fin 2)) : Fin 2 × (Fin 2 → ℚ) :=
  w.foldl (fun p a ↦ (p.1 + a, tmStep p.1 p.2)) (0, fun q' ↦ if q' = 0 then 1 else 0)

private lemma thueMorseDDFA_eval_charge_eq_tmPair (w : List (Fin 2)) :
    (thueMorseDDFA.evalFrom 0 w, thueMorseDDFA.chargeDistFrom 0 w) = tmPair w := by
  induction w using List.reverseRecOn with
  | nil =>
    refine Prod.ext (by simp [tmPair]) (funext fun x ↦ ?_); simp [tmPair, initCharge_apply]
  | append_singleton u a ih =>
    rw [DFA.evalFrom_append_singleton, DDFA.chargeDistFrom_append_singleton, thueMorseDDFA_step,
      tmPair, List.foldl_append, ← tmPair, ← ih]
    simp only [List.foldl_cons, List.foldl_nil, Prod.mk.injEq, true_and]
    funext q'; exact thueMorseDDFA_contemporaryChargeStep_apply _ a _ q'

private lemma thueMorseDDFA_evalFrom_eq_tmPair (w : List (Fin 2)) :
    thueMorseDDFA.evalFrom 0 w = (tmPair w).1 :=
  congrArg Prod.fst (thueMorseDDFA_eval_charge_eq_tmPair w)
private lemma thueMorseDDFA_chargeDistFrom_eq_tmPair (w : List (Fin 2)) :
    thueMorseDDFA.chargeDistFrom 0 w = (tmPair w).2 :=
  congrArg Prod.snd (thueMorseDDFA_eval_charge_eq_tmPair w)
private lemma tm1010_step_eq (i : ℕ) :
    (thueMorseDDFA.evalFrom 0 ([1, 0, 1, 0].take i),
      (thueMorseDDFA.contemporaryCharge 0 [1, 0, 1, 0] i 0,
        thueMorseDDFA.contemporaryCharge 0 [1, 0, 1, 0] i 1)) =
      ((tmPair ([1, 0, 1, 0].take i)).1,
        ((tmPair ([1, 0, 1, 0].take i)).2 0, (tmPair ([1, 0, 1, 0].take i)).2 1)) := by
  rw [DDFA.contemporaryCharge_def, thueMorseDDFA_evalFrom_eq_tmPair,
    thueMorseDDFA_chargeDistFrom_eq_tmPair]

/-- Step `i = 0` of `thueMorseDDFA` on `[1, 0, 1, 0]`: state `0` and charges `(1, 0)`. -/
theorem thueMorseDDFA_contemporaryCharge_1010_zero :
    (thueMorseDDFA.evalFrom 0 ([1, 0, 1, 0].take 0),
      (thueMorseDDFA.contemporaryCharge 0 [1, 0, 1, 0] 0 0,
        thueMorseDDFA.contemporaryCharge 0 [1, 0, 1, 0] 0 1)) = (0, (1, 0)) := by
  simp [thueMorseDDFA.contemporaryCharge_zero_of_ne _ (by decide : (1 : Fin 2) ≠ 0)]
/-- Step `i = 1` of `thueMorseDDFA` on `[1, 0, 1, 0]`: state `1` and charges `(1 / 2, 1 / 2)`. -/
theorem thueMorseDDFA_contemporaryCharge_1010_one :
    (thueMorseDDFA.evalFrom 0 ([1, 0, 1, 0].take 1),
      (thueMorseDDFA.contemporaryCharge 0 [1, 0, 1, 0] 1 0,
        thueMorseDDFA.contemporaryCharge 0 [1, 0, 1, 0] 1 1)) = (1, (1 / 2, 1 / 2)) := by
  rw [tm1010_step_eq]; norm_num [List.take, tmPair, tmStep]
/-- Step `i = 2` of `thueMorseDDFA` on `[1, 0, 1, 0]`: state `1` and charges `(3 / 4, 1 / 4)`. -/
theorem thueMorseDDFA_contemporaryCharge_1010_two :
    (thueMorseDDFA.evalFrom 0 ([1, 0, 1, 0].take 2),
      (thueMorseDDFA.contemporaryCharge 0 [1, 0, 1, 0] 2 0,
        thueMorseDDFA.contemporaryCharge 0 [1, 0, 1, 0] 2 1)) = (1, (3 / 4, 1 / 4)) := by
  rw [tm1010_step_eq]; norm_num [List.take, tmPair, tmStep]
/-- Step `i = 3` of `thueMorseDDFA` on `[1, 0, 1, 0]`: state `0` and charges `(7 / 8, 1 / 8)`. -/
theorem thueMorseDDFA_contemporaryCharge_1010_three :
    (thueMorseDDFA.evalFrom 0 ([1, 0, 1, 0].take 3),
      (thueMorseDDFA.contemporaryCharge 0 [1, 0, 1, 0] 3 0,
        thueMorseDDFA.contemporaryCharge 0 [1, 0, 1, 0] 3 1)) = (0, (7 / 8, 1 / 8)) := by
  rw [tm1010_step_eq]; norm_num [List.take, tmPair, tmStep]
/-- Step `i = 4` of `thueMorseDDFA` on `[1, 0, 1, 0]`: state `0` and charges `(7 / 16, 9 / 16)`. -/
theorem thueMorseDDFA_contemporaryCharge_1010_four :
    (thueMorseDDFA.evalFrom 0 ([1, 0, 1, 0].take 4),
      (thueMorseDDFA.contemporaryCharge 0 [1, 0, 1, 0] 4 0,
        thueMorseDDFA.contemporaryCharge 0 [1, 0, 1, 0] 4 1)) = (0, (7 / 16, 9 / 16)) := by
  rw [tm1010_step_eq]; norm_num [List.take, tmPair, tmStep]

/-- Final charge-extended transition of `thueMorseDDFA` from `0` on `[1, 0, 1, 0]`. -/
theorem thueMorseDDFA_chargeTransition_1010 :
    thueMorseDDFA.chargeTransition 0 [1, 0, 1, 0] = (0, 7 / 16) := by
  rw [DDFA.chargeTransition_def, thueMorseDDFA_evalFrom_eq_tmPair,
    thueMorseDDFA_chargeDistFrom_eq_tmPair]; norm_num [tmPair, tmStep]

/-- The rational sequence `a(n)` giving the final contemporary charge of the terminal state of
`thueMorseDDFA` on `binaryExpansionWord n`. -/
noncomputable def aSeq (n : ℕ) : ℚ :=
  (thueMorseDDFA.chargeTransition 0 (binaryExpansionWord n)).2
/-- Definitional unfolding of `aSeq`. -/
theorem aSeq_def (n : ℕ) :
    aSeq n = (thueMorseDDFA.chargeTransition 0 (binaryExpansionWord n)).2 := by rfl
@[simp] theorem aSeq_zero : aSeq 0 = 1 / 2 := by
  rw [aSeq_def, binaryExpansionWord_zero, DDFA.chargeTransition_def,
    thueMorseDDFA_evalFrom_eq_tmPair, thueMorseDDFA_chargeDistFrom_eq_tmPair]
  norm_num [tmPair, tmStep]
@[simp] theorem aSeq_one : aSeq 1 = 1 / 2 := by
  rw [aSeq_def, binaryExpansionWord_one, DDFA.chargeTransition_def,
    thueMorseDDFA_evalFrom_eq_tmPair, thueMorseDDFA_chargeDistFrom_eq_tmPair]
  norm_num [tmPair, tmStep]
/-- Agreement of `aSeq 10` with the `[1, 0, 1, 0]` trace value `7 / 16`. -/
theorem aSeq_ten : aSeq 10 = 7 / 16 := by
  rw [aSeq_def, binaryExpansionWord_ten, thueMorseDDFA_chargeTransition_1010]

private lemma thueMorseDDFA_chargeDistFrom_other (w : List (Fin 2)) (q : Fin 2) :
    thueMorseDDFA.chargeDistFrom 0 w (q + 1) = 1 - thueMorseDDFA.chargeDistFrom 0 w q := by
  have hsum := thueMorseDDFA.sum_chargeDistFrom 0 w
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)] at hsum
  fin_cases q
  · change thueMorseDDFA.chargeDistFrom 0 w 1 = 1 - thueMorseDDFA.chargeDistFrom 0 w 0; linarith
  · change thueMorseDDFA.chargeDistFrom 0 w 0 = 1 - thueMorseDDFA.chargeDistFrom 0 w 1; linarith

/-- Even-index dyadic recurrence for `aSeq`: for every `m ≥ 1`, `aSeq (2 * m) = aSeq m / 2`. -/
theorem aSeq_two_mul {m : ℕ} (hm : 1 ≤ m) : aSeq (2 * m) = aSeq m / 2 := by
  rw [aSeq_def, aSeq_def, DDFA.chargeTransition_def, DDFA.chargeTransition_def,
    binaryExpansionWord_two_mul (by omega), DFA.evalFrom_append_singleton,
    DDFA.chargeDistFrom_append_singleton, thueMorseDDFA_step, add_zero,
    thueMorseDDFA_contemporaryChargeStep_apply, tmStep]; simp
/-- Odd-index dyadic recurrence for `aSeq` (`m ≥ 1`): `aSeq (2 * m + 1) = 1 - aSeq m / 2`. -/
theorem aSeq_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) : aSeq (2 * m + 1) = 1 - aSeq m / 2 := by
  rw [aSeq_def, aSeq_def, DDFA.chargeTransition_def, DDFA.chargeTransition_def,
    binaryExpansionWord_two_mul_add_one (by omega), DFA.evalFrom_append_singleton,
    DDFA.chargeDistFrom_append_singleton, thueMorseDDFA_step,
    thueMorseDDFA_contemporaryChargeStep_apply, tmStep]
  simp only [fin2_add_one_ne_self, ↓reduceIte, thueMorseDDFA_chargeDistFrom_other]; ring
/-- Combined piecewise dyadic recurrence for `aSeq n` for all `n > 1`. -/
theorem aSeq_rec {n : ℕ} (hn : 1 < n) :
    aSeq n = if n % 2 = 0 then aSeq (n / 2) / 2 else 1 - aSeq ((n - 1) / 2) / 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · simp only [hmod, ↓reduceIte]
    nth_rw 1 [show n = 2 * (n / 2) by omega]; exact aSeq_two_mul (by omega)
  · simp only [show n % 2 ≠ 0 by omega, ↓reduceIte]
    nth_rw 1 [show n = 2 * ((n - 1) / 2) + 1 by omega]; exact aSeq_two_mul_add_one (by omega)
/-- Explicit verification of the initial 15 rational values of `aSeq`. -/
theorem aSeq_prefix :
    List.map aSeq (List.range 15) =
      [1 / 2, 1 / 2, 1 / 4, 3 / 4, 1 / 8, 7 / 8, 3 / 8, 5 / 8, 1 / 16, 15 / 16, 7 / 16,
        9 / 16, 3 / 16, 13 / 16, 5 / 16] := by
  rw [show List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] by decide]
  simp only [List.map, aSeq_zero, aSeq_one]
  repeat (rw [aSeq_rec (by decide)]; norm_num [aSeq_zero, aSeq_one])

/-- Sequence `b(n)` of reduced-fraction numerators `(aSeq n).num` of `aSeq`. -/
noncomputable def bSeq (n : ℕ) : ℤ := (aSeq n).num
/-- Definitional unfolding of `bSeq`. -/
theorem bSeq_def (n : ℕ) : bSeq n = (aSeq n).num := by rfl

/-- Affine-rescaled numerator sequence `(bSeq n + 1) / 2` matching OEIS `A131271` for `n ≥ 1`. -/
noncomputable def modifiedBSeq (n : ℕ) : ℤ := (bSeq n + 1) / 2
/-- Definitional unfolding of `modifiedBSeq`. -/
theorem modifiedBSeq_def (n : ℕ) : modifiedBSeq n = (bSeq n + 1) / 2 := by rfl

/-- Triangular array `T(m, k)` (`m ≥ 0`, `1 ≤ k ≤ 2 ^ m`) defining OEIS sequence `A131271`:
`T(0, 1) = 1`, `T(m + 1, 2k - 1) = T(m, k)`, and `T(m + 1, 2k) = 2 ^ (m + 1) + 1 - T(m, k)`. -/
def a131271Triangle : ℕ → ℕ → ℤ
  | 0, k => if k = 1 then 1 else 0
  | m + 1, k =>
    if k % 2 = 1 then a131271Triangle m ((k + 1) / 2)
    else 2 ^ (m + 1) + 1 - a131271Triangle m (k / 2)
/-- Base-row unfolding of `a131271Triangle`. -/
theorem a131271Triangle_zero (k : ℕ) : a131271Triangle 0 k = if k = 1 then 1 else 0 := by rfl
/-- Step-row unfolding of `a131271Triangle`. -/
theorem a131271Triangle_succ (m k : ℕ) :
    a131271Triangle (m + 1) k =
      if k % 2 = 1 then a131271Triangle m ((k + 1) / 2)
      else 2 ^ (m + 1) + 1 - a131271Triangle m (k / 2) := by rfl
@[simp] theorem a131271Triangle_zero_one : a131271Triangle 0 1 = 1 := by rfl
/-- Odd-column recurrence `T(m + 1, 2k - 1) = T(m, k)` for `1 ≤ k`. -/
theorem a131271Triangle_succ_odd {m k : ℕ} (hk : 1 ≤ k) :
    a131271Triangle (m + 1) (2 * k - 1) = a131271Triangle m k := by
  simp [a131271Triangle, show (2 * k - 1) % 2 = 1 by omega, show (2 * k - 1 + 1) / 2 = k by omega]
/-- Even-column recurrence `T(m + 1, 2k) = 2 ^ (m + 1) + 1 - T(m, k)`. -/
theorem a131271Triangle_succ_even (m k : ℕ) :
    a131271Triangle (m + 1) (2 * k) = 2 ^ (m + 1) + 1 - a131271Triangle m k := by
  simp [a131271Triangle, show 2 * k / 2 = k by omega]

/-- Every entry `a131271Triangle m k` in row `m` (`1 ≤ k ≤ 2 ^ m`) lies in `{1, …, 2 ^ m}`. -/
theorem a131271Triangle_bounds {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ m) :
    1 ≤ a131271Triangle m k ∧ a131271Triangle m k ≤ 2 ^ m := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 1 := by omega
    simp
  | succ m ih =>
    rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
    · set j := k / 2
      have hj1 : 1 ≤ j := by omega
      have hj2 : j ≤ 2 ^ m := by rw [Nat.pow_succ'] at hk2; omega
      obtain ⟨hlo, hhi⟩ := ih hj1 hj2
      rw [show k = 2 * j by omega, a131271Triangle_succ_even]
      have hpow : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by ring
      have hpos : (1 : ℤ) ≤ (2 : ℤ) ^ m := one_le_pow₀ (by norm_num)
      omega
    · set j := (k + 1) / 2
      have hj1 : 1 ≤ j := by omega
      obtain ⟨hlo, hhi⟩ := ih hj1 (by rw [Nat.pow_succ'] at hk2; omega)
      rw [show k = 2 * j - 1 by omega, a131271Triangle_succ_odd hj1]
      have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ m := by positivity
      have h2 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by ring
      exact ⟨hlo, by omega⟩

/-- Exact closed form of `aSeq` along dyadic blocks `2 ^ m + k - 1` (`1 ≤ k ≤ 2 ^ m`) in terms of
`a131271Triangle m k`. -/
theorem aSeq_eq_a131271Triangle {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ m) :
    aSeq (2 ^ m + k - 1) = (2 * a131271Triangle m k - 1 : ℚ) / 2 ^ (m + 1) := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 1 := by omega
    norm_num [a131271Triangle_zero_one]
  | succ m ih =>
    have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
    · set j := k / 2
      have hj1 : 1 ≤ j := by omega
      have hidx : 2 ^ (m + 1) + k - 1 = 2 * (2 ^ m + j - 1) + 1 := by rw [Nat.pow_succ']; omega
      rw [hidx, aSeq_two_mul_add_one (by omega), ih hj1 (by rw [Nat.pow_succ'] at hk2; omega),
        show k = 2 * j by omega, a131271Triangle_succ_even]
      push_cast; field_simp; ring
    · set j := (k + 1) / 2
      have hj1 : 1 ≤ j := by omega
      have hidx : 2 ^ (m + 1) + k - 1 = 2 * (2 ^ m + j - 1) := by rw [Nat.pow_succ']; omega
      rw [hidx, aSeq_two_mul (by omega), ih hj1 (by rw [Nat.pow_succ'] at hk2; omega),
        show k = 2 * j - 1 by omega, a131271Triangle_succ_odd hj1]
      field_simp; ring

/-- The odd numerator `2 * a131271Triangle m k - 1` is coprime to the power-of-two denominator
`2 ^ (m + 1)`. -/
theorem isCoprime_two_mul_a131271Triangle_sub_one (m k : ℕ) :
    IsCoprime (2 * a131271Triangle m k - 1) ((2 : ℤ) ^ (m + 1)) :=
  (Odd.isCoprime_two (⟨a131271Triangle m k - 1, by ring⟩ : Odd _)).pow_right
/-- Reduced-numerator formula `bSeq (2 ^ m + k - 1) = 2 * a131271Triangle m k - 1` for
`1 ≤ k ≤ 2 ^ m`. -/
theorem bSeq_eq_two_mul_a131271Triangle_sub_one {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ m) :
    bSeq (2 ^ m + k - 1) = 2 * a131271Triangle m k - 1 := by
  rw [bSeq_def, aSeq_eq_a131271Triangle hk1 hk2]
  have hcast : ((2 * a131271Triangle m k - 1 : ℚ) / 2 ^ (m + 1)) =
      (((2 * a131271Triangle m k - 1 : ℤ) : ℚ) / (((2 : ℤ) ^ (m + 1) : ℤ) : ℚ)) := by norm_cast
  rw [hcast]
  exact Rat.num_div_eq_of_coprime (by positivity)
    (Int.isCoprime_iff_nat_coprime.mp (isCoprime_two_mul_a131271Triangle_sub_one m k))
/-- Exact row-by-row agreement between `(bSeq (2 ^ m + k - 1) + 1) / 2` and the OEIS `A131271`
triangular array `a131271Triangle m k` for every `m : ℕ` and `1 ≤ k ≤ 2 ^ m`. -/
theorem bSeq_add_one_div_two_eq_a131271Triangle {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ m) :
    (bSeq (2 ^ m + k - 1) + 1) / 2 = a131271Triangle m k := by
  rw [bSeq_eq_two_mul_a131271Triangle_sub_one hk1 hk2]; omega
/-- Direct flattened-index agreement of `modifiedBSeq n` (`n ≥ 1`) with `a131271Triangle` via
`m = Nat.log 2 n` and `k = n + 1 - 2 ^ Nat.log 2 n`. -/
theorem modifiedBSeq_eq_a131271Triangle_log {n : ℕ} (hn : 1 ≤ n) :
    modifiedBSeq n = a131271Triangle (Nat.log 2 n) (n + 1 - 2 ^ Nat.log 2 n) := by
  have hlo : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hhi : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  rw [Nat.pow_succ'] at hhi; rw [modifiedBSeq_def]
  nth_rw 1 [← show 2 ^ Nat.log 2 n + (n + 1 - 2 ^ Nat.log 2 n) - 1 = n by omega]
  exact bSeq_add_one_div_two_eq_a131271Triangle (by omega) (by omega)

private def dyadicPairs (len : ℕ) : List (ℕ × ℕ) :=
  ((List.range 5).flatMap fun m ↦ (List.range (2 ^ m)).map fun j ↦ (m, j + 1)).take len
/-- Explicit verification of the initial 25 reduced-numerator entries of `bSeq`. -/
theorem bSeq_prefix :
    List.map bSeq (List.range 25) =
      [1, 1, 1, 3, 1, 7, 3, 5, 1, 15, 7, 9, 3, 13, 5, 11, 1, 31, 15, 17, 7, 25, 9, 23, 3] := by
  have h0 : bSeq 0 = 1 := by
    rw [bSeq_def, aSeq_zero]
    exact Rat.num_div_eq_of_coprime (a := 1) (b := 2) (by decide) (by decide)
  have hrange : List.range 25 = 0 :: (dyadicPairs 24).map (fun p ↦ 2 ^ p.1 + p.2 - 1) := by decide
  have hbnds : ∀ p ∈ dyadicPairs 24, 1 ≤ p.2 ∧ p.2 ≤ 2 ^ p.1 := by decide
  rw [hrange, List.map_cons, h0, List.map_map,
    show List.map (bSeq ∘ fun p : ℕ × ℕ ↦ 2 ^ p.1 + p.2 - 1) (dyadicPairs 24) =
      (dyadicPairs 24).map (fun p ↦ 2 * a131271Triangle p.1 p.2 - 1) from
      List.map_congr_left fun p hp ↦
        bSeq_eq_two_mul_a131271Triangle_sub_one (hbnds p hp).1 (hbnds p hp).2]
  decide
/-- Explicit verification of the initial 19 positive-index values `(b(n) + 1) / 2` (`n = 1..19`). -/
theorem modifiedBSeq_prefix :
    (List.range 19).map (fun i ↦ modifiedBSeq (i + 1)) =
      [1, 1, 2, 1, 4, 2, 3, 1, 8, 4, 5, 2, 7, 3, 6, 1, 16, 8, 9] := by
  have hrange : (List.range 19).map (· + 1) =
      (dyadicPairs 19).map (fun p ↦ 2 ^ p.1 + p.2 - 1) := by decide
  have hbnds : ∀ p ∈ dyadicPairs 19, 1 ≤ p.2 ∧ p.2 ≤ 2 ^ p.1 := by decide
  change List.map (modifiedBSeq ∘ (· + 1)) (List.range 19) = _
  rw [← List.map_map, hrange, List.map_map,
    show List.map (modifiedBSeq ∘ fun p : ℕ × ℕ ↦ 2 ^ p.1 + p.2 - 1) (dyadicPairs 19) =
      (dyadicPairs 19).map (fun p ↦ a131271Triangle p.1 p.2) from
      List.map_congr_left fun p hp ↦ by
        rw [Function.comp_apply, modifiedBSeq_def]
        exact bSeq_add_one_div_two_eq_a131271Triangle (hbnds p hp).1 (hbnds p hp).2]
  decide

end Papers.arxiv_2506_14072
