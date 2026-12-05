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

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Papers.arxiv_2506_14072.Defs

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# Contemporary Charge Dynamics and Charge-Extended Transition Functions

This module develops contemporary charge distributions, charge-extended transition functions, and
reduced charge-extended transition/output functions for `DDFA` and `DDFAO` following Section 2 of
John M. Campbell (`arXiv:2506.14072v1`):

- `DDFA.contemporaryChargeStep`, `DDFA.chargeDistFrom`, `DDFA.contemporaryCharge`: the three-branch
  contemporary charge recurrence $c^{q, i}$, its fiberwise redistribution identity, nonnegativity,
  total-charge conservation $\sum_{q' \in Q} c^{q, i}(q') = 1$, and `[0, 1]` bounds, plus computable
  evaluation `DDFA.chargeDistFromFin` over finite decidable types.
- `DDFA.chargeTransition`, `DDFA.chargeTransitionIcc`, `DDFAO.chargeTransition`: the charge-extended
  transition function $\delta^c : Q \times \Sigma^* \to Q \times [0, 1]$.
- `DDFA.reducedChargeTransition`, `DDFAO.reducedOutput`, `DDFA.reducedChargeTransitionRat`, and
  `DDFAO.reducedOutputRat`: formal reduced transitions in `σ →₀ ℚ` (satisfying $q \cdot 1 = q$ and
  $q \cdot 0 = 0$) and their numerical `ℚ`-valued specializations.

## Main declarations

- `Papers.arxiv_2506_14072.DDFA.contemporaryChargeStep`,
  `Papers.arxiv_2506_14072.DDFA.chargeDistFrom`,
  `Papers.arxiv_2506_14072.DDFA.chargeDistFromFin`,
  `Papers.arxiv_2506_14072.DDFA.contemporaryCharge`
- `Papers.arxiv_2506_14072.DDFA.chargeTransition`,
  `Papers.arxiv_2506_14072.DDFA.chargeTransitionIcc`,
  `Papers.arxiv_2506_14072.DDFAO.chargeTransition`
- `Papers.arxiv_2506_14072.DDFA.reducedChargeTransition`,
  `Papers.arxiv_2506_14072.DDFAO.reducedOutput`,
  `Papers.arxiv_2506_14072.DDFA.reducedChargeTransitionRat`,
  `Papers.arxiv_2506_14072.DDFAO.reducedOutputRat`

## Source correspondence

- `DischargingDFAv193.tex` (`arXiv:2506.14072v1`):
  - `\label{definitionchargeext}`,
    `\label{setdeltacqw}` (lines 429–487): `DDFA.contemporaryChargeStep`,
    `DDFA.contemporaryCharge`, `DDFA.chargeTransition`, `DDFA.chargeTransitionIcc`
  - Remark on `ℚ` conventions (lines 720–723) and `\label{reduceddefinition}` (lines 725–741):
    `DDFA.reducedChargeTransition`, `DDFAO.reducedOutput`, `DDFA.reducedChargeTransitionRat`,
    `DDFAO.reducedOutputRat`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_14072

universe u v w

section ChargeDynamics

variable {α : Type u} {σ : Type v} {Δ : Type w}

/-- One step of contemporary-charge evolution on `M : DDFA α σ` from current state `qCur` upon
reading character `a : α`, defined directly by the three-branch piecewise recurrence of the source
paper. -/
noncomputable def DDFA.contemporaryChargeStep (M : DDFA α σ) (qCur : σ) (a : α)
    (c : σ → ℚ) : σ → ℚ := by
  classical
  exact fun q' ↦
    if q' = qCur then
      if M.step qCur a ≠ qCur then
        c qCur * (1 - M.nCurrent qCur a -
          ∑ᶠ t ∈ {t : α | t ≠ a ∧ M.step qCur t ≠ qCur}, M.nNotCurrent qCur t)
      else
        c qCur * (1 - ∑ᶠ t ∈ {t : α | t ≠ a ∧ M.step qCur t ≠ qCur}, M.nNotCurrent qCur t)
    else if q' = M.step qCur a then
      c (M.step qCur a) + c qCur * (M.nCurrent qCur a +
        ∑ᶠ t ∈ {t : α | t ≠ a ∧ M.step qCur t = M.step qCur a}, M.nNotCurrent qCur t)
    else
      c q' + c qCur * ∑ᶠ t ∈ {t : α | M.step qCur t = q'}, M.nNotCurrent qCur t

private lemma DDFA.contemporaryChargeStep_congr {M₁ M₂ : DDFA α σ}
    (hstep : M₁.step = M₂.step) (hcur : M₁.nCurrent = M₂.nCurrent)
    (hnot : M₁.nNotCurrent = M₂.nNotCurrent) (qCur : σ) (a : α) (c : σ → ℚ) :
    M₁.contemporaryChargeStep qCur a c = M₂.contemporaryChargeStep qCur a c := by
  classical
  funext q'
  unfold DDFA.contemporaryChargeStep
  simp only [hstep, hcur, hnot]

/-- Current-state branch of `DDFA.contemporaryChargeStep` when `M.step qCur a ≠ qCur`. -/
theorem DDFA.contemporaryChargeStep_cur_of_ne (M : DDFA α σ) {qCur : σ} {a : α}
    (hne : M.step qCur a ≠ qCur) (c : σ → ℚ) :
    M.contemporaryChargeStep qCur a c qCur =
      c qCur * (1 - M.nCurrent qCur a -
        ∑ᶠ t ∈ {t : α | t ≠ a ∧ M.step qCur t ≠ qCur}, M.nNotCurrent qCur t) := by
  simp [DDFA.contemporaryChargeStep, hne]

/-- Current-state branch of `DDFA.contemporaryChargeStep` when `M.step qCur a = qCur`. -/
theorem DDFA.contemporaryChargeStep_cur_of_eq (M : DDFA α σ) {qCur : σ} {a : α}
    (heq : M.step qCur a = qCur) (c : σ → ℚ) :
    M.contemporaryChargeStep qCur a c qCur =
      c qCur * (1 - ∑ᶠ t ∈ {t : α | t ≠ a ∧ M.step qCur t ≠ qCur}, M.nNotCurrent qCur t) := by
  simp [DDFA.contemporaryChargeStep, heq]

/-- Next-state branch of `DDFA.contemporaryChargeStep` when `M.step qCur a ≠ qCur`. -/
theorem DDFA.contemporaryChargeStep_next_of_ne (M : DDFA α σ) {qCur : σ} {a : α}
    (hne : M.step qCur a ≠ qCur) (c : σ → ℚ) :
    M.contemporaryChargeStep qCur a c (M.step qCur a) =
      c (M.step qCur a) + c qCur * (M.nCurrent qCur a +
        ∑ᶠ t ∈ {t : α | t ≠ a ∧ M.step qCur t = M.step qCur a}, M.nNotCurrent qCur t) := by
  simp [DDFA.contemporaryChargeStep, hne]

/-- Next-state branch of `DDFA.contemporaryChargeStep` when `M.step qCur a = qCur`. -/
theorem DDFA.contemporaryChargeStep_next_of_eq (M : DDFA α σ) {qCur : σ} {a : α}
    (heq : M.step qCur a = qCur) (c : σ → ℚ) :
    M.contemporaryChargeStep qCur a c (M.step qCur a) =
      M.contemporaryChargeStep qCur a c qCur :=
  congrArg (M.contemporaryChargeStep qCur a c) heq

/-- Other-state branch of `DDFA.contemporaryChargeStep` for `q' ≠ qCur` and
`q' ≠ M.step qCur a`. -/
theorem DDFA.contemporaryChargeStep_other (M : DDFA α σ) {qCur q' : σ} {a : α}
    (hq1 : q' ≠ qCur) (hq2 : q' ≠ M.step qCur a) (c : σ → ℚ) :
    M.contemporaryChargeStep qCur a c q' =
      c q' + c qCur * ∑ᶠ t ∈ {t : α | M.step qCur t = q'}, M.nNotCurrent qCur t := by
  simp [DDFA.contemporaryChargeStep, hq1, hq2]

/-- Computable step operator over `[Fintype α] [DecidableEq α] [DecidableEq σ]` matching
`DDFA.contemporaryChargeStep`. -/
def DDFA.chargeStepFin [Fintype α] [DecidableEq α] [DecidableEq σ]
    (M : DDFA α σ) (qCur : σ) (a : α) (c : σ → ℚ) (q' : σ) : ℚ :=
  (if q' = qCur then 0 else c q') +
    c qCur * ((if M.step qCur a = q' then M.nCurrent qCur a else 0) +
      ∑ t ∈ (Finset.univ.erase a).filter (fun t ↦ M.step qCur t = q'),
        M.nNotCurrent qCur t)

/-- Unified fiber-redistribution formula for `DDFA.contemporaryChargeStep`: using the unit
total-charge identity, `qCur` redistributes its entire charge `c qCur` along `M.step qCur a` with
weight `nCurrent qCur a` and along `M.step qCur t` (`t ≠ a`) with weight `nNotCurrent qCur t`,
while all other states retain their prior charge. -/
theorem DDFA.contemporaryChargeStep_eq_finset [Fintype α] [DecidableEq α] [DecidableEq σ]
    (M : DDFA α σ) (qCur : σ) (a : α) (c : σ → ℚ) (q' : σ) :
    M.contemporaryChargeStep qCur a c q' = M.chargeStepFin qCur a c q' := by
  have htot := M.total_charge_erase qCur a
  have hsplit : ∑ t ∈ Finset.univ.erase a, M.nNotCurrent qCur t =
      (∑ t ∈ (Finset.univ.erase a).filter (fun t ↦ M.step qCur t = qCur),
          M.nNotCurrent qCur t) +
        ∑ t ∈ (Finset.univ.erase a).filter (fun t ↦ M.step qCur t ≠ qCur),
          M.nNotCurrent qCur t :=
    (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase a)
      (fun t ↦ M.step qCur t = qCur) (fun t ↦ M.nNotCurrent qCur t)).symm
  unfold DDFA.chargeStepFin
  rcases eq_or_ne qCur q' with rfl | hq1'
  · have hfin : (∑ᶠ t ∈ {t : α | t ≠ a ∧ M.step qCur t ≠ qCur}, M.nNotCurrent qCur t) =
        ∑ t ∈ (Finset.univ.erase a).filter (fun t ↦ M.step qCur t ≠ qCur),
          M.nNotCurrent qCur t := by
      have hs : {t : α | t ≠ a ∧ M.step qCur t ≠ qCur} =
          ↑((Finset.univ.erase a).filter (fun t ↦ M.step qCur t ≠ qCur)) := by
        ext t
        simp [and_comm]
      rw [hs, finsum_mem_coe_finset]
    by_cases hloop : M.step qCur a = qCur
    · rw [M.contemporaryChargeStep_cur_of_eq hloop, hfin]
      simp only [↓reduceIte, hloop, zero_add]
      congr 1
      linarith
    · rw [M.contemporaryChargeStep_cur_of_ne hloop, hfin]
      simp only [↓reduceIte, hloop, zero_add]
      congr 1
      linarith
  · have hq1 : q' ≠ qCur := hq1'.symm
    by_cases hq2 : q' = M.step qCur a
    · have hloop : M.step qCur a ≠ qCur := fun h ↦ hq1 (hq2.trans h)
      rw [hq2, M.contemporaryChargeStep_next_of_ne hloop]
      have hfin : (∑ᶠ t ∈ {t : α | t ≠ a ∧ M.step qCur t = M.step qCur a},
          M.nNotCurrent qCur t) =
          ∑ t ∈ (Finset.univ.erase a).filter (fun t ↦ M.step qCur t = M.step qCur a),
            M.nNotCurrent qCur t := by
        have hs : {t : α | t ≠ a ∧ M.step qCur t = M.step qCur a} =
            ↑((Finset.univ.erase a).filter (fun t ↦ M.step qCur t = M.step qCur a)) := by
          ext t
          simp [and_comm]
        rw [hs, finsum_mem_coe_finset]
      rw [hfin]
      simp [← hq2, hq1]
    · rw [M.contemporaryChargeStep_other hq1 hq2]
      have hfin : (∑ᶠ t ∈ {t : α | M.step qCur t = q'}, M.nNotCurrent qCur t) =
          ∑ t ∈ (Finset.univ.erase a).filter (fun t ↦ M.step qCur t = q'),
            M.nNotCurrent qCur t := by
        have hs : {t : α | M.step qCur t = q'} =
            ↑((Finset.univ.erase a).filter (fun t ↦ M.step qCur t = q')) := by
          ext t
          simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_erase, Finset.mem_univ,
            and_true]
          constructor
          · intro ht
            exact ⟨fun hta ↦ hq2 (hta ▸ ht.symm), ht⟩
          · exact And.right
        rw [hs, finsum_mem_coe_finset]
      rw [hfin]
      have hne' : M.step qCur a ≠ q' := Ne.symm hq2
      simp [hq1, hne']

theorem DDFA.chargeStepFin_def [Fintype α] [DecidableEq α] [DecidableEq σ]
    (M : DDFA α σ) (qCur : σ) (a : α) (c : σ → ℚ) (q' : σ) :
    M.chargeStepFin qCur a c q' =
      (if q' = qCur then 0 else c q') +
        c qCur * ((if M.step qCur a = q' then M.nCurrent qCur a else 0) +
          ∑ t ∈ (Finset.univ.erase a).filter (fun t ↦ M.step qCur t = q'),
            M.nNotCurrent qCur t) := by
  rfl

/-- Nonnegativity preservation of `DDFA.contemporaryChargeStep` over a finite alphabet `α`. -/
theorem DDFA.contemporaryChargeStep_nonneg [Finite α] (M : DDFA α σ) (qCur : σ) (a : α)
    {c : σ → ℚ} (hc : ∀ q, 0 ≤ c q) (q' : σ) :
    0 ≤ M.contemporaryChargeStep qCur a c q' := by
  cases nonempty_fintype α
  classical
  rw [M.contemporaryChargeStep_eq_finset, M.chargeStepFin_def]
  refine add_nonneg ?_ (mul_nonneg (hc qCur) (add_nonneg ?_ ?_))
  · split_ifs
    · exact le_rfl
    · exact hc q'
  · split_ifs
    · exact M.nCurrent_nonneg qCur a
    · exact le_rfl
  · exact Finset.sum_nonneg fun t _ ↦ M.nNotCurrent_nonneg qCur t

/-- Total-charge conservation of `DDFA.contemporaryChargeStep`: the sum of charges across a finite
state set `σ` is invariant under every transition step. -/
theorem DDFA.sum_contemporaryChargeStep [Finite α] [Fintype σ] (M : DDFA α σ) (qCur : σ) (a : α)
    (c : σ → ℚ) :
    ∑ q' : σ, M.contemporaryChargeStep qCur a c q' = ∑ q' : σ, c q' := by
  cases nonempty_fintype α
  classical
  simp_rw [M.contemporaryChargeStep_eq_finset, M.chargeStepFin_def]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ x : σ, if x = qCur then (0 : ℚ) else c x) = ∑ x ∈ Finset.univ.erase qCur, c x := by
    rw [← Finset.add_sum_erase _ (fun x ↦ if x = qCur then (0 : ℚ) else c x)
      (Finset.mem_univ qCur)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hne : x ≠ qCur := Finset.ne_of_mem_erase hx
    simp [hne]
  have h2 : (∑ x : σ, ((if M.step qCur a = x then M.nCurrent qCur a else 0) +
      ∑ t ∈ (Finset.univ.erase a).filter (fun t ↦ M.step qCur t = x),
        M.nNotCurrent qCur t)) = 1 := by
    rw [Finset.sum_add_distrib]
    have ha : (∑ x : σ, if M.step qCur a = x then M.nCurrent qCur a else 0) =
        M.nCurrent qCur a := by
      simp
    have hb : (∑ x : σ, ∑ t ∈ (Finset.univ.erase a).filter (fun t ↦ M.step qCur t = x),
        M.nNotCurrent qCur t) = ∑ t ∈ Finset.univ.erase a, M.nNotCurrent qCur t :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [ha, hb]
    exact M.total_charge_erase qCur a
  rw [h1, h2, mul_one, add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ qCur)]

/-- Initial unit-charge distribution centered at state `q : σ` (`1` at `q` and `0` elsewhere). -/
noncomputable def initCharge (q : σ) : σ → ℚ := by
  classical
  exact fun q' ↦ if q' = q then 1 else 0

@[simp]
theorem initCharge_self (q : σ) : initCharge q q = 1 := by
  simp [initCharge]

theorem initCharge_of_ne {q q' : σ} (h : q' ≠ q) : initCharge q q' = 0 := by
  simp [initCharge, h]

theorem initCharge_apply [DecidableEq σ] (q q' : σ) :
    initCharge q q' = if q' = q then 1 else 0 := by
  classical
  simp [initCharge]

/-- Coupled state-and-charge fold from an arbitrary starting pair `(q, c)` along a word `w`. -/
noncomputable def DDFA.evalChargePairFrom (M : DDFA α σ) (q : σ) (c : σ → ℚ)
    (w : List α) : σ × (σ → ℚ) :=
  w.foldl (fun p a ↦ (M.step p.1 a, M.contemporaryChargeStep p.1 a p.2)) (q, c)

@[simp]
theorem DDFA.evalChargePairFrom_nil (M : DDFA α σ) (q : σ) (c : σ → ℚ) :
    M.evalChargePairFrom q c [] = (q, c) := by
  rfl

@[simp]
theorem DDFA.evalChargePairFrom_cons (M : DDFA α σ) (q : σ) (c : σ → ℚ) (a : α) (w : List α) :
    M.evalChargePairFrom q c (a :: w) =
      M.evalChargePairFrom (M.step q a) (M.contemporaryChargeStep q a c) w := by
  rfl

theorem DDFA.evalChargePairFrom_append (M : DDFA α σ) (q : σ) (c : σ → ℚ) (u v : List α) :
    M.evalChargePairFrom q c (u ++ v) =
      M.evalChargePairFrom (M.evalChargePairFrom q c u).1 (M.evalChargePairFrom q c u).2 v := by
  simp [DDFA.evalChargePairFrom, List.foldl_append]

@[simp]
theorem DDFA.evalChargePairFrom_fst (M : DDFA α σ) (q : σ) (c : σ → ℚ) (w : List α) :
    (M.evalChargePairFrom q c w).1 = M.evalFrom q w := by
  induction w generalizing q c with
  | nil => rfl
  | cons a w ih => simp [ih]

private lemma DDFA.evalChargePairFrom_congr {M₁ M₂ : DDFA α σ}
    (hstep : M₁.step = M₂.step) (hcur : M₁.nCurrent = M₂.nCurrent)
    (hnot : M₁.nNotCurrent = M₂.nNotCurrent) (q : σ) (c : σ → ℚ) (w : List α) :
    M₁.evalChargePairFrom q c w = M₂.evalChargePairFrom q c w := by
  induction w generalizing q c with
  | nil => rfl
  | cons a w ih =>
    rw [DDFA.evalChargePairFrom_cons, DDFA.evalChargePairFrom_cons, hstep,
      DDFA.contemporaryChargeStep_congr hstep hcur hnot, ih]

/-- Charge distribution on `σ` obtained after starting with unit charge at `q` and processing the
entire word `w : List α` from left to right. -/
noncomputable def DDFA.chargeDistFrom (M : DDFA α σ) (q : σ) (w : List α) : σ → ℚ :=
  (M.evalChargePairFrom q (initCharge q) w).2

/-- Definitional unfolding of `DDFA.chargeDistFrom`. -/
theorem DDFA.chargeDistFrom_def (M : DDFA α σ) (q : σ) (w : List α) :
    M.chargeDistFrom q w = (M.evalChargePairFrom q (initCharge q) w).2 := by
  rfl

@[simp]
theorem DDFA.chargeDistFrom_nil (M : DDFA α σ) (q : σ) :
    M.chargeDistFrom q [] = initCharge q := by
  rfl

@[simp]
theorem DDFA.chargeDistFrom_append_singleton (M : DDFA α σ) (q : σ) (w : List α) (a : α) :
    M.chargeDistFrom q (w ++ [a]) =
      M.contemporaryChargeStep (M.evalFrom q w) a (M.chargeDistFrom q w) := by
  rw [DDFA.chargeDistFrom_def, M.evalChargePairFrom_append, DDFA.evalChargePairFrom_fst]
  rfl

/-- Computable charge distribution fold over `[Fintype α] [DecidableEq α] [DecidableEq σ]` for
direct evaluation by `decide`. -/
def DDFA.chargeDistFromFin [Fintype α] [DecidableEq α] [DecidableEq σ]
    (M : DDFA α σ) (q : σ) (w : List α) : σ → ℚ :=
  (w.foldl (fun p a ↦ (M.step p.1 a, M.chargeStepFin p.1 a p.2))
    (q, fun q' ↦ if q' = q then 1 else 0)).2

/-- Agreement of `DDFA.chargeDistFrom` with computable `DDFA.chargeDistFromFin`. -/
theorem DDFA.chargeDistFrom_eq_fin [Fintype α] [DecidableEq α] [DecidableEq σ]
    (M : DDFA α σ) (q : σ) (w : List α) :
    M.chargeDistFrom q w = M.chargeDistFromFin q w := by
  have hstep : ∀ u : List α,
      M.evalChargePairFrom q (initCharge q) u =
        u.foldl (fun p a ↦ (M.step p.1 a, M.chargeStepFin p.1 a p.2))
          (q, fun q' ↦ if q' = q then 1 else 0) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      ext x
      · rfl
      · exact initCharge_apply q x
    | append_singleton u a ih =>
      rw [DDFA.evalChargePairFrom_append, List.foldl_append, ← ih]
      simp only [DDFA.evalChargePairFrom_cons, DDFA.evalChargePairFrom_nil, List.foldl_cons,
        List.foldl_nil, Prod.mk.injEq, true_and]
      funext q'
      exact M.contemporaryChargeStep_eq_finset _ a _ q'
  exact congrArg Prod.snd (hstep w)

/-- Contemporary charge `c^{q, i}` on `σ` at step `i` when processing input word `w` from initial
state `q`. -/
noncomputable def DDFA.contemporaryCharge (M : DDFA α σ) (q : σ) (w : List α) (i : ℕ) : σ → ℚ :=
  M.chargeDistFrom q (w.take i)

/-- Definitional unfolding of `DDFA.contemporaryCharge`. -/
theorem DDFA.contemporaryCharge_def (M : DDFA α σ) (q : σ) (w : List α) (i : ℕ) :
    M.contemporaryCharge q w i = M.chargeDistFrom q (w.take i) := by
  rfl

@[simp]
theorem DDFA.contemporaryCharge_zero (M : DDFA α σ) (q : σ) (w : List α) :
    M.contemporaryCharge q w 0 = initCharge q := by
  rfl

@[simp]
theorem DDFA.contemporaryCharge_zero_self (M : DDFA α σ) (q : σ) (w : List α) :
    M.contemporaryCharge q w 0 q = 1 :=
  initCharge_self q

theorem DDFA.contemporaryCharge_zero_of_ne (M : DDFA α σ) {q q' : σ} (w : List α) (h : q' ≠ q) :
    M.contemporaryCharge q w 0 q' = 0 :=
  initCharge_of_ne h

/-- Step recurrence for `DDFA.contemporaryCharge` from index `i` to `i + 1` (`i < w.length`). -/
theorem DDFA.contemporaryCharge_succ (M : DDFA α σ) (q : σ) (w : List α) {i : ℕ}
    (hi : i < w.length) :
    M.contemporaryCharge q w (i + 1) =
      M.contemporaryChargeStep (M.evalFrom q (w.take i)) w[i] (M.contemporaryCharge q w i) := by
  rw [DDFA.contemporaryCharge_def, List.take_succ_eq_append_getElem hi,
    DDFA.chargeDistFrom_append_singleton, ← DDFA.contemporaryCharge_def]

@[simp]
theorem DDFA.contemporaryCharge_length (M : DDFA α σ) (q : σ) (w : List α) :
    M.contemporaryCharge q w w.length = M.chargeDistFrom q w := by
  simp [DDFA.contemporaryCharge_def]

/-- Nonnegativity of `DDFA.chargeDistFrom` at every state `q' : σ`. -/
theorem DDFA.chargeDistFrom_nonneg [Finite α] (M : DDFA α σ) (q : σ) (w : List α) (q' : σ) :
    0 ≤ M.chargeDistFrom q w q' := by
  suffices ∀ x : σ, 0 ≤ M.chargeDistFrom q w x from this q'
  induction w using List.reverseRecOn with
  | nil =>
    intro x
    classical
    simp only [DDFA.chargeDistFrom_nil, initCharge_apply]
    split_ifs <;> norm_num
  | append_singleton u a ih =>
    intro x
    rw [DDFA.chargeDistFrom_append_singleton]
    exact M.contemporaryChargeStep_nonneg _ a ih x

/-- Total-charge conservation for `DDFA.chargeDistFrom`: the charges across a finite state type `σ`
always sum to `1`. -/
theorem DDFA.sum_chargeDistFrom [Finite α] [Fintype σ] (M : DDFA α σ) (q : σ) (w : List α) :
    ∑ q' : σ, M.chargeDistFrom q w q' = 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    classical
    simp [initCharge_apply]
  | append_singleton u a ih =>
    rw [DDFA.chargeDistFrom_append_singleton, M.sum_contemporaryChargeStep, ih]

/-- Upper bound `DDFA.chargeDistFrom q w q' ≤ 1` on any finite state type `σ`. -/
theorem DDFA.chargeDistFrom_le_one [Finite α] [Finite σ] (M : DDFA α σ) (q : σ) (w : List α)
    (q' : σ) :
    M.chargeDistFrom q w q' ≤ 1 := by
  cases nonempty_fintype σ
  rw [← M.sum_chargeDistFrom q w]
  exact Finset.single_le_sum (fun x _ ↦ M.chargeDistFrom_nonneg q w x) (Finset.mem_univ q')

/-- Every entry of `DDFA.chargeDistFrom` on a finite state type `σ` lies in `[0, 1] ⊆ ℚ`. -/
theorem DDFA.chargeDistFrom_mem_Icc [Finite α] [Finite σ] (M : DDFA α σ) (q : σ) (w : List α)
    (q' : σ) :
    M.chargeDistFrom q w q' ∈ Set.Icc (0 : ℚ) 1 :=
  ⟨M.chargeDistFrom_nonneg q w q', M.chargeDistFrom_le_one q w q'⟩

/-- Every entry of `DDFA.contemporaryCharge` on a finite state type `σ` lies in `[0, 1] ⊆ ℚ`. -/
theorem DDFA.contemporaryCharge_mem_Icc [Finite α] [Finite σ] (M : DDFA α σ) (q : σ) (w : List α)
    (i : ℕ) (q' : σ) :
    M.contemporaryCharge q w i q' ∈ Set.Icc (0 : ℚ) 1 :=
  M.chargeDistFrom_mem_Icc q (w.take i) q'

/-- Charge-extended transition function `δ^c : σ → List α → σ × ℚ` of a `DDFA`, returning the final
state `M.evalFrom q w` paired with its final contemporary charge. -/
noncomputable def DDFA.chargeTransition (M : DDFA α σ) (q : σ) (w : List α) : σ × ℚ :=
  (M.evalFrom q w, M.chargeDistFrom q w (M.evalFrom q w))

/-- Definitional unfolding of `DDFA.chargeTransition`. -/
theorem DDFA.chargeTransition_def (M : DDFA α σ) (q : σ) (w : List α) :
    M.chargeTransition q w = (M.evalFrom q w, M.chargeDistFrom q w (M.evalFrom q w)) := by
  rfl

@[simp]
theorem DDFA.chargeTransition_nil (M : DDFA α σ) (q : σ) :
    M.chargeTransition q [] = (q, 1) := by
  simp [DDFA.chargeTransition_def]

@[simp]
theorem DDFA.chargeTransition_fst (M : DDFA α σ) (q : σ) (w : List α) :
    (M.chargeTransition q w).1 = M.evalFrom q w := by
  rfl

@[simp]
theorem DDFA.chargeTransition_snd (M : DDFA α σ) (q : σ) (w : List α) :
    (M.chargeTransition q w).2 = M.contemporaryCharge q w w.length (M.evalFrom q w) := by
  simp [DDFA.chargeTransition_def]

/-- The final charge `(M.chargeTransition q w).2` on a finite state type `σ` lies in `[0, 1]`. -/
theorem DDFA.chargeTransition_snd_mem_Icc [Finite α] [Finite σ] (M : DDFA α σ) (q : σ)
    (w : List α) :
    (M.chargeTransition q w).2 ∈ Set.Icc (0 : ℚ) 1 :=
  M.chargeDistFrom_mem_Icc q w (M.evalFrom q w)

/-- Subtype-codomain presentation `δ^c : σ → List α → σ × Set.Icc (0 : ℚ) 1` on a finite state
type `σ`. -/
noncomputable def DDFA.chargeTransitionIcc [Finite α] [Finite σ] (M : DDFA α σ) (q : σ)
    (w : List α) :
    σ × Set.Icc (0 : ℚ) 1 :=
  ((M.chargeTransition q w).1, ⟨(M.chargeTransition q w).2, M.chargeTransition_snd_mem_Icc q w⟩)

@[simp]
theorem DDFA.chargeTransitionIcc_fst [Finite α] [Finite σ] (M : DDFA α σ) (q : σ) (w : List α) :
    (M.chargeTransitionIcc q w).1 = M.evalFrom q w := by
  rfl

@[simp]
theorem DDFA.chargeTransitionIcc_snd_coe [Finite α] [Finite σ] (M : DDFA α σ) (q : σ)
    (w : List α) :
    ((M.chargeTransitionIcc q w).2 : ℚ) = (M.chargeTransition q w).2 := by
  rfl

/-- Contemporary charge `c^{q, i}` of a `DDFAO` (independent of the output map). -/
noncomputable def DDFAO.contemporaryCharge (M : DDFAO α σ Δ) (q : σ) (w : List α) (i : ℕ) :
    σ → ℚ :=
  (M.toDDFA ∅).contemporaryCharge q w i

/-- Charge distribution `chargeDistFrom` of a `DDFAO`. -/
noncomputable def DDFAO.chargeDistFrom (M : DDFAO α σ Δ) (q : σ) (w : List α) : σ → ℚ :=
  (M.toDDFA ∅).chargeDistFrom q w

/-- Charge-extended transition function `δ^c` of a `DDFAO`. -/
noncomputable def DDFAO.chargeTransition (M : DDFAO α σ Δ) (q : σ) (w : List α) : σ × ℚ :=
  (M.toDDFA ∅).chargeTransition q w

theorem DDFAO.contemporaryCharge_def (M : DDFAO α σ Δ) (q : σ) (w : List α) (i : ℕ) :
    M.contemporaryCharge q w i = (M.toDDFA ∅).contemporaryCharge q w i := by
  rfl

theorem DDFAO.chargeDistFrom_def (M : DDFAO α σ Δ) (q : σ) (w : List α) :
    M.chargeDistFrom q w = (M.toDDFA ∅).chargeDistFrom q w := by
  rfl

theorem DDFAO.chargeTransition_def (M : DDFAO α σ Δ) (q : σ) (w : List α) :
    M.chargeTransition q w = (M.toDDFA ∅).chargeTransition q w := by
  rfl

theorem DDFAO.chargeDistFrom_toDDFA (M : DDFAO α σ Δ) (S : Set Δ) (q : σ) (w : List α) :
    (M.toDDFA S).chargeDistFrom q w = M.chargeDistFrom q w := by
  rw [DDFA.chargeDistFrom_def, DDFAO.chargeDistFrom_def, DDFA.chargeDistFrom_def]
  exact congrArg Prod.snd
    (DDFA.evalChargePairFrom_congr (M₁ := M.toDDFA S) (M₂ := M.toDDFA ∅)
      (by simp) (by simp) (by simp) q (initCharge q) w)

theorem DDFAO.contemporaryCharge_toDDFA (M : DDFAO α σ Δ) (S : Set Δ) (q : σ) (w : List α)
    (i : ℕ) :
    (M.toDDFA S).contemporaryCharge q w i = M.contemporaryCharge q w i :=
  M.chargeDistFrom_toDDFA S q (w.take i)

theorem DDFAO.chargeTransition_toDDFA (M : DDFAO α σ Δ) (S : Set Δ) (q : σ) (w : List α) :
    (M.toDDFA S).chargeTransition q w = M.chargeTransition q w := by
  rw [DDFA.chargeTransition_def, DDFAO.chargeTransition_def, DDFA.chargeTransition_def,
    DDFAO.evalFrom_toDDFA, DDFAO.evalFrom_toDDFA, M.chargeDistFrom_toDDFA,
    ← DDFAO.chargeDistFrom_def]

@[simp]
theorem DDFAO.chargeTransition_nil (M : DDFAO α σ Δ) (q : σ) :
    M.chargeTransition q [] = (q, 1) :=
  (M.toDDFA ∅).chargeTransition_nil q

@[simp]
theorem DDFAO.chargeTransition_fst (M : DDFAO α σ Δ) (q : σ) (w : List α) :
    (M.chargeTransition q w).1 = M.evalFrom q w := by
  rw [DDFAO.chargeTransition_def, DDFA.chargeTransition_fst, DDFAO.evalFrom_toDDFA]

@[simp]
theorem DDFAO.chargeTransition_snd (M : DDFAO α σ Δ) (q : σ) (w : List α) :
    (M.chargeTransition q w).2 = M.contemporaryCharge q w w.length (M.evalFrom q w) := by
  rw [DDFAO.chargeTransition_def, DDFA.chargeTransition_snd, DDFAO.evalFrom_toDDFA,
    DDFAO.contemporaryCharge_def]

/-! ### Reduced charge-extended transition and reduced output functions -/

/-- Formal reduced charge-extended transition function `δ̄^c : σ → List α → (σ →₀ ℚ)` of a `DDFA`,
sending `(q, w)` to the formal `ℚ`-multiple `Finsupp.single (δ^c(q, w, 1)) (δ^c(q, w, 2))` in the
free `ℚ`-vector space on `σ` (where `Finsupp.single q 1` embeds `q` and `Finsupp.single q 0 = 0`).
-/
noncomputable def DDFA.reducedChargeTransition (M : DDFA α σ) (q : σ) (w : List α) : σ →₀ ℚ :=
  Finsupp.single (M.chargeTransition q w).1 (M.chargeTransition q w).2

/-- Definitional unfolding of `DDFA.reducedChargeTransition`. -/
theorem DDFA.reducedChargeTransition_def (M : DDFA α σ) (q : σ) (w : List α) :
    M.reducedChargeTransition q w =
      Finsupp.single (M.chargeTransition q w).1 (M.chargeTransition q w).2 := by
  rfl

@[simp]
theorem DDFA.reducedChargeTransition_nil (M : DDFA α σ) (q : σ) :
    M.reducedChargeTransition q [] = Finsupp.single q 1 := by
  simp [DDFA.reducedChargeTransition_def]

theorem DDFA.reducedChargeTransition_eq_smul_single_one (M : DDFA α σ) (q : σ) (w : List α) :
    M.reducedChargeTransition q w =
      (M.chargeTransition q w).2 • Finsupp.single (M.chargeTransition q w).1 (1 : ℚ) := by
  simp [DDFA.reducedChargeTransition_def]

/-- Formal reduced charge-extended transition function `δ̄^c : σ → List α → (σ →₀ ℚ)` of a `DDFAO`.
-/
noncomputable def DDFAO.reducedChargeTransition (M : DDFAO α σ Δ) (q : σ) (w : List α) : σ →₀ ℚ :=
  (M.toDDFA ∅).reducedChargeTransition q w

/-- Definitional unfolding of `DDFAO.reducedChargeTransition`. -/
theorem DDFAO.reducedChargeTransition_def (M : DDFAO α σ Δ) (q : σ) (w : List α) :
    M.reducedChargeTransition q w =
      Finsupp.single (M.chargeTransition q w).1 (M.chargeTransition q w).2 := by
  rw [DDFAO.reducedChargeTransition, DDFA.reducedChargeTransition_def, ← DDFAO.chargeTransition_def]

@[simp]
theorem DDFAO.reducedChargeTransition_nil (M : DDFAO α σ Δ) (q : σ) :
    M.reducedChargeTransition q [] = Finsupp.single q 1 :=
  (M.toDDFA ∅).reducedChargeTransition_nil q

/-- Formal reduced output map `τ̄ : (σ →₀ ℚ) →ₗ[ℚ] (Δ →₀ ℚ)` extending `M.output : σ → Δ`
`ℚ`-linearly, so that `M.reducedOutput (M.reducedChargeTransition q w)` equals the formal product
of `M.output (M.chargeTransition q w).1` and `(M.chargeTransition q w).2`. -/
noncomputable def DDFAO.reducedOutput (M : DDFAO α σ Δ) : (σ →₀ ℚ) →ₗ[ℚ] (Δ →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ M.output

/-- Definitional unfolding of `DDFAO.reducedOutput`. -/
theorem DDFAO.reducedOutput_def (M : DDFAO α σ Δ) :
    M.reducedOutput = Finsupp.lmapDomain ℚ ℚ M.output := by
  rfl

@[simp]
theorem DDFAO.reducedOutput_reducedChargeTransition (M : DDFAO α σ Δ) (q : σ) (w : List α) :
    M.reducedOutput (M.reducedChargeTransition q w) =
      Finsupp.single (M.output (M.chargeTransition q w).1) (M.chargeTransition q w).2 := by
  simp [DDFAO.reducedOutput_def, DDFAO.reducedChargeTransition_def]

/-- Numerical reduced charge-extended transition function when states are `ℚ`-valued (`σ = ℚ`). -/
noncomputable def DDFA.reducedChargeTransitionRat (M : DDFA α ℚ) (q : ℚ) (w : List α) : ℚ :=
  (M.chargeTransition q w).1 * (M.chargeTransition q w).2

/-- Definitional unfolding of `DDFA.reducedChargeTransitionRat`. -/
theorem DDFA.reducedChargeTransitionRat_def (M : DDFA α ℚ) (q : ℚ) (w : List α) :
    M.reducedChargeTransitionRat q w =
      (M.chargeTransition q w).1 * (M.chargeTransition q w).2 := by
  rfl

/-- Compatibility between `DDFA.reducedChargeTransition` and `DDFA.reducedChargeTransitionRat`:
evaluating the formal product via `Finsupp.linearCombination ℚ id` yields the numerical product. -/
theorem DDFA.linearCombination_reducedChargeTransition_eq_rat (M : DDFA α ℚ) (q : ℚ) (w : List α) :
    Finsupp.linearCombination ℚ id (M.reducedChargeTransition q w) =
      M.reducedChargeTransitionRat q w := by
  rw [DDFA.reducedChargeTransition_def, Finsupp.linearCombination_single, id_eq, smul_eq_mul,
    mul_comm, DDFA.reducedChargeTransitionRat_def]

/-- Numerical reduced charge-extended transition function of a `DDFAO` when `σ = ℚ`. -/
noncomputable def DDFAO.reducedChargeTransitionRat (M : DDFAO α ℚ Δ) (q : ℚ) (w : List α) : ℚ :=
  (M.chargeTransition q w).1 * (M.chargeTransition q w).2

/-- Definitional unfolding of `DDFAO.reducedChargeTransitionRat`. -/
theorem DDFAO.reducedChargeTransitionRat_def (M : DDFAO α ℚ Δ) (q : ℚ) (w : List α) :
    M.reducedChargeTransitionRat q w =
      (M.chargeTransition q w).1 * (M.chargeTransition q w).2 := by
  rfl

/-- Numerical reduced output evaluation `τ̄ : (σ →₀ ℚ) →ₗ[ℚ] ℚ` of a `DDFAO` with `ℚ`-valued output
alphabet (`Δ = ℚ`). -/
noncomputable def DDFAO.reducedOutputRat (M : DDFAO α σ ℚ) : (σ →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ M.output

/-- Definitional unfolding of `DDFAO.reducedOutputRat`. -/
theorem DDFAO.reducedOutputRat_def (M : DDFAO α σ ℚ) :
    M.reducedOutputRat = Finsupp.linearCombination ℚ M.output := by
  rfl

@[simp]
theorem DDFAO.reducedOutputRat_reducedChargeTransition (M : DDFAO α σ ℚ) (q : σ) (w : List α) :
    M.reducedOutputRat (M.reducedChargeTransition q w) =
      M.output (M.chargeTransition q w).1 * (M.chargeTransition q w).2 := by
  rw [DDFAO.reducedOutputRat_def, DDFAO.reducedChargeTransition_def,
    Finsupp.linearCombination_single, smul_eq_mul, mul_comm]

end ChargeDynamics

end Papers.arxiv_2506_14072
