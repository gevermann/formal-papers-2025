module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Schaurecker, David Wozabal, Nils
   Löhndorf, Thorsten Staake, "High-frequency intraday trading for battery storages",
   arXiv:2504.06932 (v1), https://arxiv.org/abs/2504.06932, DOI:
   https://doi.org/10.1016/j.apenergy.2026.128550. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06932.IntrinsicDP

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Stagewise Dynamic Programming and Equivalence with MILP and Reduced 1D DP

Formalizes the exact stagewise dynamic programming reformulation (`eq:intrinsic_dp_long`) and
proves its exact value-function equivalence with both the monolithic modified intrinsic MILP
(`eq:intrinsic_vanilla`) and the reduced one-dimensional dynamic program (`eq:intrinsic_dp`) at
step size `κ = 1` for Schaurecker, Wozabal, Löhndorf, and Staake (`arXiv:2504.06932v1`).

## Main declarations

- `Papers.arxiv_2504_06932.stageCashflow`,
  `Papers.arxiv_2504_06932.IsStageLongFeasible`,
  `Papers.arxiv_2504_06932.stageLongValues`,
  `Papers.arxiv_2504_06932.longDPValue`: stagewise Bellman recursion (`eq:intrinsic_dp_long`).
- `Papers.arxiv_2504_06932.longDPValue_zero_eq_sSup_intrinsicMILP`: exact equivalence between
  `longDPValue` at stage `0` and the supremum objective of `eq:intrinsic_vanilla`.
- `Papers.arxiv_2504_06932.reducedDPValue_one_eq_longDPValue`: exact equivalence between the
  reduced 1D dynamic program (`eq:intrinsic_dp`, `κ = 1`) and `longDPValue`.
- `Papers.arxiv_2504_06932.reducedDPValue_one_zero_eq_sSup_intrinsicMILP`: combined equivalence
  from the reduced 1D DP (`κ = 1`) to the monolithic MILP.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.06932v1`):
- Section 3.3 (`eq:intrinsic_dp_long` and `eq:intrinsic_dp`, `main.tex:357–390`): `stageCashflow`,
  `IsStageLongFeasible`, `longDPValue`, `longDPValue_zero_eq_sSup_intrinsicMILP`,
  `reducedDPValue_one_eq_longDPValue`, `reducedDPValue_one_zero_eq_sSup_intrinsicMILP`.

## Formalization notes

In `eq:intrinsic_dp_long` (`main.tex:367`), the withdrawal upper bound was printed as
`-(1 - \alpha_t)\bar{f}` instead of `-(1 - \alpha_t)\underline{f}`; `IsStageLongFeasible`
uses the physical bound `-(1 - \alpha_t)\underline{f}` matching `eq:intrinsic_vanilla`
(`main.tex:320`). See `## Formalization Notes` in `Papers/arxiv_2504_06932/README.md` and
`Papers/arxiv_2504_06932/Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06932

/-! ### Exact Stagewise DP (`eq:intrinsic_dp_long`) & Equivalence Theorems -/

/-- Single-stage net trading cashflow `∑_{j ∈ 𝒪_t^-} (P_j - ν) q_j - ∑_{j ∈ 𝒪_t^+} (P_j + ν) q_j`
in `eq:intrinsic_vanilla` and `eq:intrinsic_dp_long`. -/
def stageCashflow (B : BatteryParams) (book : OrderBook)
    (qAsk : Fin book.asks.length → ℝ) (qBid : Fin book.bids.length → ℝ) : ℝ :=
  (∑ j : Fin book.bids.length, ((book.bids.get j).price - B.nu) * qBid j) -
    (∑ j : Fin book.asks.length, ((book.asks.get j).price + B.nu) * qAsk j)

theorem stageCashflow_def (B : BatteryParams) (book : OrderBook)
    (qAsk : Fin book.asks.length → ℝ) (qBid : Fin book.bids.length → ℝ) :
    stageCashflow B book qAsk qBid =
      (∑ j : Fin book.bids.length, ((book.bids.get j).price - B.nu) * qBid j) -
        (∑ j : Fin book.asks.length, ((book.asks.get j).price + B.nu) * qAsk j) := by rfl

@[simp, grind =]
theorem stageCashflow_apply (B : BatteryParams) (book : OrderBook)
    (qAsk : Fin book.asks.length → ℝ) (qBid : Fin book.bids.length → ℝ) :
    stageCashflow B book qAsk qBid =
      (∑ j : Fin book.bids.length, ((book.bids.get j).price - B.nu) * qBid j) -
        (∑ j : Fin book.asks.length, ((book.asks.get j).price + B.nu) * qAsk j) := by
  rw [stageCashflow_def]

theorem stageCashflow_zero (B : BatteryParams) (book : OrderBook) :
    stageCashflow B book (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  simp

/-- Single-stage feasibility predicate for the stagewise dynamic program (`eq:intrinsic_dp_long`,
`main.tex:360–370`). -/
def IsStageLongFeasible (B : BatteryParams) (book : OrderBook) (s f0_t : ℝ)
    (qAsk : Fin book.asks.length → ℝ) (qBid : Fin book.bids.length → ℝ)
    (kAsk : Fin book.asks.length → ℕ) (kBid : Fin book.bids.length → ℕ)
    (f i w s' : ℝ) (alpha : Bool) : Prop :=
  (∀ j : Fin book.asks.length,
    0 ≤ qAsk j ∧ qAsk j ≤ (book.asks.get j).qty ∧ qAsk j = (kAsk j : ℝ) * B.unit) ∧
  (∀ j : Fin book.bids.length,
    0 ≤ qBid j ∧ qBid j ≤ (book.bids.get j).qty ∧ qBid j = (kBid j : ℝ) * B.unit) ∧
  f = f0_t + (∑ j : Fin book.asks.length, qAsk j) - (∑ j : Fin book.bids.length, qBid j) ∧
  f ∈ Set.Icc B.fUnder B.fBar ∧
  BinarySplitFeasible B alpha f i w ∧
  s' = s + B.etaPos * i - w / B.etaNeg ∧
  s' ∈ Set.Icc 0 B.sBar

theorem isStageLongFeasible_def (B : BatteryParams) (book : OrderBook) (s f0_t : ℝ)
    (qAsk : Fin book.asks.length → ℝ) (qBid : Fin book.bids.length → ℝ)
    (kAsk : Fin book.asks.length → ℕ) (kBid : Fin book.bids.length → ℕ)
    (f i w s' : ℝ) (alpha : Bool) :
    IsStageLongFeasible B book s f0_t qAsk qBid kAsk kBid f i w s' alpha =
      ((∀ j : Fin book.asks.length,
        0 ≤ qAsk j ∧ qAsk j ≤ (book.asks.get j).qty ∧ qAsk j = (kAsk j : ℝ) * B.unit) ∧
      (∀ j : Fin book.bids.length,
        0 ≤ qBid j ∧ qBid j ≤ (book.bids.get j).qty ∧ qBid j = (kBid j : ℝ) * B.unit) ∧
      f = f0_t + (∑ j : Fin book.asks.length, qAsk j) - (∑ j : Fin book.bids.length, qBid j) ∧
      f ∈ Set.Icc B.fUnder B.fBar ∧
      BinarySplitFeasible B alpha f i w ∧
      s' = s + B.etaPos * i - w / B.etaNeg ∧
      s' ∈ Set.Icc 0 B.sBar) := by rfl

@[simp, grind =]
theorem isStageLongFeasible_iff {B : BatteryParams} {book : OrderBook} {s f0_t : ℝ}
    {qAsk : Fin book.asks.length → ℝ} {qBid : Fin book.bids.length → ℝ}
    {kAsk : Fin book.asks.length → ℕ} {kBid : Fin book.bids.length → ℕ}
    {f i w s' : ℝ} {alpha : Bool} :
    IsStageLongFeasible B book s f0_t qAsk qBid kAsk kBid f i w s' alpha ↔
      (∀ j : Fin book.asks.length,
        0 ≤ qAsk j ∧ qAsk j ≤ (book.asks.get j).qty ∧ qAsk j = (kAsk j : ℝ) * B.unit) ∧
      (∀ j : Fin book.bids.length,
        0 ≤ qBid j ∧ qBid j ≤ (book.bids.get j).qty ∧ qBid j = (kBid j : ℝ) * B.unit) ∧
      f = f0_t + (∑ j : Fin book.asks.length, qAsk j) - (∑ j : Fin book.bids.length, qBid j) ∧
      f ∈ Set.Icc B.fUnder B.fBar ∧
      BinarySplitFeasible B alpha f i w ∧
      s' = s + B.etaPos * i - w / B.etaNeg ∧
      s' ∈ Set.Icc 0 B.sBar := by
  rw [isStageLongFeasible_def]

/-- Set of Bellman objective values `stageCashflow + cont s'` over all feasible single-stage
actions in `eq:intrinsic_dp_long`. -/
def stageLongValues (B : BatteryParams) (book : OrderBook) (s f0_t : ℝ)
    (cont : ℝ → ℝ) : Set ℝ :=
  {v : ℝ | ∃ (qAsk : Fin book.asks.length → ℝ) (qBid : Fin book.bids.length → ℝ)
    (kAsk : Fin book.asks.length → ℕ) (kBid : Fin book.bids.length → ℕ)
    (f i w s' : ℝ) (alpha : Bool),
    IsStageLongFeasible B book s f0_t qAsk qBid kAsk kBid f i w s' alpha ∧
    v = stageCashflow B book qAsk qBid + cont s'}

/-- Auxiliary backward-induction recursion for the stagewise dynamic program
(`eq:intrinsic_dp_long`), indexed by remaining stages `rem`. -/
def longDPValueAux (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook) (f0 : Fin T → ℝ) :
    ℕ → ℝ → ℝ
  | 0, _ => 0
  | rem + 1, s =>
    if h : T - (rem + 1) < T then
      sSup (stageLongValues B (books ⟨T - (rem + 1), h⟩) s (f0 ⟨T - (rem + 1), h⟩)
        (longDPValueAux B T books f0 rem))
    else 0

@[simp]
theorem longDPValueAux_zero (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (s : ℝ) :
    longDPValueAux B T books f0 0 s = 0 := by rfl

theorem longDPValueAux_succ (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (rem : ℕ) (s : ℝ) :
    longDPValueAux B T books f0 (rem + 1) s =
      if h : T - (rem + 1) < T then
        sSup (stageLongValues B (books ⟨T - (rem + 1), h⟩) s (f0 ⟨T - (rem + 1), h⟩)
          (longDPValueAux B T books f0 rem))
      else 0 := by rfl

/-- Value function `V_t(s)` of the exact stagewise dynamic program (`eq:intrinsic_dp_long`,
`main.tex:357–373`) for stage `t : ℕ` (`0`-indexed, with `V_t(s) = 0` for `t ≥ T`). -/
def longDPValue (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook) (f0 : Fin T → ℝ)
    (t : ℕ) (s : ℝ) : ℝ :=
  longDPValueAux B T books f0 (T - t) s

theorem longDPValue_def (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (t : ℕ) (s : ℝ) :
    longDPValue B T books f0 t s = longDPValueAux B T books f0 (T - t) s := by rfl

@[simp]
theorem longDPValue_of_ge (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) {t : ℕ} (ht : T ≤ t) (s : ℝ) :
    longDPValue B T books f0 t s = 0 := by
  rw [longDPValue_def, Nat.sub_eq_zero_of_le ht, longDPValueAux_zero]

theorem longDPValue_of_lt (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) {t : ℕ} (ht : t < T) (s : ℝ) :
    longDPValue B T books f0 t s =
      sSup (stageLongValues B (books ⟨t, ht⟩) s (f0 ⟨t, ht⟩)
        (longDPValue B T books f0 (t + 1))) := by
  have hsub1 : T - t = (T - (t + 1)) + 1 := by omega
  have hsub2 : T - ((T - (t + 1)) + 1) = t := by omega
  have hlt : T - ((T - (t + 1)) + 1) < T := by omega
  have hfin : (⟨T - ((T - (t + 1)) + 1), hlt⟩ : Fin T) = ⟨t, ht⟩ := Fin.ext hsub2
  rw [longDPValue_def, hsub1, longDPValueAux_succ]
  simp only [hlt, ↓reduceDIte, hfin]
  rfl

private def stageCashflowBound (B : BatteryParams) (book : OrderBook) : ℝ :=
  (∑ j : Fin book.bids.length, |(book.bids.get j).price - B.nu| * (book.bids.get j).qty) +
    (∑ j : Fin book.asks.length, |(book.asks.get j).price + B.nu| * (book.asks.get j).qty)

private theorem stageCashflowBound_nonneg (B : BatteryParams) (book : OrderBook) :
    0 ≤ stageCashflowBound B book :=
  add_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (book.bids.get j).qty_pos.le)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (book.asks.get j).qty_pos.le)

private theorem stageCashflow_le_bound (B : BatteryParams) (book : OrderBook)
    {qAsk : Fin book.asks.length → ℝ} {qBid : Fin book.bids.length → ℝ}
    (hqA : ∀ j, 0 ≤ qAsk j ∧ qAsk j ≤ (book.asks.get j).qty)
    (hqB : ∀ j, 0 ≤ qBid j ∧ qBid j ≤ (book.bids.get j).qty) :
    stageCashflow B book qAsk qBid ≤ stageCashflowBound B book := by
  rw [stageCashflow_def, stageCashflowBound, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
  · exact mul_le_mul (le_abs_self _) (hqB j).2 (hqB j).1 (abs_nonneg _)
  · rw [← neg_mul]
    exact mul_le_mul (neg_le_abs _) (hqA j).2 (hqA j).1 (abs_nonneg _)

private def stageTotalBound (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook) : ℕ → ℝ
  | 0 => 0
  | rem + 1 =>
    if h : T - (rem + 1) < T then
      stageCashflowBound B (books ⟨T - (rem + 1), h⟩) + stageTotalBound B T books rem
    else 0

private theorem stageTotalBound_nonneg (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (rem : ℕ) : 0 ≤ stageTotalBound B T books rem := by
  induction rem with
  | zero => exact le_rfl
  | succ rem ih =>
    dsimp only [stageTotalBound]
    split_ifs with h
    · exact add_nonneg (stageCashflowBound_nonneg B _) ih
    · exact le_rfl

private theorem longDPValueAux_le_bound (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (rem : ℕ) (s : ℝ) :
    longDPValueAux B T books f0 rem s ≤ stageTotalBound B T books rem := by
  induction rem generalizing s with
  | zero => simp [stageTotalBound]
  | succ rem ih =>
    rw [longDPValueAux_succ]
    dsimp only [stageTotalBound]
    split_ifs with h
    · by_cases hne : (stageLongValues B (books ⟨T - (rem + 1), h⟩) s (f0 ⟨T - (rem + 1), h⟩)
          (longDPValueAux B T books f0 rem)).Nonempty
      · refine csSup_le hne ?_
        rintro v ⟨qAsk, qBid, _, _, _, _, _, s', _, hfeas, rfl⟩
        exact add_le_add
          (stageCashflow_le_bound B _ (fun j ↦ ⟨(hfeas.1 j).1, (hfeas.1 j).2.1⟩)
            (fun j ↦ ⟨(hfeas.2.1 j).1, (hfeas.2.1 j).2.1⟩))
          (ih s')
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
        exact add_nonneg (stageCashflowBound_nonneg B _) (stageTotalBound_nonneg B T books rem)
    · exact le_rfl

private theorem stageLongValues_bddAbove (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (rem : ℕ) (t : Fin T) (s : ℝ) :
    BddAbove (stageLongValues B (books t) s (f0 t) (longDPValueAux B T books f0 rem)) := by
  refine ⟨stageCashflowBound B (books t) + stageTotalBound B T books rem, ?_⟩
  rintro v ⟨qAsk, qBid, _, _, _, _, _, s', _, hfeas, rfl⟩
  exact add_le_add
    (stageCashflow_le_bound B _ (fun j ↦ ⟨(hfeas.1 j).1, (hfeas.1 j).2.1⟩)
      (fun j ↦ ⟨(hfeas.2.1 j).1, (hfeas.2.1 j).2.1⟩))
    (longDPValueAux_le_bound B T books f0 rem s')

private theorem intrinsicMILP_bddAbove (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (s0 : ℝ) (f0 : Fin T → ℝ) :
    BddAbove {v : ℝ | ∃ sol, IsIntrinsicMILPFeasible B T books s0 f0 sol ∧
      intrinsicMILPObj B T books sol = v} := by
  refine ⟨∑ t : Fin T, stageCashflowBound B (books t), ?_⟩
  rintro v ⟨sol, hfeas, rfl⟩
  rw [isIntrinsicMILPFeasible_iff] at hfeas
  rw [intrinsicMILPObj_def]
  exact Finset.sum_le_sum fun t _ ↦ stageCashflow_le_bound B (books t)
    (fun j ↦ ⟨(hfeas.1 t j).1, (hfeas.1 t j).2.1⟩)
    (fun j ↦ ⟨(hfeas.2.1 t j).1, (hfeas.2.1 t j).2.1⟩)

private theorem intrinsicMILPObj_le_longDPValue_zero {B : BatteryParams} {T : ℕ}
    {books : Fin T → OrderBook} {s0 : ℝ} {f0 : Fin T → ℝ} {sol : IntrinsicMILPSol B T books}
    (hfeas : IsIntrinsicMILPFeasible B T books s0 f0 sol) :
    intrinsicMILPObj B T books sol ≤ longDPValue B T books f0 0 s0 := by
  rw [isIntrinsicMILPFeasible_iff] at hfeas
  let sAt : ℕ → ℝ := fun k ↦
    if hk0 : k = 0 then s0 else if hk : k - 1 < T then sol.s ⟨k - 1, hk⟩ else s0
  have hrem : ∀ (rem : ℕ), rem ≤ T →
      (∑ t : Fin T with T - rem ≤ t.val, stageCashflow B (books t) (sol.qAsk t) (sol.qBid t)) ≤
        longDPValueAux B T books f0 rem (sAt (T - rem)) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      have hemp : (Finset.univ.filter fun t : Fin T ↦ T - 0 ≤ t.val) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
          Finset.notMem_empty, iff_false, not_le]
        exact t.isLt
      rw [hemp, Finset.sum_empty, longDPValueAux_zero]
    | succ rem ih =>
      intro hle
      have ht : T - (rem + 1) < T := by omega
      let tFin : Fin T := ⟨T - (rem + 1), ht⟩
      have hsplit_filter :
          (Finset.univ.filter fun t : Fin T ↦ T - (rem + 1) ≤ t.val) =
            insert tFin (Finset.univ.filter fun t : Fin T ↦ T - rem ≤ t.val) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, tFin]
        omega
      have hnot_mem : tFin ∉ (Finset.univ.filter fun t : Fin T ↦ T - rem ≤ t.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, tFin]
        omega
      rw [hsplit_filter, Finset.sum_insert hnot_mem, longDPValueAux_succ]
      simp only [ht, ↓reduceDIte]
      have hstage_feas :
          IsStageLongFeasible B (books tFin) (sAt (T - (rem + 1))) (f0 tFin)
            (sol.qAsk tFin) (sol.qBid tFin) (sol.kAsk tFin) (sol.kBid tFin)
            (sol.f tFin) (sol.i tFin) (sol.w tFin) (sol.s tFin) (sol.alpha tFin) := by
        obtain ⟨hqA, hqB, hf_bal, hf_box, hsp, hs_eq, hs_box⟩ := hfeas
        refine ⟨hqA tFin, hqB tFin, hf_bal tFin, hf_box tFin, hsp tFin, ?_, hs_box tFin⟩
        have hs_prev :
            sAt (T - (rem + 1)) =
              if _h0 : tFin.val = 0 then s0 else sol.s ⟨tFin.val - 1, by omega⟩ := by
          dsimp only [sAt, tFin]
          split_ifs <;> first | rfl | omega
        rw [hs_prev]
        exact hs_eq tFin
      have hs_next : sAt (T - rem) = sol.s tFin := by
        have hfin : (⟨T - rem - 1, by omega⟩ : Fin T) = tFin := Fin.ext (by dsimp [tFin]; omega)
        have hne0 : T - rem ≠ 0 := by omega
        have hlt0 : T - rem - 1 < T := by omega
        dsimp only [sAt]
        simp only [hne0, hlt0, ↓reduceDIte]
        exact congrArg sol.s hfin
      have hmem_val :
          stageCashflow B (books tFin) (sol.qAsk tFin) (sol.qBid tFin) +
              longDPValueAux B T books f0 rem (sAt (T - rem)) ∈
            stageLongValues B (books tFin) (sAt (T - (rem + 1))) (f0 tFin)
              (longDPValueAux B T books f0 rem) := by
        refine ⟨sol.qAsk tFin, sol.qBid tFin, sol.kAsk tFin, sol.kBid tFin,
          sol.f tFin, sol.i tFin, sol.w tFin, sol.s tFin, sol.alpha tFin, hstage_feas, ?_⟩
        rw [hs_next]
      exact (add_le_add_right (ih (by omega)) _).trans
        (le_csSup (stageLongValues_bddAbove B T books f0 rem tFin _) hmem_val)
  have hT := hrem T le_rfl
  have hall : (Finset.univ.filter fun t : Fin T ↦ T - T ≤ t.val) = Finset.univ := by
    ext t
    simp
  rw [hall, Nat.sub_self] at hT
  have hs0_eq : sAt 0 = s0 := by
    dsimp only [sAt]
    simp only [↓reduceDIte]
  rw [hs0_eq] at hT
  rw [longDPValue_def, Nat.sub_zero, intrinsicMILPObj_def]
  exact hT

private abbrev StageAction (book : OrderBook) :=
  (Fin book.asks.length → ℝ) × (Fin book.bids.length → ℝ) ×
    (Fin book.asks.length → ℕ) × (Fin book.bids.length → ℕ) ×
    ℝ × ℝ × ℝ × ℝ × Bool

private def forwardStateRec {B : BatteryParams} {T : ℕ} {books : Fin T → OrderBook}
    (s0 : ℝ) (hs0 : s0 ∈ Set.Icc 0 B.sBar)
    (step : ∀ (t : Fin T) (s : ℝ), s ∈ Set.Icc 0 B.sBar →
      { d : StageAction (books t) // d.2.2.2.2.2.2.2.1 ∈ Set.Icc 0 B.sBar }) :
    ∀ (k : ℕ), k ≤ T → { s : ℝ // s ∈ Set.Icc 0 B.sBar }
  | 0, _ => ⟨s0, hs0⟩
  | k + 1, hk =>
    let prev := forwardStateRec s0 hs0 step k (Nat.le_of_succ_le hk)
    let st := step ⟨k, hk⟩ prev.1 prev.2
    ⟨st.1.2.2.2.2.2.2.2.1, st.2⟩

private theorem exists_milpSol_gt_of_lt_longDPValue {B : BatteryParams} {T : ℕ}
    {books : Fin T → OrderBook} {s0 : ℝ} {f0 : Fin T → ℝ}
    (hs0 : s0 ∈ Set.Icc 0 B.sBar)
    (hstage_ne : ∀ (t : Fin T) (s : ℝ), s ∈ Set.Icc 0 B.sBar →
      ∃ (qAsk : Fin (books t).asks.length → ℝ) (qBid : Fin (books t).bids.length → ℝ)
        (kAsk : Fin (books t).asks.length → ℕ) (kBid : Fin (books t).bids.length → ℕ)
        (f i w s' : ℝ) (alpha : Bool),
        IsStageLongFeasible B (books t) s (f0 t) qAsk qBid kAsk kBid f i w s' alpha)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ sol : IntrinsicMILPSol B T books,
      IsIntrinsicMILPFeasible B T books s0 f0 sol ∧
        longDPValue B T books f0 0 s0 - ε < intrinsicMILPObj B T books sol := by
  classical
  let δ : ℝ := ε / ((T : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hstep_choice :
      ∀ (t : Fin T) (s : ℝ) (_hs : s ∈ Set.Icc 0 B.sBar),
        ∃ d : StageAction (books t),
          IsStageLongFeasible B (books t) s (f0 t)
            d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2.1
            d.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2 ∧
          longDPValue B T books f0 t.val s - δ <
            stageCashflow B (books t) d.1 d.2.1 +
              longDPValue B T books f0 (t.val + 1) d.2.2.2.2.2.2.2.1 := by
    intro t s hs
    obtain ⟨q0, qb0, ka0, kb0, f1, i1, w1, s1, al1, hf1⟩ := hstage_ne t s hs
    have hne : (stageLongValues B (books t) s (f0 t)
        (longDPValue B T books f0 (t.val + 1))).Nonempty :=
      ⟨stageCashflow B (books t) q0 qb0 + longDPValue B T books f0 (t.val + 1) s1,
        q0, qb0, ka0, kb0, f1, i1, w1, s1, al1, hf1, rfl⟩
    rw [longDPValue_of_lt B T books f0 t.isLt s]
    obtain ⟨v, hv_mem, hv_gt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hδ_pos)
    obtain ⟨qAsk, qBid, kAsk, kBid, f, i, w, s', alpha, hfeas, rfl⟩ := hv_mem
    exact ⟨⟨qAsk, qBid, kAsk, kBid, f, i, w, s', alpha⟩, hfeas, hv_gt⟩
  let chooseAct : ∀ (t : Fin T) (s : ℝ) (hs : s ∈ Set.Icc 0 B.sBar), StageAction (books t) :=
    fun t s hs ↦ Classical.choose (hstep_choice t s hs)
  have chooseAct_spec :
      ∀ (t : Fin T) (s : ℝ) (hs : s ∈ Set.Icc 0 B.sBar),
        let d := chooseAct t s hs
        IsStageLongFeasible B (books t) s (f0 t)
          d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2.1
          d.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2 ∧
        longDPValue B T books f0 t.val s - δ <
          stageCashflow B (books t) d.1 d.2.1 +
            longDPValue B T books f0 (t.val + 1) d.2.2.2.2.2.2.2.1 :=
    fun t s hs ↦ Classical.choose_spec (hstep_choice t s hs)
  let step : ∀ (t : Fin T) (s : ℝ), s ∈ Set.Icc 0 B.sBar →
      { d : StageAction (books t) // d.2.2.2.2.2.2.2.1 ∈ Set.Icc 0 B.sBar } :=
    fun t s hs ↦ ⟨chooseAct t s hs, (chooseAct_spec t s hs).1.2.2.2.2.2.2⟩
  let stateRec := forwardStateRec s0 hs0 step
  let sol : IntrinsicMILPSol B T books :=
    { qAsk := fun t ↦ (chooseAct t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).1
      qBid := fun t ↦ (chooseAct t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).2.1
      kAsk := fun t ↦
        (chooseAct t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).2.2.1
      kBid := fun t ↦
        (chooseAct t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).2.2.2.1
      f := fun t ↦
        (chooseAct t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).2.2.2.2.1
      i := fun t ↦
        (chooseAct t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).2.2.2.2.2.1
      w := fun t ↦
        (chooseAct t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).2.2.2.2.2.2.1
      s := fun t ↦
        (chooseAct t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).2.2.2.2.2.2.2.1
      alpha := fun t ↦
        (chooseAct t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).2.2.2.2.2.2.2.2 }
  have hsol_feas : IsIntrinsicMILPFeasible B T books s0 f0 sol := by
    rw [isIntrinsicMILPFeasible_iff]
    refine ⟨
      fun t ↦ (chooseAct_spec t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).1.1,
      fun t ↦ (chooseAct_spec t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).1.2.1,
      fun t ↦
        (chooseAct_spec t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).1.2.2.1,
      fun t ↦
        (chooseAct_spec t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).1.2.2.2.1,
      fun t ↦
        (chooseAct_spec t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).1.2.2.2.2.1,
      ?_,
      fun t ↦
        (chooseAct_spec t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).1.2.2.2.2.2.2⟩
    intro t
    have hst :=
      (chooseAct_spec t (stateRec t.val t.isLt.le).1 (stateRec t.val t.isLt.le).2).1.2.2.2.2.2.1
    split_ifs with h0
    · have h1 : stateRec t.val t.isLt.le = stateRec 0 (Nat.zero_le T) := by congr 1
      have hprev : (stateRec t.val t.isLt.le).1 = s0 := by rw [h1]; rfl
      calc
        sol.s t =
            (chooseAct t (stateRec t.val t.isLt.le).1
              (stateRec t.val t.isLt.le).2).2.2.2.2.2.2.2.1 := rfl
        _ = (stateRec t.val t.isLt.le).1 + B.etaPos * sol.i t - sol.w t / B.etaNeg := hst
        _ = s0 + B.etaPos * sol.i t - sol.w t / B.etaNeg := by rw [hprev]
    · have h1 : stateRec t.val t.isLt.le = stateRec ((t.val - 1) + 1) (by omega) := by
        congr 1; omega
      have hprev : (stateRec t.val t.isLt.le).1 = sol.s ⟨t.val - 1, by omega⟩ := by rw [h1]; rfl
      calc
        sol.s t =
            (chooseAct t (stateRec t.val t.isLt.le).1
              (stateRec t.val t.isLt.le).2).2.2.2.2.2.2.2.1 := rfl
        _ = (stateRec t.val t.isLt.le).1 + B.etaPos * sol.i t - sol.w t / B.etaNeg := hst
        _ = sol.s ⟨t.val - 1, by omega⟩ + B.etaPos * sol.i t - sol.w t / B.etaNeg := by
          rw [hprev]
  have hval_bound : ∀ (k : ℕ) (hk : k ≤ T),
      longDPValue B T books f0 k (stateRec k hk).1 - ((T - k : ℕ) : ℝ) * δ ≤
        ∑ t : Fin T with k ≤ t.val, stageCashflow B (books t) (sol.qAsk t) (sol.qBid t) := by
    intro k
    induction hrem : T - k generalizing k with
    | zero =>
      intro hk
      rw [longDPValue_of_ge B T books f0 (by omega), Nat.cast_zero, zero_mul, sub_zero]
      have hemp : (Finset.univ.filter fun t : Fin T ↦ k ≤ t.val) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]
        omega
      rw [hemp, Finset.sum_empty]
    | succ rem ih =>
      intro hk
      have hk_lt : k < T := by omega
      let tFin : Fin T := ⟨k, hk_lt⟩
      have hsplit_filter :
          (Finset.univ.filter fun t : Fin T ↦ k ≤ t.val) =
            insert tFin (Finset.univ.filter fun t : Fin T ↦ k + 1 ≤ t.val) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, tFin]
        omega
      have hnot_mem : tFin ∉ (Finset.univ.filter fun t : Fin T ↦ k + 1 ≤ t.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, tFin]
        omega
      rw [hsplit_filter, Finset.sum_insert hnot_mem]
      have hstep := (chooseAct_spec tFin (stateRec k hk).1 (stateRec k hk).2).2
      change longDPValue B T books f0 k (stateRec k hk).1 - δ <
        stageCashflow B (books tFin) (sol.qAsk tFin) (sol.qBid tFin) +
          longDPValue B T books f0 (k + 1) (stateRec (k + 1) hk_lt).1 at hstep
      have hih := ih (k := k + 1) (by omega) hk_lt
      have hrem_eq : (rem : ℝ) = ((T - (k + 1) : ℕ) : ℝ) := by congr 1; omega
      rw [hrem_eq] at hih
      have hcast : ((rem + 1 : ℕ) : ℝ) = ((T - (k + 1) : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, hrem_eq]
      rw [hcast]
      linarith
  refine ⟨sol, hsol_feas, ?_⟩
  have h0 := hval_bound 0 (Nat.zero_le T)
  have hall : (Finset.univ.filter fun t : Fin T ↦ 0 ≤ t.val) = Finset.univ := by ext t; simp
  rw [hall, Nat.sub_zero] at h0
  change longDPValue B T books f0 0 s0 - (T : ℝ) * δ ≤
    ∑ t : Fin T, stageCashflow B (books t) (sol.qAsk t) (sol.qBid t) at h0
  simp only [stageCashflow_def] at h0
  have hTδ : (T : ℝ) * δ < ε := by
    dsimp only [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  rw [intrinsicMILPObj_def]
  linarith

/-- **Theorem A (`eq:intrinsic_vanilla` = `eq:intrinsic_dp_long`)**: when `s0 ∈ [0, s̄]` and every
stage `t` admits at least one feasible single-stage action from every physical storage state
`s ∈ [0, s̄]`, the stagewise dynamic program value `longDPValue B T books f0 0 s0` equals the
supremum objective value of the monolithic modified intrinsic MILP. -/
theorem longDPValue_zero_eq_sSup_intrinsicMILP (B : BatteryParams) (T : ℕ)
    (books : Fin T → OrderBook) {s0 : ℝ} {f0 : Fin T → ℝ}
    (hs0 : s0 ∈ Set.Icc 0 B.sBar)
    (hstage_ne : ∀ (t : Fin T) (s : ℝ), s ∈ Set.Icc 0 B.sBar →
      ∃ (qAsk : Fin (books t).asks.length → ℝ) (qBid : Fin (books t).bids.length → ℝ)
        (kAsk : Fin (books t).asks.length → ℕ) (kBid : Fin (books t).bids.length → ℕ)
        (f i w s' : ℝ) (alpha : Bool),
        IsStageLongFeasible B (books t) s (f0 t) qAsk qBid kAsk kBid f i w s' alpha) :
    longDPValue B T books f0 0 s0 =
      sSup {v : ℝ | ∃ sol, IsIntrinsicMILPFeasible B T books s0 f0 sol ∧
        intrinsicMILPObj B T books sol = v} := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨sol, hfeas, hgt⟩ := exists_milpSol_gt_of_lt_longDPValue hs0 hstage_ne hε
    have hle : intrinsicMILPObj B T books sol ≤
        sSup {v : ℝ | ∃ sol', IsIntrinsicMILPFeasible B T books s0 f0 sol' ∧
          intrinsicMILPObj B T books sol' = v} :=
      le_csSup (intrinsicMILP_bddAbove B T books s0 f0) ⟨sol, hfeas, rfl⟩
    linarith
  · obtain ⟨sol0, hfeas0, _⟩ := exists_milpSol_gt_of_lt_longDPValue hs0 hstage_ne zero_lt_one
    refine csSup_le ⟨intrinsicMILPObj B T books sol0, sol0, hfeas0, rfl⟩ ?_
    rintro v ⟨sol, hfeas, rfl⟩
    exact intrinsicMILPObj_le_longDPValue_zero hfeas

private theorem weaklyUncrossed_cashflow_le_clearingReward (B : BatteryParams) (book : OrderBook)
    (huncrossed : book.IsWeaklyUncrossed) (haskSort : book.IsAskSorted)
    (hbidSort : book.IsBidSorted)
    (qAsk : Fin book.asks.length → ℝ) (qBid : Fin book.bids.length → ℝ)
    (hqAsk : ∀ i : Fin book.asks.length, 0 ≤ qAsk i ∧ qAsk i ≤ (book.asks.get i).qty)
    (hqBid : ∀ j : Fin book.bids.length, 0 ≤ qBid j ∧ qBid j ≤ (book.bids.get j).qty) :
    stageCashflow B book qAsk qBid ≤
      book.clearingReward B
        ((∑ i : Fin book.asks.length, qAsk i) - (∑ j : Fin book.bids.length, qBid j)) := by
  set A := ∑ i : Fin book.asks.length, qAsk i
  set Bq := ∑ j : Fin book.bids.length, qBid j
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ (hqAsk i).1
  have hB0 : 0 ≤ Bq := Finset.sum_nonneg fun j _ ↦ (hqBid j).1
  rw [OrderBook.isWeaklyUncrossed_iff] at huncrossed
  have hcross :
      A * (∑ j : Fin book.bids.length, (book.bids.get j).price * qBid j) ≤
        Bq * (∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk i) := by
    calc
      A * (∑ j : Fin book.bids.length, (book.bids.get j).price * qBid j) =
          ∑ j : Fin book.bids.length, ∑ i : Fin book.asks.length,
            qAsk i * ((book.bids.get j).price * qBid j) := by
          simp only [A, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i : Fin book.asks.length, ∑ j : Fin book.bids.length,
            qAsk i * ((book.bids.get j).price * qBid j) := Finset.sum_comm
      _ ≤ ∑ i : Fin book.asks.length, ∑ j : Fin book.bids.length,
            qAsk i * ((book.asks.get i).price * qBid j) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hpr : (book.bids.get j).price ≤ (book.asks.get i).price :=
            huncrossed (book.asks.get i) (List.get_mem _ i) (book.bids.get j) (List.get_mem _ j)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpr (hqBid j).1) (hqAsk i).1
      _ = Bq * (∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk i) := by
          simp only [Bq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  rcases lt_or_ge A Bq with hAB | hBA
  · have hB_pos : 0 < Bq := lt_of_le_of_lt hA0 hAB
    let r : ℝ := (Bq - A) / Bq
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hAB.le) hB_pos.le
    have hr1 : r ≤ 1 := (div_le_one hB_pos).mpr (by linarith)
    let qBid' : Fin book.bids.length → ℝ := fun j ↦ r * qBid j
    have hqBid' : ∀ j, 0 ≤ qBid' j ∧ qBid' j ≤ (book.bids.get j).qty := fun j ↦
      ⟨mul_nonneg hr0 (hqBid j).1, (mul_le_of_le_one_left (hqBid j).1 hr1).trans (hqBid j).2⟩
    have hsum_qBid' : (∑ j : Fin book.bids.length, qBid' j) = Bq - A := by
      change (∑ j : Fin book.bids.length, r * qBid j) = Bq - A
      rw [← Finset.mul_sum]
      exact div_mul_cancel₀ _ hB_pos.ne'
    have hopt := orderBook_cashflow_le_clearingReward B book haskSort hbidSort
      (fun _ ↦ 0) qBid' (fun i ↦ ⟨le_rfl, (book.asks.get i).qty_pos.le⟩) hqBid'
      (Or.inl (by simp))
    simp only [mul_zero, Finset.sum_const_zero, zero_sub, sub_zero, hsum_qBid', neg_sub] at hopt
    have hask_ge :
        (A / Bq) * (∑ j : Fin book.bids.length, (book.bids.get j).price * qBid j) ≤
          ∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk i := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hB_pos]
      linarith
    have hnu_le : B.nu * (Bq - A) ≤ B.nu * (Bq + A) :=
      mul_le_mul_of_nonneg_left (by linarith) B.nu_nonneg
    have hratio : 1 - A / Bq = r := by
      dsimp only [r]
      field_simp [hB_pos.ne']
    have hcf_le :
        stageCashflow B book qAsk qBid ≤
          ∑ j : Fin book.bids.length, ((book.bids.get j).price - B.nu) * qBid' j := by
      simp only [stageCashflow_def, sub_mul, add_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum_pq :
          (∑ j : Fin book.bids.length, (book.bids.get j).price * qBid' j) =
            r * ∑ j : Fin book.bids.length, (book.bids.get j).price * qBid j := by
        dsimp only [qBid']
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_pq, hsum_qBid']
      have hmul_eq :
          (∑ j : Fin book.bids.length, (book.bids.get j).price * qBid j) -
            (A / Bq) * (∑ j : Fin book.bids.length, (book.bids.get j).price * qBid j) =
          r * ∑ j : Fin book.bids.length, (book.bids.get j).price * qBid j := by
        calc
          (∑ j, (book.bids.get j).price * qBid j) -
              (A / Bq) * (∑ j, (book.bids.get j).price * qBid j) =
            (1 - A / Bq) * (∑ j, (book.bids.get j).price * qBid j) := by ring
          _ = r * ∑ j, (book.bids.get j).price * qBid j := by rw [hratio]
      change (∑ j, (book.bids.get j).price * qBid j) - B.nu * Bq -
          ((∑ i, (book.asks.get i).price * qAsk i) + B.nu * A) ≤
        r * (∑ j, (book.bids.get j).price * qBid j) - B.nu * (Bq - A)
      linarith
    exact hcf_le.trans hopt
  · rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
    · exact orderBook_cashflow_le_clearingReward B book haskSort hbidSort qAsk qBid hqAsk hqBid
        (Or.inl hA_eq.symm)
    · let r : ℝ := (A - Bq) / A
      have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hBA) hA_pos.le
      have hr1 : r ≤ 1 := (div_le_one hA_pos).mpr (by linarith)
      let qAsk' : Fin book.asks.length → ℝ := fun i ↦ r * qAsk i
      have hqAsk' : ∀ i, 0 ≤ qAsk' i ∧ qAsk' i ≤ (book.asks.get i).qty := fun i ↦
        ⟨mul_nonneg hr0 (hqAsk i).1, (mul_le_of_le_one_left (hqAsk i).1 hr1).trans (hqAsk i).2⟩
      have hsum_qAsk' : (∑ i : Fin book.asks.length, qAsk' i) = A - Bq := by
        change (∑ i : Fin book.asks.length, r * qAsk i) = A - Bq
        rw [← Finset.mul_sum]
        exact div_mul_cancel₀ _ hA_pos.ne'
      have hopt := orderBook_cashflow_le_clearingReward B book haskSort hbidSort
        qAsk' (fun _ ↦ 0) hqAsk' (fun j ↦ ⟨le_rfl, (book.bids.get j).qty_pos.le⟩)
        (Or.inr (by simp))
      simp only [mul_zero, Finset.sum_const_zero, zero_sub, sub_zero, hsum_qAsk'] at hopt
      have hbid_le :
          (∑ j : Fin book.bids.length, (book.bids.get j).price * qBid j) ≤
            (Bq / A) * (∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk i) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hA_pos]
        linarith
      have hnu_le : B.nu * (A - Bq) ≤ B.nu * (A + Bq) :=
        mul_le_mul_of_nonneg_left (by linarith) B.nu_nonneg
      have hratio : Bq / A - 1 = -r := by
        dsimp only [r]
        field_simp [hA_pos.ne']
        ring
      have hcf_le :
          stageCashflow B book qAsk qBid ≤
            -(∑ i : Fin book.asks.length, ((book.asks.get i).price + B.nu) * qAsk' i) := by
        simp only [stageCashflow_def, sub_mul, add_mul, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsum_pq :
            (∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk' i) =
              r * ∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk i := by
          dsimp only [qAsk']
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum_pq, hsum_qAsk']
        have hmul_eq :
            (Bq / A) * (∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk i) -
              (∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk i) =
            -(r * ∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk i) := by
          calc
            (Bq / A) * (∑ i, (book.asks.get i).price * qAsk i) -
                (∑ i, (book.asks.get i).price * qAsk i) =
              (Bq / A - 1) * (∑ i, (book.asks.get i).price * qAsk i) := by ring
            _ = (-r) * (∑ i, (book.asks.get i).price * qAsk i) := by rw [hratio]
            _ = -(r * ∑ i, (book.asks.get i).price * qAsk i) := by ring
        change (∑ j, (book.bids.get j).price * qBid j) - B.nu * Bq -
            ((∑ i, (book.asks.get i).price * qAsk i) + B.nu * A) ≤
          -(r * (∑ i, (book.asks.get i).price * qAsk i) + B.nu * (A - Bq))
        linarith
      exact hcf_le.trans hopt

/-- **Theorem B (`eq:intrinsic_dp` at `κ = 1` equals `eq:intrinsic_dp_long`)**: when each
order book is weakly uncrossed, merit-order sorted, unit-granular, and deep enough to accommodate
every feasible position change `f - f_t^0`, the reduced 1D dynamic program value function at
step size `κ = 1` agrees identically with `longDPValue` for every stage `t` and storage state
`s ∈ [0, s̄]`. -/
theorem reducedDPValue_one_eq_longDPValue (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ)
    (huncrossed : ∀ t : Fin T, (books t).IsWeaklyUncrossed)
    (haskSort : ∀ t : Fin T, (books t).IsAskSorted)
    (hbidSort : ∀ t : Fin T, (books t).IsBidSorted)
    (hgran : ∀ t : Fin T, (books t).IsUnitGranular B)
    (hdepth : ∀ (t : Fin T) (f : ℝ), f ∈ Set.Icc B.fUnder B.fBar →
      -(books t).totalBidQty ≤ f - f0 t ∧ f - f0 t ≤ (books t).totalAskQty)
    (t : ℕ) (s : ℝ) (hs : s ∈ Set.Icc 0 B.sBar) :
    reducedDPValue B T books f0 1 t s = longDPValue B T books f0 t s := by
  have haux : ∀ (rem : ℕ) (s : ℝ), s ∈ Set.Icc 0 B.sBar →
      reducedDPValueAux B T books f0 1 rem s = longDPValueAux B T books f0 rem s := by
    intro rem
    induction rem with
    | zero => intro _ _; rw [reducedDPValueAux_zero, longDPValueAux_zero]
    | succ rem ih =>
      intro s hs
      rw [reducedDPValueAux_succ, longDPValueAux_succ]
      split_ifs with ht
      · let tFin : Fin T := ⟨T - (rem + 1), ht⟩
        let S := feasibleLotFinset B 1 s (f0 tFin)
        let V := stageLongValues B (books tFin) s (f0 tFin) (longDPValueAux B T books f0 rem)
        have hlot_to_stage : ∀ k ∈ S,
            ∃ d : StageAction (books tFin),
              IsStageLongFeasible B (books tFin) s (f0 tFin)
                d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2.1
                d.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2 ∧
              (books tFin).clearingReward B ((k : ℝ) * B.unit) +
                reducedDPValueAux B T books f0 1 rem
                  (stateTransition B s (f0 tFin + (k : ℝ) * B.unit)) =
              stageCashflow B (books tFin) d.1 d.2.1 +
                longDPValueAux B T books f0 rem d.2.2.2.2.2.2.2.1 := by
          intro k hk
          rw [mem_feasibleLotFinset_iff, feasibleLotActions_def, Set.mem_ofPred_eq] at hk
          obtain ⟨_, hf_mem, hs'_mem⟩ := hk
          obtain ⟨hbidD, haskD⟩ := hdepth tFin (f0 tFin + (k : ℝ) * B.unit) hf_mem
          obtain ⟨qAsk, qBid, kAsk, kBid, hqA, hqB, hsum_eq, _, hcf_eq⟩ :=
            exists_lot_fills_eq_clearingReward B (books tFin) (hgran tFin) k
              (by linarith) (by linarith)
          obtain ⟨alpha, i, w, hsplit⟩ :=
            (exists_binarySplitFeasible_iff B (f0 tFin + (k : ℝ) * B.unit)).mpr hf_mem
          refine ⟨⟨qAsk, qBid, kAsk, kBid, f0 tFin + (k : ℝ) * B.unit, i, w,
            stateTransition B s (f0 tFin + (k : ℝ) * B.unit), alpha⟩, ?_, ?_⟩
          · exact ⟨hqA, hqB, by linarith, hf_mem, hsplit,
              (binarySplit_stateTransition_eq hsplit s).symm, hs'_mem⟩
          · rw [← stageCashflow_def] at hcf_eq
            rw [hcf_eq, ih _ hs'_mem]
        have hstage_to_lot : ∀ v ∈ V, ∃ k ∈ S,
            v ≤ (books tFin).clearingReward B ((k : ℝ) * B.unit) +
              reducedDPValueAux B T books f0 1 rem
                (stateTransition B s (f0 tFin + (k : ℝ) * B.unit)) := by
          rintro v ⟨qAsk, qBid, kAsk, kBid, f, i, w, s', alpha, hfeas, rfl⟩
          obtain ⟨hqA, hqB, hf_eq, hf_mem, hsplit, hs'_eq, hs'_mem⟩ := hfeas
          let k : ℤ := (∑ j, (kAsk j : ℤ)) - (∑ j, (kBid j : ℤ))
          have hk_mul : (k : ℝ) * B.unit = (∑ j, qAsk j) - (∑ j, qBid j) := by
            dsimp only [k]; push_cast
            rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
            congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
            · exact (hqA j).2.2.symm
            · exact (hqB j).2.2.symm
          have hf_k : f = f0 tFin + (k : ℝ) * B.unit := by linarith
          have hs'_st : s' = stateTransition B s (f0 tFin + (k : ℝ) * B.unit) := by
            rw [hs'_eq, binarySplit_stateTransition_eq hsplit s, hf_k]
          have hk_mem : k ∈ S := by
            rw [mem_feasibleLotFinset_iff, feasibleLotActions_def, Set.mem_ofPred_eq]
            exact ⟨⟨k, (one_mul k).symm⟩, hf_k ▸ hf_mem, hs'_st ▸ hs'_mem⟩
          refine ⟨k, hk_mem, ?_⟩
          have hcf_le : stageCashflow B (books tFin) qAsk qBid ≤
              (books tFin).clearingReward B ((k : ℝ) * B.unit) := by
            rw [hk_mul]
            exact weaklyUncrossed_cashflow_le_clearingReward B (books tFin)
              (huncrossed tFin) (haskSort tFin) (hbidSort tFin) qAsk qBid
              (fun j ↦ ⟨(hqA j).1, (hqA j).2.1⟩) (fun j ↦ ⟨(hqB j).1, (hqB j).2.1⟩)
          rw [← hs'_st, ih s' hs'_mem]
          linarith
        dsimp only
        split_ifs with hne
        · apply le_antisymm
          · refine Finset.sup'_le hne _ fun k hk ↦ ?_
            obtain ⟨d, hfeas, heq⟩ := hlot_to_stage k hk
            rw [heq]
            exact le_csSup (stageLongValues_bddAbove B T books f0 rem tFin s)
              ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1,
                d.2.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.2, hfeas, rfl⟩
          · obtain ⟨k0, hk0⟩ := hne
            obtain ⟨d0, hfeas0, _⟩ := hlot_to_stage k0 hk0
            refine csSup_le ⟨_, d0.1, d0.2.1, d0.2.2.1, d0.2.2.2.1, d0.2.2.2.2.1, d0.2.2.2.2.2.1,
              d0.2.2.2.2.2.2.1, d0.2.2.2.2.2.2.2.1, d0.2.2.2.2.2.2.2.2, hfeas0, rfl⟩ ?_
            intro v hv
            obtain ⟨k, hk, hle⟩ := hstage_to_lot v hv
            exact hle.trans (Finset.le_sup' (fun j : ℤ ↦
              (books tFin).clearingReward B ((j : ℝ) * B.unit) +
                reducedDPValueAux B T books f0 1 rem
                  (stateTransition B s (f0 tFin + (j : ℝ) * B.unit))) hk)
        · have hV_empty : V = ∅ := by
            ext v
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hv
            obtain ⟨k, hk, _⟩ := hstage_to_lot v hv
            exact hne ⟨k, hk⟩
          change (0 : ℝ) = sSup V
          rw [hV_empty, Real.sSup_empty]
      · rfl
  rw [reducedDPValue_def, longDPValue_def]
  exact haux (T - t) s hs

/-- Combined equivalence connecting the reduced 1D dynamic program (`eq:intrinsic_dp`, `κ = 1`),
the stagewise dynamic program (`eq:intrinsic_dp_long`), and the monolithic modified intrinsic
MILP (`eq:intrinsic_vanilla`). -/
theorem reducedDPValue_one_zero_eq_sSup_intrinsicMILP (B : BatteryParams) (T : ℕ)
    (books : Fin T → OrderBook) {s0 : ℝ} {f0 : Fin T → ℝ}
    (hs0 : s0 ∈ Set.Icc 0 B.sBar)
    (huncrossed : ∀ t : Fin T, (books t).IsWeaklyUncrossed)
    (haskSort : ∀ t : Fin T, (books t).IsAskSorted)
    (hbidSort : ∀ t : Fin T, (books t).IsBidSorted)
    (hgran : ∀ t : Fin T, (books t).IsUnitGranular B)
    (hdepth : ∀ (t : Fin T) (f : ℝ), f ∈ Set.Icc B.fUnder B.fBar →
      -(books t).totalBidQty ≤ f - f0 t ∧ f - f0 t ≤ (books t).totalAskQty)
    (hstage_ne : ∀ (t : Fin T) (s : ℝ), s ∈ Set.Icc 0 B.sBar →
      ∃ (qAsk : Fin (books t).asks.length → ℝ) (qBid : Fin (books t).bids.length → ℝ)
        (kAsk : Fin (books t).asks.length → ℕ) (kBid : Fin (books t).bids.length → ℕ)
        (f i w s' : ℝ) (alpha : Bool),
        IsStageLongFeasible B (books t) s (f0 t) qAsk qBid kAsk kBid f i w s' alpha) :
    reducedDPValue B T books f0 1 0 s0 =
      sSup {v : ℝ | ∃ sol, IsIntrinsicMILPFeasible B T books s0 f0 sol ∧
        intrinsicMILPObj B T books sol = v} := by
  rw [reducedDPValue_one_eq_longDPValue B T books f0 huncrossed haskSort hbidSort hgran hdepth
    0 s0 hs0]
  exact longDPValue_zero_eq_sSup_intrinsicMILP B T books hs0 hstage_ne

end Papers.arxiv_2504_06932
