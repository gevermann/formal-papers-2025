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

public import Papers.arxiv_2504_06932.OrderBook
public import PaperLib.Optimization.GomoryCut.Disjunction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified Intrinsic MILP and Rolling Intrinsic Policy

Formalizes the modified intrinsic mixed-integer linear program (`eq:intrinsic_vanilla`), its exact
embedding into `Optimization.milpFeasibleSet`, and the rolling intrinsic rebalancing policy
(`alg:RI`) for Schaurecker, Wozabal, Löhndorf, and Staake (`arXiv:2504.06932v1`).

## Main declarations

- `Papers.arxiv_2504_06932.IntrinsicMILPSol`,
  `Papers.arxiv_2504_06932.IsIntrinsicMILPFeasible`,
  `Papers.arxiv_2504_06932.intrinsicMILPObj`,
  `Papers.arxiv_2504_06932.zero_isIntrinsicMILPFeasible`: modified intrinsic MILP
  (`eq:intrinsic_vanilla`) and baseline null-trade feasibility.
- `Papers.arxiv_2504_06932.isIntrinsicMILPFeasible_iff_mem_milpFeasibleSet`: exact equivalence
  between `IsIntrinsicMILPFeasible` and membership in `Optimization.milpFeasibleSet`.
- `Papers.arxiv_2504_06932.RollingIntrinsicState`,
  `Papers.arxiv_2504_06932.IsValidRIStep`,
  `Papers.arxiv_2504_06932.isValidRIStep_preserves_feasibility`: rolling intrinsic policy
  (`alg:RI`) monotone profit and physical feasibility preservation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.06932v1`):
- Section 3.1 (`eq:intrinsic_vanilla`, `main.tex:310–324`): `IntrinsicMILPSol`,
  `IsIntrinsicMILPFeasible`, `intrinsicMILPObj`, `isIntrinsicMILPFeasible_iff_mem_milpFeasibleSet`.
- Section 3.2 (`alg:RI`, `main.tex:331–346`): `RollingIntrinsicState`, `IsValidRIStep`,
  `isValidRIStep_preserves_feasibility`.

## Formalization notes

None in this module; see `Papers/arxiv_2504_06932/BellmanDP.lean`,
`Papers/arxiv_2504_06932/Errata.lean`, and `## Formalization Notes` in
`Papers/arxiv_2504_06932/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06932

open scoped Matrix

/-! ### 1. Modified Intrinsic MILP (`eq:intrinsic_vanilla`, `main.tex:310–324`) -/

/-- Decision vector for the modified intrinsic mixed-integer linear program
(`eq:intrinsic_vanilla`): continuous order fills `qAsk`, `qBid`, integer lot counts `kAsk`,
`kBid`, updated positions `f`, charging/discharging powers `i`, `w`, storage trajectory `s`, and
binary charge/discharge indicators `alpha`. -/
@[ext]
structure IntrinsicMILPSol (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook) where
  /-- Executed ask (buy) quantities `q_i` for `i ∈ 𝒪_t^+`. -/
  qAsk : ∀ t : Fin T, Fin (books t).asks.length → ℝ
  /-- Executed bid (sell) quantities `q_i` for `i ∈ 𝒪_t^-`. -/
  qBid : ∀ t : Fin T, Fin (books t).bids.length → ℝ
  /-- Integer trading lot counts `k_i ∈ ℕ` for ask orders. -/
  kAsk : ∀ t : Fin T, Fin (books t).asks.length → ℕ
  /-- Integer trading lot counts `k_i ∈ ℕ` for bid orders. -/
  kBid : ∀ t : Fin T, Fin (books t).bids.length → ℕ
  /-- Updated net power position `f_t` (MW). -/
  f : Fin T → ℝ
  /-- Charging power `i_t ≥ 0` (MW). -/
  i : Fin T → ℝ
  /-- Discharging power `w_t ≥ 0` (MW). -/
  w : Fin T → ℝ
  /-- End-of-period storage energy level `s_t` (MWh). -/
  s : Fin T → ℝ
  /-- Binary activity indicator `α_t ∈ {false, true}` (`true` for charging, `false` for
  discharging). -/
  alpha : Fin T → Bool

/-- Recursive storage trajectory generated from initial state `s0` under power schedule `f0`. -/
def baselineStorage (B : BatteryParams) (T : ℕ) (s0 : ℝ) (f0 : Fin T → ℝ) : ℕ → ℝ
  | 0 => s0
  | t + 1 =>
    if ht : t < T then
      stateTransition B (baselineStorage B T s0 f0 t) (f0 ⟨t, ht⟩)
    else
      baselineStorage B T s0 f0 t

@[simp, grind =]
theorem baselineStorage_zero (B : BatteryParams) (T : ℕ) (s0 : ℝ) (f0 : Fin T → ℝ) :
    baselineStorage B T s0 f0 0 = s0 := by rfl

theorem baselineStorage_succ (B : BatteryParams) (T : ℕ) (s0 : ℝ) (f0 : Fin T → ℝ) (t : ℕ) :
    baselineStorage B T s0 f0 (t + 1) =
      if ht : t < T then
        stateTransition B (baselineStorage B T s0 f0 t) (f0 ⟨t, ht⟩)
      else
        baselineStorage B T s0 f0 t := by rfl

theorem baselineStorage_succ_of_lt (B : BatteryParams) (T : ℕ) (s0 : ℝ) (f0 : Fin T → ℝ)
    {t : ℕ} (ht : t < T) :
    baselineStorage B T s0 f0 (t + 1) =
      stateTransition B (baselineStorage B T s0 f0 t) (f0 ⟨t, ht⟩) := by
  rw [baselineStorage_succ]
  split_ifs
  rfl

/-- Feasibility predicate for `sol` in the modified intrinsic MILP (`eq:intrinsic_vanilla`,
`main.tex:312–324`). -/
def IsIntrinsicMILPFeasible (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (s0 : ℝ) (f0 : Fin T → ℝ) (sol : IntrinsicMILPSol B T books) : Prop :=
  (∀ (t : Fin T) (j : Fin (books t).asks.length),
    0 ≤ sol.qAsk t j ∧ sol.qAsk t j ≤ ((books t).asks.get j).qty ∧
      sol.qAsk t j = (sol.kAsk t j : ℝ) * B.unit) ∧
  (∀ (t : Fin T) (j : Fin (books t).bids.length),
    0 ≤ sol.qBid t j ∧ sol.qBid t j ≤ ((books t).bids.get j).qty ∧
      sol.qBid t j = (sol.kBid t j : ℝ) * B.unit) ∧
  (∀ t : Fin T,
    sol.f t = f0 t + (∑ j : Fin (books t).asks.length, sol.qAsk t j) -
      (∑ j : Fin (books t).bids.length, sol.qBid t j)) ∧
  (∀ t : Fin T, sol.f t ∈ Set.Icc B.fUnder B.fBar) ∧
  (∀ t : Fin T, BinarySplitFeasible B (sol.alpha t) (sol.f t) (sol.i t) (sol.w t)) ∧
  (∀ t : Fin T,
    sol.s t = (if _h0 : t.val = 0 then s0 else sol.s ⟨t.val - 1, by omega⟩) +
      B.etaPos * sol.i t - sol.w t / B.etaNeg) ∧
  (∀ t : Fin T, sol.s t ∈ Set.Icc 0 B.sBar)

theorem isIntrinsicMILPFeasible_def (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (s0 : ℝ) (f0 : Fin T → ℝ) (sol : IntrinsicMILPSol B T books) :
    IsIntrinsicMILPFeasible B T books s0 f0 sol =
      ((∀ (t : Fin T) (j : Fin (books t).asks.length),
        0 ≤ sol.qAsk t j ∧ sol.qAsk t j ≤ ((books t).asks.get j).qty ∧
          sol.qAsk t j = (sol.kAsk t j : ℝ) * B.unit) ∧
      (∀ (t : Fin T) (j : Fin (books t).bids.length),
        0 ≤ sol.qBid t j ∧ sol.qBid t j ≤ ((books t).bids.get j).qty ∧
          sol.qBid t j = (sol.kBid t j : ℝ) * B.unit) ∧
      (∀ t : Fin T,
        sol.f t = f0 t + (∑ j : Fin (books t).asks.length, sol.qAsk t j) -
          (∑ j : Fin (books t).bids.length, sol.qBid t j)) ∧
      (∀ t : Fin T, sol.f t ∈ Set.Icc B.fUnder B.fBar) ∧
      (∀ t : Fin T, BinarySplitFeasible B (sol.alpha t) (sol.f t) (sol.i t) (sol.w t)) ∧
      (∀ t : Fin T,
        sol.s t = (if _h0 : t.val = 0 then s0 else sol.s ⟨t.val - 1, by omega⟩) +
          B.etaPos * sol.i t - sol.w t / B.etaNeg) ∧
      (∀ t : Fin T, sol.s t ∈ Set.Icc 0 B.sBar)) := by rfl

@[simp, grind =]
theorem isIntrinsicMILPFeasible_iff {B : BatteryParams} {T : ℕ} {books : Fin T → OrderBook}
    {s0 : ℝ} {f0 : Fin T → ℝ} {sol : IntrinsicMILPSol B T books} :
    IsIntrinsicMILPFeasible B T books s0 f0 sol ↔
      (∀ (t : Fin T) (j : Fin (books t).asks.length),
        0 ≤ sol.qAsk t j ∧ sol.qAsk t j ≤ ((books t).asks.get j).qty ∧
          sol.qAsk t j = (sol.kAsk t j : ℝ) * B.unit) ∧
      (∀ (t : Fin T) (j : Fin (books t).bids.length),
        0 ≤ sol.qBid t j ∧ sol.qBid t j ≤ ((books t).bids.get j).qty ∧
          sol.qBid t j = (sol.kBid t j : ℝ) * B.unit) ∧
      (∀ t : Fin T,
        sol.f t = f0 t + (∑ j : Fin (books t).asks.length, sol.qAsk t j) -
          (∑ j : Fin (books t).bids.length, sol.qBid t j)) ∧
      (∀ t : Fin T, sol.f t ∈ Set.Icc B.fUnder B.fBar) ∧
      (∀ t : Fin T, BinarySplitFeasible B (sol.alpha t) (sol.f t) (sol.i t) (sol.w t)) ∧
      (∀ t : Fin T,
        sol.s t = (if _h0 : t.val = 0 then s0 else sol.s ⟨t.val - 1, by omega⟩) +
          B.etaPos * sol.i t - sol.w t / B.etaNeg) ∧
      (∀ t : Fin T, sol.s t ∈ Set.Icc 0 B.sBar) := by
  rw [isIntrinsicMILPFeasible_def]

/-- Linear objective function of the modified intrinsic MILP (`eq:intrinsic_vanilla`,
`main.tex:311`). -/
def intrinsicMILPObj (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (sol : IntrinsicMILPSol B T books) : ℝ :=
  ∑ t : Fin T,
    ((∑ j : Fin (books t).bids.length, (((books t).bids.get j).price - B.nu) * sol.qBid t j) -
      (∑ j : Fin (books t).asks.length, (((books t).asks.get j).price + B.nu) * sol.qAsk t j))

theorem intrinsicMILPObj_def (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (sol : IntrinsicMILPSol B T books) :
    intrinsicMILPObj B T books sol =
      ∑ t : Fin T,
        ((∑ j : Fin (books t).bids.length,
          (((books t).bids.get j).price - B.nu) * sol.qBid t j) -
          (∑ j : Fin (books t).asks.length,
            (((books t).asks.get j).price + B.nu) * sol.qAsk t j)) := by rfl

private theorem baselineStorage_eq_sol_s {B : BatteryParams} {T : ℕ} {books : Fin T → OrderBook}
    {s0 : ℝ} {f0 : Fin T → ℝ} {sol : IntrinsicMILPSol B T books}
    (hfeas : IsIntrinsicMILPFeasible B T books s0 f0 sol) :
    ∀ (k : ℕ) (hk : k < T), baselineStorage B T s0 sol.f (k + 1) = sol.s ⟨k, hk⟩ := by
  obtain ⟨_, _, _, _, hsplit, hs_eq, _⟩ := hfeas
  intro k
  induction k with
  | zero =>
    intro hk
    rw [baselineStorage_succ_of_lt B T s0 sol.f hk, baselineStorage_zero, hs_eq ⟨0, hk⟩]
    simp only [↓reduceDIte]
    exact (binarySplit_stateTransition_eq (hsplit ⟨0, hk⟩) s0).symm
  | succ k ih =>
    intro hk
    have hk' : k < T := Nat.lt_of_succ_lt hk
    rw [baselineStorage_succ_of_lt B T s0 sol.f hk, ih hk', hs_eq ⟨k + 1, hk⟩]
    simp only [Nat.succ_ne_zero, ↓reduceDIte]
    have hfin : (⟨(k + 1) - 1, by omega⟩ : Fin T) = ⟨k, hk'⟩ := Fin.ext (Nat.add_sub_cancel k 1)
    rw [hfin]
    exact (binarySplit_stateTransition_eq (hsplit ⟨k + 1, hk⟩) (sol.s ⟨k, hk'⟩)).symm

/-- Whenever the initial storage `s0` and baseline schedule `f0` satisfy physical power and
storage limits, the zero-trade solution (`qAsk = 0`, `qBid = 0`, `f = f0`) is feasible for the
modified intrinsic MILP and attains objective value `0`. -/
theorem zero_isIntrinsicMILPFeasible (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    {s0 : ℝ} {f0 : Fin T → ℝ} (_hs0 : s0 ∈ Set.Icc 0 B.sBar)
    (hf0 : ∀ t : Fin T, f0 t ∈ Set.Icc B.fUnder B.fBar)
    (hs0_traj : ∀ t : Fin T, baselineStorage B T s0 f0 (t.val + 1) ∈ Set.Icc 0 B.sBar) :
    ∃ sol : IntrinsicMILPSol B T books,
      IsIntrinsicMILPFeasible B T books s0 f0 sol ∧ intrinsicMILPObj B T books sol = 0 := by
  classical
  let sol : IntrinsicMILPSol B T books :=
    { qAsk := fun _ _ ↦ 0
      qBid := fun _ _ ↦ 0
      kAsk := fun _ _ ↦ 0
      kBid := fun _ _ ↦ 0
      f := f0
      i := fun t ↦ if 0 ≤ f0 t then f0 t else 0
      w := fun t ↦ if 0 ≤ f0 t then 0 else -f0 t
      s := fun t ↦ baselineStorage B T s0 f0 (t.val + 1)
      alpha := fun t ↦ decide (0 ≤ f0 t) }
  have hsplit : ∀ t : Fin T, BinarySplitFeasible B (sol.alpha t) (sol.f t) (sol.i t) (sol.w t) := by
    intro t
    rw [binarySplitFeasible_iff]
    rcases le_or_gt 0 (f0 t) with hnonneg | hneg
    · have ha : sol.alpha t = true := decide_eq_true hnonneg
      have hi : sol.i t = f0 t := ite_eq_left_iff.mpr fun h ↦ absurd hnonneg h
      have hw : sol.w t = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hnonneg h
      rw [ha, hi, hw]
      refine ⟨hf0 t, by dsimp [sol]; ring, hnonneg, ?_, le_rfl, by norm_num⟩
      simpa using (hf0 t).2
    · have ha : sol.alpha t = false := decide_eq_false (not_le.mpr hneg)
      have hi : sol.i t = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hneg)
      have hw : sol.w t = -f0 t := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hneg)
      rw [ha, hi, hw]
      have h1 := (hf0 t).1
      refine ⟨hf0 t, by dsimp [sol]; ring, le_rfl, by norm_num, by linarith, ?_⟩
      norm_num
      linarith
  refine ⟨sol, ?_, ?_⟩
  · rw [isIntrinsicMILPFeasible_iff]
    refine ⟨fun t j ↦ ⟨le_rfl, ((books t).asks.get j).qty_pos.le, by simp [sol]⟩,
      fun t j ↦ ⟨le_rfl, ((books t).bids.get j).qty_pos.le, by simp [sol]⟩,
      fun t ↦ by simp [sol], hf0, hsplit, ?_, hs0_traj⟩
    intro t
    split_ifs with h0
    · have ht0 : t = ⟨0, Nat.zero_lt_of_lt t.isLt⟩ := Fin.ext h0
      have hf0_eq : sol.f t = f0 ⟨0, Nat.zero_lt_of_lt t.isLt⟩ := congrArg f0 ht0
      have hs1 : sol.s t = baselineStorage B T s0 f0 1 := by
        dsimp only [sol]
        rw [h0]
      rw [hs1, baselineStorage_succ_of_lt B T s0 f0 (Nat.zero_lt_of_lt t.isLt),
        baselineStorage_zero, ← hf0_eq, ← binarySplit_stateTransition_eq (hsplit t) s0]
    · have ht_prev : t.val - 1 < T := by omega
      have hsucc : t.val + 1 = (t.val - 1 + 1) + 1 := by omega
      have hfin : (⟨t.val - 1 + 1, by omega⟩ : Fin T) = t := Fin.ext (by dsimp; omega)
      have hs_step :
          sol.s t = stateTransition B (sol.s ⟨t.val - 1, ht_prev⟩) (sol.f t) := by
        dsimp only [sol]
        rw [hsucc, baselineStorage_succ_of_lt B T s0 f0 (by omega), hfin]
      rw [hs_step, ← binarySplit_stateTransition_eq (hsplit t) (sol.s ⟨t.val - 1, ht_prev⟩)]
  · simp [intrinsicMILPObj_def, sol]

/-! ### 2. Equivalence with `Optimization.milpFeasibleSet` -/

/-- Flattened real coordinate index `(qAsk, qBid, kAsk, kBid, f, i, w, s, alpha)` for embedding
`IntrinsicMILPSol` into `MILPVarIdx T books → ℝ`. -/
abbrev MILPVarIdx (T : ℕ) (books : Fin T → OrderBook) :=
  ((Σ t : Fin T, Fin (books t).asks.length) ⊕ (Σ t : Fin T, Fin (books t).bids.length)) ⊕
    ((Σ t : Fin T, Fin (books t).asks.length) ⊕ (Σ t : Fin T, Fin (books t).bids.length)) ⊕
    (Fin T ⊕ Fin T ⊕ Fin T ⊕ Fin T ⊕ Fin T)

/-- Flattened linear inequality row index for `Optimization.milpFeasibleSet`: paired `≤`/`≥`
inequalities for the five equality families (`qAsk = u kAsk`, `qBid = u kBid`, net position
balance, binary split sum, and storage evolution) plus the two binary coupling upper bounds. -/
abbrev MILPRowIdx (T : ℕ) (books : Fin T → OrderBook) :=
  (Bool ×
    ((Σ t : Fin T, Fin (books t).asks.length) ⊕
      (Σ t : Fin T, Fin (books t).bids.length) ⊕
      (Fin T ⊕ Fin T ⊕ Fin T))) ⊕
  (Fin T ⊕ Fin T)

/-- Embed an `IntrinsicMILPSol` into the coordinate space `MILPVarIdx T books → ℝ`. -/
def packMILPVec {B : BatteryParams} {T : ℕ} {books : Fin T → OrderBook}
    (sol : IntrinsicMILPSol B T books) : MILPVarIdx T books → ℝ
  | Sum.inl (Sum.inl ⟨t, j⟩) => sol.qAsk t j
  | Sum.inl (Sum.inr ⟨t, j⟩) => sol.qBid t j
  | Sum.inr (Sum.inl (Sum.inl ⟨t, j⟩)) => (sol.kAsk t j : ℝ)
  | Sum.inr (Sum.inl (Sum.inr ⟨t, j⟩)) => (sol.kBid t j : ℝ)
  | Sum.inr (Sum.inr (Sum.inl t)) => sol.f t
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => sol.i t
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) => sol.w t
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))) => sol.s t
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))))) =>
      if sol.alpha t then 1 else 0

/-- Subset of integer-constrained coordinates `(kAsk, kBid, alpha)` in `MILPVarIdx T books`. -/
def milpIntVarSet (T : ℕ) (books : Fin T → OrderBook) : Set (MILPVarIdx T books) :=
  {v | (∃ tj, v = Sum.inr (Sum.inl (Sum.inl tj))) ∨
    (∃ tj, v = Sum.inr (Sum.inl (Sum.inr tj))) ∨
    (∃ t, v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))))))}

private def intrinsicMILPEqRow (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook) :
    ((Σ t : Fin T, Fin (books t).asks.length) ⊕
      (Σ t : Fin T, Fin (books t).bids.length) ⊕
      (Fin T ⊕ Fin T ⊕ Fin T)) → MILPVarIdx T books → ℝ
  | Sum.inl tj, Sum.inl (Sum.inl tj') => if tj = tj' then 1 else 0
  | Sum.inl tj, Sum.inr (Sum.inl (Sum.inl tj')) => if tj = tj' then -B.unit else 0
  | Sum.inl _, _ => 0
  | Sum.inr (Sum.inl tj), Sum.inl (Sum.inr tj') => if tj = tj' then 1 else 0
  | Sum.inr (Sum.inl tj), Sum.inr (Sum.inl (Sum.inr tj')) => if tj = tj' then -B.unit else 0
  | Sum.inr (Sum.inl _), _ => 0
  | Sum.inr (Sum.inr (Sum.inl t)), Sum.inr (Sum.inr (Sum.inl t')) => if t = t' then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl t)), Sum.inl (Sum.inl ⟨t', _⟩) => if t = t' then -1 else 0
  | Sum.inr (Sum.inr (Sum.inl t)), Sum.inl (Sum.inr ⟨t', _⟩) => if t = t' then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl _)), _ => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))), Sum.inr (Sum.inr (Sum.inl t')) =>
      if t = t' then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))), Sum.inr (Sum.inr (Sum.inr (Sum.inl t'))) =>
      if t = t' then -1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t')))) => if t = t' then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), _ => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t'))))) =>
      (if t = t' then 1 else 0) + (if t.val ≠ 0 ∧ t' = ⟨t.val - 1, by omega⟩ then -1 else 0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inl t'))) => if t = t' then -B.etaPos else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t')))) =>
      if t = t' then 1 / B.etaNeg else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))), _ => 0

private def intrinsicMILPEqRhs (T : ℕ) (books : Fin T → OrderBook) (s0 : ℝ) (f0 : Fin T → ℝ) :
    ((Σ t : Fin T, Fin (books t).asks.length) ⊕
      (Σ t : Fin T, Fin (books t).bids.length) ⊕
      (Fin T ⊕ Fin T ⊕ Fin T)) → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl t)) => f0 t
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) => if t.val = 0 then s0 else 0

/-- Constraint matrix for `Optimization.milpFeasibleSet` encoding the linear equalities and
binary coupling inequalities of `eq:intrinsic_vanilla`. -/
def intrinsicMILPMatrix (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook) :
    Matrix (MILPRowIdx T books) (MILPVarIdx T books) ℝ
  | Sum.inl (false, r), c => intrinsicMILPEqRow B T books r c
  | Sum.inl (true, r), c => -intrinsicMILPEqRow B T books r c
  | Sum.inr (Sum.inl t), Sum.inr (Sum.inr (Sum.inr (Sum.inl t'))) => if t = t' then 1 else 0
  | Sum.inr (Sum.inl t), Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t'))))) =>
      if t = t' then -B.fBar else 0
  | Sum.inr (Sum.inl _), _ => 0
  | Sum.inr (Sum.inr t), Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t')))) =>
      if t = t' then 1 else 0
  | Sum.inr (Sum.inr t), Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t'))))) =>
      if t = t' then -B.fUnder else 0
  | Sum.inr (Sum.inr _), _ => 0

/-- Right-hand side vector for `Optimization.milpFeasibleSet` corresponding to
`intrinsicMILPMatrix`. -/
def intrinsicMILPRhs (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (s0 : ℝ) (f0 : Fin T → ℝ) : MILPRowIdx T books → ℝ
  | Sum.inl (false, r) => intrinsicMILPEqRhs T books s0 f0 r
  | Sum.inl (true, r) => -intrinsicMILPEqRhs T books s0 f0 r
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => -B.fUnder

/-- Extended-real lower variable bounds for `Optimization.milpFeasibleSet` encoding
`eq:intrinsic_vanilla`. -/
def intrinsicMILPLower (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook) :
    MILPVarIdx T books → EReal
  | Sum.inl (Sum.inl _) => (0 : ℝ)
  | Sum.inl (Sum.inr _) => (0 : ℝ)
  | Sum.inr (Sum.inl (Sum.inl _)) => (0 : ℝ)
  | Sum.inr (Sum.inl (Sum.inr _)) => (0 : ℝ)
  | Sum.inr (Sum.inr (Sum.inl _)) => (B.fUnder : ℝ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => (0 : ℝ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => (0 : ℝ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => (0 : ℝ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))) => (0 : ℝ)

/-- Extended-real upper variable bounds for `Optimization.milpFeasibleSet` encoding
`eq:intrinsic_vanilla`. -/
def intrinsicMILPUpper (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook) :
    MILPVarIdx T books → EReal
  | Sum.inl (Sum.inl ⟨t, j⟩) => (((books t).asks.get j).qty : ℝ)
  | Sum.inl (Sum.inr ⟨t, j⟩) => (((books t).bids.get j).qty : ℝ)
  | Sum.inr (Sum.inl (Sum.inl _)) => ⊤
  | Sum.inr (Sum.inl (Sum.inr _)) => ⊤
  | Sum.inr (Sum.inr (Sum.inl _)) => (B.fBar : ℝ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => ⊤
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => ⊤
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => (B.sBar : ℝ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))) => (1 : ℝ)

private theorem sum_ite_eq_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (c : ℝ)
    (g : ι → ℝ) :
    (∑ x : ι, (if a = x then c else 0) * g x) = c * g a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hne
    simp [hne.symm]
  · intro hmem
    exact absurd (Finset.mem_univ a) hmem

private theorem packMILPVec_eq_row_dotProduct {B : BatteryParams} {T : ℕ}
    {books : Fin T → OrderBook} (sol : IntrinsicMILPSol B T books)
    (r : (Σ t : Fin T, Fin (books t).asks.length) ⊕
      (Σ t : Fin T, Fin (books t).bids.length) ⊕
      (Fin T ⊕ Fin T ⊕ Fin T)) :
    intrinsicMILPEqRow B T books r ⬝ᵥ packMILPVec sol =
      match r with
      | Sum.inl ⟨t, j⟩ => sol.qAsk t j - (sol.kAsk t j : ℝ) * B.unit
      | Sum.inr (Sum.inl ⟨t, j⟩) => sol.qBid t j - (sol.kBid t j : ℝ) * B.unit
      | Sum.inr (Sum.inr (Sum.inl t)) =>
          sol.f t - (∑ j : Fin (books t).asks.length, sol.qAsk t j) +
            (∑ j : Fin (books t).bids.length, sol.qBid t j)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => sol.f t - sol.i t + sol.w t
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) =>
          sol.s t - (if _h0 : t.val = 0 then 0 else sol.s ⟨t.val - 1, by omega⟩) -
            B.etaPos * sol.i t + sol.w t / B.etaNeg := by
  classical
  rcases r with ⟨t, j⟩ | ⟨t, j⟩ | t | t | t
  · simp only [dotProduct, Fintype.sum_sum_type, intrinsicMILPEqRow, packMILPVec,
      zero_mul, Finset.sum_const_zero, add_zero]
    rw [sum_ite_eq_single (⟨t, j⟩ : Σ t', Fin (books t').asks.length) 1 (fun x ↦ sol.qAsk x.1 x.2),
      sum_ite_eq_single (⟨t, j⟩ : Σ t', Fin (books t').asks.length) (-B.unit)
        (fun x ↦ (sol.kAsk x.1 x.2 : ℝ))]
    ring
  · simp only [dotProduct, Fintype.sum_sum_type, intrinsicMILPEqRow, packMILPVec,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_ite_eq_single (⟨t, j⟩ : Σ t', Fin (books t').bids.length) 1 (fun x ↦ sol.qBid x.1 x.2),
      sum_ite_eq_single (⟨t, j⟩ : Σ t', Fin (books t').bids.length) (-B.unit)
        (fun x ↦ (sol.kBid x.1 x.2 : ℝ))]
    ring
  · simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, intrinsicMILPEqRow,
      packMILPVec, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hqA : ∀ x : Fin T,
        (∑ j : Fin (books x).asks.length, (if t = x then (-1 : ℝ) else 0) * sol.qAsk x j) =
          (if t = x then (-1 : ℝ) else 0) * ∑ j, sol.qAsk x j :=
      fun x ↦ (Finset.mul_sum _ _ _).symm
    have hqB : ∀ x : Fin T,
        (∑ j : Fin (books x).bids.length, (if t = x then (1 : ℝ) else 0) * sol.qBid x j) =
          (if t = x then (1 : ℝ) else 0) * ∑ j, sol.qBid x j :=
      fun x ↦ (Finset.mul_sum _ _ _).symm
    simp only [hqA, hqB]
    rw [sum_ite_eq_single t (-1 : ℝ) (fun x ↦ ∑ j, sol.qAsk x j),
      sum_ite_eq_single t (1 : ℝ) (fun x ↦ ∑ j, sol.qBid x j), sum_ite_eq_single t 1 sol.f]
    ring
  · simp only [dotProduct, Fintype.sum_sum_type, intrinsicMILPEqRow, packMILPVec,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_ite_eq_single t 1 sol.f, sum_ite_eq_single t (-1) sol.i, sum_ite_eq_single t 1 sol.w]
    ring
  · simp only [dotProduct, Fintype.sum_sum_type, intrinsicMILPEqRow, packMILPVec,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hs : (∑ x : Fin T,
        ((if t = x then (1 : ℝ) else 0) +
          (if t.val ≠ 0 ∧ x = ⟨t.val - 1, by omega⟩ then -1 else 0)) * sol.s x) =
          sol.s t - (if _h0 : t.val = 0 then 0 else sol.s ⟨t.val - 1, by omega⟩) := by
      simp only [add_mul, Finset.sum_add_distrib, sum_ite_eq_single t 1 sol.s]
      split_ifs with h0
      · simp [h0]
      · rw [Finset.sum_eq_single ⟨t.val - 1, by omega⟩]
        · simp [h0, sub_eq_add_neg]
        · intro x _ hne
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
    rw [sum_ite_eq_single t (-B.etaPos) sol.i, sum_ite_eq_single t (1 / B.etaNeg) sol.w, hs]
    ring

private theorem packMILPVec_ineq_dotProduct {B : BatteryParams} {T : ℕ}
    {books : Fin T → OrderBook} (sol : IntrinsicMILPSol B T books) (r : Fin T ⊕ Fin T) :
    (fun c ↦ intrinsicMILPMatrix B T books (Sum.inr r) c) ⬝ᵥ packMILPVec sol =
      match r with
      | Sum.inl t => sol.i t - B.fBar * (if sol.alpha t then 1 else 0)
      | Sum.inr t => sol.w t - B.fUnder * (if sol.alpha t then 1 else 0) := by
  classical
  rcases r with t | t
  · simp only [dotProduct, Fintype.sum_sum_type, intrinsicMILPMatrix, packMILPVec,
      zero_mul, Finset.sum_const_zero, zero_add]
    rw [sum_ite_eq_single t 1 sol.i,
      sum_ite_eq_single t (-B.fBar) (fun x ↦ if sol.alpha x then (1 : ℝ) else 0)]
    ring
  · simp only [dotProduct, Fintype.sum_sum_type, intrinsicMILPMatrix, packMILPVec,
      zero_mul, Finset.sum_const_zero, zero_add]
    rw [sum_ite_eq_single t 1 sol.w,
      sum_ite_eq_single t (-B.fUnder) (fun x ↦ if sol.alpha x then (1 : ℝ) else 0)]
    ring

/-- Exact equivalence between feasibility in the modified intrinsic MILP (`eq:intrinsic_vanilla`)
and membership of `packMILPVec sol` in `Optimization.milpFeasibleSet`. -/
theorem isIntrinsicMILPFeasible_iff_mem_milpFeasibleSet
    (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook) (s0 : ℝ) (f0 : Fin T → ℝ)
    (sol : IntrinsicMILPSol B T books) :
    IsIntrinsicMILPFeasible B T books s0 f0 sol ↔
      packMILPVec sol ∈ Optimization.milpFeasibleSet
        (intrinsicMILPMatrix B T books) (intrinsicMILPRhs B T books s0 f0)
        (intrinsicMILPLower B T books) (intrinsicMILPUpper B T books)
        (milpIntVarSet T books) := by
  rw [Optimization.mem_milpFeasibleSet_iff, Optimization.mem_lpRelaxSet_iff,
    isIntrinsicMILPFeasible_iff]
  have hint : packMILPVec sol ∈ mixedIntPoints (milpIntVarSet T books) := by
    rw [mem_mixedIntPoints_iff]
    intro v hv
    rcases hv with ⟨⟨t, j⟩, rfl⟩ | ⟨⟨t, j⟩, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨(sol.kAsk t j : ℤ), by simp [packMILPVec]⟩
    · exact ⟨(sol.kBid t j : ℤ), by simp [packMILPVec]⟩
    · refine ⟨if sol.alpha t then 1 else 0, ?_⟩
      cases h : sol.alpha t <;> simp [packMILPVec, h]
  have hbox :
      (∀ j, intrinsicMILPLower B T books j ≤ (packMILPVec sol j : EReal) ∧
        (packMILPVec sol j : EReal) ≤ intrinsicMILPUpper B T books j) ↔
      (∀ (t : Fin T) (j : Fin (books t).asks.length),
        0 ≤ sol.qAsk t j ∧ sol.qAsk t j ≤ ((books t).asks.get j).qty) ∧
      (∀ (t : Fin T) (j : Fin (books t).bids.length),
        0 ≤ sol.qBid t j ∧ sol.qBid t j ≤ ((books t).bids.get j).qty) ∧
      (∀ t : Fin T, sol.f t ∈ Set.Icc B.fUnder B.fBar) ∧
      (∀ t : Fin T, 0 ≤ sol.i t) ∧
      (∀ t : Fin T, 0 ≤ sol.w t) ∧
      (∀ t : Fin T, sol.s t ∈ Set.Icc 0 B.sBar) := by
    constructor
    · intro h
      refine ⟨
        fun t j ↦ by
          simpa [intrinsicMILPLower, intrinsicMILPUpper, packMILPVec] using
            h (Sum.inl (Sum.inl ⟨t, j⟩)),
        fun t j ↦ by
          simpa [intrinsicMILPLower, intrinsicMILPUpper, packMILPVec] using
            h (Sum.inl (Sum.inr ⟨t, j⟩)),
        fun t ↦ by
          simpa [intrinsicMILPLower, intrinsicMILPUpper, packMILPVec, Set.mem_Icc] using
            h (Sum.inr (Sum.inr (Sum.inl t))),
        fun t ↦ by
          simpa [intrinsicMILPLower, packMILPVec] using
            (h (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))).1,
        fun t ↦ by
          simpa [intrinsicMILPLower, packMILPVec] using
            (h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))).1,
        fun t ↦ by
          simpa [intrinsicMILPLower, intrinsicMILPUpper, packMILPVec, Set.mem_Icc] using
            h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))))⟩
    · rintro ⟨hqA, hqB, hf, hi, hw, hs⟩ v
      rcases v with (⟨t, j⟩ | ⟨t, j⟩) | (⟨t, j⟩ | ⟨t, j⟩) | t | t | t | t | t
      · simpa [intrinsicMILPLower, intrinsicMILPUpper, packMILPVec] using hqA t j
      · simpa [intrinsicMILPLower, intrinsicMILPUpper, packMILPVec] using hqB t j
      · simp [intrinsicMILPLower, intrinsicMILPUpper, packMILPVec]
      · simp [intrinsicMILPLower, intrinsicMILPUpper, packMILPVec]
      · simpa [intrinsicMILPLower, intrinsicMILPUpper, packMILPVec, Set.mem_Icc] using hf t
      · simp [intrinsicMILPLower, intrinsicMILPUpper, packMILPVec, hi t]
      · simp [intrinsicMILPLower, intrinsicMILPUpper, packMILPVec, hw t]
      · simpa [intrinsicMILPLower, intrinsicMILPUpper, packMILPVec, Set.mem_Icc] using hs t
      · cases h : sol.alpha t <;> simp [intrinsicMILPLower, intrinsicMILPUpper, packMILPVec, h]
  constructor
  · rintro ⟨hqA, hqB, hf_bal, hf_box, hsplit, hs_eq, hs_box⟩
    simp only [binarySplitFeasible_iff] at hsplit
    refine ⟨⟨?_, hbox.mpr ⟨fun t j ↦ ⟨(hqA t j).1, (hqA t j).2.1⟩,
      fun t j ↦ ⟨(hqB t j).1, (hqB t j).2.1⟩, hf_box,
      fun t ↦ (hsplit t).2.2.1, fun t ↦ (hsplit t).2.2.2.2.1, hs_box⟩⟩, hint⟩
    intro row
    rcases row with ⟨neg, r⟩ | r
    · have heq : intrinsicMILPEqRow B T books r ⬝ᵥ packMILPVec sol =
          intrinsicMILPEqRhs T books s0 f0 r := by
        rw [packMILPVec_eq_row_dotProduct]
        rcases r with ⟨t, j⟩ | ⟨t, j⟩ | t | t | t
        · dsimp only [intrinsicMILPEqRhs]
          linarith [(hqA t j).2.2]
        · dsimp only [intrinsicMILPEqRhs]
          linarith [(hqB t j).2.2]
        · dsimp only [intrinsicMILPEqRhs]
          linarith [hf_bal t]
        · dsimp only [intrinsicMILPEqRhs]
          linarith [(hsplit t).2.1]
        · dsimp only [intrinsicMILPEqRhs]
          have hs_t := hs_eq t
          split_ifs at hs_t ⊢ <;> linarith
      cases neg
      · change intrinsicMILPEqRow B T books r ⬝ᵥ packMILPVec sol ≤
          intrinsicMILPEqRhs T books s0 f0 r
        exact heq.le
      · change -(intrinsicMILPEqRow B T books r) ⬝ᵥ packMILPVec sol ≤
          -intrinsicMILPEqRhs T books s0 f0 r
        rw [neg_dotProduct, heq]
    · change (fun c ↦ intrinsicMILPMatrix B T books (Sum.inr r) c) ⬝ᵥ packMILPVec sol ≤
        intrinsicMILPRhs B T books s0 f0 (Sum.inr r)
      rw [packMILPVec_ineq_dotProduct]
      rcases r with t | t
      · dsimp only [intrinsicMILPRhs]
        have hi_le := (hsplit t).2.2.2.1
        linarith
      · dsimp only [intrinsicMILPRhs]
        have hw_le := (hsplit t).2.2.2.2.2
        linarith
  · rintro ⟨⟨hmat, hbounds⟩, _⟩
    obtain ⟨hqA_box, hqB_box, hf_box, hi0, hw0, hs_box⟩ := hbox.mp hbounds
    have heq_row : ∀ r, intrinsicMILPEqRow B T books r ⬝ᵥ packMILPVec sol =
        intrinsicMILPEqRhs T books s0 f0 r := by
      intro r
      have hle : intrinsicMILPEqRow B T books r ⬝ᵥ packMILPVec sol ≤
          intrinsicMILPEqRhs T books s0 f0 r := hmat (Sum.inl (false, r))
      have hge : -(intrinsicMILPEqRow B T books r) ⬝ᵥ packMILPVec sol ≤
          -intrinsicMILPEqRhs T books s0 f0 r := hmat (Sum.inl (true, r))
      rw [neg_dotProduct] at hge
      linarith
    refine ⟨?_, ?_, ?_, hf_box, ?_, ?_, hs_box⟩
    · intro t j
      have h1 := heq_row (Sum.inl ⟨t, j⟩)
      rw [packMILPVec_eq_row_dotProduct] at h1
      dsimp only [intrinsicMILPEqRhs] at h1
      exact ⟨(hqA_box t j).1, (hqA_box t j).2, by linarith⟩
    · intro t j
      have h1 := heq_row (Sum.inr (Sum.inl ⟨t, j⟩))
      rw [packMILPVec_eq_row_dotProduct] at h1
      dsimp only [intrinsicMILPEqRhs] at h1
      exact ⟨(hqB_box t j).1, (hqB_box t j).2, by linarith⟩
    · intro t
      have h1 := heq_row (Sum.inr (Sum.inr (Sum.inl t)))
      rw [packMILPVec_eq_row_dotProduct] at h1
      dsimp only [intrinsicMILPEqRhs] at h1
      linarith
    · intro t
      have hsum := heq_row (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))
      rw [packMILPVec_eq_row_dotProduct] at hsum
      dsimp only [intrinsicMILPEqRhs] at hsum
      have hi_ub := hmat (Sum.inr (Sum.inl t))
      change (fun c ↦ intrinsicMILPMatrix B T books (Sum.inr (Sum.inl t)) c) ⬝ᵥ
        packMILPVec sol ≤ 0 at hi_ub
      rw [packMILPVec_ineq_dotProduct] at hi_ub
      have hw_ub := hmat (Sum.inr (Sum.inr t))
      change (fun c ↦ intrinsicMILPMatrix B T books (Sum.inr (Sum.inr t)) c) ⬝ᵥ
        packMILPVec sol ≤ -B.fUnder at hw_ub
      rw [packMILPVec_ineq_dotProduct] at hw_ub
      rw [binarySplitFeasible_iff]
      refine ⟨hf_box t, by linarith, hi0 t, by linarith, hw0 t, by linarith⟩
    · intro t
      have hs := heq_row (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))))
      rw [packMILPVec_eq_row_dotProduct] at hs
      dsimp only [intrinsicMILPEqRhs] at hs
      split_ifs at hs ⊢ <;> linarith

/-! ### 3. Rolling Intrinsic Policy (`alg:RI`, `main.tex:331–346`) -/

/-- State of the rolling intrinsic policy (`alg:RI`), tracking the current scheduled power
positions `fCurr` and cumulative realized trading profit `cumProfit`. -/
@[ext]
structure RollingIntrinsicState (T : ℕ) where
  /-- Current forward power schedule `f_t` (MW). -/
  fCurr : Fin T → ℝ
  /-- Cumulative realized profit from all intrinsic rebalancings (€). -/
  cumProfit : ℝ

/-- One rebalancing iteration of the rolling intrinsic algorithm (`alg:RI`, `main.tex:337–343`):
re-solving the modified intrinsic MILP (`eq:intrinsic_vanilla`) from current positions `st.fCurr`,
updating `st'.fCurr = sol.f`, and adding the optimal trading objective to `st.cumProfit`. -/
def IsValidRIStep (B : BatteryParams) (T : ℕ) (s0 : ℝ) (book : Fin T → OrderBook)
    (st st' : RollingIntrinsicState T) : Prop :=
  ∃ sol : IntrinsicMILPSol B T book,
    IsIntrinsicMILPFeasible B T book s0 st.fCurr sol ∧
    st'.fCurr = sol.f ∧
    st'.cumProfit = st.cumProfit + intrinsicMILPObj B T book sol ∧
    ∀ sol' : IntrinsicMILPSol B T book,
      IsIntrinsicMILPFeasible B T book s0 st.fCurr sol' →
      intrinsicMILPObj B T book sol' ≤ intrinsicMILPObj B T book sol

theorem isValidRIStep_def (B : BatteryParams) (T : ℕ) (s0 : ℝ) (book : Fin T → OrderBook)
    (st st' : RollingIntrinsicState T) :
    IsValidRIStep B T s0 book st st' =
      (∃ sol : IntrinsicMILPSol B T book,
        IsIntrinsicMILPFeasible B T book s0 st.fCurr sol ∧
        st'.fCurr = sol.f ∧
        st'.cumProfit = st.cumProfit + intrinsicMILPObj B T book sol ∧
        ∀ sol' : IntrinsicMILPSol B T book,
          IsIntrinsicMILPFeasible B T book s0 st.fCurr sol' →
          intrinsicMILPObj B T book sol' ≤ intrinsicMILPObj B T book sol) := by rfl

@[simp, grind =]
theorem isValidRIStep_iff {B : BatteryParams} {T : ℕ} {s0 : ℝ} {book : Fin T → OrderBook}
    {st st' : RollingIntrinsicState T} :
    IsValidRIStep B T s0 book st st' ↔
      ∃ sol : IntrinsicMILPSol B T book,
        IsIntrinsicMILPFeasible B T book s0 st.fCurr sol ∧
        st'.fCurr = sol.f ∧
        st'.cumProfit = st.cumProfit + intrinsicMILPObj B T book sol ∧
        ∀ sol' : IntrinsicMILPSol B T book,
          IsIntrinsicMILPFeasible B T book s0 st.fCurr sol' →
          intrinsicMILPObj B T book sol' ≤ intrinsicMILPObj B T book sol := by
  rw [isValidRIStep_def]

/-- Monotone profit and physical feasibility preservation of the rolling intrinsic policy
(`alg:RI`, `main.tex:348`): every valid RI rebalancing step is non-loss-making
(`st.cumProfit ≤ st'.cumProfit`) and preserves power and storage feasibility of `st'.fCurr`. -/
theorem isValidRIStep_preserves_feasibility (B : BatteryParams) (T : ℕ) (s0 : ℝ)
    (book : Fin T → OrderBook) {st st' : RollingIntrinsicState T}
    (hs0 : s0 ∈ Set.Icc 0 B.sBar)
    (hfCurr : ∀ t : Fin T, st.fCurr t ∈ Set.Icc B.fUnder B.fBar)
    (hsCurr : ∀ t : Fin T, baselineStorage B T s0 st.fCurr (t.val + 1) ∈ Set.Icc 0 B.sBar)
    (hstep : IsValidRIStep B T s0 book st st') :
    st.cumProfit ≤ st'.cumProfit ∧
      (∀ t : Fin T, st'.fCurr t ∈ Set.Icc B.fUnder B.fBar) ∧
      (∀ t : Fin T, baselineStorage B T s0 st'.fCurr (t.val + 1) ∈ Set.Icc 0 B.sBar) := by
  obtain ⟨sol, hfeas, hf_eq, hprof_eq, hopt⟩ := hstep
  obtain ⟨sol0, hfeas0, hobj0⟩ := zero_isIntrinsicMILPFeasible B T book hs0 hfCurr hsCurr
  have hobj_nonneg : 0 ≤ intrinsicMILPObj B T book sol := by
    rw [← hobj0]
    exact hopt sol0 hfeas0
  refine ⟨by linarith, ?_, ?_⟩
  · intro t
    rw [hf_eq]
    exact hfeas.2.2.2.1 t
  · intro t
    rw [hf_eq, baselineStorage_eq_sol_s hfeas t.val t.isLt]
    exact hfeas.2.2.2.2.2.2 t

/-- Existence of a valid rolling intrinsic rebalancing step (`alg:RI`, `main.tex:331–348`):
whenever the initial storage `s0` and baseline schedule `st.fCurr` satisfy physical power and
storage limits, the modified intrinsic MILP (`eq:intrinsic_vanilla`) has a finite nonempty set of
attainable objective values (since each integer lot count `k_i` is bounded by `⌊Q_i / u⌋`), hence
attains its maximum and admits a successor state `st'` satisfying `IsValidRIStep`. -/
theorem exists_isValidRIStep (B : BatteryParams) (T : ℕ) (s0 : ℝ)
    (book : Fin T → OrderBook) (st : RollingIntrinsicState T)
    (hs0 : s0 ∈ Set.Icc 0 B.sBar)
    (hfCurr : ∀ t : Fin T, st.fCurr t ∈ Set.Icc B.fUnder B.fBar)
    (hsCurr : ∀ t : Fin T, baselineStorage B T s0 st.fCurr (t.val + 1) ∈ Set.Icc 0 B.sBar) :
    ∃ st' : RollingIntrinsicState T, IsValidRIStep B T s0 book st st' := by
  classical
  let askBound (t : Fin T) (j : Fin (book t).asks.length) : ℕ :=
    Nat.floor (((book t).asks.get j).qty / B.unit) + 1
  let bidBound (t : Fin T) (j : Fin (book t).bids.length) : ℕ :=
    Nat.floor (((book t).bids.get j).qty / B.unit) + 1
  let Key :=
    (∀ t : Fin T, ∀ j : Fin (book t).asks.length, Fin (askBound t j)) ×
      (∀ t : Fin T, ∀ j : Fin (book t).bids.length, Fin (bidBound t j))
  let keyObj : Key → ℝ := fun key ↦
    ∑ t : Fin T,
      ((∑ j : Fin (book t).bids.length,
          (((book t).bids.get j).price - B.nu) * ((key.2 t j).val : ℝ) * B.unit) -
        (∑ j : Fin (book t).asks.length,
          (((book t).asks.get j).price + B.nu) * ((key.1 t j).val : ℝ) * B.unit))
  let objSet : Set ℝ :=
    {v : ℝ | ∃ sol : IntrinsicMILPSol B T book,
      IsIntrinsicMILPFeasible B T book s0 st.fCurr sol ∧
      intrinsicMILPObj B T book sol = v}
  have hsub : objSet ⊆ Set.range keyObj := by
    rintro v ⟨sol, hfeas, rfl⟩
    have hkAsk_lt : ∀ (t : Fin T) (j : Fin (book t).asks.length),
        sol.kAsk t j < askBound t j := by
      intro t j
      have hq := hfeas.1 t j
      have hle : (sol.kAsk t j : ℝ) ≤ ((book t).asks.get j).qty / B.unit := by
        rw [le_div_iff₀ B.unit_pos]
        linarith [hq.2.1, hq.2.2]
      have hfl : sol.kAsk t j ≤ Nat.floor (((book t).asks.get j).qty / B.unit) :=
        Nat.le_floor hle
      exact Nat.lt_succ_of_le hfl
    have hkBid_lt : ∀ (t : Fin T) (j : Fin (book t).bids.length),
        sol.kBid t j < bidBound t j := by
      intro t j
      have hq := hfeas.2.1 t j
      have hle : (sol.kBid t j : ℝ) ≤ ((book t).bids.get j).qty / B.unit := by
        rw [le_div_iff₀ B.unit_pos]
        linarith [hq.2.1, hq.2.2]
      have hfl : sol.kBid t j ≤ Nat.floor (((book t).bids.get j).qty / B.unit) :=
        Nat.le_floor hle
      exact Nat.lt_succ_of_le hfl
    refine ⟨(fun t j ↦ ⟨sol.kAsk t j, hkAsk_lt t j⟩, fun t j ↦ ⟨sol.kBid t j, hkBid_lt t j⟩), ?_⟩
    rw [intrinsicMILPObj_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hfeas.2.1 t j).2.2]
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hfeas.1 t j).2.2]
      ring
  have hfin : objSet.Finite := (Set.finite_range keyObj).subset hsub
  obtain ⟨sol0, hfeas0, hobj0⟩ := zero_isIntrinsicMILPFeasible B T book hs0 hfCurr hsCurr
  have hne : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.mpr ⟨sol0, hfeas0, hobj0⟩⟩
  obtain ⟨vMax, hvMax_mem, hvMax_ge⟩ := Finset.exists_max_image hfin.toFinset id hne
  obtain ⟨solMax, hfeasMax, hobjMax⟩ := hfin.mem_toFinset.mp hvMax_mem
  refine ⟨⟨solMax.f, st.cumProfit + intrinsicMILPObj B T book solMax⟩,
    solMax, hfeasMax, rfl, rfl, fun sol' hfeas' ↦ ?_⟩
  have hmem' : intrinsicMILPObj B T book sol' ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨sol', hfeas', rfl⟩
  have hle := hvMax_ge (intrinsicMILPObj B T book sol') hmem'
  simpa [hobjMax] using hle

end Papers.arxiv_2504_06932
