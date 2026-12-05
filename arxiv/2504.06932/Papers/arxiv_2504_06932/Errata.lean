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

public import Papers.arxiv_2504_06932.Defs
public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Intended-Domain Non-Vacuity

Formalizes concrete counterexamples on canonical carriers for the three typographic discrepancies
identified in `main.tex` (`arXiv:2504.06932v1`), together with a
joint non-vacuity witness establishing consistency of all standing assumptions on the benchmark
battery and limit order book.

## Main declarations

- `Papers.arxiv_2504_06932.LiteralDPLongWithdrBound`,
  `Papers.arxiv_2504_06932.literalDPLong_forces_zero_withdr`,
  `Papers.arxiv_2504_06932.errata_dp_long_counterexample`: withdrawal upper bound using `fBar`
  instead of `fUnder` forces `w = 0`, blocking profitable discharging on a 10 MWh / 10 MW unit
  battery.
- `Papers.arxiv_2504_06932.paperLiteralInterp`,
  `Papers.arxiv_2504_06932.errata_interp_counterexample`,
  `Papers.arxiv_2504_06932.repairedUniformInterp_eq_piecewiseLinear`: uniform-grid linear
  interpolation using `m` instead of `m - 1` fails to preserve constants (`11 / 10 ≠ 1`), whereas
  the `(m - 1)` factor agrees with `IntervalSubdivision.piecewiseLinear`.
- `Papers.arxiv_2504_06932.algTwoLiteralNextState`,
  `Papers.arxiv_2504_06932.errata_algTwo_nextState_counterexample`: unscaled forward-pass state
  update `s + fHat` omits charging and discharging efficiencies and violates `[0, sBar]` on
  `stdBatteryParams`.
- `Papers.arxiv_2504_06932.exists_intended_domain_witness`: joint intended-domain non-vacuity
  for `stdBatteryParams`, `figOneOrderBook`, `s0 = 5`, and `f0 = 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.06932v1`):
- `eq:intrinsic_dp_long` (`main.tex:367`): `LiteralDPLongWithdrBound`,
  `literalDPLong_forces_zero_withdr`, `errata_dp_long_counterexample`.
- Value-function interpolation (`main.tex:401`): `paperLiteralInterp`,
  `errata_interp_counterexample`, `repairedUniformInterp_eq_piecewiseLinear`.
- Forward pass (`main.tex:428`, `alg:DP_RI_algo`): `algTwoLiteralNextState`,
  `errata_algTwo_nextState_counterexample`.

## Formalization notes

All three items documented under `## Formalization Notes` in `Papers/arxiv_2504_06932/README.md`
are formalized with explicit counterexamples and repaired formulations below.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06932

/-! ### 1. Discrepancy 1: Withdrawal bound in `eq:intrinsic_dp_long` -/

/-- Literal withdrawal bound from the long DP formulation, using `B.fBar` (`≥ 0`) in place of
the negative withdrawal limit `B.fUnder` (`≤ 0`). -/
def LiteralDPLongWithdrBound (B : BatteryParams) (alpha : Bool) (w : ℝ) : Prop :=
  0 ≤ w ∧ w ≤ -(1 - (if alpha then (1 : ℝ) else 0)) * B.fBar

theorem literalDPLongWithdrBound_def (B : BatteryParams) (alpha : Bool) (w : ℝ) :
    LiteralDPLongWithdrBound B alpha w =
      (0 ≤ w ∧ w ≤ -(1 - (if alpha then (1 : ℝ) else 0)) * B.fBar) := by rfl

@[simp, grind =]
theorem literalDPLongWithdrBound_iff {B : BatteryParams} {alpha : Bool} {w : ℝ} :
    LiteralDPLongWithdrBound B alpha w ↔
      0 ≤ w ∧ w ≤ -(1 - (if alpha then (1 : ℝ) else 0)) * B.fBar := by
  rw [literalDPLongWithdrBound_def]

/-- Repaired withdrawal bound matching the MILP formulation, using `B.fUnder ≤ 0`. -/
def MILPWithdrBound (B : BatteryParams) (alpha : Bool) (w : ℝ) : Prop :=
  0 ≤ w ∧ w ≤ -(1 - (if alpha then (1 : ℝ) else 0)) * B.fUnder

theorem milpWithdrBound_def (B : BatteryParams) (alpha : Bool) (w : ℝ) :
    MILPWithdrBound B alpha w =
      (0 ≤ w ∧ w ≤ -(1 - (if alpha then (1 : ℝ) else 0)) * B.fUnder) := by rfl

@[simp, grind =]
theorem milpWithdrBound_iff {B : BatteryParams} {alpha : Bool} {w : ℝ} :
    MILPWithdrBound B alpha w ↔
      0 ≤ w ∧ w ≤ -(1 - (if alpha then (1 : ℝ) else 0)) * B.fUnder := by
  rw [milpWithdrBound_def]

/-- When `0 < B.fBar`, the literal DP withdrawal bound in discharging mode (`alpha = false`) is
infeasible (`[0, -B.fBar] = ∅`). -/
theorem literalDPLong_false_infeasible (B : BatteryParams) (hf : 0 < B.fBar) (w : ℝ) :
    ¬ LiteralDPLongWithdrBound B false w := by
  rw [literalDPLongWithdrBound_iff]
  intro ⟨h0, h1⟩
  norm_num at h1
  linarith

/-- Whenever `0 < B.fBar`, any `w` satisfying `LiteralDPLongWithdrBound B alpha w` is forced to
equal `0`, preventing all discharging. -/
theorem literalDPLong_forces_zero_withdr (B : BatteryParams) (hf : 0 < B.fBar) (alpha : Bool)
    {w : ℝ} (hw : LiteralDPLongWithdrBound B alpha w) : w = 0 := by
  cases alpha
  · exact absurd hw (literalDPLong_false_infeasible B hf w)
  · rw [literalDPLongWithdrBound_iff] at hw
    norm_num at hw
    linarith

/-- Unit-efficiency 10 MWh / 10 MW battery parameters (`s̄ = 10`, `f̲ = -10`, `f̄ = 10`,
`η⁺ = η⁻ = 1`, `u = 1`, `ν = 0`) for the 1-period discharging counterexample. -/
def unitTenBattery : BatteryParams where
  sBar := 10
  fUnder := -10
  fBar := 10
  etaPos := 1
  etaNeg := 1
  unit := 1
  nuTrade := 0
  nuDeg := 0
  sBar_nonneg := by norm_num
  fUnder_nonpos := by norm_num
  fBar_nonneg := by norm_num
  etaPos_pos := by norm_num
  etaPos_le_one := by norm_num
  etaNeg_pos := by norm_num
  etaNeg_le_one := by norm_num
  unit_pos := by norm_num
  nuTrade_nonneg := by norm_num
  nuDeg_nonneg := by norm_num

@[simp]
theorem unitTenBattery_sBar : unitTenBattery.sBar = 10 := by rfl

@[simp]
theorem unitTenBattery_fUnder : unitTenBattery.fUnder = -10 := by rfl

@[simp]
theorem unitTenBattery_fBar : unitTenBattery.fBar = 10 := by rfl

@[simp]
theorem unitTenBattery_etaPos : unitTenBattery.etaPos = 1 := by rfl

@[simp]
theorem unitTenBattery_etaNeg : unitTenBattery.etaNeg = 1 := by rfl

@[simp]
theorem unitTenBattery_unit : unitTenBattery.unit = 1 := by rfl

@[simp]
theorem unitTenBattery_nu : unitTenBattery.nu = 0 := by
  rw [BatteryParams.nu_def]
  dsimp [unitTenBattery]
  norm_num

/-- Single-bid limit order book with bid price `50` €/MWh and volume `10` MWh. -/
def unitTenBook : OrderBook where
  asks := []
  bids := [⟨50, 10, by norm_num⟩]

@[simp]
theorem unitTenBook_asks : unitTenBook.asks = [] := by rfl

@[simp]
theorem unitTenBook_bids : unitTenBook.bids = [⟨50, 10, by norm_num⟩] := by rfl

/-- Single-stage MILP objective over an order book `book` and battery parameters `B`. -/
def oneStageProfit (B : BatteryParams) (book : OrderBook)
    (qAsk : Fin book.asks.length → ℝ) (qBid : Fin book.bids.length → ℝ) : ℝ :=
  (∑ j : Fin book.bids.length, ((book.bids.get j).price - B.nu) * qBid j) -
    (∑ i : Fin book.asks.length, ((book.asks.get i).price + B.nu) * qAsk i)

theorem oneStageProfit_def (B : BatteryParams) (book : OrderBook)
    (qAsk : Fin book.asks.length → ℝ) (qBid : Fin book.bids.length → ℝ) :
    oneStageProfit B book qAsk qBid =
      (∑ j : Fin book.bids.length, ((book.bids.get j).price - B.nu) * qBid j) -
        (∑ i : Fin book.asks.length, ((book.asks.get i).price + B.nu) * qAsk i) := by rfl

/-- Single-stage feasibility for initial state `s0` and initial position `f0` parameterized by a
withdrawal bound predicate `withdrBound`. -/
def IsOneStageFeasible (B : BatteryParams) (book : OrderBook) (s0 f0 : ℝ)
    (withdrBound : Bool → ℝ → Prop)
    (qAsk : Fin book.asks.length → ℝ) (qBid : Fin book.bids.length → ℝ)
    (kAsk : Fin book.asks.length → ℕ) (kBid : Fin book.bids.length → ℕ)
    (f i w s1 : ℝ) (alpha : Bool) : Prop :=
  (∀ j : Fin book.asks.length,
    0 ≤ qAsk j ∧ qAsk j ≤ (book.asks.get j).qty ∧ qAsk j = (kAsk j : ℝ) * B.unit) ∧
  (∀ j : Fin book.bids.length,
    0 ≤ qBid j ∧ qBid j ≤ (book.bids.get j).qty ∧ qBid j = (kBid j : ℝ) * B.unit) ∧
  f = f0 + (∑ j : Fin book.asks.length, qAsk j) - (∑ j : Fin book.bids.length, qBid j) ∧
  f ∈ Set.Icc B.fUnder B.fBar ∧
  f = i - w ∧
  0 ≤ i ∧ i ≤ (if alpha then (1 : ℝ) else 0) * B.fBar ∧
  withdrBound alpha w ∧
  s1 = s0 + B.etaPos * i - w / B.etaNeg ∧
  s1 ∈ Set.Icc 0 B.sBar

theorem isOneStageFeasible_def (B : BatteryParams) (book : OrderBook) (s0 f0 : ℝ)
    (withdrBound : Bool → ℝ → Prop)
    (qAsk : Fin book.asks.length → ℝ) (qBid : Fin book.bids.length → ℝ)
    (kAsk : Fin book.asks.length → ℕ) (kBid : Fin book.bids.length → ℕ)
    (f i w s1 : ℝ) (alpha : Bool) :
    IsOneStageFeasible B book s0 f0 withdrBound qAsk qBid kAsk kBid f i w s1 alpha =
      ((∀ j : Fin book.asks.length,
        0 ≤ qAsk j ∧ qAsk j ≤ (book.asks.get j).qty ∧ qAsk j = (kAsk j : ℝ) * B.unit) ∧
      (∀ j : Fin book.bids.length,
        0 ≤ qBid j ∧ qBid j ≤ (book.bids.get j).qty ∧ qBid j = (kBid j : ℝ) * B.unit) ∧
      f = f0 + (∑ j : Fin book.asks.length, qAsk j) - (∑ j : Fin book.bids.length, qBid j) ∧
      f ∈ Set.Icc B.fUnder B.fBar ∧
      f = i - w ∧
      0 ≤ i ∧ i ≤ (if alpha then (1 : ℝ) else 0) * B.fBar ∧
      withdrBound alpha w ∧
      s1 = s0 + B.etaPos * i - w / B.etaNeg ∧
      s1 ∈ Set.Icc 0 B.sBar) := by rfl

/-- Concrete 1-period counterexample showing that the repaired MILP withdrawal bound earns
profit `500 > 0` by discharging `f = -10`, `w = 10`, `alpha = false`, whereas every feasible
action under `LiteralDPLongWithdrBound` earns profit `≤ 0`. -/
theorem errata_dp_long_counterexample :
    (∃ (qAsk : Fin unitTenBook.asks.length → ℝ) (qBid : Fin unitTenBook.bids.length → ℝ)
        (kAsk : Fin unitTenBook.asks.length → ℕ) (kBid : Fin unitTenBook.bids.length → ℕ)
        (i s1 : ℝ),
      IsOneStageFeasible unitTenBattery unitTenBook 10 0 (MILPWithdrBound unitTenBattery)
        qAsk qBid kAsk kBid (-10) i 10 s1 false ∧
      oneStageProfit unitTenBattery unitTenBook qAsk qBid = 500 ∧
      0 < oneStageProfit unitTenBattery unitTenBook qAsk qBid) ∧
    (∀ (qAsk : Fin unitTenBook.asks.length → ℝ) (qBid : Fin unitTenBook.bids.length → ℝ)
        (kAsk : Fin unitTenBook.asks.length → ℕ) (kBid : Fin unitTenBook.bids.length → ℕ)
        (f i w s1 : ℝ) (alpha : Bool),
      IsOneStageFeasible unitTenBattery unitTenBook 10 0
        (LiteralDPLongWithdrBound unitTenBattery) qAsk qBid kAsk kBid f i w s1 alpha →
      oneStageProfit unitTenBattery unitTenBook qAsk qBid ≤ 0) := by
  have hAskSum : ∀ g : Fin unitTenBook.asks.length → ℝ,
      (∑ j : Fin unitTenBook.asks.length, g j) = 0 := by
    intro g
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact absurd j.isLt (by simp [unitTenBook_asks])
  have hBidSum : ∀ g : Fin unitTenBook.bids.length → ℝ,
      (∑ j : Fin unitTenBook.bids.length, g j) = g ⟨0, by simp [unitTenBook_bids]⟩ := by
    intro g
    refine Finset.sum_eq_single (⟨0, by simp [unitTenBook_bids]⟩ : Fin unitTenBook.bids.length)
      (fun j _ hj ↦ ?_) (by simp)
    exfalso
    apply hj
    ext
    have hjlt : j.val < 1 := by simpa [unitTenBook_bids] using j.isLt
    change j.val = 0
    omega
  constructor
  · refine ⟨fun _ ↦ 0, fun _ ↦ 10, fun _ ↦ 0, fun _ ↦ 10, 0, 0, ?_, ?_, ?_⟩
    · rw [isOneStageFeasible_def]
      refine ⟨fun j ↦ absurd j.isLt (by simp [unitTenBook_asks]), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · intro j
        have hj : j = ⟨0, by simp [unitTenBook_bids]⟩ := by
          ext
          have hjlt : j.val < 1 := by simpa [unitTenBook_bids] using j.isLt
          change j.val = 0
          omega
        subst hj
        simp [unitTenBook_bids, unitTenBattery_unit]
      · rw [hAskSum, hBidSum]; norm_num
      · simp [Set.mem_Icc, unitTenBattery_fUnder, unitTenBattery_fBar]
      · norm_num
      · norm_num
      · simp [unitTenBattery_fBar]
      · rw [milpWithdrBound_iff, unitTenBattery_fUnder]; norm_num
      · simp [unitTenBattery_etaPos, unitTenBattery_etaNeg]
      · simp [Set.mem_Icc, unitTenBattery_sBar]
    · rw [oneStageProfit_def, hBidSum, hAskSum, unitTenBattery_nu]
      have hb0 : (unitTenBook.bids.get ⟨0, by simp [unitTenBook_bids]⟩).price = 50 := by
        simp [unitTenBook_bids]
      rw [hb0]; norm_num
    · rw [oneStageProfit_def, hBidSum, hAskSum, unitTenBattery_nu]
      have hb0 : (unitTenBook.bids.get ⟨0, by simp [unitTenBook_bids]⟩).price = 50 := by
        simp [unitTenBook_bids]
      rw [hb0]; norm_num
  · intro qAsk qBid kAsk kBid f i w s1 alpha hFeas
    rw [isOneStageFeasible_def] at hFeas
    obtain ⟨_, hBid, hf_eq, _, hfiw, hi0, _, hw, _, _⟩ := hFeas
    have hw0 : w = 0 :=
      literalDPLong_forces_zero_withdr unitTenBattery (by norm_num) alpha hw
    have hq0 : 0 ≤ qBid ⟨0, by simp [unitTenBook_bids]⟩ :=
      (hBid ⟨0, by simp [unitTenBook_bids]⟩).1
    rw [hAskSum, hBidSum] at hf_eq
    have hq_nonpos : qBid ⟨0, by simp [unitTenBook_bids]⟩ ≤ 0 := by linarith
    have hq_eq : qBid ⟨0, by simp [unitTenBook_bids]⟩ = 0 := le_antisymm hq_nonpos hq0
    rw [oneStageProfit_def, hBidSum, hAskSum, hq_eq]
    norm_num

/-! ### 2. Discrepancy 2: Linear interpolation factor on uniform storage grids -/

/-- Literal linear interpolation formula from the value-function approximation equation, using the
point count `m` instead of the subinterval count `m - 1`. -/
def paperLiteralInterp (m : ℕ) (sBar s_i s_next V_i V_next s : ℝ) : ℝ :=
  (m * (s_next - s) / sBar) * V_i + (m * (s - s_i) / sBar) * V_next

theorem paperLiteralInterp_def (m : ℕ) (sBar s_i s_next V_i V_next s : ℝ) :
    paperLiteralInterp m sBar s_i s_next V_i V_next s =
      (m * (s_next - s) / sBar) * V_i + (m * (s - s_i) / sBar) * V_next := by rfl

@[simp, grind =]
theorem paperLiteralInterp_apply (m : ℕ) (sBar s_i s_next V_i V_next s : ℝ) :
    paperLiteralInterp m sBar s_i s_next V_i V_next s =
      (m * (s_next - s) / sBar) * V_i + (m * (s - s_i) / sBar) * V_next := by
  rw [paperLiteralInterp_def]

/-- Every cell of `IntervalSubdivision.uniform` on `[0, sBar]` has length `sBar / n`. -/
theorem uniform_zero_cell_sub {sBar : ℝ} (hsBar : 0 ≤ sBar) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (IntervalSubdivision.uniform hsBar n hn).pts i.succ -
      (IntervalSubdivision.uniform hsBar n hn).pts i.castSucc = sBar / (n : ℝ) := by
  simp only [IntervalSubdivision.uniform_pts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]
  ring

/-- Counterexample on the 11-point uniform grid (`m = 11`, `n = 10` cells, `s̄ = 10`, `s_0 = 0`,
`s_1 = 1`) with constant value function `V ≡ 1`: the literal interpolation formula evaluates to
`11 / 10 ≠ 1`, whereas `IntervalSubdivision.piecewiseLinear` evaluates to `1`. -/
theorem errata_interp_counterexample :
    let P := IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 10) 10 (by norm_num)
    let V : ℝ → ℝ := fun _ ↦ 1
    P.pts 0 = 0 ∧ P.pts 1 = 1 ∧
      paperLiteralInterp 11 10 0 1 1 1 0 = 11 / 10 ∧
      (11 / 10 : ℝ) ≠ 1 ∧
      P.piecewiseLinear V 0 = 1 := by
  intro P V
  refine ⟨by dsimp [P]; simp, ?_, ?_, by norm_num, ?_⟩
  · have h0 : P.pts 0 = 0 := by dsimp [P]; simp
    have hcell := uniform_zero_cell_sub (by norm_num : (0 : ℝ) ≤ 10) (by norm_num) (0 : Fin 10)
    change P.pts (0 : Fin 10).succ = 1
    change P.pts (0 : Fin 10).castSucc = 0 at h0
    linarith
  · rw [paperLiteralInterp_apply]
    norm_num
  · rw [IntervalSubdivision.piecewiseLinear_left]

/-- Repaired linear interpolation on an `m`-point (`m ≥ 2`) uniform grid of `[0, sBar]` (`0 < sBar`)
with factor `m - 1` agrees identically on every cell `i : Fin (m - 1)` with
`IntervalSubdivision.piecewiseLinear`. -/
theorem repairedUniformInterp_eq_piecewiseLinear {m : ℕ} (hm : 2 ≤ m) {sBar : ℝ}
    (hsBar : 0 < sBar) (V : ℝ → ℝ) (i : Fin (m - 1)) {s : ℝ}
    (hs : s ∈ Set.Icc
      ((IntervalSubdivision.uniform hsBar.le (m - 1) (Nat.sub_pos_of_lt hm)).pts i.castSucc)
      ((IntervalSubdivision.uniform hsBar.le (m - 1) (Nat.sub_pos_of_lt hm)).pts i.succ)) :
    let P := IntervalSubdivision.uniform hsBar.le (m - 1) (Nat.sub_pos_of_lt hm)
    ((m - 1 : ℕ) * (P.pts i.succ - s) / sBar) * V (P.pts i.castSucc) +
      ((m - 1 : ℕ) * (s - P.pts i.castSucc) / sBar) * V (P.pts i.succ) =
      P.piecewiseLinear V s := by
  intro P
  have hlen : P.pts i.succ - P.pts i.castSucc = sBar / ((m - 1 : ℕ) : ℝ) :=
    uniform_zero_cell_sub hsBar.le (Nat.sub_pos_of_lt hm) i
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := hm1_pos.ne'
  have hsBar_ne : sBar ≠ 0 := hsBar.ne'
  have hlin :
      ((m - 1 : ℕ) * (P.pts i.succ - s) / sBar) * V (P.pts i.castSucc) +
        ((m - 1 : ℕ) * (s - P.pts i.castSucc) / sBar) * V (P.pts i.succ) =
      ((s - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) •
        (V (P.pts i.succ) - V (P.pts i.castSucc)) + V (P.pts i.castSucc) := by
    rw [hlen]
    simp only [smul_eq_mul]
    field_simp [hsBar_ne, hm1_ne]
    have hdiff : P.pts i.succ * ((m - 1 : ℕ) : ℝ) - P.pts i.castSucc * ((m - 1 : ℕ) : ℝ) =
      sBar := by
      have := congrArg (· * ((m - 1 : ℕ) : ℝ)) hlen
      rw [div_mul_cancel₀ _ hm1_ne] at this
      linarith
    linear_combination V (P.pts i.castSucc) * hdiff
  rw [hlin]
  dsimp only [P] at hs ⊢
  rw [IntervalSubdivision.piecewiseLinear_eq_lineMap _ V i hs, AffineMap.lineMap_apply_module']
  rfl

/-! ### 3. Discrepancy 3: Missing efficiencies in Algorithm 2 forward pass -/

/-- Literal state update `s + fHat` from the forward pass of Algorithm 2, omitting the asymmetric
charging and discharging efficiencies `η⁺` and `η⁻`. -/
def algTwoLiteralNextState (s fHat : ℝ) : ℝ := s + fHat

theorem algTwoLiteralNextState_def (s fHat : ℝ) :
    algTwoLiteralNextState s fHat = s + fHat := by rfl

@[simp, grind =]
theorem algTwoLiteralNextState_apply (s fHat : ℝ) :
    algTwoLiteralNextState s fHat = s + fHat := by
  rw [algTwoLiteralNextState_def]

/-- Whenever `B.etaPos < 1` and `0 < fHat`, the true state transition lies strictly below the
unscaled forward-pass update `algTwoLiteralNextState`. -/
theorem stateTransition_lt_algTwoLiteralNextState_of_pos (B : BatteryParams) (hpos : B.etaPos < 1)
    (s : ℝ) {fHat : ℝ} (hf : 0 < fHat) :
    stateTransition B s fHat < algTwoLiteralNextState s fHat := by
  rw [stateTransition_pos B s hf, algTwoLiteralNextState_apply]
  nlinarith

/-- Whenever `B.etaNeg < 1` and `fHat < 0`, the true state transition lies strictly below the
unscaled forward-pass update `algTwoLiteralNextState`. -/
theorem stateTransition_lt_algTwoLiteralNextState_of_neg (B : BatteryParams) (hneg : B.etaNeg < 1)
    (s : ℝ) {fHat : ℝ} (hf : fHat < 0) :
    stateTransition B s fHat < algTwoLiteralNextState s fHat := by
  rw [stateTransition_nonpos B s hf.le, algTwoLiteralNextState_apply]
  have hmul : fHat < fHat * B.etaNeg := by nlinarith
  have hdiv : fHat / B.etaNeg < fHat := by
    rw [div_lt_iff₀ B.etaNeg_pos]
    exact hmul
  linarith

/-- Concrete counterexample on `stdBatteryParams` (`η⁺ = η⁻ = 19 / 20`, `s̄ = 10`, `f̲ = -10`):
starting at `s = 10` with `fHat = -10`, `algTwoLiteralNextState 10 (-10) = 0 ∈ [0, 10]`, whereas
`stateTransition stdBatteryParams 10 (-10) = -10 / 19 < 0 ∉ [0, 10]`, and charging from `s = 0`
with `fHat = 10` also mismatches (`10 ≠ 19 / 2`). -/
theorem errata_algTwo_nextState_counterexample :
    algTwoLiteralNextState 10 (-10) = 0 ∧
      algTwoLiteralNextState 10 (-10) ∈ Set.Icc 0 stdBatteryParams.sBar ∧
      stateTransition stdBatteryParams 10 (-10) < 0 ∧
      stateTransition stdBatteryParams 10 (-10) ∉ Set.Icc 0 stdBatteryParams.sBar ∧
      algTwoLiteralNextState 0 10 ≠ stateTransition stdBatteryParams 0 10 := by
  have hneg : stateTransition stdBatteryParams 10 (-10) = -10 / 19 := by
    rw [stateTransition_nonpos stdBatteryParams 10 (by norm_num), stdBatteryParams_etaNeg]
    norm_num
  have hpos : stateTransition stdBatteryParams 0 10 = 19 / 2 := by
    rw [stateTransition_pos stdBatteryParams 0 (by norm_num), stdBatteryParams_etaPos]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [algTwoLiteralNextState_apply]; norm_num
  · rw [algTwoLiteralNextState_apply, stdBatteryParams_sBar, Set.mem_Icc]; norm_num
  · rw [hneg]; norm_num
  · rw [hneg, Set.mem_Icc]; norm_num
  · rw [algTwoLiteralNextState_apply, hpos]; norm_num

/-! ### 4. Intended-domain joint non-vacuity witness -/

/-- Joint non-vacuity on the benchmark parameters `stdBatteryParams` and Figure 1 order book
`figOneOrderBook` with interior initial state `s0 = 5` and initial position `f0 = 0`. -/
theorem stdBatteryParams_figOne_joint_assumptions :
    ∃ (ha : figOneOrderBook.asks ≠ []) (hb : figOneOrderBook.bids ≠ []),
      0 < stdBatteryParams.sBar ∧
      stdBatteryParams.fUnder < 0 ∧
      0 < stdBatteryParams.fBar ∧
      stdBatteryParams.etaPos < 1 ∧
      stdBatteryParams.etaNeg < 1 ∧
      0 < stdBatteryParams.unit ∧
      0 < stdBatteryParams.nu ∧
      figOneOrderBook.IsUncrossed ∧
      0 < figOneOrderBook.bidAskSpread ha hb ∧
      (5 : ℝ) ∈ Set.Icc 0 stdBatteryParams.sBar ∧
      (0 : ℝ) ∈ Set.Icc stdBatteryParams.fUnder stdBatteryParams.fBar ∧
      IsSimpleIntrinsicFeasible stdBatteryParams 1 5 (fun _ ↦ 0) (fun _ ↦ 0) ∧
      stateTransition stdBatteryParams 5 (0 + stdBatteryParams.unit) ∈
        Set.Icc 0 stdBatteryParams.sBar := by
  refine ⟨by rw [figOneOrderBook_asks]; simp, by rw [figOneOrderBook_bids]; simp, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [stdBatteryParams_nu], figOneOrderBook_isUncrossed, ?_, ?_, ?_, ?_, ?_⟩
  · rw [figOneOrderBook_bidAskSpread]; norm_num
  · simp [Set.mem_Icc]; norm_num
  · simp [Set.mem_Icc]
  · rw [isSimpleIntrinsicFeasible_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [Set.mem_Icc]
    · simp [simpleStorage_apply, Set.mem_Icc]; norm_num
  · rw [stateTransition_pos stdBatteryParams 5 (by simp [stdBatteryParams_unit])]
    simp [Set.mem_Icc, stdBatteryParams_etaPos, stdBatteryParams_unit, stdBatteryParams_sBar]
    norm_num

/-- Existential intended-domain joint non-vacuity witness showing that all standing battery, order
book, initial state, and transition assumptions are jointly consistent on non-degenerate
data. -/
theorem exists_intended_domain_witness :
    ∃ (B : BatteryParams) (book : OrderBook) (s0 f0 : ℝ)
      (ha : book.asks ≠ []) (hb : book.bids ≠ []),
      0 < B.sBar ∧ B.fUnder < 0 ∧ 0 < B.fBar ∧
      B.etaPos < 1 ∧ B.etaNeg < 1 ∧ 0 < B.unit ∧ 0 < B.nu ∧
      book.IsUncrossed ∧ 0 < book.bidAskSpread ha hb ∧
      s0 ∈ Set.Icc 0 B.sBar ∧ f0 ∈ Set.Icc B.fUnder B.fBar ∧
      IsSimpleIntrinsicFeasible B 1 s0 (fun _ ↦ f0) (fun _ ↦ 0) ∧
      stateTransition B s0 (f0 + B.unit) ∈ Set.Icc 0 B.sBar := by
  obtain ⟨ha, hb, h⟩ := stdBatteryParams_figOne_joint_assumptions
  exact ⟨stdBatteryParams, figOneOrderBook, 5, 0, ha, hb, h⟩

end Papers.arxiv_2504_06932
