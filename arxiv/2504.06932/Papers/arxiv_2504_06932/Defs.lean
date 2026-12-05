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

public import PaperLib.Optimization.GomoryCut.Disjunction
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Battery Storage Parameters, Limit Order Books, and Simple Intrinsic LP

Foundational definitions for the continuous intraday battery storage optimization model of
Schaurecker, Wozabal, Löhndorf, and Staake (`arXiv:2504.06932v1`), including physical battery
parameters, limit order books, the asymmetric state transition function, and the benchmark simple
intrinsic linear program bridged to `Optimization.lpRelaxSet`.

## Main declarations

- `Papers.arxiv_2504_06932.BatteryParams`: capacity, power limits, charging/discharging
  efficiencies, minimum trading lot, and trading/degradation cost rates.
- `Papers.arxiv_2504_06932.LimitOrder`, `Papers.arxiv_2504_06932.OrderBook`,
  `Papers.arxiv_2504_06932.OrderBook.IsUncrossed`,
  `Papers.arxiv_2504_06932.OrderBook.bidAskSpread`: intraday limit order book state and spread.
- `Papers.arxiv_2504_06932.stateTransition`: piecewise-linear battery state-of-charge transition
  `S(s, f)` and its exact feasibility characterization `stateTransition_lot_mem_Icc_iff`.
- `Papers.arxiv_2504_06932.IsSimpleIntrinsicFeasible`,
  `Papers.arxiv_2504_06932.simpleIntrinsicObj`,
  `Papers.arxiv_2504_06932.isSimpleIntrinsicFeasible_iff_mem_lpRelaxSet`: simple intrinsic LP
  formulation and equivalence with `Optimization.lpRelaxSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.06932v1`):
- `eq:simple_intrinsic` (Section 3.1): `IsSimpleIntrinsicFeasible`, `simpleIntrinsicObj`,
  `isSimpleIntrinsicFeasible_iff_mem_lpRelaxSet`.
- Section 3.1 order book and battery setup: `BatteryParams`, `LimitOrder`, `OrderBook`,
  `OrderBook.IsUncrossed`.
- Figure 1 (`fig:id_price`, `Drawings/LOB.tex`): `figOneOrderBook`, `OrderBook.bidAskSpread`.
- Section 3.3 state transition (`eq:intrinsic_dp`): `stateTransition`,
  `stateTransition_lot_mem_Icc_iff`.
- Section 4.1 benchmark parameters: `stdBatteryParams`.

## Formalization notes

None in this module; see `## Formalization Notes` in `Papers/arxiv_2504_06932/README.md` for
downstream formula notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06932

open scoped Matrix

/-! ### 1. Battery storage parameters -/

/-- Physical and market parameters for a battery energy storage system trading on an intraday
electricity exchange: storage capacity `sBar`, withdrawal/injection bounds `fUnder ≤ 0 ≤ fBar`,
charging/discharging efficiencies `etaPos, etaNeg ∈ (0, 1]`, minimum trading unit `unit > 0`, and
nonnegative trading and degradation cost rates `nuTrade`, `nuDeg`. -/
@[ext]
structure BatteryParams where
  /-- Maximum storage capacity `s̄` (MWh). -/
  sBar : ℝ
  /-- Minimum power / maximum withdrawal limit `f̲` (MW, nonpositive). -/
  fUnder : ℝ
  /-- Maximum power / maximum injection limit `f̄` (MW, nonnegative). -/
  fBar : ℝ
  /-- Charging efficiency `η⁺ ∈ (0, 1]`. -/
  etaPos : ℝ
  /-- Discharging efficiency `η⁻ ∈ (0, 1]`. -/
  etaNeg : ℝ
  /-- Minimum tradable quantity unit `u > 0` (MWh). -/
  unit : ℝ
  /-- Volume-based exchange trading fee `ν_trade ≥ 0` (€/MWh). -/
  nuTrade : ℝ
  /-- Linear battery cycling degradation cost `ν_deg ≥ 0` (€/MWh). -/
  nuDeg : ℝ
  /-- Nonnegativity of storage capacity `0 ≤ s̄`. -/
  sBar_nonneg : 0 ≤ sBar
  /-- Nonpositivity of withdrawal bound `f̲ ≤ 0`. -/
  fUnder_nonpos : fUnder ≤ 0
  /-- Nonnegativity of injection bound `0 ≤ f̄`. -/
  fBar_nonneg : 0 ≤ fBar
  /-- Strict positivity of charging efficiency `0 < η⁺`. -/
  etaPos_pos : 0 < etaPos
  /-- Upper bound `η⁺ ≤ 1`. -/
  etaPos_le_one : etaPos ≤ 1
  /-- Strict positivity of discharging efficiency `0 < η⁻`. -/
  etaNeg_pos : 0 < etaNeg
  /-- Upper bound `η⁻ ≤ 1`. -/
  etaNeg_le_one : etaNeg ≤ 1
  /-- Strict positivity of minimum trading lot `0 < u`. -/
  unit_pos : 0 < unit
  /-- Nonnegativity of trading fee `0 ≤ ν_trade`. -/
  nuTrade_nonneg : 0 ≤ nuTrade
  /-- Nonnegativity of degradation cost `0 ≤ ν_deg`. -/
  nuDeg_nonneg : 0 ≤ nuDeg

namespace BatteryParams

/-- Combined variable trading and degradation cost rate `ν = ν_trade + ν_deg`. -/
def nu (B : BatteryParams) : ℝ := B.nuTrade + B.nuDeg

theorem nu_def (B : BatteryParams) : B.nu = B.nuTrade + B.nuDeg := by rfl

@[simp]
theorem nu_nonneg (B : BatteryParams) : 0 ≤ B.nu := by
  rw [nu_def]
  exact add_nonneg B.nuTrade_nonneg B.nuDeg_nonneg

@[simp]
theorem etaPos_ne_zero (B : BatteryParams) : B.etaPos ≠ 0 := B.etaPos_pos.ne'

@[simp]
theorem etaNeg_ne_zero (B : BatteryParams) : B.etaNeg ≠ 0 := B.etaNeg_pos.ne'

@[simp]
theorem unit_ne_zero (B : BatteryParams) : B.unit ≠ 0 := B.unit_pos.ne'

@[simp]
theorem etaMul_pos (B : BatteryParams) : 0 < B.etaPos * B.etaNeg :=
  mul_pos B.etaPos_pos B.etaNeg_pos

@[simp]
theorem etaMul_le_one (B : BatteryParams) : B.etaPos * B.etaNeg ≤ 1 := by
  nlinarith [B.etaPos_pos, B.etaPos_le_one, B.etaNeg_pos, B.etaNeg_le_one]

end BatteryParams

/-- Standard 1-hour, 10 MWh / 10 MW battery parameters from the Section 4.1 case study
(`s̄ = 10`, `f̲ = -10`, `f̄ = 10`, `η⁺ = η⁻ = 0.95`, `u = 0.1`, `ν_trade = 0.09`, `ν_deg = 4`). -/
def stdBatteryParams : BatteryParams where
  sBar := 10
  fUnder := -10
  fBar := 10
  etaPos := 19 / 20
  etaNeg := 19 / 20
  unit := 1 / 10
  nuTrade := 9 / 100
  nuDeg := 4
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
theorem stdBatteryParams_sBar : stdBatteryParams.sBar = 10 := by rfl

@[simp]
theorem stdBatteryParams_fUnder : stdBatteryParams.fUnder = -10 := by rfl

@[simp]
theorem stdBatteryParams_fBar : stdBatteryParams.fBar = 10 := by rfl

@[simp]
theorem stdBatteryParams_etaPos : stdBatteryParams.etaPos = 19 / 20 := by rfl

@[simp]
theorem stdBatteryParams_etaNeg : stdBatteryParams.etaNeg = 19 / 20 := by rfl

@[simp]
theorem stdBatteryParams_unit : stdBatteryParams.unit = 1 / 10 := by rfl

@[simp]
theorem stdBatteryParams_nu : stdBatteryParams.nu = 409 / 100 := by
  rw [BatteryParams.nu_def]
  dsimp [stdBatteryParams]
  norm_num

/-! ### 2. Limit order books and bid-ask spread -/

/-- A single active limit order on the exchange, specified by limit price `price` and strictly
positive remaining volume `qty > 0`. -/
@[ext]
structure LimitOrder where
  /-- Limit price `P_i` (€/MWh). -/
  price : ℝ
  /-- Active volume `Q_i > 0` (MWh). -/
  qty : ℝ
  /-- Strict positivity of limit-order volume `0 < Q_i`. -/
  qty_pos : 0 < qty

/-- A limit order book snapshot for one delivery contract, separating active sell offers (`asks`)
and active buy offers (`bids`). -/
@[ext]
structure OrderBook where
  /-- Active ask (sell) orders `𝒪_t^+`. -/
  asks : List LimitOrder
  /-- Active bid (buy) orders `𝒪_t^-`. -/
  bids : List LimitOrder

namespace OrderBook

/-- An order book is uncrossed if every active ask price strictly exceeds every active bid price. -/
def IsUncrossed (book : OrderBook) : Prop :=
  ∀ a ∈ book.asks, ∀ b ∈ book.bids, b.price < a.price

theorem isUncrossed_def (book : OrderBook) :
    book.IsUncrossed = ∀ a ∈ book.asks, ∀ b ∈ book.bids, b.price < a.price := by rfl

@[simp, grind =]
theorem isUncrossed_iff {book : OrderBook} :
    book.IsUncrossed ↔ ∀ a ∈ book.asks, ∀ b ∈ book.bids, b.price < a.price := by
  rw [isUncrossed_def]

/-- Weakly uncrossed condition allowing equal top-of-book prices (`b.price ≤ a.price`). -/
def IsWeaklyUncrossed (book : OrderBook) : Prop :=
  ∀ a ∈ book.asks, ∀ b ∈ book.bids, b.price ≤ a.price

theorem isWeaklyUncrossed_def (book : OrderBook) :
    book.IsWeaklyUncrossed = ∀ a ∈ book.asks, ∀ b ∈ book.bids, b.price ≤ a.price := by rfl

@[simp, grind =]
theorem isWeaklyUncrossed_iff {book : OrderBook} :
    book.IsWeaklyUncrossed ↔ ∀ a ∈ book.asks, ∀ b ∈ book.bids, b.price ≤ a.price := by
  rw [isWeaklyUncrossed_def]

theorem IsUncrossed.isWeaklyUncrossed {book : OrderBook} (h : book.IsUncrossed) :
    book.IsWeaklyUncrossed :=
  fun a ha b hb ↦ (h a ha b hb).le

/-- Lowest ask price among active ask orders when `book.asks` is nonempty. -/
def bestAsk (book : OrderBook) (h : book.asks ≠ []) : ℝ :=
  have hne : (Finset.univ : Finset (Fin book.asks.length)).Nonempty :=
    ⟨⟨0, List.length_pos_of_ne_nil h⟩, Finset.mem_univ _⟩
  Finset.univ.inf' hne fun i : Fin book.asks.length ↦ (book.asks.get i).price

theorem bestAsk_def (book : OrderBook) (h : book.asks ≠ []) :
    book.bestAsk h =
      let _ : Nonempty (Fin book.asks.length) := ⟨⟨0, List.length_pos_of_ne_nil h⟩⟩
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin book.asks.length ↦
        (book.asks.get i).price := by rfl

theorem bestAsk_le_of_mem {book : OrderBook} (h : book.asks ≠ []) {a : LimitOrder}
    (ha : a ∈ book.asks) : book.bestAsk h ≤ a.price := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
  rw [bestAsk_def]
  exact Finset.inf'_le (fun j : Fin book.asks.length ↦ (book.asks.get j).price)
    (Finset.mem_univ i)

theorem exists_mem_bestAsk {book : OrderBook} (h : book.asks ≠ []) :
    ∃ a ∈ book.asks, a.price = book.bestAsk h := by
  have hne : (Finset.univ : Finset (Fin book.asks.length)).Nonempty :=
    ⟨⟨0, List.length_pos_of_ne_nil h⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_inf' hne (fun j : Fin book.asks.length ↦ (book.asks.get j).price)
  exact ⟨book.asks.get i, List.get_mem _ i, hi.symm⟩

/-- Highest bid price among active bid orders when `book.bids` is nonempty. -/
def bestBid (book : OrderBook) (h : book.bids ≠ []) : ℝ :=
  have hne : (Finset.univ : Finset (Fin book.bids.length)).Nonempty :=
    ⟨⟨0, List.length_pos_of_ne_nil h⟩, Finset.mem_univ _⟩
  Finset.univ.sup' hne fun j : Fin book.bids.length ↦ (book.bids.get j).price

theorem bestBid_def (book : OrderBook) (h : book.bids ≠ []) :
    book.bestBid h =
      let _ : Nonempty (Fin book.bids.length) := ⟨⟨0, List.length_pos_of_ne_nil h⟩⟩
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin book.bids.length ↦
        (book.bids.get j).price := by rfl

theorem le_bestBid_of_mem {book : OrderBook} (h : book.bids ≠ []) {b : LimitOrder}
    (hb : b ∈ book.bids) : b.price ≤ book.bestBid h := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
  rw [bestBid_def]
  exact Finset.le_sup' (fun k : Fin book.bids.length ↦ (book.bids.get k).price)
    (Finset.mem_univ j)

theorem exists_mem_bestBid {book : OrderBook} (h : book.bids ≠ []) :
    ∃ b ∈ book.bids, b.price = book.bestBid h := by
  have hne : (Finset.univ : Finset (Fin book.bids.length)).Nonempty :=
    ⟨⟨0, List.length_pos_of_ne_nil h⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_sup' hne (fun k : Fin book.bids.length ↦ (book.bids.get k).price)
  exact ⟨book.bids.get j, List.get_mem _ j, hj.symm⟩

/-- Bid-ask spread `δ = bestAsk - bestBid` when both sides of the book are nonempty. -/
def bidAskSpread (book : OrderBook) (ha : book.asks ≠ []) (hb : book.bids ≠ []) : ℝ :=
  book.bestAsk ha - book.bestBid hb

theorem bidAskSpread_def (book : OrderBook) (ha : book.asks ≠ []) (hb : book.bids ≠ []) :
    book.bidAskSpread ha hb = book.bestAsk ha - book.bestBid hb := by rfl

theorem bidAskSpread_pos {book : OrderBook} (hu : book.IsUncrossed) (ha : book.asks ≠ [])
    (hb : book.bids ≠ []) : 0 < book.bidAskSpread ha hb := by
  obtain ⟨a, ha_mem, ha_eq⟩ := book.exists_mem_bestAsk ha
  obtain ⟨b, hb_mem, hb_eq⟩ := book.exists_mem_bestBid hb
  rw [bidAskSpread_def, ← ha_eq, ← hb_eq, sub_pos]
  exact hu a ha_mem b hb_mem

theorem bidAskSpread_nonneg {book : OrderBook} (hu : book.IsWeaklyUncrossed) (ha : book.asks ≠ [])
    (hb : book.bids ≠ []) : 0 ≤ book.bidAskSpread ha hb := by
  obtain ⟨a, ha_mem, ha_eq⟩ := book.exists_mem_bestAsk ha
  obtain ⟨b, hb_mem, hb_eq⟩ := book.exists_mem_bestBid hb
  rw [bidAskSpread_def, ← ha_eq, ← hb_eq, sub_nonneg]
  exact hu a ha_mem b hb_mem

end OrderBook

/-- Concrete order book snapshot at `T = 1` from Figure 1 (`Drawings/LOB.tex`), with ask stack
`(37, 22), (45, 12), (80, 2), (200, 50)` and bid stack `(35, 17), (32, 97), (22, 12), (-20, 42)`.
-/
def figOneOrderBook : OrderBook where
  asks :=
    [ ⟨37, 22, by norm_num⟩
    , ⟨45, 12, by norm_num⟩
    , ⟨80, 2, by norm_num⟩
    , ⟨200, 50, by norm_num⟩ ]
  bids :=
    [ ⟨35, 17, by norm_num⟩
    , ⟨32, 97, by norm_num⟩
    , ⟨22, 12, by norm_num⟩
    , ⟨-20, 42, by norm_num⟩ ]

@[simp]
theorem figOneOrderBook_asks :
    figOneOrderBook.asks =
      [ ⟨37, 22, by norm_num⟩
      , ⟨45, 12, by norm_num⟩
      , ⟨80, 2, by norm_num⟩
      , ⟨200, 50, by norm_num⟩ ] := by rfl

@[simp]
theorem figOneOrderBook_bids :
    figOneOrderBook.bids =
      [ ⟨35, 17, by norm_num⟩
      , ⟨32, 97, by norm_num⟩
      , ⟨22, 12, by norm_num⟩
      , ⟨-20, 42, by norm_num⟩ ] := by rfl

theorem figOneOrderBook_isUncrossed : figOneOrderBook.IsUncrossed := by
  intro a ha b hb
  rw [figOneOrderBook_asks] at ha
  rw [figOneOrderBook_bids] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> norm_num

theorem figOneOrderBook_bestAsk :
    figOneOrderBook.bestAsk (by rw [figOneOrderBook_asks]; simp) = 37 := by
  apply le_antisymm
  · exact OrderBook.bestAsk_le_of_mem _
      (a := ⟨37, 22, by norm_num⟩) (by rw [figOneOrderBook_asks]; simp)
  · obtain ⟨a, ha, ha_eq⟩ :=
      figOneOrderBook.exists_mem_bestAsk (by rw [figOneOrderBook_asks]; simp)
    rw [← ha_eq]
    rw [figOneOrderBook_asks] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> norm_num

theorem figOneOrderBook_bestBid :
    figOneOrderBook.bestBid (by rw [figOneOrderBook_bids]; simp) = 35 := by
  apply le_antisymm
  · obtain ⟨b, hb, hb_eq⟩ :=
      figOneOrderBook.exists_mem_bestBid (by rw [figOneOrderBook_bids]; simp)
    rw [← hb_eq]
    rw [figOneOrderBook_bids] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> norm_num
  · exact OrderBook.le_bestBid_of_mem _
      (b := ⟨35, 17, by norm_num⟩) (by rw [figOneOrderBook_bids]; simp)

theorem figOneOrderBook_bidAskSpread :
    figOneOrderBook.bidAskSpread
      (by rw [figOneOrderBook_asks]; simp) (by rw [figOneOrderBook_bids]; simp) = 2 := by
  rw [OrderBook.bidAskSpread_def, figOneOrderBook_bestAsk, figOneOrderBook_bestBid]
  norm_num

/-! ### 3. Battery state transition function -/

/-- Asymmetric battery state transition function `S(s, f)`: charging scales injection `f > 0` by
`η⁺`, while discharging divides withdrawal `f ≤ 0` by `η⁻`. -/
def stateTransition (B : BatteryParams) (s f : ℝ) : ℝ :=
  if 0 < f then s + B.etaPos * f else s + f / B.etaNeg

theorem stateTransition_def (B : BatteryParams) (s f : ℝ) :
    stateTransition B s f = if 0 < f then s + B.etaPos * f else s + f / B.etaNeg := by rfl

@[simp, grind =]
theorem stateTransition_pos (B : BatteryParams) (s : ℝ) {f : ℝ} (hf : 0 < f) :
    stateTransition B s f = s + B.etaPos * f := by
  rw [stateTransition_def, ite_eq_left_iff.mpr fun h ↦ absurd hf h]

@[simp, grind =]
theorem stateTransition_nonpos (B : BatteryParams) (s : ℝ) {f : ℝ} (hf : f ≤ 0) :
    stateTransition B s f = s + f / B.etaNeg := by
  rw [stateTransition_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hf)]

theorem stateTransition_zero (B : BatteryParams) (s : ℝ) :
    stateTransition B s 0 = s := by
  simp

theorem stateTransition_mono_left (B : BatteryParams) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (f : ℝ) :
    stateTransition B s₁ f ≤ stateTransition B s₂ f := by
  rw [stateTransition_def, stateTransition_def]
  split_ifs <;> linarith

theorem stateTransition_mono_right (B : BatteryParams) (s : ℝ) {f₁ f₂ : ℝ} (hf : f₁ ≤ f₂) :
    stateTransition B s f₁ ≤ stateTransition B s f₂ := by
  rcases lt_or_ge 0 f₁ with h₁ | h₁ <;> rcases lt_or_ge 0 f₂ with h₂ | h₂
  · rw [stateTransition_pos B s h₁, stateTransition_pos B s h₂]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hf B.etaPos_pos.le) s
  · linarith
  · rw [stateTransition_nonpos B s h₁, stateTransition_pos B s h₂]
    have hneg : f₁ / B.etaNeg ≤ 0 := div_nonpos_of_nonpos_of_nonneg h₁ B.etaNeg_pos.le
    have hpos : 0 ≤ B.etaPos * f₂ := mul_nonneg B.etaPos_pos.le h₂.le
    linarith
  · rw [stateTransition_nonpos B s h₁, stateTransition_nonpos B s h₂]
    exact add_le_add_right (div_le_div_of_nonneg_right hf B.etaNeg_pos.le) s

/-- Storage energy limits `S(s, f) ∈ [0, s̄]` are equivalent to `-η⁻ * s ≤ f ≤ (s̄ - s) / η⁺`
whenever `s ∈ [0, s̄]`. -/
theorem stateTransition_mem_Icc_iff (B : BatteryParams) {s f : ℝ} (hs : s ∈ Set.Icc 0 B.sBar) :
    stateTransition B s f ∈ Set.Icc 0 B.sBar ↔
      -B.etaNeg * s ≤ f ∧ f ≤ (B.sBar - s) / B.etaPos := by
  rcases lt_or_ge 0 f with hf | hf
  · rw [stateTransition_pos B s hf, Set.mem_Icc]
    have h1 : 0 ≤ s + B.etaPos * f := add_nonneg hs.1 (mul_nonneg B.etaPos_pos.le hf.le)
    have h2 : -B.etaNeg * s ≤ f := by
      have hneg : -B.etaNeg * s ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr B.etaNeg_pos.le) hs.1
      linarith
    have h3 : s + B.etaPos * f ≤ B.sBar ↔ f ≤ (B.sBar - s) / B.etaPos := by
      rw [le_div_iff₀ B.etaPos_pos]
      constructor <;> intro h <;> linarith
    constructor
    · intro ⟨_, hu⟩
      exact ⟨h2, h3.mp hu⟩
    · intro ⟨_, hu⟩
      exact ⟨h1, h3.mpr hu⟩
  · rw [stateTransition_nonpos B s hf, Set.mem_Icc]
    have h1 : s + f / B.etaNeg ≤ B.sBar := by
      have hdiv : f / B.etaNeg ≤ 0 := div_nonpos_of_nonpos_of_nonneg hf B.etaNeg_pos.le
      linarith [hs.2]
    have h2 : f ≤ (B.sBar - s) / B.etaPos :=
      le_trans hf (div_nonneg (sub_nonneg.mpr hs.2) B.etaPos_pos.le)
    have h3 : 0 ≤ s + f / B.etaNeg ↔ -B.etaNeg * s ≤ f := by
      constructor
      · intro h
        have hm := mul_le_mul_of_nonneg_left h B.etaNeg_pos.le
        have hmul : B.etaNeg * (s + f / B.etaNeg) = B.etaNeg * s + f := by
          field_simp [B.etaNeg_ne_zero]
        linarith
      · intro h
        have hd : -s ≤ f / B.etaNeg := by
          rw [le_div_iff₀ B.etaNeg_pos]
          linarith
        linarith
    constructor
    · intro ⟨hl, _⟩
      exact ⟨h3.mp hl, h2⟩
    · intro ⟨hl, _⟩
      exact ⟨h3.mpr hl, h1⟩

/-- Lot-parameterized energy bounds for `f = f0 + k * u` in `eq:intrinsic_dp`. -/
theorem stateTransition_lot_mem_Icc_iff (B : BatteryParams) {s f0 k : ℝ}
    (hs : s ∈ Set.Icc 0 B.sBar) :
    stateTransition B s (f0 + k * B.unit) ∈ Set.Icc 0 B.sBar ↔
      -(B.etaNeg * s + f0) / B.unit ≤ k ∧
        k ≤ (B.sBar - s) / (B.etaPos * B.unit) - f0 / B.unit := by
  rw [stateTransition_mem_Icc_iff B hs]
  have hu := B.unit_pos
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hu]
      linarith
    · rw [le_sub_iff_add_le]
      calc
        k + f0 / B.unit = (f0 + k * B.unit) / B.unit := by field_simp [hu.ne']; ring
        _ ≤ ((B.sBar - s) / B.etaPos) / B.unit := div_le_div_of_nonneg_right hr hu.le
        _ = (B.sBar - s) / (B.etaPos * B.unit) := div_div _ _ _
  · rintro ⟨hl, hr⟩
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hu] at hl
      linarith
    · have h1 : f0 / B.unit + k ≤ (B.sBar - s) / (B.etaPos * B.unit) := by linarith
      have h2 : (f0 + k * B.unit) / B.unit ≤ ((B.sBar - s) / B.etaPos) / B.unit := by
        rw [← div_div] at h1
        calc
          (f0 + k * B.unit) / B.unit = f0 / B.unit + k := by field_simp [hu.ne']
          _ ≤ (B.sBar - s) / B.etaPos / B.unit := h1
      exact (div_le_div_iff_of_pos_right hu).mp h2

/-! ### 4. Benchmark simple intrinsic LP (`eq:simple_intrinsic`) -/

/-- Future positions `f_t = f0_t + q_t` in the simple intrinsic problem (`eq:simple_intrinsic`). -/
def simplePositions {T : ℕ} (f0 q : Fin T → ℝ) (t : Fin T) : ℝ := f0 t + q t

@[simp, grind =]
theorem simplePositions_apply {T : ℕ} (f0 q : Fin T → ℝ) (t : Fin T) :
    simplePositions f0 q t = f0 t + q t := by rfl

/-- Storage level `s_{t+1} = s0 + ∑_{j ≤ t} (f0_j + q_j)` at the end of period `t` in the
simple intrinsic LP (`eq:simple_intrinsic`). -/
def simpleStorage {T : ℕ} (s0 : ℝ) (f0 q : Fin T → ℝ) (t : Fin T) : ℝ :=
  s0 + ∑ j : Fin T, if j ≤ t then f0 j + q j else 0

@[simp, grind =]
theorem simpleStorage_apply {T : ℕ} (s0 : ℝ) (f0 q : Fin T → ℝ) (t : Fin T) :
    simpleStorage s0 f0 q t = s0 + ∑ j : Fin T, if j ≤ t then f0 j + q j else 0 := by rfl

/-- Feasibility of traded quantities `q : Fin T → ℝ` for the simple intrinsic LP
(`eq:simple_intrinsic`). -/
def IsSimpleIntrinsicFeasible (B : BatteryParams) (T : ℕ) (s0 : ℝ) (f0 q : Fin T → ℝ) : Prop :=
  (∀ t : Fin T, simplePositions f0 q t ∈ Set.Icc B.fUnder B.fBar) ∧
    (∀ t : Fin T, simpleStorage s0 f0 q t ∈ Set.Icc 0 B.sBar)

theorem isSimpleIntrinsicFeasible_def (B : BatteryParams) (T : ℕ) (s0 : ℝ) (f0 q : Fin T → ℝ) :
    IsSimpleIntrinsicFeasible B T s0 f0 q =
      ((∀ t : Fin T, simplePositions f0 q t ∈ Set.Icc B.fUnder B.fBar) ∧
        (∀ t : Fin T, simpleStorage s0 f0 q t ∈ Set.Icc 0 B.sBar)) := by rfl

@[simp, grind =]
theorem isSimpleIntrinsicFeasible_iff {B : BatteryParams} {T : ℕ} {s0 : ℝ} {f0 q : Fin T → ℝ} :
    IsSimpleIntrinsicFeasible B T s0 f0 q ↔
      (∀ t : Fin T, f0 t + q t ∈ Set.Icc B.fUnder B.fBar) ∧
        (∀ t : Fin T, simpleStorage s0 f0 q t ∈ Set.Icc 0 B.sBar) := by
  simp [isSimpleIntrinsicFeasible_def]

/-- Linear objective `∑_{t=1}^T P_t (-q_t)` of the simple intrinsic LP (`eq:simple_intrinsic`). -/
def simpleIntrinsicObj {T : ℕ} (P q : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, P t * (-q t)

theorem simpleIntrinsicObj_def {T : ℕ} (P q : Fin T → ℝ) :
    simpleIntrinsicObj P q = ∑ t : Fin T, P t * (-q t) := by rfl

/-- Constraint matrix for `Optimization.lpRelaxSet` encoding the upper and lower cumulative
storage bounds in `eq:simple_intrinsic`. -/
def simpleIntrinsicMatrix (T : ℕ) : Matrix (Fin T ⊕ Fin T) (Fin T) ℝ
  | Sum.inl t, j => if j ≤ t then 1 else 0
  | Sum.inr t, j => if j ≤ t then -1 else 0

/-- Right-hand side vector for `Optimization.lpRelaxSet` encoding the upper and lower cumulative
storage bounds in `eq:simple_intrinsic`. -/
def simpleIntrinsicRhs (B : BatteryParams) (T : ℕ) (s0 : ℝ) (f0 : Fin T → ℝ) :
    Fin T ⊕ Fin T → ℝ
  | Sum.inl t => B.sBar - s0 - ∑ j : Fin T, if j ≤ t then f0 j else 0
  | Sum.inr t => s0 + ∑ j : Fin T, if j ≤ t then f0 j else 0

/-- Exact equivalence between `IsSimpleIntrinsicFeasible` (`eq:simple_intrinsic`) and membership
in `Optimization.lpRelaxSet` from `PaperLib.Optimization.GomoryCut.Disjunction`. -/
theorem isSimpleIntrinsicFeasible_iff_mem_lpRelaxSet (B : BatteryParams) (T : ℕ) (s0 : ℝ)
    (f0 q : Fin T → ℝ) :
    IsSimpleIntrinsicFeasible B T s0 f0 q ↔
      q ∈ Optimization.lpRelaxSet (simpleIntrinsicMatrix T) (simpleIntrinsicRhs B T s0 f0)
        (fun t ↦ ((B.fUnder - f0 t : ℝ) : EReal))
        (fun t ↦ ((B.fBar - f0 t : ℝ) : EReal)) := by
  rw [isSimpleIntrinsicFeasible_iff, Optimization.mem_lpRelaxSet_iff]
  have hbox :
      (∀ t : Fin T, f0 t + q t ∈ Set.Icc B.fUnder B.fBar) ↔
        ∀ t : Fin T,
          ((B.fUnder - f0 t : ℝ) : EReal) ≤ (q t : EReal) ∧
            (q t : EReal) ≤ ((B.fBar - f0 t : ℝ) : EReal) := by
    simp only [Set.mem_Icc, EReal.coe_le_coe_iff]
    constructor <;> intro h t <;> obtain ⟨h1, h2⟩ := h t <;> constructor <;> linarith
  have hmat :
      (∀ t : Fin T, simpleStorage s0 f0 q t ∈ Set.Icc 0 B.sBar) ↔
        simpleIntrinsicMatrix T *ᵥ q ≤ simpleIntrinsicRhs B T s0 f0 := by
    have hsplit :
        ∀ t : Fin T,
          (∑ j : Fin T, if j ≤ t then f0 j + q j else 0) =
            (∑ j : Fin T, if j ≤ t then f0 j else 0) +
              (∑ j : Fin T, if j ≤ t then q j else 0) := by
      intro t
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    constructor
    · intro hs r
      rcases r with t | t
      · have hle := (hs t).2
        simp only [simpleStorage_apply, hsplit t] at hle
        dsimp [simpleIntrinsicMatrix, simpleIntrinsicRhs, Matrix.mulVec, dotProduct]
        have hmul : (∑ j : Fin T, (if j ≤ t then (1 : ℝ) else 0) * q j) =
            ∑ j : Fin T, if j ≤ t then q j else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        linarith
      · have hge := (hs t).1
        simp only [simpleStorage_apply, hsplit t] at hge
        dsimp [simpleIntrinsicMatrix, simpleIntrinsicRhs, Matrix.mulVec, dotProduct]
        have hmul : (∑ j : Fin T, (if j ≤ t then (-1 : ℝ) else 0) * q j) =
            -(∑ j : Fin T, if j ≤ t then q j else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        linarith
    · intro hle t
      have hu := hle (Sum.inl t)
      have hl := hle (Sum.inr t)
      dsimp [simpleIntrinsicMatrix, simpleIntrinsicRhs, Matrix.mulVec, dotProduct] at hu hl
      have hmul1 : (∑ j : Fin T, (if j ≤ t then (1 : ℝ) else 0) * q j) =
          ∑ j : Fin T, if j ≤ t then q j else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      have hmul2 : (∑ j : Fin T, (if j ≤ t then (-1 : ℝ) else 0) * q j) =
          -(∑ j : Fin T, if j ≤ t then q j else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      simp only [simpleStorage_apply, Set.mem_Icc, hsplit t]
      constructor <;> linarith
  exact (and_congr hbox hmat).trans and_comm

end Papers.arxiv_2504_06932
