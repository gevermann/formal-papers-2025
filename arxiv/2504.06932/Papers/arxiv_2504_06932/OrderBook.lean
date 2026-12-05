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
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limit Order Book Merit-Order Clearing and Reduced 1D Dynamic Program

Formalizes the intraday limit order book clearing mechanics and reduced one-dimensional dynamic
programming Bellman equation of Schaurecker, Wozabal, Löhndorf, and Staake (`arXiv:2504.06932v1`).

## Main declarations

- `Papers.arxiv_2504_06932.roundTripNegPriceProfit`,
  `Papers.arxiv_2504_06932.roundTripNegPriceProfit_pos_iff`,
  `Papers.arxiv_2504_06932.negPriceArbitrage_implies_both_neg`,
  `Papers.arxiv_2504_06932.no_negPriceArbitrage_of_nonneg_ask`: negative-price simultaneous
  charge/discharge arbitrage analysis (`main.tex:304–306`).
- `Papers.arxiv_2504_06932.BinarySplitFeasible`,
  `Papers.arxiv_2504_06932.binarySplitFeasible_disjoint_activity`,
  `Papers.arxiv_2504_06932.exists_binarySplitFeasible_iff`,
  `Papers.arxiv_2504_06932.binarySplit_stateTransition_eq`: binary activity indicator
  equivalence (`main.tex:318–325`).
- `Papers.arxiv_2504_06932.OrderBook.IsAskSorted`,
  `Papers.arxiv_2504_06932.OrderBook.IsBidSorted`,
  `Papers.arxiv_2504_06932.OrderBook.totalAskQty`,
  `Papers.arxiv_2504_06932.OrderBook.totalBidQty`,
  `Papers.arxiv_2504_06932.OrderBook.IsUnitGranular`,
  `Papers.arxiv_2504_06932.greedyExecValue`,
  `Papers.arxiv_2504_06932.OrderBook.clearingReward`,
  `Papers.arxiv_2504_06932.OrderBook.piFun`,
  `Papers.arxiv_2504_06932.orderBook_cashflow_le_clearingReward`,
  `Papers.arxiv_2504_06932.exists_lot_fills_eq_clearingReward`: merit-order clearing reward
  `\pi_t`, optimality over sorted order books, and exact lot realization (`main.tex:376`).
- `Papers.arxiv_2504_06932.figOneOrderBook_buy30_clearingReward`,
  `Papers.arxiv_2504_06932.figOneOrderBookUpdated`: Figure 1 (`Drawings/LOB.tex`) matching.
- `Papers.arxiv_2504_06932.feasibleLotActions`,
  `Papers.arxiv_2504_06932.feasibleLotFinset`,
  `Papers.arxiv_2504_06932.reducedDPValue`: reduced 1D Bellman DP (`eq:intrinsic_dp`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.06932v1`):
- Negative-price simultaneous charge/discharge (`main.tex:304–306`).
- Binary variable split in `eq:intrinsic_vanilla` (`main.tex:318–325`).
- Merit-order order book clearing `\pi_t` (`main.tex:376`) and Figure 1 (`Drawings/LOB.tex`).
- Reduced 1D dynamic program `eq:intrinsic_dp` (`main.tex:381–390`).

## Formalization notes

None in this module; see `## Formalization Notes` in `Papers/arxiv_2504_06932/README.md` for
downstream formula notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06932

/-! ### 1. Negative-price simultaneous charge/discharge arbitrage (`main.tex:304–306`) -/

/-- Net cashflow `-q P_i + η⁻ (η⁺ q) P_j` from simultaneously buying `q` MWh at ask price `P_i`
and immediately re-selling the efficiency-discounted energy `η⁻ (η⁺ q)` at bid price `P_j`. -/
def roundTripNegPriceProfit (B : BatteryParams) (askPrice bidPrice q : ℝ) : ℝ :=
  -q * askPrice + B.etaNeg * (B.etaPos * q) * bidPrice

theorem roundTripNegPriceProfit_def (B : BatteryParams) (askPrice bidPrice q : ℝ) :
    roundTripNegPriceProfit B askPrice bidPrice q =
      -q * askPrice + B.etaNeg * (B.etaPos * q) * bidPrice := by rfl

/-- Simultaneous charge-and-discharge arbitrage of quantity `q > 0` yields strictly positive
profit if and only if `askPrice < η⁺ η⁻ bidPrice` (`main.tex:305`). -/
theorem roundTripNegPriceProfit_pos_iff (B : BatteryParams) (askPrice bidPrice : ℝ) {q : ℝ}
    (hq : 0 < q) :
    0 < roundTripNegPriceProfit B askPrice bidPrice q ↔
      askPrice < B.etaPos * B.etaNeg * bidPrice := by
  have hfac : roundTripNegPriceProfit B askPrice bidPrice q =
      q * (B.etaPos * B.etaNeg * bidPrice - askPrice) := by
    rw [roundTripNegPriceProfit_def]
    ring
  rw [hfac, mul_pos_iff_of_pos_left hq, sub_pos]

/-- In an uncrossed order book (`bidPrice < askPrice`), profitable simultaneous charge-and-discharge
arbitrage (`askPrice < η⁺ η⁻ bidPrice`) requires both prices to be strictly negative. -/
theorem negPriceArbitrage_implies_both_neg (B : BatteryParams) {askPrice bidPrice : ℝ}
    (huncrossed : bidPrice < askPrice) (harb : askPrice < B.etaPos * B.etaNeg * bidPrice) :
    askPrice < 0 ∧ bidPrice < 0 := by
  have hmul_pos := B.etaMul_pos
  have hmul_le := B.etaMul_le_one
  have hbid : bidPrice < 0 := by
    by_contra hnonneg
    push Not at hnonneg
    have h1 : B.etaPos * B.etaNeg * bidPrice ≤ 1 * bidPrice :=
      mul_le_mul_of_nonneg_right hmul_le hnonneg
    linarith
  have hask : askPrice < 0 := by
    have h2 : B.etaPos * B.etaNeg * bidPrice < 0 := mul_neg_of_pos_of_neg hmul_pos hbid
    linarith
  exact ⟨hask, hbid⟩

/-- Whenever the ask price is nonnegative and `bidPrice ≤ askPrice`, simultaneous charge and
discharge of any `q ≥ 0` cannot earn strictly positive profit. -/
theorem no_negPriceArbitrage_of_nonneg_ask (B : BatteryParams) {askPrice bidPrice q : ℝ}
    (hask : 0 ≤ askPrice) (huncrossed : bidPrice ≤ askPrice) (hq : 0 ≤ q) :
    roundTripNegPriceProfit B askPrice bidPrice q ≤ 0 := by
  have hfac : roundTripNegPriceProfit B askPrice bidPrice q =
      q * (B.etaPos * B.etaNeg * bidPrice - askPrice) := by
    rw [roundTripNegPriceProfit_def]
    ring
  have hmul_pos := B.etaMul_pos
  have hmul_le := B.etaMul_le_one
  have h1 : B.etaPos * B.etaNeg * bidPrice ≤ B.etaPos * B.etaNeg * askPrice :=
    mul_le_mul_of_nonneg_left huncrossed hmul_pos.le
  have h2 : B.etaPos * B.etaNeg * askPrice ≤ 1 * askPrice :=
    mul_le_mul_of_nonneg_right hmul_le hask
  rw [hfac]
  exact mul_nonpos_of_nonneg_of_nonpos hq (by linarith)

/-! ### 2. Binary-variable simultaneous-activity prevention (`main.tex:318–325`) -/

/-- Binary-variable decomposition of net power position `f = i - w` into charging `i ≥ 0` and
discharging `w ≥ 0` governed by the indicator `alpha ∈ {false, true}` (`main.tex:318–320`). -/
def BinarySplitFeasible (B : BatteryParams) (alpha : Bool) (f i w : ℝ) : Prop :=
  f ∈ Set.Icc B.fUnder B.fBar ∧
    f = i - w ∧
    0 ≤ i ∧
    i ≤ (if alpha then (1 : ℝ) else 0) * B.fBar ∧
    0 ≤ w ∧
    w ≤ -(1 - (if alpha then (1 : ℝ) else 0)) * B.fUnder

theorem binarySplitFeasible_def (B : BatteryParams) (alpha : Bool) (f i w : ℝ) :
    BinarySplitFeasible B alpha f i w =
      (f ∈ Set.Icc B.fUnder B.fBar ∧
        f = i - w ∧
        0 ≤ i ∧
        i ≤ (if alpha then (1 : ℝ) else 0) * B.fBar ∧
        0 ≤ w ∧
        w ≤ -(1 - (if alpha then (1 : ℝ) else 0)) * B.fUnder) := by rfl

@[simp, grind =]
theorem binarySplitFeasible_iff {B : BatteryParams} {alpha : Bool} {f i w : ℝ} :
    BinarySplitFeasible B alpha f i w ↔
      f ∈ Set.Icc B.fUnder B.fBar ∧
        f = i - w ∧
        0 ≤ i ∧
        i ≤ (if alpha then (1 : ℝ) else 0) * B.fBar ∧
        0 ≤ w ∧
        w ≤ -(1 - (if alpha then (1 : ℝ) else 0)) * B.fUnder := by
  rw [binarySplitFeasible_def]

/-- Any binary split `(alpha, i, w)` satisfies `i = 0` or `w = 0`, ruling out simultaneous
charging and discharging. -/
theorem binarySplitFeasible_disjoint_activity {B : BatteryParams} {alpha : Bool} {f i w : ℝ}
    (h : BinarySplitFeasible B alpha f i w) : i = 0 ∨ w = 0 := by
  rw [binarySplitFeasible_iff] at h
  obtain ⟨_, _, hi0, hi1, hw0, hw1⟩ := h
  cases alpha
  · norm_num at hi1
    exact Or.inl (by linarith)
  · norm_num at hw1
    exact Or.inr (by linarith)

/-- A net position `f` admits a valid binary charge/discharge split `(alpha, i, w)` if and only
if `f ∈ [f̲, f̄]`. -/
theorem exists_binarySplitFeasible_iff (B : BatteryParams) (f : ℝ) :
    (∃ (alpha : Bool) (i w : ℝ), BinarySplitFeasible B alpha f i w) ↔
      f ∈ Set.Icc B.fUnder B.fBar := by
  constructor
  · rintro ⟨alpha, i, w, h⟩
    exact h.1
  · intro hf
    rcases le_or_gt 0 f with hnonneg | hneg
    · refine ⟨true, f, 0, ?_⟩
      rw [binarySplitFeasible_iff]
      refine ⟨hf, by ring, hnonneg, ?_, le_rfl, ?_⟩
      · simpa using hf.2
      · norm_num
    · refine ⟨false, 0, -f, ?_⟩
      rw [binarySplitFeasible_iff]
      refine ⟨hf, by ring, le_rfl, ?_, by linarith, ?_⟩
      · norm_num
      · have h1 := hf.1
        norm_num
        linarith

/-- Under any valid binary split `(alpha, i, w)` of `f`, the MILP state update
`s + η⁺ i - w / η⁻` equals the piecewise-linear state transition `stateTransition B s f`. -/
theorem binarySplit_stateTransition_eq {B : BatteryParams} {alpha : Bool} {f i w : ℝ}
    (h : BinarySplitFeasible B alpha f i w) (s : ℝ) :
    s + B.etaPos * i - w / B.etaNeg = stateTransition B s f := by
  rw [binarySplitFeasible_iff] at h
  obtain ⟨_, hfiw, hi0, hi1, hw0, hw1⟩ := h
  cases alpha
  · norm_num at hi1
    have hi : i = 0 := by linarith
    have hf_nonpos : f ≤ 0 := by linarith
    rw [stateTransition_nonpos B s hf_nonpos, hfiw, hi]
    simp only [mul_zero, add_zero, zero_sub, neg_div]
    ring
  · norm_num at hw1
    have hw : w = 0 := by linarith
    have hf_nonneg : 0 ≤ f := by linarith
    rcases eq_or_lt_of_le hf_nonneg with rfl | hf_pos
    · have hi : i = 0 := by linarith
      rw [stateTransition_zero, hi, hw]
      simp
    · rw [stateTransition_pos B s hf_pos, hfiw, hw]
      simp

/-! ### 3. Limit Order Book Merit-Order Clearing `\pi_t` (`main.tex:376`, `Drawings/LOB.tex`) -/

namespace OrderBook

/-- Ask orders sorted in nondecreasing limit price order (lowest ask first). -/
def IsAskSorted (book : OrderBook) : Prop :=
  book.asks.Pairwise (fun a₁ a₂ ↦ a₁.price ≤ a₂.price)

theorem isAskSorted_def (book : OrderBook) :
    book.IsAskSorted = book.asks.Pairwise (fun a₁ a₂ ↦ a₁.price ≤ a₂.price) := by rfl

@[simp, grind =]
theorem isAskSorted_iff {book : OrderBook} :
    book.IsAskSorted ↔ book.asks.Pairwise (fun a₁ a₂ ↦ a₁.price ≤ a₂.price) := by
  rw [isAskSorted_def]

/-- Bid orders sorted in nonincreasing limit price order (highest bid first). -/
def IsBidSorted (book : OrderBook) : Prop :=
  book.bids.Pairwise (fun b₁ b₂ ↦ b₂.price ≤ b₁.price)

theorem isBidSorted_def (book : OrderBook) :
    book.IsBidSorted = book.bids.Pairwise (fun b₁ b₂ ↦ b₂.price ≤ b₁.price) := by rfl

@[simp, grind =]
theorem isBidSorted_iff {book : OrderBook} :
    book.IsBidSorted ↔ book.bids.Pairwise (fun b₁ b₂ ↦ b₂.price ≤ b₁.price) := by
  rw [isBidSorted_def]

/-- Total available volume across all active ask orders in `book`. -/
def totalAskQty (book : OrderBook) : ℝ :=
  (book.asks.map LimitOrder.qty).sum

theorem totalAskQty_def (book : OrderBook) :
    book.totalAskQty = (book.asks.map LimitOrder.qty).sum := by rfl

@[simp, grind =]
theorem totalAskQty_apply (book : OrderBook) :
    book.totalAskQty = (book.asks.map LimitOrder.qty).sum := by
  rw [totalAskQty_def]

/-- Total available volume across all active bid orders in `book`. -/
def totalBidQty (book : OrderBook) : ℝ :=
  (book.bids.map LimitOrder.qty).sum

theorem totalBidQty_def (book : OrderBook) :
    book.totalBidQty = (book.bids.map LimitOrder.qty).sum := by rfl

@[simp, grind =]
theorem totalBidQty_apply (book : OrderBook) :
    book.totalBidQty = (book.bids.map LimitOrder.qty).sum := by
  rw [totalBidQty_def]

/-- Every limit order volume in `book` is an integer multiple of the minimum trading unit
`B.unit`. -/
def IsUnitGranular (B : BatteryParams) (book : OrderBook) : Prop :=
  (∀ a ∈ book.asks, ∃ k : ℕ, a.qty = (k : ℝ) * B.unit) ∧
    (∀ b ∈ book.bids, ∃ k : ℕ, b.qty = (k : ℝ) * B.unit)

theorem isUnitGranular_def (B : BatteryParams) (book : OrderBook) :
    book.IsUnitGranular B =
      ((∀ a ∈ book.asks, ∃ k : ℕ, a.qty = (k : ℝ) * B.unit) ∧
        (∀ b ∈ book.bids, ∃ k : ℕ, b.qty = (k : ℝ) * B.unit)) := by rfl

@[simp, grind =]
theorem isUnitGranular_iff {B : BatteryParams} {book : OrderBook} :
    book.IsUnitGranular B ↔
      (∀ a ∈ book.asks, ∃ k : ℕ, a.qty = (k : ℝ) * B.unit) ∧
        (∀ b ∈ book.bids, ∃ k : ℕ, b.qty = (k : ℝ) * B.unit) := by
  rw [isUnitGranular_def]

end OrderBook

/-- Greedy sequential execution value `∑ fill_i * P_i` obtained by filling up to `rem` units
along a prioritized list of limit orders `os`. -/
def greedyExecValue : List LimitOrder → ℝ → ℝ
  | [], _ => 0
  | o :: os, rem =>
    if rem ≤ 0 then 0
    else
      let fill := min rem o.qty
      fill * o.price + greedyExecValue os (rem - fill)

@[simp, grind =]
theorem greedyExecValue_nil (rem : ℝ) : greedyExecValue [] rem = 0 := by rfl

@[simp, grind =]
theorem greedyExecValue_cons (o : LimitOrder) (os : List LimitOrder) (rem : ℝ) :
    greedyExecValue (o :: os) rem =
      if rem ≤ 0 then 0
      else
        let fill := min rem o.qty
        fill * o.price + greedyExecValue os (rem - fill) := by rfl

theorem greedyExecValue_of_nonpos (os : List LimitOrder) {rem : ℝ} (hrem : rem ≤ 0) :
    greedyExecValue os rem = 0 := by
  cases os with
  | nil => rfl
  | cons o os =>
    rw [greedyExecValue_cons, ite_eq_left_iff.mpr fun h ↦ absurd hrem h]

namespace OrderBook

/-- Net clearing reward (revenue minus cost and fees) from changing position by
`deltaF = f_t - f_t^0`: buying `deltaF > 0` matches asks greedily and pays `ν · deltaF`,
whereas selling `deltaF < 0` matches bids greedily and pays `ν · (-deltaF)`. -/
def clearingReward (B : BatteryParams) (book : OrderBook) (deltaF : ℝ) : ℝ :=
  if 0 < deltaF then
    -(greedyExecValue book.asks deltaF + B.nu * deltaF)
  else if deltaF < 0 then
    greedyExecValue book.bids (-deltaF) - B.nu * (-deltaF)
  else
    0

theorem clearingReward_def (B : BatteryParams) (book : OrderBook) (deltaF : ℝ) :
    book.clearingReward B deltaF =
      if 0 < deltaF then
        -(greedyExecValue book.asks deltaF + B.nu * deltaF)
      else if deltaF < 0 then
        greedyExecValue book.bids (-deltaF) - B.nu * (-deltaF)
      else
        0 := by rfl

theorem clearingReward_pos (B : BatteryParams) (book : OrderBook) {deltaF : ℝ}
    (h : 0 < deltaF) :
    book.clearingReward B deltaF = -(greedyExecValue book.asks deltaF + B.nu * deltaF) := by
  rw [clearingReward_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

theorem clearingReward_neg (B : BatteryParams) (book : OrderBook) {deltaF : ℝ}
    (h : deltaF < 0) :
    book.clearingReward B deltaF = greedyExecValue book.bids (-deltaF) - B.nu * (-deltaF) := by
  rw [clearingReward_def, ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr h.le),
    ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

@[simp]
theorem clearingReward_zero (B : BatteryParams) (book : OrderBook) :
    book.clearingReward B 0 = 0 := by
  rw [clearingReward_def]
  simp

/-- Paper reward function `π_t(f_t^0 - f_t)` parameterized by net sold quantity `f_t^0 - f_t`
(`main.tex:376`, `eq:intrinsic_dp`). -/
def piFun (B : BatteryParams) (book : OrderBook) (f0MinusF : ℝ) : ℝ :=
  book.clearingReward B (-f0MinusF)

theorem piFun_def (B : BatteryParams) (book : OrderBook) (f0MinusF : ℝ) :
    book.piFun B f0MinusF = book.clearingReward B (-f0MinusF) := by rfl

@[simp, grind =]
theorem piFun_apply (B : BatteryParams) (book : OrderBook) (f0MinusF : ℝ) :
    book.piFun B f0MinusF = book.clearingReward B (-f0MinusF) := by
  rw [piFun_def]

/-- Evaluating `piFun` at `f0 - f` equals `clearingReward` at `f - f0`. -/
theorem piFun_sub_eq_clearingReward (B : BatteryParams) (book : OrderBook) (f0 f : ℝ) :
    book.piFun B (f0 - f) = book.clearingReward B (f - f0) := by
  rw [piFun_apply, neg_sub]

end OrderBook

private theorem list_sum_qty_nonneg (os : List LimitOrder) :
    0 ≤ (os.map LimitOrder.qty).sum := by
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp hx
  exact o.qty_pos.le

private theorem sum_get_qty_eq_map_sum (os : List LimitOrder) :
    (∑ i : Fin os.length, (os.get i).qty) = (os.map LimitOrder.qty).sum := by
  induction os with
  | nil => simp
  | cons o os ih =>
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp

private theorem greedyExecValue_ge_mul_of_all_ge (os : List LimitOrder) {p₀ r : ℝ}
    (hp : ∀ o ∈ os, p₀ ≤ o.price) (hr0 : 0 ≤ r) (hr : r ≤ (os.map LimitOrder.qty).sum) :
    r * p₀ ≤ greedyExecValue os r := by
  induction os generalizing r with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hr
    have hr_eq : r = 0 := le_antisymm hr hr0
    subst hr_eq
    simp
  | cons o os ih =>
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · simp
    · rw [greedyExecValue_cons, ite_eq_right_iff.mpr fun h ↦ absurd hr_pos (not_lt.mpr h)]
      dsimp only
      have hpo : p₀ ≤ o.price := hp o List.mem_cons_self
      have hpos : ∀ o' ∈ os, p₀ ≤ o'.price := fun o' ho' ↦ hp o' (List.mem_cons_of_mem _ ho')
      have hf_nonneg : 0 ≤ min r o.qty := le_min hr0 o.qty_pos.le
      have hrem_nonneg : 0 ≤ r - min r o.qty := sub_nonneg.mpr (min_le_left r o.qty)
      have hrem_le : r - min r o.qty ≤ (os.map LimitOrder.qty).sum := by
        simp only [List.map_cons, List.sum_cons] at hr
        have hsum0 := list_sum_qty_nonneg os
        rcases le_total r o.qty with hle | hge
        · rw [min_eq_left hle]
          linarith
        · rw [min_eq_right hge]
          linarith
      have h1 : min r o.qty * p₀ ≤ min r o.qty * o.price :=
        mul_le_mul_of_nonneg_left hpo hf_nonneg
      have h2 : (r - min r o.qty) * p₀ ≤ greedyExecValue os (r - min r o.qty) :=
        ih hpos hrem_nonneg hrem_le
      linarith

private theorem greedyExecValue_le_mul_of_all_le (os : List LimitOrder) {p₀ r : ℝ}
    (hp : ∀ o ∈ os, o.price ≤ p₀) (hr0 : 0 ≤ r) (hr : r ≤ (os.map LimitOrder.qty).sum) :
    greedyExecValue os r ≤ r * p₀ := by
  induction os generalizing r with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hr
    have hr_eq : r = 0 := le_antisymm hr hr0
    subst hr_eq
    simp
  | cons o os ih =>
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · simp
    · rw [greedyExecValue_cons, ite_eq_right_iff.mpr fun h ↦ absurd hr_pos (not_lt.mpr h)]
      dsimp only
      have hpo : o.price ≤ p₀ := hp o List.mem_cons_self
      have hpos : ∀ o' ∈ os, o'.price ≤ p₀ := fun o' ho' ↦ hp o' (List.mem_cons_of_mem _ ho')
      have hf_nonneg : 0 ≤ min r o.qty := le_min hr0 o.qty_pos.le
      have hrem_nonneg : 0 ≤ r - min r o.qty := sub_nonneg.mpr (min_le_left r o.qty)
      have hrem_le : r - min r o.qty ≤ (os.map LimitOrder.qty).sum := by
        simp only [List.map_cons, List.sum_cons] at hr
        have hsum0 := list_sum_qty_nonneg os
        rcases le_total r o.qty with hle | hge
        · rw [min_eq_left hle]
          linarith
        · rw [min_eq_right hge]
          linarith
      have h1 : min r o.qty * o.price ≤ min r o.qty * p₀ :=
        mul_le_mul_of_nonneg_left hpo hf_nonneg
      have h2 : greedyExecValue os (r - min r o.qty) ≤ (r - min r o.qty) * p₀ :=
        ih hpos hrem_nonneg hrem_le
      linarith

private theorem greedyExecValue_sub_le (os : List LimitOrder) {p₀ δ y : ℝ}
    (hp : ∀ o ∈ os, p₀ ≤ o.price) (hδ0 : 0 ≤ δ) (hδy : δ ≤ y)
    (hy : y ≤ (os.map LimitOrder.qty).sum) :
    δ * p₀ + greedyExecValue os (y - δ) ≤ greedyExecValue os y := by
  induction os generalizing δ y with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hy
    have hδ_eq : δ = 0 := by linarith
    subst hδ_eq
    simp
  | cons o os ih =>
    rcases le_or_gt y 0 with hy0 | hy_pos
    · have hδ_eq : δ = 0 := by linarith
      subst hδ_eq
      simp
    · rcases le_or_gt (y - δ) 0 with hyd | hyd_pos
      · have hyd_eq : y - δ = 0 := le_antisymm hyd (sub_nonneg.mpr hδy)
        have hδ_eq : δ = y := by linarith
        subst hδ_eq
        rw [sub_self, greedyExecValue_of_nonpos _ le_rfl, add_zero]
        exact greedyExecValue_ge_mul_of_all_ge (o :: os) hp hy_pos.le hy
      · rw [greedyExecValue_cons o os (y - δ),
          ite_eq_right_iff.mpr fun h ↦ absurd hyd_pos (not_lt.mpr h)]
        rw [greedyExecValue_cons o os y,
          ite_eq_right_iff.mpr fun h ↦ absurd hy_pos (not_lt.mpr h)]
        dsimp only
        have hpo : p₀ ≤ o.price := hp o List.mem_cons_self
        have hpos : ∀ o' ∈ os, p₀ ≤ o'.price := fun o' ho' ↦ hp o' (List.mem_cons_of_mem _ ho')
        set f₁ := min (y - δ) o.qty
        set f₂ := min y o.qty
        have hf1_le_f2 : f₁ ≤ f₂ := min_le_min_right o.qty (by linarith)
        have hf2_sub_f1_le : f₂ - f₁ ≤ δ := by
          rcases le_total y o.qty with hle | hge
          · have h1 : f₁ = y - δ := min_eq_left (by linarith)
            have h2 : f₂ = y := min_eq_left hle
            linarith
          · have h2 : f₂ = o.qty := min_eq_right hge
            rcases le_total (y - δ) o.qty with h1le | h1ge
            · have h1 : f₁ = y - δ := min_eq_left h1le
              linarith
            · have h1 : f₁ = o.qty := min_eq_right h1ge
              linarith
        set δ' := δ - (f₂ - f₁)
        have hδ'0 : 0 ≤ δ' := sub_nonneg.mpr hf2_sub_f1_le
        have hδ'y : δ' ≤ y - f₂ := by
          have hf1_le : f₁ ≤ y - δ := min_le_left _ _
          dsimp only [δ']
          linarith
        have hy'_le : y - f₂ ≤ (os.map LimitOrder.qty).sum := by
          simp only [List.map_cons, List.sum_cons] at hy
          have hsum0 := list_sum_qty_nonneg os
          rcases le_total y o.qty with hle | hge
          · have h2 : f₂ = y := min_eq_left hle
            linarith
          · have h2 : f₂ = o.qty := min_eq_right hge
            linarith
        have hrem_eq : (y - δ) - f₁ = (y - f₂) - δ' := by
          dsimp only [δ']
          ring
        have hih := ih hpos hδ'0 hδ'y hy'_le
        rw [← hrem_eq] at hih
        have hhead : (f₂ - f₁) * p₀ ≤ (f₂ - f₁) * o.price :=
          mul_le_mul_of_nonneg_left hpo (sub_nonneg.mpr hf1_le_f2)
        dsimp only [δ'] at hih
        linarith

private theorem greedyExecValue_le_sub (os : List LimitOrder) {p₀ δ y : ℝ}
    (hp : ∀ o ∈ os, o.price ≤ p₀) (hδ0 : 0 ≤ δ) (hδy : δ ≤ y)
    (hy : y ≤ (os.map LimitOrder.qty).sum) :
    greedyExecValue os y ≤ δ * p₀ + greedyExecValue os (y - δ) := by
  induction os generalizing δ y with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hy
    have hδ_eq : δ = 0 := by linarith
    subst hδ_eq
    simp
  | cons o os ih =>
    rcases le_or_gt y 0 with hy0 | hy_pos
    · have hδ_eq : δ = 0 := by linarith
      subst hδ_eq
      simp
    · rcases le_or_gt (y - δ) 0 with hyd | hyd_pos
      · have hyd_eq : y - δ = 0 := le_antisymm hyd (sub_nonneg.mpr hδy)
        have hδ_eq : δ = y := by linarith
        subst hδ_eq
        rw [sub_self, greedyExecValue_of_nonpos _ le_rfl, add_zero]
        exact greedyExecValue_le_mul_of_all_le (o :: os) hp hy_pos.le hy
      · rw [greedyExecValue_cons o os y,
          ite_eq_right_iff.mpr fun h ↦ absurd hy_pos (not_lt.mpr h)]
        rw [greedyExecValue_cons o os (y - δ),
          ite_eq_right_iff.mpr fun h ↦ absurd hyd_pos (not_lt.mpr h)]
        dsimp only
        have hpo : o.price ≤ p₀ := hp o List.mem_cons_self
        have hpos : ∀ o' ∈ os, o'.price ≤ p₀ := fun o' ho' ↦ hp o' (List.mem_cons_of_mem _ ho')
        set f₁ := min (y - δ) o.qty
        set f₂ := min y o.qty
        have hf1_le_f2 : f₁ ≤ f₂ := min_le_min_right o.qty (by linarith)
        have hf2_sub_f1_le : f₂ - f₁ ≤ δ := by
          rcases le_total y o.qty with hle | hge
          · have h1 : f₁ = y - δ := min_eq_left (by linarith)
            have h2 : f₂ = y := min_eq_left hle
            linarith
          · have h2 : f₂ = o.qty := min_eq_right hge
            rcases le_total (y - δ) o.qty with h1le | h1ge
            · have h1 : f₁ = y - δ := min_eq_left h1le
              linarith
            · have h1 : f₁ = o.qty := min_eq_right h1ge
              linarith
        set δ' := δ - (f₂ - f₁)
        have hδ'0 : 0 ≤ δ' := sub_nonneg.mpr hf2_sub_f1_le
        have hδ'y : δ' ≤ y - f₂ := by
          have hf1_le : f₁ ≤ y - δ := min_le_left _ _
          dsimp only [δ']
          linarith
        have hy'_le : y - f₂ ≤ (os.map LimitOrder.qty).sum := by
          simp only [List.map_cons, List.sum_cons] at hy
          have hsum0 := list_sum_qty_nonneg os
          rcases le_total y o.qty with hle | hge
          · have h2 : f₂ = y := min_eq_left hle
            linarith
          · have h2 : f₂ = o.qty := min_eq_right hge
            linarith
        have hrem_eq : (y - δ) - f₁ = (y - f₂) - δ' := by
          dsimp only [δ']
          ring
        have hih := ih hpos hδ'0 hδ'y hy'_le
        rw [← hrem_eq] at hih
        have hhead : (f₂ - f₁) * o.price ≤ (f₂ - f₁) * p₀ :=
          mul_le_mul_of_nonneg_left hpo (sub_nonneg.mpr hf1_le_f2)
        dsimp only [δ'] at hih
        linarith

private theorem greedyExecValue_le_sum_of_pairwise_le (os : List LimitOrder)
    (hsort : os.Pairwise (fun o₁ o₂ ↦ o₁.price ≤ o₂.price))
    (q : Fin os.length → ℝ) (hq : ∀ i : Fin os.length, 0 ≤ q i ∧ q i ≤ (os.get i).qty) :
    greedyExecValue os (∑ i : Fin os.length, q i) ≤
      ∑ i : Fin os.length, (os.get i).price * q i := by
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [List.pairwise_cons] at hsort
    obtain ⟨hp, hsort'⟩ := hsort
    let q' : Fin os.length → ℝ := fun i ↦ q i.succ
    have hq0 : 0 ≤ q 0 ∧ q 0 ≤ o.qty := hq 0
    have hq' : ∀ i : Fin os.length, 0 ≤ q' i ∧ q' i ≤ (os.get i).qty := fun i ↦ hq i.succ
    have hsum_q : (∑ i : Fin (o :: os).length, q i) = q 0 + ∑ i : Fin os.length, q' i := by
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
    have hsum_pq : (∑ i : Fin (o :: os).length, ((o :: os).get i).price * q i) =
        o.price * q 0 + ∑ i : Fin os.length, (os.get i).price * q' i := by
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsum_q, hsum_pq]
    set S' := ∑ i : Fin os.length, q' i
    have hS'0 : 0 ≤ S' := Finset.sum_nonneg fun i _ ↦ (hq' i).1
    have hS'_le : S' ≤ (os.map LimitOrder.qty).sum := by
      rw [← sum_get_qty_eq_map_sum]
      exact Finset.sum_le_sum fun i _ ↦ (hq' i).2
    rcases le_or_gt (q 0 + S') 0 with hrem0 | hrem_pos
    · have hq0_eq : q 0 = 0 := by linarith
      have hS'_sum : (∑ i : Fin os.length, q' i) = 0 := by linarith
      rw [greedyExecValue_of_nonpos _ hrem0]
      have hih := ih hsort' q' hq'
      rw [hS'_sum, greedyExecValue_of_nonpos _ le_rfl] at hih
      rw [hq0_eq, mul_zero, zero_add]
      exact hih
    · rw [greedyExecValue_cons, ite_eq_right_iff.mpr fun h ↦ absurd hrem_pos (not_lt.mpr h)]
      dsimp only
      set fill := min (q 0 + S') o.qty
      have hq0_le_fill : q 0 ≤ fill := le_min (by linarith) hq0.2
      set δ := fill - q 0
      have hδ0 : 0 ≤ δ := sub_nonneg.mpr hq0_le_fill
      have hδ_le_S' : δ ≤ S' := by
        have hfill_le : fill ≤ q 0 + S' := min_le_left _ _
        dsimp only [δ]
        linarith
      have hrem_sub : (q 0 + S') - fill = S' - δ := by
        dsimp only [δ]
        ring
      rw [hrem_sub]
      have hsub := greedyExecValue_sub_le os hp hδ0 hδ_le_S' hS'_le
      have hih := ih hsort' q' hq'
      have hfill_eq : fill * o.price = o.price * q 0 + δ * o.price := by
        dsimp only [δ]
        ring
      linarith

private theorem sum_le_greedyExecValue_of_pairwise_ge (os : List LimitOrder)
    (hsort : os.Pairwise (fun o₁ o₂ ↦ o₂.price ≤ o₁.price))
    (q : Fin os.length → ℝ) (hq : ∀ i : Fin os.length, 0 ≤ q i ∧ q i ≤ (os.get i).qty) :
    (∑ i : Fin os.length, (os.get i).price * q i) ≤
      greedyExecValue os (∑ i : Fin os.length, q i) := by
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [List.pairwise_cons] at hsort
    obtain ⟨hp, hsort'⟩ := hsort
    let q' : Fin os.length → ℝ := fun i ↦ q i.succ
    have hq0 : 0 ≤ q 0 ∧ q 0 ≤ o.qty := hq 0
    have hq' : ∀ i : Fin os.length, 0 ≤ q' i ∧ q' i ≤ (os.get i).qty := fun i ↦ hq i.succ
    have hsum_q : (∑ i : Fin (o :: os).length, q i) = q 0 + ∑ i : Fin os.length, q' i := by
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
    have hsum_pq : (∑ i : Fin (o :: os).length, ((o :: os).get i).price * q i) =
        o.price * q 0 + ∑ i : Fin os.length, (os.get i).price * q' i := by
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsum_q, hsum_pq]
    set S' := ∑ i : Fin os.length, q' i
    have hS'0 : 0 ≤ S' := Finset.sum_nonneg fun i _ ↦ (hq' i).1
    have hS'_le : S' ≤ (os.map LimitOrder.qty).sum := by
      rw [← sum_get_qty_eq_map_sum]
      exact Finset.sum_le_sum fun i _ ↦ (hq' i).2
    rcases le_or_gt (q 0 + S') 0 with hrem0 | hrem_pos
    · have hq0_eq : q 0 = 0 := by linarith
      have hS'_sum : (∑ i : Fin os.length, q' i) = 0 := by linarith
      rw [greedyExecValue_of_nonpos _ hrem0]
      have hih := ih hsort' q' hq'
      rw [hS'_sum, greedyExecValue_of_nonpos _ le_rfl] at hih
      rw [hq0_eq, mul_zero, zero_add]
      exact hih
    · rw [greedyExecValue_cons, ite_eq_right_iff.mpr fun h ↦ absurd hrem_pos (not_lt.mpr h)]
      dsimp only
      set fill := min (q 0 + S') o.qty
      have hq0_le_fill : q 0 ≤ fill := le_min (by linarith) hq0.2
      set δ := fill - q 0
      have hδ0 : 0 ≤ δ := sub_nonneg.mpr hq0_le_fill
      have hδ_le_S' : δ ≤ S' := by
        have hfill_le : fill ≤ q 0 + S' := min_le_left _ _
        dsimp only [δ]
        linarith
      have hrem_sub : (q 0 + S') - fill = S' - δ := by
        dsimp only [δ]
        ring
      rw [hrem_sub]
      have hsub := greedyExecValue_le_sub os hp hδ0 hδ_le_S' hS'_le
      have hih := ih hsort' q' hq'
      have hfill_eq : fill * o.price = o.price * q 0 + δ * o.price := by
        dsimp only [δ]
        ring
      linarith

/-- Merit-order optimality upper bound: for any price-sorted order book and any feasible ask/bid
fills with disjoint buy/sell activity, the net trading cashflow is bounded above by the greedy
clearing reward `book.clearingReward B deltaF`. -/
theorem orderBook_cashflow_le_clearingReward (B : BatteryParams) (book : OrderBook)
    (haskSort : book.IsAskSorted) (hbidSort : book.IsBidSorted)
    (qAsk : Fin book.asks.length → ℝ) (qBid : Fin book.bids.length → ℝ)
    (hqAsk : ∀ i : Fin book.asks.length, 0 ≤ qAsk i ∧ qAsk i ≤ (book.asks.get i).qty)
    (hqBid : ∀ j : Fin book.bids.length, 0 ≤ qBid j ∧ qBid j ≤ (book.bids.get j).qty)
    (hdisj : (∑ i : Fin book.asks.length, qAsk i) = 0 ∨
      (∑ j : Fin book.bids.length, qBid j) = 0) :
    (∑ j : Fin book.bids.length, ((book.bids.get j).price - B.nu) * qBid j) -
      (∑ i : Fin book.asks.length, ((book.asks.get i).price + B.nu) * qAsk i) ≤
      book.clearingReward B
        ((∑ i : Fin book.asks.length, qAsk i) - (∑ j : Fin book.bids.length, qBid j)) := by
  set A := ∑ i : Fin book.asks.length, qAsk i
  set Bq := ∑ j : Fin book.bids.length, qBid j
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ (hqAsk i).1
  have hB0 : 0 ≤ Bq := Finset.sum_nonneg fun j _ ↦ (hqBid j).1
  have hbid_expand :
      (∑ j : Fin book.bids.length, ((book.bids.get j).price - B.nu) * qBid j) =
        (∑ j : Fin book.bids.length, (book.bids.get j).price * qBid j) - B.nu * Bq := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Bq]
  have hask_expand :
      (∑ i : Fin book.asks.length, ((book.asks.get i).price + B.nu) * qAsk i) =
        (∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk i) + B.nu * A := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, A]
  rw [hbid_expand, hask_expand]
  rcases hdisj with hA_eq | hB_eq
  · have hqAsk_zero : ∀ i : Fin book.asks.length, qAsk i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hqAsk j).1).mp hA_eq i (Finset.mem_univ i)
    have hask_pq_zero : (∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hqAsk_zero i, mul_zero]
    rw [hA_eq, hask_pq_zero, mul_zero, add_zero, sub_zero, zero_sub]
    rcases eq_or_lt_of_le hB0 with hBq0 | hBq_pos
    · have hqBid_zero : ∀ j : Fin book.bids.length, qBid j = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (hqBid k).1).mp
          hBq0.symm j (Finset.mem_univ j)
      have hbid_pq_zero : (∑ j : Fin book.bids.length, (book.bids.get j).price * qBid j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hqBid_zero j, mul_zero]
      rw [← hBq0, hbid_pq_zero, neg_zero, OrderBook.clearingReward_zero]
      linarith
    · rw [OrderBook.clearingReward_neg B book (neg_lt_zero.mpr hBq_pos), neg_neg]
      have hopt := sum_le_greedyExecValue_of_pairwise_ge book.bids hbidSort qBid hqBid
      linarith
  · have hqBid_zero : ∀ j : Fin book.bids.length, qBid j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (hqBid k).1).mp hB_eq j (Finset.mem_univ j)
    have hbid_pq_zero : (∑ j : Fin book.bids.length, (book.bids.get j).price * qBid j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hqBid_zero j, mul_zero]
    rw [hB_eq, hbid_pq_zero, mul_zero, sub_zero, zero_sub, sub_zero]
    rcases eq_or_lt_of_le hA0 with hA0' | hA_pos
    · have hqAsk_zero : ∀ i : Fin book.asks.length, qAsk i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hqAsk j).1).mp
          hA0'.symm i (Finset.mem_univ i)
      have hask_pq_zero : (∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hqAsk_zero i, mul_zero]
      rw [← hA0', hask_pq_zero, OrderBook.clearingReward_zero]
      linarith
    · rw [OrderBook.clearingReward_pos B book hA_pos]
      have hopt := greedyExecValue_le_sum_of_pairwise_le book.asks haskSort qAsk hqAsk
      linarith

private def greedyLotCounts (B : BatteryParams) : List LimitOrder → ℕ → List ℕ
  | [], _ => []
  | o :: os, remLots =>
    let capLots := ⌊o.qty / B.unit⌋₊
    let fillLots := min remLots capLots
    fillLots :: greedyLotCounts B os (remLots - fillLots)

private theorem greedyLotCounts_length (B : BatteryParams) (os : List LimitOrder) (remLots : ℕ) :
    (greedyLotCounts B os remLots).length = os.length := by
  induction os generalizing remLots with
  | nil => rfl
  | cons o os ih => simp [greedyLotCounts, ih]

private theorem greedyLotCounts_get_zero (B : BatteryParams) (o : LimitOrder)
    (os : List LimitOrder) (remLots : ℕ) :
    (greedyLotCounts B (o :: os) remLots).get
      ((0 : Fin (o :: os).length).cast (greedyLotCounts_length B (o :: os) remLots).symm) =
      min remLots ⌊o.qty / B.unit⌋₊ := rfl

private theorem greedyLotCounts_get_succ (B : BatteryParams) (o : LimitOrder)
    (os : List LimitOrder) (remLots : ℕ) (j : Fin os.length) :
    (greedyLotCounts B (o :: os) remLots).get
      (j.succ.cast (greedyLotCounts_length B (o :: os) remLots).symm) =
      (greedyLotCounts B os (remLots - min remLots ⌊o.qty / B.unit⌋₊)).get
        (j.cast (greedyLotCounts_length B os (remLots - min remLots ⌊o.qty / B.unit⌋₊)).symm) :=
  rfl

private theorem greedyLotCounts_spec (B : BatteryParams) (os : List LimitOrder)
    (hgran : ∀ o ∈ os, ∃ n : ℕ, o.qty = (n : ℝ) * B.unit) :
    ∀ (remLots : ℕ),
      (remLots : ℝ) * B.unit ≤ (os.map LimitOrder.qty).sum →
      let counts := greedyLotCounts B os remLots
      (∀ (i : Fin os.length),
        let cnt := counts.get (i.cast (greedyLotCounts_length B os remLots).symm)
        (cnt : ℝ) * B.unit ≤ (os.get i).qty) ∧
      (∑ i : Fin os.length,
        ((counts.get (i.cast (greedyLotCounts_length B os remLots).symm) : ℝ) * B.unit)) =
        (remLots : ℝ) * B.unit ∧
      (∑ i : Fin os.length,
        (os.get i).price *
          ((counts.get (i.cast (greedyLotCounts_length B os remLots).symm) : ℝ) * B.unit)) =
        greedyExecValue os ((remLots : ℝ) * B.unit) := by
  induction os with
  | nil =>
    intro remLots hrem
    simp only [List.map_nil, List.sum_nil] at hrem
    have hrem0 : remLots = 0 := by
      by_contra hne
      have hpos : (0 : ℝ) < (remLots : ℝ) * B.unit :=
        mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) B.unit_pos
      linarith
    subst hrem0
    simp [greedyLotCounts]
  | cons o os ih =>
    intro remLots hrem
    obtain ⟨n, hn⟩ := hgran o List.mem_cons_self
    have hgran' : ∀ o' ∈ os, ∃ m : ℕ, o'.qty = (m : ℝ) * B.unit :=
      fun o' ho' ↦ hgran o' (List.mem_cons_of_mem _ ho')
    have hcap : ⌊o.qty / B.unit⌋₊ = n := by
      rw [hn, mul_div_cancel_right₀ _ B.unit_ne_zero, Nat.floor_natCast]
    set fillLots := min remLots ⌊o.qty / B.unit⌋₊
    have hfill_eq : fillLots = min remLots n := by
      dsimp only [fillLots]
      rw [hcap]
    have hfill_mul : (fillLots : ℝ) * B.unit = min ((remLots : ℝ) * B.unit) o.qty := by
      rw [hfill_eq, hn]
      rcases le_total remLots n with hle | hge
      · have h1 : min remLots n = remLots := min_eq_left hle
        have h2 : min ((remLots : ℝ) * B.unit) ((n : ℝ) * B.unit) = (remLots : ℝ) * B.unit :=
          min_eq_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) B.unit_pos.le)
        rw [h1, h2]
      · have h1 : min remLots n = n := min_eq_right hge
        have h2 : min ((remLots : ℝ) * B.unit) ((n : ℝ) * B.unit) = (n : ℝ) * B.unit :=
          min_eq_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge) B.unit_pos.le)
        rw [h1, h2]
    have hsub_mul : ((remLots - fillLots : ℕ) : ℝ) * B.unit =
        (remLots : ℝ) * B.unit - min ((remLots : ℝ) * B.unit) o.qty := by
      have hle : fillLots ≤ remLots := min_le_left _ _
      rw [Nat.cast_sub hle, sub_mul, hfill_mul]
    have htail_le : ((remLots - fillLots : ℕ) : ℝ) * B.unit ≤ (os.map LimitOrder.qty).sum := by
      rw [hsub_mul]
      simp only [List.map_cons, List.sum_cons] at hrem
      have hsum0 := list_sum_qty_nonneg os
      rcases le_total ((remLots : ℝ) * B.unit) o.qty with hle | hge
      · rw [min_eq_left hle]
        linarith
      · rw [min_eq_right hge]
        linarith
    obtain ⟨ih_le, ih_sum, ih_val⟩ := ih hgran' (remLots - fillLots) htail_le
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · rw [greedyLotCounts_get_zero]
        change (fillLots : ℝ) * B.unit ≤ o.qty
        rw [hfill_mul]
        exact min_le_right _ _
      · intro j
        rw [greedyLotCounts_get_succ]
        exact ih_le j
    · dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [greedyLotCounts_get_zero, greedyLotCounts_get_succ]
      change (fillLots : ℝ) * B.unit + _ = (remLots : ℝ) * B.unit
      rw [ih_sum, hfill_mul, hsub_mul]
      ring
    · dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ, greedyLotCounts_get_zero]
      change o.price * ((fillLots : ℝ) * B.unit) +
        (∑ i : Fin os.length, (os.get i).price *
          (((greedyLotCounts B os (remLots - fillLots)).get
            (i.cast (greedyLotCounts_length B os (remLots - fillLots)).symm) : ℝ) * B.unit)) =
        greedyExecValue (o :: os) ((remLots : ℝ) * B.unit)
      rw [ih_val, hfill_mul, hsub_mul]
      rcases Nat.eq_zero_or_pos remLots with rfl | hrem_pos
      · simp [min_eq_left o.qty_pos.le, greedyExecValue_of_nonpos]
      · have hpos : (0 : ℝ) < (remLots : ℝ) * B.unit :=
          mul_pos (Nat.cast_pos.mpr hrem_pos) B.unit_pos
        rw [greedyExecValue_cons, ite_eq_right_iff.mpr fun h ↦ absurd hpos (not_lt.mpr h)]
        dsimp only
        ring

/-- Exact integer-lot realization of merit-order clearing: for any unit-granular order book and
any integer lot change `k : ℤ` within available book depth (`-totalBidQty ≤ k * u ≤ totalAskQty`),
there exist feasible integer-lot fills realizing `book.clearingReward B (k * u)` with disjoint
buy/sell activity. -/
theorem exists_lot_fills_eq_clearingReward (B : BatteryParams) (book : OrderBook)
    (hgran : book.IsUnitGranular B) (k : ℤ)
    (hbidDepth : -book.totalBidQty ≤ (k : ℝ) * B.unit)
    (haskDepth : (k : ℝ) * B.unit ≤ book.totalAskQty) :
    ∃ (qAsk : Fin book.asks.length → ℝ) (qBid : Fin book.bids.length → ℝ)
      (kAsk : Fin book.asks.length → ℕ) (kBid : Fin book.bids.length → ℕ),
      (∀ i : Fin book.asks.length,
        0 ≤ qAsk i ∧ qAsk i ≤ (book.asks.get i).qty ∧ qAsk i = (kAsk i : ℝ) * B.unit) ∧
      (∀ j : Fin book.bids.length,
        0 ≤ qBid j ∧ qBid j ≤ (book.bids.get j).qty ∧ qBid j = (kBid j : ℝ) * B.unit) ∧
      (∑ i : Fin book.asks.length, qAsk i) - (∑ j : Fin book.bids.length, qBid j) =
        (k : ℝ) * B.unit ∧
      ((∑ i : Fin book.asks.length, qAsk i) = 0 ∨
        (∑ j : Fin book.bids.length, qBid j) = 0) ∧
      (∑ j : Fin book.bids.length, ((book.bids.get j).price - B.nu) * qBid j) -
        (∑ i : Fin book.asks.length, ((book.asks.get i).price + B.nu) * qAsk i) =
        book.clearingReward B ((k : ℝ) * B.unit) := by
  rw [OrderBook.isUnitGranular_iff] at hgran
  obtain ⟨hgranAsk, hgranBid⟩ := hgran
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · set N : ℕ := (-k).toNat
    have hN_cast : (N : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hN_mul : (N : ℝ) * B.unit = -((k : ℝ) * B.unit) := by
      have h1 : ((N : ℤ) : ℝ) = (-k : ℝ) := by exact_mod_cast hN_cast
      simp only [Int.cast_natCast] at h1
      rw [h1]
      ring
    have hN_le : (N : ℝ) * B.unit ≤ (book.bids.map LimitOrder.qty).sum := by
      rw [hN_mul, ← OrderBook.totalBidQty_apply]
      linarith
    obtain ⟨h_le, h_sum, h_val⟩ := greedyLotCounts_spec B book.bids hgranBid N hN_le
    let counts := greedyLotCounts B book.bids N
    let kBid : Fin book.bids.length → ℕ :=
      fun j ↦ counts.get (j.cast (greedyLotCounts_length B book.bids N).symm)
    let qBid : Fin book.bids.length → ℝ := fun j ↦ (kBid j : ℝ) * B.unit
    refine ⟨fun _ ↦ 0, qBid, fun _ ↦ 0, kBid, ?_, ?_, ?_, Or.inl (by simp), ?_⟩
    · intro i
      exact ⟨le_rfl, (book.asks.get i).qty_pos.le, by simp⟩
    · intro j
      refine ⟨mul_nonneg (Nat.cast_nonneg _) B.unit_pos.le, ?_, rfl⟩
      exact h_le j
    · simp only [Finset.sum_const_zero, zero_sub]
      have hsum_eq : (∑ j : Fin book.bids.length, qBid j) = -((k : ℝ) * B.unit) := by
        calc
          (∑ j : Fin book.bids.length, qBid j) = (N : ℝ) * B.unit := h_sum
          _ = -((k : ℝ) * B.unit) := hN_mul
      rw [hsum_eq, neg_neg]
    · have hk_real_neg : (k : ℝ) * B.unit < 0 :=
        mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hk_neg) B.unit_pos
      have hsum_eq : (∑ j : Fin book.bids.length, qBid j) = -((k : ℝ) * B.unit) := by
        calc
          (∑ j : Fin book.bids.length, qBid j) = (N : ℝ) * B.unit := h_sum
          _ = -((k : ℝ) * B.unit) := hN_mul
      have hval_eq :
          (∑ j : Fin book.bids.length, (book.bids.get j).price * qBid j) =
            greedyExecValue book.bids (-((k : ℝ) * B.unit)) := by
        calc
          (∑ j : Fin book.bids.length, (book.bids.get j).price * qBid j) =
              greedyExecValue book.bids ((N : ℝ) * B.unit) := h_val
          _ = greedyExecValue book.bids (-((k : ℝ) * B.unit)) := by rw [hN_mul]
      simp only [mul_zero, Finset.sum_const_zero, sub_zero, sub_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      rw [hval_eq, hsum_eq, OrderBook.clearingReward_neg B book hk_real_neg]
  · refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, ?_, ?_, ?_, Or.inl (by simp), ?_⟩
    · intro i
      exact ⟨le_rfl, (book.asks.get i).qty_pos.le, by simp⟩
    · intro j
      exact ⟨le_rfl, (book.bids.get j).qty_pos.le, by simp⟩
    · simp
    · simp
  · set N : ℕ := k.toNat
    have hN_cast : (N : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have hN_mul : (N : ℝ) * B.unit = (k : ℝ) * B.unit := by
      have h1 : ((N : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast hN_cast
      simp only [Int.cast_natCast] at h1
      rw [h1]
    have hN_le : (N : ℝ) * B.unit ≤ (book.asks.map LimitOrder.qty).sum := by
      rw [hN_mul, ← OrderBook.totalAskQty_apply]
      exact haskDepth
    obtain ⟨h_le, h_sum, h_val⟩ := greedyLotCounts_spec B book.asks hgranAsk N hN_le
    let counts := greedyLotCounts B book.asks N
    let kAsk : Fin book.asks.length → ℕ :=
      fun i ↦ counts.get (i.cast (greedyLotCounts_length B book.asks N).symm)
    let qAsk : Fin book.asks.length → ℝ := fun i ↦ (kAsk i : ℝ) * B.unit
    refine ⟨qAsk, fun _ ↦ 0, kAsk, fun _ ↦ 0, ?_, ?_, ?_, Or.inr (by simp), ?_⟩
    · intro i
      refine ⟨mul_nonneg (Nat.cast_nonneg _) B.unit_pos.le, ?_, rfl⟩
      exact h_le i
    · intro j
      exact ⟨le_rfl, (book.bids.get j).qty_pos.le, by simp⟩
    · simp only [Finset.sum_const_zero, sub_zero]
      calc
        (∑ i : Fin book.asks.length, qAsk i) = (N : ℝ) * B.unit := h_sum
        _ = (k : ℝ) * B.unit := hN_mul
    · have hk_real_pos : 0 < (k : ℝ) * B.unit :=
        mul_pos (Int.cast_pos.mpr hk_pos) B.unit_pos
      have hsum_eq : (∑ i : Fin book.asks.length, qAsk i) = (k : ℝ) * B.unit := by
        calc
          (∑ i : Fin book.asks.length, qAsk i) = (N : ℝ) * B.unit := h_sum
          _ = (k : ℝ) * B.unit := hN_mul
      have hval_eq :
          (∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk i) =
            greedyExecValue book.asks ((k : ℝ) * B.unit) := by
        calc
          (∑ i : Fin book.asks.length, (book.asks.get i).price * qAsk i) =
              greedyExecValue book.asks ((N : ℝ) * B.unit) := h_val
          _ = greedyExecValue book.asks ((k : ℝ) * B.unit) := by rw [hN_mul]
      simp only [mul_zero, Finset.sum_const_zero, zero_sub, add_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [hval_eq, hsum_eq, OrderBook.clearingReward_pos B book hk_real_pos]

/-! ### 4. Figure 1 (`fig:id_price`, `Drawings/LOB.tex`) verification -/

/-- The ask stack of `figOneOrderBook` is sorted in nondecreasing price order
(`37 ≤ 45 ≤ 80 ≤ 200`). -/
theorem figOneOrderBook_isAskSorted : figOneOrderBook.IsAskSorted := by
  rw [OrderBook.isAskSorted_iff, figOneOrderBook_asks]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
    and_true]
  repeat' constructor <;> norm_num

/-- The bid stack of `figOneOrderBook` is sorted in nonincreasing price order
(`35 ≥ 32 ≥ 22 ≥ -20`). -/
theorem figOneOrderBook_isBidSorted : figOneOrderBook.IsBidSorted := by
  rw [OrderBook.isBidSorted_iff, figOneOrderBook_bids]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
    and_true]
  repeat' constructor <;> norm_num

/-- Buying `30` MWh against `figOneOrderBook` with zero fees (`ν = 0`) clears `22` MWh at `37` €/MWh
and `8` MWh at `45` €/MWh for a net reward of `-1174` € (`Drawings/LOB.tex`). -/
theorem figOneOrderBook_buy30_clearingReward (B : BatteryParams) (hnu : B.nu = 0) :
    figOneOrderBook.clearingReward B 30 = -1174 := by
  rw [OrderBook.clearingReward_pos B figOneOrderBook (by norm_num), figOneOrderBook_asks, hnu]
  simp only [greedyExecValue_cons, greedyExecValue_nil]
  norm_num

/-- Total ask volume in Figure 1 is `22 + 12 + 2 + 50 = 86` MWh (`Drawings/LOB.tex`). -/
theorem figOneOrderBook_totalAskQty : figOneOrderBook.totalAskQty = 86 := by
  rw [OrderBook.totalAskQty_apply, figOneOrderBook_asks]
  norm_num

/-- Total bid volume in Figure 1 is `17 + 97 + 12 + 42 = 168` MWh (`Drawings/LOB.tex`). -/
theorem figOneOrderBook_totalBidQty : figOneOrderBook.totalBidQty = 168 := by
  rw [OrderBook.totalBidQty_apply, figOneOrderBook_bids]
  norm_num

/-- Every ask and bid order volume in Figure 1 (`22, 12, 2, 50` and `17, 97, 12, 42` MWh) is an
integer multiple of the benchmark trading unit `stdBatteryParams.unit = 0.1` MWh
(`main.tex:474`, `Drawings/LOB.tex`). -/
theorem figOneOrderBook_isUnitGranular :
    figOneOrderBook.IsUnitGranular stdBatteryParams := by
  rw [OrderBook.isUnitGranular_iff, figOneOrderBook_asks, figOneOrderBook_bids]
  constructor
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨220, by simp [stdBatteryParams_unit]; norm_num⟩
    · exact ⟨120, by simp [stdBatteryParams_unit]; norm_num⟩
    · exact ⟨20, by simp [stdBatteryParams_unit]; norm_num⟩
    · exact ⟨500, by simp [stdBatteryParams_unit]; norm_num⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨170, by simp [stdBatteryParams_unit]; norm_num⟩
    · exact ⟨970, by simp [stdBatteryParams_unit]; norm_num⟩
    · exact ⟨120, by simp [stdBatteryParams_unit]; norm_num⟩
    · exact ⟨420, by simp [stdBatteryParams_unit]; norm_num⟩

/-- Updated order book at `T = 2` in Figure 1 (`Drawings/LOB.tex`) after matching the incoming
`30` MWh buy order against `22` MWh at `37` €/MWh and `8` MWh at `45` €/MWh, leaving `4` MWh at
`45` €/MWh at the top of the ask stack. -/
def figOneOrderBookUpdated : OrderBook where
  asks :=
    [ ⟨45, 4, by norm_num⟩
    , ⟨80, 2, by norm_num⟩
    , ⟨200, 50, by norm_num⟩ ]
  bids := figOneOrderBook.bids

@[simp]
theorem figOneOrderBookUpdated_asks :
    figOneOrderBookUpdated.asks =
      [ ⟨45, 4, by norm_num⟩
      , ⟨80, 2, by norm_num⟩
      , ⟨200, 50, by norm_num⟩ ] := by rfl

@[simp]
theorem figOneOrderBookUpdated_bids :
    figOneOrderBookUpdated.bids = figOneOrderBook.bids := by rfl

/-- The updated Figure 1 order book remains strictly uncrossed (`35 < 45`). -/
theorem figOneOrderBookUpdated_isUncrossed : figOneOrderBookUpdated.IsUncrossed := by
  rw [OrderBook.isUncrossed_iff]
  intro a ha b hb
  rw [figOneOrderBookUpdated_asks] at ha
  rw [figOneOrderBookUpdated_bids, figOneOrderBook_bids] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> norm_num

/-! ### 5. Reduced 1D DP Feasible Lot Actions & Value Function (`eq:intrinsic_dp`,
  `main.tex:381–390`) -/

/-- Set of feasible integer lot trades `k_t ∈ ℤ` at state `(s, f_t^0)` satisfying step-size
multiplicity `k_t ∈ κ ℤ`, power bounds `f_t^0 + k_t u ∈ [f̲, f̄]`, and storage energy bounds
`S(s, f_t^0 + k_t u) ∈ [0, s̄]` (`eq:intrinsic_dp`). -/
def feasibleLotActions (B : BatteryParams) (kappa : ℕ) (s f0_t : ℝ) : Set ℤ :=
  {k : ℤ | (∃ m : ℤ, k = (kappa : ℤ) * m) ∧
    f0_t + (k : ℝ) * B.unit ∈ Set.Icc B.fUnder B.fBar ∧
    stateTransition B s (f0_t + (k : ℝ) * B.unit) ∈ Set.Icc 0 B.sBar}

theorem feasibleLotActions_def (B : BatteryParams) (kappa : ℕ) (s f0_t : ℝ) :
    feasibleLotActions B kappa s f0_t =
      {k : ℤ | (∃ m : ℤ, k = (kappa : ℤ) * m) ∧
        f0_t + (k : ℝ) * B.unit ∈ Set.Icc B.fUnder B.fBar ∧
        stateTransition B s (f0_t + (k : ℝ) * B.unit) ∈ Set.Icc 0 B.sBar} := by rfl

/-- Exact characterization of `feasibleLotActions` as the intersection of the storage-limit
interval, the power-limit interval, and `κ ℤ` in `eq:intrinsic_dp` (`main.tex:385`). -/
theorem mem_feasibleLotActions_iff (B : BatteryParams) (kappa : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 B.sBar) (f0_t : ℝ) (k : ℤ) :
    k ∈ feasibleLotActions B kappa s f0_t ↔
      (k : ℝ) ∈ Set.Icc (-(B.etaNeg * s + f0_t) / B.unit)
        ((B.sBar - s) / (B.etaPos * B.unit) - f0_t / B.unit) ∧
      (k : ℝ) ∈ Set.Icc ((B.fUnder - f0_t) / B.unit) ((B.fBar - f0_t) / B.unit) ∧
      ∃ m : ℤ, k = (kappa : ℤ) * m := by
  rw [feasibleLotActions_def, Set.mem_ofPred_eq, stateTransition_lot_mem_Icc_iff B hs]
  have hu := B.unit_pos
  have hpow :
      f0_t + (k : ℝ) * B.unit ∈ Set.Icc B.fUnder B.fBar ↔
        (k : ℝ) ∈ Set.Icc ((B.fUnder - f0_t) / B.unit) ((B.fBar - f0_t) / B.unit) := by
    simp only [Set.mem_Icc, div_le_iff₀ hu, le_div_iff₀ hu]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpow, Set.mem_Icc, Set.mem_Icc]
  tauto

/-- Finite set of feasible integer lot trades `k_t ∈ ℤ` obtained by filtering the bounded integer
interval `[⌊(f̲ - f_t^0)/u⌋, ⌈(f̄ - f_t^0)/u⌉]`. -/
def feasibleLotFinset (B : BatteryParams) (kappa : ℕ) (s f0_t : ℝ) : Finset ℤ :=
  @Finset.filter ℤ (fun k : ℤ ↦ k ∈ feasibleLotActions B kappa s f0_t) (Classical.decPred _)
    (Finset.Icc ⌊(B.fUnder - f0_t) / B.unit⌋ ⌈(B.fBar - f0_t) / B.unit⌉)

theorem feasibleLotFinset_def (B : BatteryParams) (kappa : ℕ) (s f0_t : ℝ) :
    feasibleLotFinset B kappa s f0_t =
      @Finset.filter ℤ (fun k : ℤ ↦ k ∈ feasibleLotActions B kappa s f0_t) (Classical.decPred _)
        (Finset.Icc ⌊(B.fUnder - f0_t) / B.unit⌋ ⌈(B.fBar - f0_t) / B.unit⌉) := by rfl

/-- Membership in `feasibleLotFinset` coincides unconditionally with membership in
`feasibleLotActions`. -/
theorem mem_feasibleLotFinset_iff (B : BatteryParams) (kappa : ℕ) (s f0_t : ℝ) (k : ℤ) :
    k ∈ feasibleLotFinset B kappa s f0_t ↔ k ∈ feasibleLotActions B kappa s f0_t := by
  rw [feasibleLotFinset_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun hk ↦ ⟨?_, hk⟩⟩
  rw [feasibleLotActions_def, Set.mem_ofPred_eq, Set.mem_Icc] at hk
  obtain ⟨_, ⟨hlo, hhi⟩, _⟩ := hk
  have hu := B.unit_pos
  refine ⟨(Int.floor_mono ?_).trans (Int.floor_intCast k).le,
    (Int.ceil_intCast k).symm.trans_le (Int.ceil_mono ?_)⟩
  · rw [div_le_iff₀ hu]
    linarith
  · rw [le_div_iff₀ hu]
    linarith

/-- Zero lot trade (`k = 0`) is always feasible whenever the initial position `f0_t` and resulting
state `S(s, f0_t)` lie within their physical bounds. -/
theorem zero_mem_feasibleLotFinset {B : BatteryParams} (kappa : ℕ) {s f0_t : ℝ}
    (hf : f0_t ∈ Set.Icc B.fUnder B.fBar)
    (hnext : stateTransition B s f0_t ∈ Set.Icc 0 B.sBar) :
    (0 : ℤ) ∈ feasibleLotFinset B kappa s f0_t := by
  rw [mem_feasibleLotFinset_iff, feasibleLotActions_def, Set.mem_ofPred_eq]
  refine ⟨⟨0, by ring⟩, ?_, ?_⟩
  · simpa using hf
  · simpa using hnext

/-- Under valid physical position and passive transition, `feasibleLotFinset` is nonempty. -/
theorem feasibleLotFinset_nonempty {B : BatteryParams} (kappa : ℕ) {s f0_t : ℝ}
    (hf : f0_t ∈ Set.Icc B.fUnder B.fBar)
    (hnext : stateTransition B s f0_t ∈ Set.Icc 0 B.sBar) :
    (feasibleLotFinset B kappa s f0_t).Nonempty :=
  ⟨0, zero_mem_feasibleLotFinset kappa hf hnext⟩

/-- Auxiliary backward-induction recursion for the reduced 1D dynamic program (`eq:intrinsic_dp`),
indexed by remaining stages `rem`. -/
def reducedDPValueAux (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook) (f0 : Fin T → ℝ)
    (kappa : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | rem + 1, s =>
    if h : T - (rem + 1) < T then
      let t : Fin T := ⟨T - (rem + 1), h⟩
      let S := feasibleLotFinset B kappa s (f0 t)
      if hne : S.Nonempty then
        S.sup' hne fun k : ℤ ↦
          (books t).clearingReward B ((k : ℝ) * B.unit) +
            reducedDPValueAux B T books f0 kappa rem
              (stateTransition B s (f0 t + (k : ℝ) * B.unit))
      else 0
    else 0

@[simp]
theorem reducedDPValueAux_zero (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) (s : ℝ) :
    reducedDPValueAux B T books f0 kappa 0 s = 0 := by rfl

theorem reducedDPValueAux_succ (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) (rem : ℕ) (s : ℝ) :
    reducedDPValueAux B T books f0 kappa (rem + 1) s =
      if h : T - (rem + 1) < T then
        let t : Fin T := ⟨T - (rem + 1), h⟩
        let S := feasibleLotFinset B kappa s (f0 t)
        if hne : S.Nonempty then
          S.sup' hne fun k : ℤ ↦
            (books t).clearingReward B ((k : ℝ) * B.unit) +
              reducedDPValueAux B T books f0 kappa rem
                (stateTransition B s (f0 t + (k : ℝ) * B.unit))
        else 0
      else 0 := by rfl

/-- Value function `V_t(s)` of the reduced one-dimensional dynamic program (`eq:intrinsic_dp`,
`main.tex:381–390`) for stage `t : ℕ` (`0`-indexed, with terminal condition `V_t(s) = 0` for
`t ≥ T`). -/
def reducedDPValue (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook) (f0 : Fin T → ℝ)
    (kappa : ℕ) (t : ℕ) (s : ℝ) : ℝ :=
  reducedDPValueAux B T books f0 kappa (T - t) s

theorem reducedDPValue_def (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) (t : ℕ) (s : ℝ) :
    reducedDPValue B T books f0 kappa t s =
      reducedDPValueAux B T books f0 kappa (T - t) s := by rfl

/-- Terminal boundary condition `V_t(s) = 0` for `t ≥ T`. -/
@[simp]
theorem reducedDPValue_of_ge (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) {t : ℕ} (ht : T ≤ t) (s : ℝ) :
    reducedDPValue B T books f0 kappa t s = 0 := by
  rw [reducedDPValue_def, Nat.sub_eq_zero_of_le ht, reducedDPValueAux_zero]

/-- Bellman recursion for `reducedDPValue` at any active stage `t < T` (`eq:intrinsic_dp`). -/
theorem reducedDPValue_of_lt (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) {t : ℕ} (ht : t < T) (s : ℝ) :
    reducedDPValue B T books f0 kappa t s =
      let S := feasibleLotFinset B kappa s (f0 ⟨t, ht⟩)
      if hne : S.Nonempty then
        S.sup' hne fun k : ℤ ↦
          (books ⟨t, ht⟩).clearingReward B ((k : ℝ) * B.unit) +
            reducedDPValue B T books f0 kappa (t + 1)
              (stateTransition B s (f0 ⟨t, ht⟩ + (k : ℝ) * B.unit))
      else 0 := by
  have hsub1 : T - t = (T - (t + 1)) + 1 := by omega
  have hsub2 : T - ((T - (t + 1)) + 1) = t := by omega
  rw [reducedDPValue_def, hsub1, reducedDPValueAux_succ]
  split_ifs with h
  · have hfin : (⟨T - ((T - (t + 1)) + 1), h⟩ : Fin T) = ⟨t, ht⟩ := Fin.ext hsub2
    simp only [hfin, reducedDPValue_def]
  · omega

/-- Upper bound on `reducedDPValue` from a uniform upper bound over `feasibleLotActions`. -/
theorem reducedDPValue_le_of_forall (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) {t : ℕ} (ht : t < T) {s c : ℝ}
    (hne : (feasibleLotFinset B kappa s (f0 ⟨t, ht⟩)).Nonempty)
    (h : ∀ k ∈ feasibleLotActions B kappa s (f0 ⟨t, ht⟩),
      (books ⟨t, ht⟩).clearingReward B ((k : ℝ) * B.unit) +
        reducedDPValue B T books f0 kappa (t + 1)
          (stateTransition B s (f0 ⟨t, ht⟩ + (k : ℝ) * B.unit)) ≤ c) :
    reducedDPValue B T books f0 kappa t s ≤ c := by
  rw [reducedDPValue_of_lt B T books f0 kappa ht s]
  dsimp only
  split_ifs
  exact Finset.sup'_le hne _ fun k hk ↦
    h k ((mem_feasibleLotFinset_iff B kappa s (f0 ⟨t, ht⟩) k).mp hk)

/-- Any feasible lot action `k ∈ feasibleLotActions` achieves at most `reducedDPValue`. -/
theorem le_reducedDPValue_of_mem (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) {t : ℕ} (ht : t < T) {s : ℝ} {k : ℤ}
    (hk : k ∈ feasibleLotActions B kappa s (f0 ⟨t, ht⟩)) :
    (books ⟨t, ht⟩).clearingReward B ((k : ℝ) * B.unit) +
      reducedDPValue B T books f0 kappa (t + 1)
        (stateTransition B s (f0 ⟨t, ht⟩ + (k : ℝ) * B.unit)) ≤
      reducedDPValue B T books f0 kappa t s := by
  have hk_fin : k ∈ feasibleLotFinset B kappa s (f0 ⟨t, ht⟩) :=
    (mem_feasibleLotFinset_iff B kappa s (f0 ⟨t, ht⟩) k).mpr hk
  have hne : (feasibleLotFinset B kappa s (f0 ⟨t, ht⟩)).Nonempty := ⟨k, hk_fin⟩
  rw [reducedDPValue_of_lt B T books f0 kappa ht s]
  dsimp only
  split_ifs
  exact Finset.le_sup' (fun j : ℤ ↦
    (books ⟨t, ht⟩).clearingReward B ((j : ℝ) * B.unit) +
      reducedDPValue B T books f0 kappa (t + 1)
        (stateTransition B s (f0 ⟨t, ht⟩ + (j : ℝ) * B.unit))) hk_fin

/-- Whenever `feasibleLotFinset` is nonempty at stage `t < T`, `reducedDPValue` is attained by some
feasible lot action `k ∈ feasibleLotActions`. -/
theorem exists_mem_reducedDPValue_eq (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) {t : ℕ} (ht : t < T) {s : ℝ}
    (hne : (feasibleLotFinset B kappa s (f0 ⟨t, ht⟩)).Nonempty) :
    ∃ k ∈ feasibleLotActions B kappa s (f0 ⟨t, ht⟩),
      reducedDPValue B T books f0 kappa t s =
        (books ⟨t, ht⟩).clearingReward B ((k : ℝ) * B.unit) +
          reducedDPValue B T books f0 kappa (t + 1)
            (stateTransition B s (f0 ⟨t, ht⟩ + (k : ℝ) * B.unit)) := by
  rw [reducedDPValue_of_lt B T books f0 kappa ht s]
  dsimp only
  split_ifs
  obtain ⟨k, hk_fin, hk_eq⟩ := Finset.exists_mem_eq_sup' hne fun j : ℤ ↦
    (books ⟨t, ht⟩).clearingReward B ((j : ℝ) * B.unit) +
      reducedDPValue B T books f0 kappa (t + 1)
        (stateTransition B s (f0 ⟨t, ht⟩ + (j : ℝ) * B.unit))
  exact ⟨k, (mem_feasibleLotFinset_iff B kappa s (f0 ⟨t, ht⟩) k).mp hk_fin, hk_eq⟩

end Papers.arxiv_2504_06932
