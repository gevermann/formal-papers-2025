module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Forsyth, Yuying Li, "Risk Measures
   for DC Pension Plan Decumulation", arXiv:2502.16364 (v1), https://arxiv.org/abs/2502.16364.
   Original paper copyright (c) 2025 the author(s) (with CRSP data-index notice copyright (c) 2024
   Center for Research in Security), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16364.RiskFormulations

/-!
# Admissibility Bounds, Control Stability, and Trajectory Measurability

This module establishes pointwise admissibility bounds, closure properties, nonemptiness, and
Borel measurability for full-horizon and tail feedback controls in the two-fund Kou
jump-diffusion decumulation market of Peter A. Forsyth and Yuying Li, *Risk Measures for DC
Pension Plan Decumulation* (`arXiv:2502.16364v1`), under standard Lean axioms:

1. **Admissibility bounds**: pointwise withdrawal bounds in `[qMin, qMax]`, stock-allocation
   bounds in `[0, 1]`, and terminal liquidation zeros at `t_M` for both full-horizon and tail
   admissible controls.
2. **Admissibility closure and nonemptiness**: admissibility of `bengenControl`, nonemptiness of
   `admissibleControls` and `admissibleTailControls`, and preservation under tail restriction
   (`toTail`) and prefix-tail splicing (`replaceTail`).
3. **Borel measurability**: Borel measurability of `preHoldings`, `terminalWealth`, and
   `totalWithdrawals`, together with joint and fixed-state Borel measurability of
   `tailPreHoldings`, `tailTerminalWealth`, and `tailTotalWithdrawals`.

## Main declarations

* `Papers.arxiv_2502_16364.TwoFundMarket.withdraw_mem_Icc_of_lt`,
  `Papers.arxiv_2502_16364.TwoFundMarket.withdraw_last_eq_zero`,
  `Papers.arxiv_2502_16364.TwoFundMarket.stockFrac_mem_Icc`,
  `Papers.arxiv_2502_16364.TwoFundMarket.stockFrac_last_eq_zero`
* `Papers.arxiv_2502_16364.TwoFundMarket.tailWithdraw_mem_Icc_of_lt`,
  `Papers.arxiv_2502_16364.TwoFundMarket.tailWithdraw_last_eq_zero`,
  `Papers.arxiv_2502_16364.TwoFundMarket.tailStockFrac_mem_Icc`,
  `Papers.arxiv_2502_16364.TwoFundMarket.tailStockFrac_last_eq_zero`
* `Papers.arxiv_2502_16364.bengenControl_mem_admissibleControls`,
  `Papers.arxiv_2502_16364.TwoFundMarket.admissibleControls_nonempty`,
  `Papers.arxiv_2502_16364.TwoFundMarket.toTail_mem_admissibleTailControls`,
  `Papers.arxiv_2502_16364.TwoFundMarket.admissibleTailControls_nonempty`,
  `Papers.arxiv_2502_16364.TwoFundMarket.replaceTail_mem_admissibleControls`
* `Papers.arxiv_2502_16364.TwoFundMarket.measurable_preHoldings`,
  `Papers.arxiv_2502_16364.TwoFundMarket.measurable_terminalWealth`,
  `Papers.arxiv_2502_16364.TwoFundMarket.measurable_totalWithdrawals`,
  `Papers.arxiv_2502_16364.TwoFundMarket.measurable_uncurry_tailPreHoldings`,
  `Papers.arxiv_2502_16364.TwoFundMarket.measurable_tailPreHoldings`,
  `Papers.arxiv_2502_16364.TwoFundMarket.measurable_uncurry_tailTerminalWealth`,
  `Papers.arxiv_2502_16364.TwoFundMarket.measurable_tailTerminalWealth`,
  `Papers.arxiv_2502_16364.TwoFundMarket.measurable_uncurry_tailTotalWithdrawals`,
  `Papers.arxiv_2502_16364.TwoFundMarket.measurable_tailTotalWithdrawals`

## Source correspondence

* `paper.tex` (`arXiv:2502.16364v1`):
  Section 2.1, Section 4.4, and Section 5.8 (Bengen rule).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_16364

/-! ### Admissibility and measurability -/

private theorem admissibleWithdrawalSet_subset_Icc
    {m : TwoFundMarket} {wMinus : ℝ} {i : Fin (m.steps + 1)} (hi : i.val < m.steps) :
    m.admissibleWithdrawalSet wMinus i ⊆ Set.Icc m.qMin m.qMax := by
  intro q hq
  rw [m.mem_admissibleWithdrawalSet_iff] at hq
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ne_of_lt hi h)] at hq
  split_ifs at hq with hmax
  · exact hq
  · exact ⟨hq.1, hq.2.trans (max_le m.qMin_le_qMax (le_of_not_ge hmax))⟩

private theorem admissibleAllocationSet_subset_Icc
    (m : TwoFundMarket) (wPlus : ℝ) (i : Fin (m.steps + 1)) :
    m.admissibleAllocationSet wPlus i ⊆ Set.Icc 0 1 := by
  intro p hp
  rw [m.mem_admissibleAllocationSet_iff] at hp
  split_ifs at hp
  · subst hp; exact ⟨le_rfl, zero_le_one⟩
  · exact hp
  · subst hp; exact ⟨le_rfl, zero_le_one⟩

/-- Any admissible full-horizon control withdraws within `[qMin, qMax]` at every pre-terminal
rebalancing date `i < m.steps`. -/
theorem TwoFundMarket.withdraw_mem_Icc_of_lt
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    {i : Fin (m.steps + 1)} (hi : i.val < m.steps) (x : ℝ × ℝ) :
    P.withdraw i x ∈ Set.Icc m.qMin m.qMax := by
  have hval := (m.mem_admissibleValueSet_iff _ _ _ _).mp
    (((m.mem_admissibleControls_iff P).mp hP).2 i x)
  exact admissibleWithdrawalSet_subset_Icc hi hval.1

/-- Any admissible full-horizon control makes zero withdrawal at terminal liquidation `t_M`. -/
theorem TwoFundMarket.withdraw_last_eq_zero
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x : ℝ × ℝ) :
    P.withdraw (Fin.last m.steps) x = 0 := by
  have hval := (m.mem_admissibleValueSet_iff _ _ _ _).mp
    (((m.mem_admissibleControls_iff P).mp hP).2 (Fin.last m.steps) x)
  have h := hval.1
  rw [m.mem_admissibleWithdrawalSet_iff] at h
  simpa using h

/-- Any admissible full-horizon control chooses stock fraction in `[0, 1]` at every step and
state. -/
theorem TwoFundMarket.stockFrac_mem_Icc
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (i : Fin (m.steps + 1)) (x : ℝ × ℝ) :
    P.stockFrac i x ∈ Set.Icc 0 1 := by
  have hval := (m.mem_admissibleValueSet_iff _ _ _ _).mp
    (((m.mem_admissibleControls_iff P).mp hP).2 i x)
  exact admissibleAllocationSet_subset_Icc m _ i hval.2

/-- Any admissible full-horizon control sets stock fraction to zero at terminal liquidation
`t_M`. -/
theorem TwoFundMarket.stockFrac_last_eq_zero
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x : ℝ × ℝ) :
    P.stockFrac (Fin.last m.steps) x = 0 := by
  have hval := (m.mem_admissibleValueSet_iff _ _ _ _).mp
    (((m.mem_admissibleControls_iff P).mp hP).2 (Fin.last m.steps) x)
  have h := hval.2
  rw [m.mem_admissibleAllocationSet_iff] at h
  simpa using h

/-- Any admissible tail control withdraws within `[qMin, qMax]` at every pre-terminal remaining
step `k < m.steps - n`. -/
theorem TwoFundMarket.tailWithdraw_mem_Icc_of_lt
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) {k : Fin (m.steps - n + 1)}
    (hk : k.val < m.steps - n) (x : ℝ × ℝ) :
    Pn.withdraw k x ∈ Set.Icc m.qMin m.qMax := by
  have hlt : (tailStepIndex hn k).val < m.steps := by simp; omega
  have hval := (m.mem_admissibleValueSet_iff _ _ _ _).mp
    (((m.mem_admissibleTailControls_iff hn Pn).mp hPn).2 k x)
  exact admissibleWithdrawalSet_subset_Icc hlt hval.1

/-- Any admissible tail control makes zero withdrawal at terminal liquidation `t_M`. -/
theorem TwoFundMarket.tailWithdraw_last_eq_zero
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) (x : ℝ × ℝ) :
    Pn.withdraw (Fin.last (m.steps - n)) x = 0 := by
  have hval := (m.mem_admissibleValueSet_iff _ _ _ _).mp
    (((m.mem_admissibleTailControls_iff hn Pn).mp hPn).2 (Fin.last (m.steps - n)) x)
  have h := hval.1
  rw [m.mem_admissibleWithdrawalSet_iff] at h
  have heq : n + (m.steps - n) = m.steps := by omega
  simp only [tailStepIndex_val, Fin.val_last, heq, ↓reduceIte] at h
  exact h

/-- Any admissible tail control chooses stock fraction in `[0, 1]` at every remaining step and
state. -/
theorem TwoFundMarket.tailStockFrac_mem_Icc
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) (k : Fin (m.steps - n + 1)) (x : ℝ × ℝ) :
    Pn.stockFrac k x ∈ Set.Icc 0 1 := by
  have hval := (m.mem_admissibleValueSet_iff _ _ _ _).mp
    (((m.mem_admissibleTailControls_iff hn Pn).mp hPn).2 k x)
  exact admissibleAllocationSet_subset_Icc m _ _ hval.2

/-- Any admissible tail control sets stock fraction to zero at terminal liquidation `t_M`. -/
theorem TwoFundMarket.tailStockFrac_last_eq_zero
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) (x : ℝ × ℝ) :
    Pn.stockFrac (Fin.last (m.steps - n)) x = 0 := by
  have hval := (m.mem_admissibleValueSet_iff _ _ _ _).mp
    (((m.mem_admissibleTailControls_iff hn Pn).mp hPn).2 (Fin.last (m.steps - n)) x)
  have h := hval.2
  rw [m.mem_admissibleAllocationSet_iff] at h
  have heq : n + (m.steps - n) = m.steps := by omega
  simp only [tailStepIndex_val, Fin.val_last, heq, ↓reduceIte] at h
  exact h

private theorem measurable_portfolioWealth : Measurable portfolioWealth := by
  rw [portfolioWealth_def]; fun_prop

/-- The Bengen constant-withdrawal rule `bengenControl m qBengen` belongs to
`m.admissibleControls` for every target withdrawal rate `qBengen : ℝ`. -/
theorem bengenControl_mem_admissibleControls (m : TwoFundMarket) (qBengen : ℝ) :
    bengenControl m qBengen ∈ m.admissibleControls := by
  rw [m.mem_admissibleControls_iff]
  have hmeas_w : ∀ i : Fin (m.steps + 1), Measurable ((bengenControl m qBengen).withdraw i) := by
    intro i
    have hfun : (bengenControl m qBengen).withdraw i = fun x : ℝ × ℝ ↦
        if i.val = m.steps then 0
        else min (max m.qMin qBengen)
          (if m.qMax ≤ portfolioWealth x then m.qMax else max m.qMin (portfolioWealth x)) :=
      funext (bengenControl_withdraw m qBengen i)
    rw [hfun]
    by_cases hi : i.val = m.steps
    · simp [hi, measurable_const]
    · simp only [hi, ↓reduceIte]
      exact measurable_const.min
        (Measurable.ite (measurableSet_Ici.preimage measurable_portfolioWealth)
          measurable_const (measurable_const.max measurable_portfolioWealth))
  have hmeas_p : ∀ i : Fin (m.steps + 1), Measurable ((bengenControl m qBengen).stockFrac i) := by
    intro i
    have hfun : (bengenControl m qBengen).stockFrac i = fun x : ℝ × ℝ ↦
        if i.val = m.steps then 0
        else if 0 < portfolioWealth x - (bengenControl m qBengen).withdraw i x then (1 : ℝ) / 2
        else 0 :=
      funext (bengenControl_stockFrac m qBengen i)
    rw [hfun]
    by_cases hi : i.val = m.steps
    · simp [hi, measurable_const]
    · simp only [hi, ↓reduceIte]
      exact Measurable.ite
        (measurableSet_Ioi.preimage (measurable_portfolioWealth.sub (hmeas_w i)))
        measurable_const measurable_const
  refine ⟨fun i ↦ ⟨hmeas_w i, hmeas_p i⟩, fun i x ↦ ?_⟩
  rw [m.mem_admissibleValueSet_iff, m.mem_admissibleWithdrawalSet_iff,
    m.mem_admissibleAllocationSet_iff, postWithdrawalWealth_apply]
  by_cases hi : i.val = m.steps
  · simp [hi]
  · simp only [bengenControl_withdraw, bengenControl_stockFrac, hi, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · split_ifs with hmax
      · exact ⟨le_min (le_max_left _ _) m.qMin_le_qMax, min_le_right _ _⟩
      · exact ⟨le_min (le_max_left _ _) (le_max_left _ _), min_le_right _ _⟩
    · split_ifs <;> norm_num

/-- Every `TwoFundMarket` admits at least one admissible feedback control. -/
theorem TwoFundMarket.admissibleControls_nonempty (m : TwoFundMarket) :
    m.admissibleControls.Nonempty :=
  ⟨bengenControl m m.qMin, bengenControl_mem_admissibleControls m m.qMin⟩

/-- Restricting an admissible full-horizon control `P` to `[t_n, ..., t_M]` yields an admissible
tail control in `m.admissibleTailControls hn`. -/
theorem TwoFundMarket.toTail_mem_admissibleTailControls
    {m : TwoFundMarket} {n : ℕ} (hn : n ≤ m.steps) {P : FeedbackControl m.steps}
    (hP : P ∈ m.admissibleControls) :
    P.toTail hn ∈ m.admissibleTailControls hn := by
  rw [m.mem_admissibleControls_iff] at hP
  rw [m.mem_admissibleTailControls_iff]
  refine ⟨fun k ↦ ?_, fun k x ↦ ?_⟩
  · have hw : (P.toTail hn).withdraw k = P.withdraw (tailStepIndex hn k) :=
      funext (FeedbackControl.toTail_withdraw hn P k)
    have hp : (P.toTail hn).stockFrac k = P.stockFrac (tailStepIndex hn k) :=
      funext (FeedbackControl.toTail_stockFrac hn P k)
    rw [hw, hp]
    exact hP.1 (tailStepIndex hn k)
  · simpa [postWithdrawalWealth_apply] using hP.2 (tailStepIndex hn k) x

/-- Every `TwoFundMarket` admits at least one admissible tail control at any step
`n ≤ m.steps`. -/
theorem TwoFundMarket.admissibleTailControls_nonempty
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) :
    (m.admissibleTailControls hn).Nonempty :=
  let ⟨P, hP⟩ := m.admissibleControls_nonempty
  ⟨P.toTail hn, m.toTail_mem_admissibleTailControls hn hP⟩

/-- Splicing an admissible full-horizon prefix control `P` with an admissible tail control `Pn`
from step `n` onward produces an admissible full-horizon control. -/
theorem TwoFundMarket.replaceTail_mem_admissibleControls
    {m : TwoFundMarket} {n : ℕ} (hn : n ≤ m.steps) {P : FeedbackControl m.steps}
    {Pn : TailControl m.steps n} (hP : P ∈ m.admissibleControls)
    (hPn : Pn ∈ m.admissibleTailControls hn) :
    P.replaceTail hn Pn ∈ m.admissibleControls := by
  rw [m.mem_admissibleControls_iff] at hP ⊢
  rw [m.mem_admissibleTailControls_iff] at hPn
  refine ⟨fun i ↦ ?_, fun i x ↦ ?_⟩
  · by_cases h : n ≤ i.val
    · let k : Fin (m.steps - n + 1) := ⟨i.val - n, by omega⟩
      have hi : i = tailStepIndex hn k := by ext; simp [k]; omega
      have hw : (P.replaceTail hn Pn).withdraw i = Pn.withdraw k := by
        ext x; rw [hi, FeedbackControl.replaceTail_withdraw_tailStepIndex]
      have hp : (P.replaceTail hn Pn).stockFrac i = Pn.stockFrac k := by
        ext x; rw [hi, FeedbackControl.replaceTail_stockFrac_tailStepIndex]
      rw [hw, hp]; exact hPn.1 k
    · have hlt : i.val < n := lt_of_not_ge h
      have hw : (P.replaceTail hn Pn).withdraw i = P.withdraw i :=
        funext (FeedbackControl.replaceTail_withdraw_of_lt hn P Pn hlt)
      have hp : (P.replaceTail hn Pn).stockFrac i = P.stockFrac i :=
        funext (FeedbackControl.replaceTail_stockFrac_of_lt hn P Pn hlt)
      rw [hw, hp]; exact hP.1 i
  · by_cases h : n ≤ i.val
    · let k : Fin (m.steps - n + 1) := ⟨i.val - n, by omega⟩
      have hi : i = tailStepIndex hn k := by ext; simp [k]; omega
      rw [hi]; simpa [postWithdrawalWealth_apply] using hPn.2 k x
    · have hlt : i.val < n := lt_of_not_ge h
      simpa [postWithdrawalWealth_apply,
        FeedbackControl.replaceTail_withdraw_of_lt hn P Pn hlt x,
        FeedbackControl.replaceTail_stockFrac_of_lt hn P Pn hlt x] using hP.2 i x

private theorem measurable_evolveHoldings (m : TwoFundMarket) :
    Measurable (fun p : (ℝ × ℝ) × StepShock ↦ m.evolveHoldings p.1 p.2) := by
  have hspread : Measurable (fun p : (ℝ × ℝ) × StepShock ↦
      if p.1.2 < 0 then m.borrowingSpread else 0) :=
    Measurable.ite (measurableSet_Iio.preimage (measurable_snd.comp measurable_fst))
      measurable_const measurable_const
  have hfun : (fun p : (ℝ × ℝ) × StepShock ↦ m.evolveHoldings p.1 p.2) = fun p ↦
      (p.1.1 * Real.exp
          ((m.stock.drift - (m.stock.jumpIntensity : ℝ) * m.stock.jumpMeanExcess -
              m.stock.volatility ^ 2 / 2) * m.dt +
            m.stock.volatility * (Real.sqrt m.dt * p.2.1.1) + p.2.2.1),
        p.1.2 * Real.exp
          ((m.bond.drift - (m.bond.jumpIntensity : ℝ) * m.bond.jumpMeanExcess +
              (if p.1.2 < 0 then m.borrowingSpread else 0) -
              m.bond.volatility ^ 2 / 2) * m.dt +
            m.bond.volatility * (Real.sqrt m.dt *
              (m.correlation * p.2.1.1 + Real.sqrt (1 - m.correlation ^ 2) * p.2.1.2)) +
            p.2.2.2)) := by
    funext p
    simp [TwoFundMarket.evolveHoldings_apply, TwoFundMarket.stockStepMultiplier_apply,
      TwoFundMarket.bondStepMultiplier_apply, TwoFundMarket.stockWienerInc_apply,
      TwoFundMarket.bondWienerInc_apply]
  rw [hfun]
  refine Measurable.prodMk (by fun_prop) ?_
  refine (measurable_snd.comp measurable_fst).mul (Real.measurable_exp.comp ?_)
  refine ((((measurable_const.add hspread).sub measurable_const).mul measurable_const).add
    (by fun_prop)).add (measurable_snd.comp (measurable_snd.comp measurable_snd))

private theorem measurable_rebalanceHoldings
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (i : Fin (m.steps + 1)) :
    Measurable (rebalanceHoldings P i) := by
  have hm := ((m.mem_admissibleControls_iff P).mp hP).1 i
  have hwPlus : Measurable (postWithdrawalWealth P i) := by
    rw [postWithdrawalWealth_def]; exact measurable_portfolioWealth.sub hm.1
  rw [rebalanceHoldings_def]
  exact (hm.2.mul hwPlus).prodMk ((measurable_const.sub hm.2).mul hwPlus)

/-- Pre-withdrawal holdings `m.preHoldings P x₀ i` are Borel measurable at every date `i` for
any admissible control `P`. -/
theorem TwoFundMarket.measurable_preHoldings
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (i : Fin (m.steps + 1)) :
    Measurable (m.preHoldings P x₀ i) := by
  induction i using Fin.induction with
  | zero =>
      have h0 : m.preHoldings P x₀ 0 = fun _ ↦ x₀ := funext (m.preHoldings_zero P x₀)
      rw [h0]; exact measurable_const
  | succ j ih =>
      have hs : m.preHoldings P x₀ j.succ = fun ω ↦
          m.evolveHoldings
            (rebalanceHoldings P j.castSucc (m.preHoldings P x₀ j.castSucc ω)) (ω j) :=
        funext (m.preHoldings_succ P x₀ j)
      rw [hs]
      exact (measurable_evolveHoldings m).comp
        (((measurable_rebalanceHoldings hP j.castSucc).comp ih).prodMk (measurable_pi_apply j))

/-- Terminal wealth `m.terminalWealth P x₀` is Borel measurable for any admissible control
`P`. -/
theorem TwoFundMarket.measurable_terminalWealth
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) :
    Measurable (m.terminalWealth P x₀) := by
  have hm := ((m.mem_admissibleControls_iff P).mp hP).1 (Fin.last m.steps)
  have hpre := m.measurable_preHoldings hP x₀ (Fin.last m.steps)
  have hfun : m.terminalWealth P x₀ = fun ω ↦
      portfolioWealth (m.preHoldings P x₀ (Fin.last m.steps) ω) -
        P.withdraw (Fin.last m.steps) (m.preHoldings P x₀ (Fin.last m.steps) ω) := by
    funext ω; simp
  rw [hfun]
  exact (measurable_portfolioWealth.comp hpre).sub (hm.1.comp hpre)

/-- Cumulative withdrawals `m.totalWithdrawals P x₀` are Borel measurable for any admissible
control `P`. -/
theorem TwoFundMarket.measurable_totalWithdrawals
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) :
    Measurable (m.totalWithdrawals P x₀) := by
  rw [m.totalWithdrawals_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (((m.mem_admissibleControls_iff P).mp hP).1 i).1.comp (m.measurable_preHoldings hP x₀ i)

/-- Tail pre-withdrawal holdings `(x_n, ω) ↦ m.tailPreHoldings n Pn x_n k ω` are jointly Borel
measurable in `(x_n, ω)` for any admissible tail control `Pn`. -/
theorem TwoFundMarket.measurable_uncurry_tailPreHoldings
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) (k : Fin (m.steps - n + 1)) :
    Measurable
      (fun p : (ℝ × ℝ) × (Fin (m.steps - n) → StepShock) ↦
        m.tailPreHoldings n Pn p.1 k p.2) := by
  induction k using Fin.induction with
  | zero =>
      have h0 : (fun p : (ℝ × ℝ) × (Fin (m.steps - n) → StepShock) ↦
          m.tailPreHoldings n Pn p.1 0 p.2) = Prod.fst :=
        funext fun p ↦ m.tailPreHoldings_zero n Pn p.1 p.2
      rw [h0]; exact measurable_fst
  | succ j ih =>
      have hm := ((m.mem_admissibleTailControls_iff hn Pn).mp hPn).1 j.castSucc
      let reb : ℝ × ℝ → ℝ × ℝ := fun x ↦
        (Pn.stockFrac j.castSucc x * (portfolioWealth x - Pn.withdraw j.castSucc x),
          (1 - Pn.stockFrac j.castSucc x) * (portfolioWealth x - Pn.withdraw j.castSucc x))
      have hwPlus : Measurable (fun x : ℝ × ℝ ↦ portfolioWealth x - Pn.withdraw j.castSucc x) :=
        measurable_portfolioWealth.sub hm.1
      have hreb : Measurable reb :=
        (hm.2.mul hwPlus).prodMk ((measurable_const.sub hm.2).mul hwPlus)
      have hs : (fun p : (ℝ × ℝ) × (Fin (m.steps - n) → StepShock) ↦
          m.tailPreHoldings n Pn p.1 j.succ p.2) = fun p ↦
          m.evolveHoldings (reb (m.tailPreHoldings n Pn p.1 j.castSucc p.2)) (p.2 j) :=
        funext fun p ↦ m.tailPreHoldings_succ n Pn p.1 j p.2
      rw [hs]
      exact (measurable_evolveHoldings m).comp
        ((hreb.comp ih).prodMk ((measurable_pi_apply j).comp measurable_snd))

/-- Tail pre-withdrawal holdings `m.tailPreHoldings n Pn x_n k` are Borel measurable for any
admissible tail control `Pn`. -/
theorem TwoFundMarket.measurable_tailPreHoldings
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) (x_n : ℝ × ℝ) (k : Fin (m.steps - n + 1)) :
    Measurable (m.tailPreHoldings n Pn x_n k) :=
  (m.measurable_uncurry_tailPreHoldings hPn k).comp (measurable_const.prodMk measurable_id)

/-- Tail terminal wealth `(x_n, ω) ↦ m.tailTerminalWealth n Pn x_n ω` is jointly Borel
measurable for any admissible tail control `Pn`. -/
theorem TwoFundMarket.measurable_uncurry_tailTerminalWealth
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) :
    Measurable
      (fun p : (ℝ × ℝ) × (Fin (m.steps - n) → StepShock) ↦
        m.tailTerminalWealth n Pn p.1 p.2) := by
  have hm := ((m.mem_admissibleTailControls_iff hn Pn).mp hPn).1 (Fin.last (m.steps - n))
  have hpre := m.measurable_uncurry_tailPreHoldings hPn (Fin.last (m.steps - n))
  have hfun : (fun p : (ℝ × ℝ) × (Fin (m.steps - n) → StepShock) ↦
      m.tailTerminalWealth n Pn p.1 p.2) = fun p ↦
      portfolioWealth (m.tailPreHoldings n Pn p.1 (Fin.last (m.steps - n)) p.2) -
        Pn.withdraw (Fin.last (m.steps - n))
          (m.tailPreHoldings n Pn p.1 (Fin.last (m.steps - n)) p.2) :=
    funext fun p ↦ m.tailTerminalWealth_apply n Pn p.1 p.2
  rw [hfun]
  exact (measurable_portfolioWealth.comp hpre).sub (hm.1.comp hpre)

/-- Tail terminal wealth `m.tailTerminalWealth n Pn x_n` is Borel measurable for any admissible
tail control `Pn`. -/
theorem TwoFundMarket.measurable_tailTerminalWealth
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) (x_n : ℝ × ℝ) :
    Measurable (m.tailTerminalWealth n Pn x_n) :=
  (m.measurable_uncurry_tailTerminalWealth hPn).comp (measurable_const.prodMk measurable_id)

/-- Tail cumulative withdrawals `(x_n, ω) ↦ m.tailTotalWithdrawals n Pn x_n ω` are jointly
Borel measurable for any admissible tail control `Pn`. -/
theorem TwoFundMarket.measurable_uncurry_tailTotalWithdrawals
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) :
    Measurable
      (fun p : (ℝ × ℝ) × (Fin (m.steps - n) → StepShock) ↦
        m.tailTotalWithdrawals n Pn p.1 p.2) := by
  have hfun : (fun p : (ℝ × ℝ) × (Fin (m.steps - n) → StepShock) ↦
      m.tailTotalWithdrawals n Pn p.1 p.2) = fun p ↦
      ∑ k : Fin (m.steps - n + 1), Pn.withdraw k (m.tailPreHoldings n Pn p.1 k p.2) :=
    funext fun p ↦ m.tailTotalWithdrawals_apply n Pn p.1 p.2
  rw [hfun]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (((m.mem_admissibleTailControls_iff hn Pn).mp hPn).1 k).1.comp
      (m.measurable_uncurry_tailPreHoldings hPn k)

/-- Tail cumulative withdrawals `m.tailTotalWithdrawals n Pn x_n` are Borel measurable for any
admissible tail control `Pn`. -/
theorem TwoFundMarket.measurable_tailTotalWithdrawals
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) (x_n : ℝ × ℝ) :
    Measurable (m.tailTotalWithdrawals n Pn x_n) :=
  (m.measurable_uncurry_tailTotalWithdrawals hPn).comp (measurable_const.prodMk measurable_id)

end Papers.arxiv_2502_16364
