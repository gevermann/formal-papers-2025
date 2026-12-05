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

public import Papers.arxiv_2502_16364.Integrability

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Subgame Time Consistency of Linear Shortfall Pareto Control

This module establishes the prefix-tail Fubini tower decomposition and subgame time-consistency
theorems for the `EW-LS` scalarized Pareto control problem of Peter A. Forsyth and Yuying Li,
*Risk Measures for DC Pension Plan Decumulation* (`arXiv:2502.16364v1`),
under standard Lean axioms:

1. **Prefix-tail trajectory alignment**: invariance of pre-withdrawal holdings before `t_n` under
   tail replacement (`preHoldings_replaceTail_of_le`), prefix measurability of early states
   (`preHoldings_eq_of_prefix_eq`), and alignment of spliced controls with `tailPreHoldings`,
   `tailTerminalWealth`, and `prefixWithdrawals + tailTotalWithdrawals`.
2. **Fubini tower decomposition**: splitting `trajectoryMeasure` via `MeasurableEquiv` into
   independent prefix and tail product laws to obtain
   `integrable_prefixWithdrawals_add_ewLsTailObjective`, `ewLsObjective_replaceTail_eq`,
   `ewLsObjective_eq_integral_toTail`, and the `n = 0` equivalences `ewLsTailObjective_zero` and
   `solvesEwLsTail_zero_iff`.
3. **Time consistency and Bellman optimality**: `ewLsObjective_le_replaceTail`, optimality of
   spliced tail solutions (`solvesEwLs_replaceTail_of_solvesEwLsTail`), and almost-sure subgame
   optimality (`ewLs_subgame_optimality_ae`,
   `ewLs_subgame_optimality_of_solvesEwLs_and_toTail`).

## Main declarations

* `Papers.arxiv_2502_16364.TwoFundMarket.prefixWithdrawals`
* `Papers.arxiv_2502_16364.TwoFundMarket.preHoldings_replaceTail_of_le`,
  `Papers.arxiv_2502_16364.TwoFundMarket.preHoldings_eq_of_prefix_eq`,
  `Papers.arxiv_2502_16364.TwoFundMarket.preHoldings_replaceTail_tailStepIndex`,
  `Papers.arxiv_2502_16364.TwoFundMarket.terminalWealth_replaceTail_eq`,
  `Papers.arxiv_2502_16364.TwoFundMarket.totalWithdrawals_replaceTail_eq`
* `Papers.arxiv_2502_16364.TwoFundMarket.integrable_prefixWithdrawals_add_ewLsTailObjective`,
  `Papers.arxiv_2502_16364.TwoFundMarket.ewLsObjective_replaceTail_eq`,
  `Papers.arxiv_2502_16364.TwoFundMarket.ewLsObjective_eq_integral_toTail`,
  `Papers.arxiv_2502_16364.TwoFundMarket.ewLsTailObjective_zero`,
  `Papers.arxiv_2502_16364.TwoFundMarket.solvesEwLsTail_zero_iff`
* `Papers.arxiv_2502_16364.TwoFundMarket.ewLsObjective_le_replaceTail`,
  `Papers.arxiv_2502_16364.TwoFundMarket.solvesEwLs_replaceTail_of_solvesEwLsTail`,
  `Papers.arxiv_2502_16364.TwoFundMarket.ewLs_subgame_optimality_ae`,
  `Papers.arxiv_2502_16364.TwoFundMarket.ewLs_subgame_optimality_of_solvesEwLs_and_toTail`

## Source correspondence

* `paper.tex` (`arXiv:2502.16364v1`):
  subgame `EW-LS_{t_n}` time-consistency equivalence.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_16364

/-! ### Prefix-tail trajectory alignment -/

/-- Cumulative real withdrawals `\sum_{i=0}^{n-1} \mathfrak{q}_i` over the prefix `[t_0, t_n)`. -/
noncomputable def TwoFundMarket.prefixWithdrawals
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (P : FeedbackControl m.steps)
    (x₀ : ℝ × ℝ) (ω : Fin m.steps → StepShock) : ℝ :=
  ∑ j : Fin n, P.withdraw ⟨j.val, by omega⟩ (m.preHoldings P x₀ ⟨j.val, by omega⟩ ω)

theorem TwoFundMarket.prefixWithdrawals_def
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (P : FeedbackControl m.steps)
    (x₀ : ℝ × ℝ) :
    m.prefixWithdrawals hn P x₀ = fun ω ↦
      ∑ j : Fin n, P.withdraw ⟨j.val, by omega⟩ (m.preHoldings P x₀ ⟨j.val, by omega⟩ ω) := by
  rfl

@[simp, grind =] theorem TwoFundMarket.prefixWithdrawals_apply
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (P : FeedbackControl m.steps)
    (x₀ : ℝ × ℝ) (ω : Fin m.steps → StepShock) :
    m.prefixWithdrawals hn P x₀ ω =
      ∑ j : Fin n, P.withdraw ⟨j.val, by omega⟩ (m.preHoldings P x₀ ⟨j.val, by omega⟩ ω) := by
  rfl

@[simp] theorem FeedbackControl.toTail_replaceTail
    {M n : ℕ} (hn : n ≤ M) (P : FeedbackControl M) (Pn : TailControl M n) :
    (P.replaceTail hn Pn).toTail hn = Pn := by
  ext k x
  · rw [FeedbackControl.toTail_withdraw,
      FeedbackControl.replaceTail_withdraw_tailStepIndex]
  · rw [FeedbackControl.toTail_stockFrac,
      FeedbackControl.replaceTail_stockFrac_tailStepIndex]

/-- Pre-withdrawal holdings up to date `t_i` (`i ≤ n`) are unchanged when replacing the tail
control from `t_n` onward. -/
theorem TwoFundMarket.preHoldings_replaceTail_of_le
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (P : FeedbackControl m.steps)
    (Pn : TailControl m.steps n) (x₀ : ℝ × ℝ) {i : Fin (m.steps + 1)} (hi : i.val ≤ n)
    (ω : Fin m.steps → StepShock) :
    m.preHoldings (P.replaceTail hn Pn) x₀ i ω = m.preHoldings P x₀ i ω := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
      have hj : j.castSucc.val < n := by
        simp only [Fin.val_castSucc]
        rw [Fin.val_succ] at hi
        omega
      have hle : j.castSucc.val ≤ n := hj.le
      rw [m.preHoldings_succ, m.preHoldings_succ, ih hle]
      simp [rebalanceHoldings_apply, postWithdrawalWealth_apply,
        FeedbackControl.replaceTail_withdraw_of_lt hn P Pn hj,
        FeedbackControl.replaceTail_stockFrac_of_lt hn P Pn hj]

/-- Pre-withdrawal holdings at date `t_i` (`i ≤ n`) depend only on the prefix shocks
`ω 0, ..., ω (n - 1)`. -/
theorem TwoFundMarket.preHoldings_eq_of_prefix_eq
    (m : TwoFundMarket) (P : FeedbackControl m.steps) (x₀ : ℝ × ℝ)
    {n : ℕ} {i : Fin (m.steps + 1)} (hi : i.val ≤ n)
    {ω₁ ω₂ : Fin m.steps → StepShock}
    (hω : ∀ j : Fin m.steps, j.val < n → ω₁ j = ω₂ j) :
    m.preHoldings P x₀ i ω₁ = m.preHoldings P x₀ i ω₂ := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
      have hj : j.val < n := by rw [Fin.val_succ] at hi; omega
      have hle : j.castSucc.val ≤ n := by simp only [Fin.val_castSucc]; exact hj.le
      rw [m.preHoldings_succ, m.preHoldings_succ, ih hle, hω j hj]

private theorem prefixWithdrawals_eq_of_prefix_eq
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (P : FeedbackControl m.steps)
    (x₀ : ℝ × ℝ) {ω₁ ω₂ : Fin m.steps → StepShock}
    (hω : ∀ j : Fin m.steps, j.val < n → ω₁ j = ω₂ j) :
    m.prefixWithdrawals hn P x₀ ω₁ = m.prefixWithdrawals hn P x₀ ω₂ := by
  rw [m.prefixWithdrawals_apply, m.prefixWithdrawals_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [m.preHoldings_eq_of_prefix_eq P x₀ (hi := (j.isLt).le) hω]

/-- Pre-withdrawal holdings under `P.replaceTail hn Pn` from date `t_n` onward coincide with the
tail subgame trajectory `tailPreHoldings` started at `m.preHoldings P x₀ ⟨n, by omega⟩ ω`. -/
theorem TwoFundMarket.preHoldings_replaceTail_tailStepIndex
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (P : FeedbackControl m.steps)
    (Pn : TailControl m.steps n) (x₀ : ℝ × ℝ) (k : Fin (m.steps - n + 1))
    (ω : Fin m.steps → StepShock) :
    m.preHoldings (P.replaceTail hn Pn) x₀ (tailStepIndex hn k) ω =
      m.tailPreHoldings n Pn (m.preHoldings P x₀ ⟨n, by omega⟩ ω) k
        (fun j : Fin (m.steps - n) ↦ ω ⟨n + j.val, by omega⟩) := by
  induction k using Fin.induction with
  | zero =>
      have h0 : tailStepIndex hn 0 = ⟨n, by omega⟩ := by ext; simp
      rw [h0, m.tailPreHoldings_zero]
      exact m.preHoldings_replaceTail_of_le hn P Pn x₀ le_rfl ω
  | succ k ih =>
      let j : Fin m.steps := ⟨n + k.val, by omega⟩
      have hjc : tailStepIndex hn k.castSucc = j.castSucc := by ext; simp [j]
      have hjs : tailStepIndex hn k.succ = j.succ := by ext; simp [j]; omega
      rw [hjs, m.preHoldings_succ, ← hjc, ih, m.tailPreHoldings_succ,
        rebalanceHoldings_apply, postWithdrawalWealth_apply,
        FeedbackControl.replaceTail_withdraw_tailStepIndex,
        FeedbackControl.replaceTail_stockFrac_tailStepIndex]

/-- Terminal wealth under `P.replaceTail hn Pn` equals the tail subgame terminal wealth evaluated
from `m.preHoldings P x₀ ⟨n, by omega⟩ ω` on tail shocks `k ↦ ω ⟨n + k.val, by omega⟩`. -/
theorem TwoFundMarket.terminalWealth_replaceTail_eq
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (P : FeedbackControl m.steps)
    (Pn : TailControl m.steps n) (x₀ : ℝ × ℝ) (ω : Fin m.steps → StepShock) :
    m.terminalWealth (P.replaceTail hn Pn) x₀ ω =
      m.tailTerminalWealth n Pn (m.preHoldings P x₀ ⟨n, by omega⟩ ω)
        (fun k : Fin (m.steps - n) ↦ ω ⟨n + k.val, by omega⟩) := by
  have hlast : Fin.last m.steps = tailStepIndex hn (Fin.last (m.steps - n)) := by
    ext; simp; omega
  rw [m.terminalWealth_apply, postWithdrawalWealth_apply, hlast,
    FeedbackControl.replaceTail_withdraw_tailStepIndex,
    m.preHoldings_replaceTail_tailStepIndex hn P Pn x₀ (Fin.last (m.steps - n)) ω,
    m.tailTerminalWealth_apply]

/-- Cumulative withdrawals under `P.replaceTail hn Pn` split into prefix withdrawals over
`[0, n)` plus tail subgame cumulative withdrawals from date `t_n` onward. -/
theorem TwoFundMarket.totalWithdrawals_replaceTail_eq
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (P : FeedbackControl m.steps)
    (Pn : TailControl m.steps n) (x₀ : ℝ × ℝ) (ω : Fin m.steps → StepShock) :
    m.totalWithdrawals (P.replaceTail hn Pn) x₀ ω =
      m.prefixWithdrawals hn P x₀ ω +
        m.tailTotalWithdrawals n Pn (m.preHoldings P x₀ ⟨n, by omega⟩ ω)
          (fun k : Fin (m.steps - n) ↦ ω ⟨n + k.val, by omega⟩) := by
  rw [m.totalWithdrawals_apply, m.prefixWithdrawals_apply, m.tailTotalWithdrawals_apply]
  let e : Fin (n + (m.steps - n + 1)) ≃ Fin (m.steps + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hej : e (Fin.castAdd (m.steps - n + 1) j) = ⟨j.val, by omega⟩ := by ext; simp [e]
    rw [hej, FeedbackControl.replaceTail_withdraw_of_lt hn P Pn j.isLt,
      m.preHoldings_replaceTail_of_le hn P Pn x₀ (i := ⟨j.val, by omega⟩) j.isLt.le ω]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hek : e (Fin.natAdd n k) = tailStepIndex hn k := by ext; simp [e]
    rw [hek, FeedbackControl.replaceTail_withdraw_tailStepIndex,
      m.preHoldings_replaceTail_tailStepIndex]

/-! ### Prefix-tail shock splitting and Fubini tower -/

private def prefixIndexEquiv (M n : ℕ) (hn : n ≤ M) :
    Fin n ≃ {i : Fin M // i.val < n} where
  toFun j := ⟨⟨j.val, lt_of_lt_of_le j.isLt hn⟩, j.isLt⟩
  invFun i := ⟨i.1.val, i.2⟩
  left_inv _ := rfl
  right_inv _ := by ext; rfl

private def tailIndexEquiv (M n : ℕ) (hn : n ≤ M) :
    Fin (M - n) ≃ {i : Fin M // ¬ i.val < n} where
  toFun k := ⟨⟨n + k.val, by omega⟩, by simp⟩
  invFun i := ⟨i.1.val - n, by omega⟩
  left_inv k := by ext; simp
  right_inv i := by ext; exact Nat.add_sub_of_le (not_lt.mp i.2)

private def splitShocks (M n : ℕ) (hn : n ≤ M) :
    (Fin M → StepShock) ≃ᵐ (Fin n → StepShock) × (Fin (M - n) → StepShock) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M ↦ StepShock) (fun i ↦ i.val < n)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ ↦ StepShock) (prefixIndexEquiv M n hn)).symm.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ StepShock) (tailIndexEquiv M n hn)).symm)

private theorem splitShocks_apply (M n : ℕ) (hn : n ≤ M) (ω : Fin M → StepShock) :
    splitShocks M n hn ω =
      (fun j : Fin n ↦ ω ⟨j.val, by omega⟩,
        fun k : Fin (M - n) ↦ ω ⟨n + k.val, by omega⟩) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun k ↦ ?_)
  · exact Equiv.piCongrLeft_symm_apply (fun _ ↦ StepShock) (prefixIndexEquiv M n hn)
      (fun i ↦ ω i.1) j
  · exact Equiv.piCongrLeft_symm_apply (fun _ ↦ StepShock) (tailIndexEquiv M n hn)
      (fun i ↦ ω i.1) k

private theorem measurePreserving_splitShocks
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) :
    MeasurePreserving (splitShocks m.steps n hn) m.trajectoryMeasure
      ((Measure.pi fun _ : Fin n ↦ m.stepMeasure).prod (m.tailTrajectoryMeasure n)) := by
  rw [m.trajectoryMeasure_def, m.tailTrajectoryMeasure_def]
  have h1 := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin m.steps ↦ m.stepMeasure) (fun i : Fin m.steps ↦ i.val < n)
  have h2 := (measurePreserving_piCongrLeft
    (fun _ : {i : Fin m.steps // i.val < n} ↦ m.stepMeasure)
    (prefixIndexEquiv m.steps n hn)).symm
  have h3 := (measurePreserving_piCongrLeft
    (fun _ : {i : Fin m.steps // ¬ i.val < n} ↦ m.stepMeasure)
    (tailIndexEquiv m.steps n hn)).symm
  exact (h2.prod h3).comp h1

private def extendPrefix (M n : ℕ) (hn : n ≤ M) (ω₁ : Fin n → StepShock) :
    Fin M → StepShock :=
  (splitShocks M n hn).symm (ω₁, fun _ ↦ ((0, 0), (0, 0)))

private theorem splitShocks_symm_prefix_eq
    (M n : ℕ) (hn : n ≤ M) (ω₁ : Fin n → StepShock) (ω₂ : Fin (M - n) → StepShock)
    {j : Fin M} (hj : j.val < n) :
    (splitShocks M n hn).symm (ω₁, ω₂) j = extendPrefix M n hn ω₁ j := by
  have h1 := congrArg (fun p ↦ p.1 ⟨j.val, hj⟩) ((splitShocks M n hn).apply_symm_apply (ω₁, ω₂))
  have h2 := congrArg (fun p ↦ p.1 ⟨j.val, hj⟩)
    ((splitShocks M n hn).apply_symm_apply (ω₁, fun _ ↦ ((0, 0), (0, 0))))
  rw [splitShocks_apply] at h1 h2; exact h1.trans h2.symm

private theorem splitShocks_symm_tail_eq
    (M n : ℕ) (hn : n ≤ M) (ω₁ : Fin n → StepShock) (ω₂ : Fin (M - n) → StepShock) :
    (fun k : Fin (M - n) ↦ (splitShocks M n hn).symm (ω₁, ω₂) ⟨n + k.val, by omega⟩) =
      ω₂ := by
  have h := congrArg Prod.snd ((splitShocks M n hn).apply_symm_apply (ω₁, ω₂))
  rw [splitShocks_apply] at h; exact h

private theorem extendPrefix_splitShocks_eq
    (M n : ℕ) (hn : n ≤ M) (ω : Fin M → StepShock) {j : Fin M} (hj : j.val < n) :
    extendPrefix M n hn (splitShocks M n hn ω).1 j = ω j := by
  have h := congrArg (fun p ↦ p.1 ⟨j.val, hj⟩)
    ((splitShocks M n hn).apply_symm_apply ((splitShocks M n hn ω).1, fun _ ↦ ((0, 0), (0, 0))))
  rw [splitShocks_apply, splitShocks_apply] at h; exact h

private noncomputable def ewLsSplicedIntegrand
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (P : FeedbackControl m.steps)
    (Pn : TailControl m.steps n) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ)
    (ω : Fin m.steps → StepShock) : ℝ :=
  m.totalWithdrawals (P.replaceTail hn Pn) x₀ ω +
    κHat * payoffLS Wbar (m.terminalWealth (P.replaceTail hn Pn) x₀ ω) +
    ε * m.terminalWealth (P.replaceTail hn Pn) x₀ ω

private noncomputable def prefixTailEwLsSum
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (P : FeedbackControl m.steps)
    (Pn : TailControl m.steps n) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ)
    (ω₁ : Fin n → StepShock) : ℝ :=
  let ωp := extendPrefix m.steps n hn ω₁
  m.prefixWithdrawals hn P x₀ ωp +
    m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ωp) ε Wbar κHat Pn

private theorem ewLsSplicedIntegrand_symm_eq
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (P : FeedbackControl m.steps)
    (Pn : TailControl m.steps n) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ)
    (ω₁ : Fin n → StepShock) (ω₂ : Fin (m.steps - n) → StepShock) :
    ewLsSplicedIntegrand m hn P Pn x₀ ε Wbar κHat ((splitShocks m.steps n hn).symm (ω₁, ω₂)) =
      let ωp := extendPrefix m.steps n hn ω₁
      let xₙ := m.preHoldings P x₀ ⟨n, by omega⟩ ωp
      m.prefixWithdrawals hn P x₀ ωp +
        (m.tailTotalWithdrawals n Pn xₙ ω₂ +
          κHat * payoffLS Wbar (m.tailTerminalWealth n Pn xₙ ω₂) +
          ε * m.tailTerminalWealth n Pn xₙ ω₂) := by
  have hpre : ∀ j : Fin m.steps, j.val < n →
      (splitShocks m.steps n hn).symm (ω₁, ω₂) j = extendPrefix m.steps n hn ω₁ j :=
    fun j hj ↦ splitShocks_symm_prefix_eq m.steps n hn ω₁ ω₂ hj
  have htail := splitShocks_symm_tail_eq m.steps n hn ω₁ ω₂
  have hx := m.preHoldings_eq_of_prefix_eq P x₀ (i := ⟨n, by omega⟩) le_rfl hpre
  have hpw := prefixWithdrawals_eq_of_prefix_eq m hn P x₀ hpre
  dsimp [ewLsSplicedIntegrand]
  rw [m.totalWithdrawals_replaceTail_eq, m.terminalWealth_replaceTail_eq, htail, hx, hpw]
  ring

private theorem integral_tail_ewLsSplicedIntegrand
    {m : TwoFundMarket} {n : ℕ} (hn : n ≤ m.steps) (P : FeedbackControl m.steps)
    {Pn : TailControl m.steps n} (hPn : Pn ∈ m.admissibleTailControls hn)
    (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) (ω₁ : Fin n → StepShock) :
    ∫ ω₂, ewLsSplicedIntegrand m hn P Pn x₀ ε Wbar κHat
        ((splitShocks m.steps n hn).symm (ω₁, ω₂)) ∂m.tailTrajectoryMeasure n =
      prefixTailEwLsSum m hn P Pn x₀ ε Wbar κHat ω₁ := by
  simp_rw [ewLsSplicedIntegrand_symm_eq]
  have hint := m.integrable_ewLsTailIntegrand hPn
    (m.preHoldings P x₀ ⟨n, by omega⟩ (extendPrefix m.steps n hn ω₁)) ε Wbar κHat
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    ← m.ewLsTailObjective_apply]
  rfl

private theorem prefixTailEwLsSum_splitShocks_eq
    {m : TwoFundMarket} {n : ℕ} (hn : n ≤ m.steps) (P : FeedbackControl m.steps)
    (Pn : TailControl m.steps n) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ)
    (ω : Fin m.steps → StepShock) :
    prefixTailEwLsSum m hn P Pn x₀ ε Wbar κHat (splitShocks m.steps n hn ω).1 =
      m.prefixWithdrawals hn P x₀ ω +
        m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat Pn := by
  have hpre : ∀ j : Fin m.steps, j.val < n →
      extendPrefix m.steps n hn (splitShocks m.steps n hn ω).1 j = ω j :=
    fun j hj ↦ extendPrefix_splitShocks_eq m.steps n hn ω hj
  dsimp [prefixTailEwLsSum]
  rw [prefixWithdrawals_eq_of_prefix_eq m hn P x₀ hpre,
    m.preHoldings_eq_of_prefix_eq P x₀ le_rfl hpre]

private theorem integrable_ewLsSplicedIntegrand_prod
    {m : TwoFundMarket} {n : ℕ} (hn : n ≤ m.steps)
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    {Pn : TailControl m.steps n} (hPn : Pn ∈ m.admissibleTailControls hn)
    (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) :
    Integrable
      (fun p ↦ ewLsSplicedIntegrand m hn P Pn x₀ ε Wbar κHat ((splitShocks m.steps n hn).symm p))
      ((Measure.pi fun _ : Fin n ↦ m.stepMeasure).prod (m.tailTrajectoryMeasure n)) :=
  (measurePreserving_splitShocks m hn).symm.integrable_comp_of_integrable
    (m.integrable_ewLsIntegrand (m.replaceTail_mem_admissibleControls hn hP hPn) x₀ ε Wbar κHat)

/-- For admissible controls `P` and `Pn`, the tower integrand `prefixWithdrawals +
ewLsTailObjective` at the intermediate state `m.preHoldings P x₀ ⟨n, by omega⟩` is Bochner
integrable under `m.trajectoryMeasure`. -/
theorem TwoFundMarket.integrable_prefixWithdrawals_add_ewLsTailObjective
    {m : TwoFundMarket} {n : ℕ} (hn : n ≤ m.steps)
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    {Pn : TailControl m.steps n} (hPn : Pn ∈ m.admissibleTailControls hn)
    (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) :
    Integrable
      (fun ω ↦ m.prefixWithdrawals hn P x₀ ω +
        m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat Pn)
      m.trajectoryMeasure := by
  have hleft : Integrable (prefixTailEwLsSum m hn P Pn x₀ ε Wbar κHat)
      (Measure.pi fun _ : Fin n ↦ m.stepMeasure) := by
    rw [← funext (integral_tail_ewLsSplicedIntegrand hn P hPn x₀ ε Wbar κHat)]
    exact (integrable_ewLsSplicedIntegrand_prod hn hP hPn x₀ ε Wbar κHat).integral_prod_left
  have hmp_fst : MeasurePreserving (Prod.fst ∘ splitShocks m.steps n hn)
      m.trajectoryMeasure (Measure.pi fun _ : Fin n ↦ m.stepMeasure) :=
    measurePreserving_fst.comp (measurePreserving_splitShocks m hn)
  rw [← funext (prefixTailEwLsSum_splitShocks_eq hn P Pn x₀ ε Wbar κHat)]
  exact hmp_fst.integrable_comp_of_integrable hleft

/-- Fubini tower decomposition of `ewLsObjective` for a spliced control
`P.replaceTail hn Pn`. -/
theorem TwoFundMarket.ewLsObjective_replaceTail_eq
    {m : TwoFundMarket} {n : ℕ} (hn : n ≤ m.steps)
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    {Pn : TailControl m.steps n} (hPn : Pn ∈ m.admissibleTailControls hn)
    (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) :
    m.ewLsObjective x₀ ε Wbar κHat (P.replaceTail hn Pn) =
      ∫ ω, (m.prefixWithdrawals hn P x₀ ω +
        m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat Pn)
        ∂m.trajectoryMeasure := by
  have hmp := measurePreserving_splitShocks m hn
  have hprod := integrable_ewLsSplicedIntegrand_prod hn hP hPn x₀ ε Wbar κHat
  calc m.ewLsObjective x₀ ε Wbar κHat (P.replaceTail hn Pn)
    _ = ∫ ω, ewLsSplicedIntegrand m hn P Pn x₀ ε Wbar κHat ω ∂m.trajectoryMeasure :=
        m.ewLsObjective_apply _ _ _ _ _
    _ = ∫ p, ewLsSplicedIntegrand m hn P Pn x₀ ε Wbar κHat
          ((splitShocks m.steps n hn).symm p)
          ∂((Measure.pi fun _ : Fin n ↦ m.stepMeasure).prod (m.tailTrajectoryMeasure n)) :=
        (hmp.symm.integral_comp' _).symm
    _ = ∫ ω₁, (∫ ω₂, ewLsSplicedIntegrand m hn P Pn x₀ ε Wbar κHat
          ((splitShocks m.steps n hn).symm (ω₁, ω₂)) ∂m.tailTrajectoryMeasure n)
          ∂(Measure.pi fun _ : Fin n ↦ m.stepMeasure) := integral_prod _ hprod
    _ = ∫ ω₁, prefixTailEwLsSum m hn P Pn x₀ ε Wbar κHat ω₁
          ∂(Measure.pi fun _ : Fin n ↦ m.stepMeasure) := by
        congr 1; funext ω₁; exact integral_tail_ewLsSplicedIntegrand hn P hPn x₀ ε Wbar κHat ω₁
    _ = ∫ p : (Fin n → StepShock) × (Fin (m.steps - n) → StepShock),
          prefixTailEwLsSum m hn P Pn x₀ ε Wbar κHat p.1
          ∂((Measure.pi fun _ : Fin n ↦ m.stepMeasure).prod (m.tailTrajectoryMeasure n)) := by
        rw [integral_fun_fst (prefixTailEwLsSum m hn P Pn x₀ ε Wbar κHat), probReal_univ,
          one_smul]
    _ = ∫ ω, prefixTailEwLsSum m hn P Pn x₀ ε Wbar κHat (splitShocks m.steps n hn ω).1
          ∂m.trajectoryMeasure :=
        (hmp.integral_comp' (fun p ↦ prefixTailEwLsSum m hn P Pn x₀ ε Wbar κHat p.1)).symm
    _ = ∫ ω, (m.prefixWithdrawals hn P x₀ ω +
          m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat Pn)
          ∂m.trajectoryMeasure := by
        congr 1; funext ω; exact prefixTailEwLsSum_splitShocks_eq hn P Pn x₀ ε Wbar κHat ω

/-- Fubini tower decomposition of `ewLsObjective` for an admissible control `P` via `P.toTail
hn`. -/
theorem TwoFundMarket.ewLsObjective_eq_integral_toTail
    {m : TwoFundMarket} {n : ℕ} (hn : n ≤ m.steps)
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) :
    m.ewLsObjective x₀ ε Wbar κHat P =
      ∫ ω, (m.prefixWithdrawals hn P x₀ ω +
        m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat (P.toTail hn))
        ∂m.trajectoryMeasure := by
  calc m.ewLsObjective x₀ ε Wbar κHat P
    _ = m.ewLsObjective x₀ ε Wbar κHat (P.replaceTail hn (P.toTail hn)) := by
        rw [FeedbackControl.replaceTail_toTail_self]
    _ = _ :=
        m.ewLsObjective_replaceTail_eq hn hP (m.toTail_mem_admissibleTailControls hn hP)
          x₀ ε Wbar κHat

private theorem tailPreHoldings_zero_toTail
    (m : TwoFundMarket) (P : FeedbackControl m.steps) (x₀ : ℝ × ℝ)
    (k : Fin (m.steps + 1)) (ω : Fin m.steps → StepShock) :
    m.tailPreHoldings 0 (P.toTail (Nat.zero_le m.steps)) x₀ k ω = m.preHoldings P x₀ k ω := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
      have hj : tailStepIndex (Nat.zero_le m.steps) j.castSucc = j.castSucc := by ext; simp
      rw [m.tailPreHoldings_succ, m.preHoldings_succ, ih, rebalanceHoldings_apply,
        postWithdrawalWealth_apply]
      simp [hj]

/-- At initial date `n = 0`, `ewLsTailObjective` of `P.toTail` agrees with `ewLsObjective` of
`P`. -/
theorem TwoFundMarket.ewLsTailObjective_zero
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) (P : FeedbackControl m.steps) :
    m.ewLsTailObjective 0 x₀ ε Wbar κHat (P.toTail (Nat.zero_le m.steps)) =
      m.ewLsObjective x₀ ε Wbar κHat P := by
  rw [m.ewLsTailObjective_apply, m.ewLsObjective_apply]
  have htw :
      m.tailTerminalWealth 0 (P.toTail (Nat.zero_le m.steps)) x₀ = m.terminalWealth P x₀ := by
    funext ω
    have hlast : tailStepIndex (Nat.zero_le m.steps) (Fin.last m.steps) = Fin.last m.steps := by
      ext; simp
    rw [m.tailTerminalWealth_apply, m.terminalWealth_apply, postWithdrawalWealth_apply]
    simp [tailPreHoldings_zero_toTail, hlast]
  have hsum :
      m.tailTotalWithdrawals 0 (P.toTail (Nat.zero_le m.steps)) x₀ = m.totalWithdrawals P x₀ := by
    funext ω
    rw [m.tailTotalWithdrawals_apply, m.totalWithdrawals_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : tailStepIndex (Nat.zero_le m.steps) k = k := by ext; simp
    simp [tailPreHoldings_zero_toTail, hk]
  change ∫ ω, _ ∂m.tailTrajectoryMeasure 0 = ∫ ω, _ ∂m.trajectoryMeasure
  have hmeas : m.tailTrajectoryMeasure 0 = m.trajectoryMeasure := by
    rw [m.tailTrajectoryMeasure_def, m.trajectoryMeasure_def]
    rfl
  rw [hmeas]
  simp_rw [htw, hsum]
  rfl

private theorem replaceTail_zero_mem_admissibleControls
    {m : TwoFundMarket} (P : FeedbackControl m.steps) {Pn : TailControl m.steps 0}
    (hPn : Pn ∈ m.admissibleTailControls (Nat.zero_le m.steps)) :
    P.replaceTail (Nat.zero_le m.steps) Pn ∈ m.admissibleControls := by
  rw [m.mem_admissibleTailControls_iff] at hPn
  rw [m.mem_admissibleControls_iff]
  have hw : ∀ i : Fin (m.steps + 1),
      (P.replaceTail (Nat.zero_le m.steps) Pn).withdraw i = Pn.withdraw i := fun i ↦ by
    have hi : tailStepIndex (Nat.zero_le m.steps) i = i := by ext; simp
    funext x; rw [← hi, FeedbackControl.replaceTail_withdraw_tailStepIndex, hi]
  have hp : ∀ i : Fin (m.steps + 1),
      (P.replaceTail (Nat.zero_le m.steps) Pn).stockFrac i = Pn.stockFrac i := fun i ↦ by
    have hi : tailStepIndex (Nat.zero_le m.steps) i = i := by ext; simp
    funext x; rw [← hi, FeedbackControl.replaceTail_stockFrac_tailStepIndex, hi]
  refine ⟨fun i ↦ by rw [hw, hp]; exact hPn.1 i, fun i x ↦ ?_⟩
  have hi : tailStepIndex (Nat.zero_le m.steps) i = i := by ext; simp
  rw [postWithdrawalWealth_apply, hw, hp]
  have hmem := hPn.2 i x
  rwa [hi] at hmem

/-- At initial date `n = 0`, `SolvesEwLsTail` for `P.toTail` is equivalent to `SolvesEwLs` for
`P`. -/
theorem TwoFundMarket.solvesEwLsTail_zero_iff
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) (P : FeedbackControl m.steps) :
    m.SolvesEwLsTail (Nat.zero_le m.steps) x₀ ε Wbar κHat (P.toTail (Nat.zero_le m.steps)) ↔
      m.SolvesEwLs x₀ ε Wbar κHat P := by
  rw [m.solvesEwLsTail_iff, m.solvesEwLs_iff]
  constructor
  · rintro ⟨hPtail, hmax⟩
    have hP : P ∈ m.admissibleControls := by
      rw [← FeedbackControl.replaceTail_toTail_self (Nat.zero_le m.steps) P]
      exact replaceTail_zero_mem_admissibleControls P hPtail
    refine ⟨hP, fun Q hQ ↦ ?_⟩
    change m.ewLsObjective x₀ ε Wbar κHat Q ≤ m.ewLsObjective x₀ ε Wbar κHat P
    rw [← m.ewLsTailObjective_zero x₀ ε Wbar κHat Q,
      ← m.ewLsTailObjective_zero x₀ ε Wbar κHat P]
    exact hmax (m.toTail_mem_admissibleTailControls (Nat.zero_le m.steps) hQ)
  · rintro ⟨hP, hmax⟩
    refine ⟨m.toTail_mem_admissibleTailControls (Nat.zero_le m.steps) hP, fun Qn hQn ↦ ?_⟩
    let Q := P.replaceTail (Nat.zero_le m.steps) Qn
    have hQ : Q ∈ m.admissibleControls := replaceTail_zero_mem_admissibleControls P hQn
    have hQt : Q.toTail (Nat.zero_le m.steps) = Qn :=
      FeedbackControl.toTail_replaceTail (Nat.zero_le m.steps) P Qn
    change m.ewLsTailObjective 0 x₀ ε Wbar κHat Qn ≤
      m.ewLsTailObjective 0 x₀ ε Wbar κHat (P.toTail (Nat.zero_le m.steps))
    rw [← hQt, m.ewLsTailObjective_zero x₀ ε Wbar κHat Q,
      m.ewLsTailObjective_zero x₀ ε Wbar κHat P]
    exact hmax hQ

/-! ### Time consistency and Bellman optimality for `EW-LS` -/

/-- Almost-sure improvement of the tail `EW-LS_{t_n}` objective along `m.preHoldings P x₀ ⟨n, _⟩`
implies improvement of the full-horizon `EW-LS_{t_0}` objective under `P.replaceTail hn Pn`. -/
theorem TwoFundMarket.ewLsObjective_le_replaceTail
    {m : TwoFundMarket} {n : ℕ} (hn : n ≤ m.steps)
    {x₀ : ℝ × ℝ} {ε Wbar κHat : ℝ} {P : FeedbackControl m.steps}
    {Pn : TailControl m.steps n}
    (hP : P ∈ m.admissibleControls) (hPn : Pn ∈ m.admissibleTailControls hn)
    (hle : ∀ᵐ ω ∂m.trajectoryMeasure,
      m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat (P.toTail hn) ≤
        m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat Pn) :
    m.ewLsObjective x₀ ε Wbar κHat P ≤ m.ewLsObjective x₀ ε Wbar κHat (P.replaceTail hn Pn) := by
  rw [m.ewLsObjective_eq_integral_toTail hn hP x₀ ε Wbar κHat,
    m.ewLsObjective_replaceTail_eq hn hP hPn x₀ ε Wbar κHat]
  refine integral_mono_ae
    (m.integrable_prefixWithdrawals_add_ewLsTailObjective hn hP
      (m.toTail_mem_admissibleTailControls hn hP) x₀ ε Wbar κHat)
    (m.integrable_prefixWithdrawals_add_ewLsTailObjective hn hP hPn x₀ ε Wbar κHat) ?_
  filter_upwards [hle] with ω hω
  linarith

/-- Splicing a globally optimal `EW-LS_{t_n}` tail control `Pn` onto an optimal `EW-LS_{t_0}`
control `P` preserves full-horizon `EW-LS_{t_0}` optimality. -/
theorem TwoFundMarket.solvesEwLs_replaceTail_of_solvesEwLsTail
    {m : TwoFundMarket} {n : ℕ} (hn : n ≤ m.steps)
    {x₀ : ℝ × ℝ} {ε Wbar κHat : ℝ} {P : FeedbackControl m.steps}
    {Pn : TailControl m.steps n}
    (hP : m.SolvesEwLs x₀ ε Wbar κHat P)
    (hPn : ∀ x_n : ℝ × ℝ, m.SolvesEwLsTail hn x_n ε Wbar κHat Pn) :
    m.SolvesEwLs x₀ ε Wbar κHat (P.replaceTail hn Pn) := by
  obtain ⟨hPadm, hPmax⟩ := (m.solvesEwLs_iff x₀ ε Wbar κHat P).mp hP
  have hPnAdm : Pn ∈ m.admissibleTailControls hn :=
    ((m.solvesEwLsTail_iff hn (0, 0) ε Wbar κHat Pn).mp (hPn (0, 0))).1
  refine (m.solvesEwLs_iff x₀ ε Wbar κHat _).mpr
    ⟨m.replaceTail_mem_admissibleControls hn hPadm hPnAdm, fun Q hQ ↦ ?_⟩
  have hle : m.ewLsObjective x₀ ε Wbar κHat P ≤
      m.ewLsObjective x₀ ε Wbar κHat (P.replaceTail hn Pn) := by
    refine m.ewLsObjective_le_replaceTail hn hPadm hPnAdm (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact ((m.solvesEwLsTail_iff hn (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat Pn).mp
      (hPn (m.preHoldings P x₀ ⟨n, by omega⟩ ω))).2
      (m.toTail_mem_admissibleTailControls hn hPadm)
  exact (hPmax hQ).trans hle

/-- If `P` solves `EW-LS_{t_0}` and `Pn` solves `EW-LS_{t_n}` at every state `x_n`, then the
tail restriction `P.toTail hn` solves `EW-LS_{t_n}` at `m.preHoldings P x₀ ⟨n, by omega⟩ ω`
almost surely under `m.trajectoryMeasure`. -/
theorem TwoFundMarket.ewLs_subgame_optimality_ae
    {m : TwoFundMarket} {n : ℕ} (hn : n ≤ m.steps)
    {x₀ : ℝ × ℝ} {ε Wbar κHat : ℝ} {P : FeedbackControl m.steps}
    {Pn : TailControl m.steps n}
    (hP : m.SolvesEwLs x₀ ε Wbar κHat P)
    (hPn : ∀ x_n : ℝ × ℝ, m.SolvesEwLsTail hn x_n ε Wbar κHat Pn) :
    ∀ᵐ ω ∂m.trajectoryMeasure,
      m.SolvesEwLsTail hn (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat (P.toTail hn) := by
  obtain ⟨hPadm, hPmax⟩ := (m.solvesEwLs_iff x₀ ε Wbar κHat P).mp hP
  have hPtAdm := m.toTail_mem_admissibleTailControls hn hPadm
  have hPnAdm : Pn ∈ m.admissibleTailControls hn :=
    ((m.solvesEwLsTail_iff hn (0, 0) ε Wbar κHat Pn).mp (hPn (0, 0))).1
  let f : (Fin m.steps → StepShock) → ℝ := fun ω ↦
    m.prefixWithdrawals hn P x₀ ω +
      m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat (P.toTail hn)
  let g : (Fin m.steps → StepShock) → ℝ := fun ω ↦
    m.prefixWithdrawals hn P x₀ ω +
      m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat Pn
  have hf := m.integrable_prefixWithdrawals_add_ewLsTailObjective hn hPadm hPtAdm x₀ ε Wbar κHat
  have hg := m.integrable_prefixWithdrawals_add_ewLsTailObjective hn hPadm hPnAdm x₀ ε Wbar κHat
  have hnn : 0 ≤ᵐ[m.trajectoryMeasure] (g - f) := Filter.Eventually.of_forall fun ω ↦ by
    change 0 ≤ g ω - f ω
    have hle :
        m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat (P.toTail hn) ≤
          m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat Pn :=
      ((m.solvesEwLsTail_iff hn (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat Pn).mp
        (hPn (m.preHoldings P x₀ ⟨n, by omega⟩ ω))).2 hPtAdm
    dsimp [f, g]; linarith
  have hint_le : ∫ ω, (g - f) ω ∂m.trajectoryMeasure ≤ 0 := by
    change ∫ ω, (g ω - f ω) ∂m.trajectoryMeasure ≤ 0
    rw [integral_sub hg hf, ← m.ewLsObjective_replaceTail_eq hn hPadm hPnAdm x₀ ε Wbar κHat,
      ← m.ewLsObjective_eq_integral_toTail hn hPadm x₀ ε Wbar κHat]
    have hQ : m.ewLsObjective x₀ ε Wbar κHat (P.replaceTail hn Pn) ≤
        m.ewLsObjective x₀ ε Wbar κHat P :=
      hPmax (m.replaceTail_mem_admissibleControls hn hPadm hPnAdm)
    linarith
  have hae_zero : (g - f) =ᵐ[m.trajectoryMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn (hg.sub hf)).mp
      (le_antisymm hint_le (integral_nonneg_of_ae hnn))
  filter_upwards [hae_zero] with ω hω
  change g ω - f ω = 0 at hω
  have heq : m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat
      (P.toTail hn) =
      m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat Pn := by
    dsimp [f, g] at hω; linarith
  refine (m.solvesEwLsTail_iff hn _ ε Wbar κHat (P.toTail hn)).mpr ⟨hPtAdm, fun Qn hQn ↦ ?_⟩
  change m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat Qn ≤
    m.ewLsTailObjective n (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat (P.toTail hn)
  rw [heq]
  exact ((m.solvesEwLsTail_iff hn (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat Pn).mp
    (hPn (m.preHoldings P x₀ ⟨n, by omega⟩ ω))).2 hQn

/-- If `P` solves `EW-LS_{t_0}` and `Q` provides an optimal tail strategy `Q.toTail hn` solving
`EW-LS_{t_n}` at every state `x_n`, then `P.toTail hn` solves `EW-LS_{t_n}` at
`m.preHoldings P x₀ ⟨n, by omega⟩ ω` almost surely under `m.trajectoryMeasure`. -/
theorem TwoFundMarket.ewLs_subgame_optimality_of_solvesEwLs_and_toTail
    {m : TwoFundMarket} {n : ℕ} (hn : n ≤ m.steps)
    {x₀ : ℝ × ℝ} {ε Wbar κHat : ℝ} {P Q : FeedbackControl m.steps}
    (hP : m.SolvesEwLs x₀ ε Wbar κHat P)
    (hQ : ∀ x_n : ℝ × ℝ, m.SolvesEwLsTail hn x_n ε Wbar κHat (Q.toTail hn)) :
    ∀ᵐ ω ∂m.trajectoryMeasure,
      m.SolvesEwLsTail hn (m.preHoldings P x₀ ⟨n, by omega⟩ ω) ε Wbar κHat (P.toTail hn) :=
  m.ewLs_subgame_optimality_ae hn hP hQ

end Papers.arxiv_2502_16364
