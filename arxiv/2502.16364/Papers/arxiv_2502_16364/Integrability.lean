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

public import Papers.arxiv_2502_16364.Admissibility
public import Papers.arxiv_2502_16364.MarketMoments

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Control-Independent `L¹` Envelopes, Integrability, and Objective Decompositions

This module establishes control-uniform withdrawal bounds, control-independent `L¹` dominating
envelopes, Bochner integrability of trajectories and scalarized Pareto integrands, affine tail
value growth bounds, and expectation decompositions for the two-fund Kou jump-diffusion
decumulation market of Peter A. Forsyth and Yuying Li, *Risk Measures for DC Pension Plan
Decumulation* (`arXiv:2502.16364v1`), under standard Lean axioms:

1. **Cumulative withdrawal bounds**: deterministic interval bounds `[M qMin, M qMax]` and
   `[(M - n) qMin, (M - n) qMax]` on full-horizon and tail total withdrawals, together with
   expected withdrawal bounds under `trajectoryMeasure`.
2. **Control-independent `L¹` envelopes and integrability**: step-wise growth-factor domination
   yielding control-uniform `L¹` envelopes for `preHoldings` and `terminalWealth`, uniform `L¹`
   norm bounds on terminal wealth, Bochner integrability of holdings, withdrawals, terminal
   wealth, and shortfall payoffs, and integrability of `ewPsObjective`, `ewLsObjective`,
   `ewEsAuxObjective`, and `ewLsTailObjective` integrands.
3. **Affine tail growth and objective decompositions**: uniform affine growth bounds on
   `ewLsTailObjective` in the state `L¹` norm and exact decompositions of `ewPsObjective`,
   `ewLsObjective`, and `ewEsAuxObjective` into `expectedWithdrawals`, shortfall terms, and
   expected terminal wealth.

## Main declarations

* `Papers.arxiv_2502_16364.TwoFundMarket.totalWithdrawals_mem_Icc`,
  `Papers.arxiv_2502_16364.TwoFundMarket.tailTotalWithdrawals_mem_Icc`,
  `Papers.arxiv_2502_16364.TwoFundMarket.expectedWithdrawals_mem_Icc`
* `Papers.arxiv_2502_16364.TwoFundMarket.exists_integrable_preHoldings_envelope`,
  `Papers.arxiv_2502_16364.TwoFundMarket.exists_integrable_terminalWealth_envelope`,
  `Papers.arxiv_2502_16364.TwoFundMarket.exists_uniform_bound_integral_abs_terminalWealth`
* `Papers.arxiv_2502_16364.TwoFundMarket.integrable_preHoldings`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integrable_totalWithdrawals`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integrable_terminalWealth`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integrable_tailTotalWithdrawals`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integrable_tailTerminalWealth`
* `Papers.arxiv_2502_16364.TwoFundMarket.integrable_payoffPS_terminalWealth`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integrable_payoffLS_terminalWealth`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integrable_ewPsIntegrand`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integrable_ewLsIntegrand`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integrable_ewEsAuxIntegrand`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integrable_ewLsTailIntegrand`
* `Papers.arxiv_2502_16364.TwoFundMarket.exists_affine_bound_ewLsTailObjective`,
  `Papers.arxiv_2502_16364.TwoFundMarket.ewPsObjective_eq`,
  `Papers.arxiv_2502_16364.TwoFundMarket.ewLsObjective_eq`,
  `Papers.arxiv_2502_16364.TwoFundMarket.ewEsAuxObjective_eq`

## Source correspondence

* `paper.tex` (`arXiv:2502.16364v1`):
  admissible withdrawal bounds, scalarized Pareto objectives `EW-PS`,
  `EW-LS`, and `EW-ES`, and
  single-step jump-diffusion return distributions.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_16364

/-! ### Control-independent `L¹` envelope, integrability, and objective decompositions -/

/-- Total real withdrawals along any trajectory under an admissible control lie in
`[M qMin, M qMax]`. -/
theorem TwoFundMarket.totalWithdrawals_mem_Icc
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ω : Fin m.steps → StepShock) :
    m.totalWithdrawals P x₀ ω ∈
      Set.Icc ((m.steps : ℝ) * m.qMin) ((m.steps : ℝ) * m.qMax) := by
  rw [m.totalWithdrawals_apply, Fin.sum_univ_castSucc, m.withdraw_last_eq_zero hP _, add_zero]
  refine ⟨?_, ?_⟩
  · calc (m.steps : ℝ) * m.qMin
      _ = ∑ _j : Fin m.steps, m.qMin := by simp
      _ ≤ ∑ j : Fin m.steps, P.withdraw j.castSucc (m.preHoldings P x₀ j.castSucc ω) :=
          Finset.sum_le_sum fun j _ ↦
            (m.withdraw_mem_Icc_of_lt hP (i := j.castSucc) j.isLt _).1
  · calc ∑ j : Fin m.steps, P.withdraw j.castSucc (m.preHoldings P x₀ j.castSucc ω)
      _ ≤ ∑ _j : Fin m.steps, m.qMax :=
          Finset.sum_le_sum fun j _ ↦
            (m.withdraw_mem_Icc_of_lt hP (i := j.castSucc) j.isLt _).2
      _ = (m.steps : ℝ) * m.qMax := by simp

/-- Tail cumulative withdrawals along any trajectory under an admissible tail control lie in
`[(M - n) qMin, (M - n) qMax]`. -/
theorem TwoFundMarket.tailTotalWithdrawals_mem_Icc
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) (x_n : ℝ × ℝ)
    (ω : Fin (m.steps - n) → StepShock) :
    m.tailTotalWithdrawals n Pn x_n ω ∈
      Set.Icc (((m.steps - n : ℕ) : ℝ) * m.qMin)
        (((m.steps - n : ℕ) : ℝ) * m.qMax) := by
  rw [m.tailTotalWithdrawals_apply, Fin.sum_univ_castSucc,
    m.tailWithdraw_last_eq_zero hPn _, add_zero]
  refine ⟨?_, ?_⟩
  · calc ((m.steps - n : ℕ) : ℝ) * m.qMin
      _ = ∑ _j : Fin (m.steps - n), m.qMin := by simp
      _ ≤ ∑ j : Fin (m.steps - n),
            Pn.withdraw j.castSucc (m.tailPreHoldings n Pn x_n j.castSucc ω) :=
          Finset.sum_le_sum fun j _ ↦
            (m.tailWithdraw_mem_Icc_of_lt hPn (k := j.castSucc) j.isLt _).1
  · calc ∑ j : Fin (m.steps - n),
            Pn.withdraw j.castSucc (m.tailPreHoldings n Pn x_n j.castSucc ω)
      _ ≤ ∑ _j : Fin (m.steps - n), m.qMax :=
          Finset.sum_le_sum fun j _ ↦
            (m.tailWithdraw_mem_Icc_of_lt hPn (k := j.castSucc) j.isLt _).2
      _ = ((m.steps - n : ℕ) : ℝ) * m.qMax := by simp

private noncomputable def qAbsMax (m : TwoFundMarket) : ℝ := max |m.qMin| |m.qMax|

private theorem qAbsMax_nonneg (m : TwoFundMarket) : 0 ≤ qAbsMax m :=
  (abs_nonneg m.qMin).trans (le_max_left _ _)

private theorem abs_le_qAbsMax {m : TwoFundMarket} {q : ℝ} (hq : q ∈ Set.Icc m.qMin m.qMax) :
    |q| ≤ qAbsMax m := by
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_left |m.qMin| |m.qMax|)).trans ((neg_abs_le m.qMin).trans hq.1),
    hq.2.trans ((le_abs_self m.qMax).trans (le_max_right |m.qMin| |m.qMax|))⟩

private theorem abs_le_mul_qAbsMax {m : TwoFundMarket} {N : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc ((N : ℝ) * m.qMin) ((N : ℝ) * m.qMax)) :
    |s| ≤ (N : ℝ) * qAbsMax m := by
  rw [abs_le]
  have h1 : -qAbsMax m ≤ m.qMin :=
    (neg_le_neg (le_max_left |m.qMin| |m.qMax|)).trans (neg_abs_le m.qMin)
  have h2 : m.qMax ≤ qAbsMax m :=
    (le_abs_self m.qMax).trans (le_max_right |m.qMin| |m.qMax|)
  exact ⟨by nlinarith [hs.1, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)],
    by nlinarith [hs.2, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)]⟩

private noncomputable def stepGrowthFactor (m : TwoFundMarket) (ξ : StepShock) : ℝ :=
  1 + m.stockStepMultiplier ξ + m.bondStepMultiplier 1 ξ + m.bondStepMultiplier (-1) ξ

private theorem one_le_stepGrowthFactor (m : TwoFundMarket) (ξ : StepShock) :
    1 ≤ stepGrowthFactor m ξ := by
  dsimp [stepGrowthFactor]
  linarith [m.stockStepMultiplier_pos ξ, m.bondStepMultiplier_pos 1 ξ,
    m.bondStepMultiplier_pos (-1) ξ]

private theorem stockStepMultiplier_le_stepGrowthFactor (m : TwoFundMarket) (ξ : StepShock) :
    m.stockStepMultiplier ξ ≤ stepGrowthFactor m ξ := by
  dsimp [stepGrowthFactor]
  linarith [m.bondStepMultiplier_pos 1 ξ, m.bondStepMultiplier_pos (-1) ξ]

private theorem bondStepMultiplier_le_stepGrowthFactor
    (m : TwoFundMarket) (bPost : ℝ) (ξ : StepShock) :
    m.bondStepMultiplier bPost ξ ≤ stepGrowthFactor m ξ := by
  dsimp [stepGrowthFactor]
  by_cases hb : bPost < 0
  · have heq : m.bondStepMultiplier bPost ξ = m.bondStepMultiplier (-1) ξ := by
      simp [TwoFundMarket.bondStepMultiplier_apply, hb]
    linarith [heq, m.stockStepMultiplier_pos ξ, m.bondStepMultiplier_pos 1 ξ]
  · have heq : m.bondStepMultiplier bPost ξ = m.bondStepMultiplier 1 ξ := by
      have h1 : ¬ ((1 : ℝ) < 0) := by norm_num
      simp [TwoFundMarket.bondStepMultiplier_apply, hb, h1]
    linarith [heq, m.stockStepMultiplier_pos ξ, m.bondStepMultiplier_pos (-1) ξ]

private theorem integrable_stepGrowthFactor (m : TwoFundMarket) :
    Integrable (stepGrowthFactor m) m.stepMeasure :=
  (((integrable_const 1).add m.integrable_stockStepMultiplier).add
    (m.integrable_bondStepMultiplier 1)).add (m.integrable_bondStepMultiplier (-1))

private theorem evolveHoldings_l1_le (m : TwoFundMarket) {x : ℝ × ℝ} {q p : ℝ}
    (hq : q ∈ Set.Icc m.qMin m.qMax) (hp : p ∈ Set.Icc 0 1) (ξ : StepShock) :
    let wPlus := portfolioWealth x - q
    let y := m.evolveHoldings (p * wPlus, (1 - p) * wPlus) ξ
    |y.1| + |y.2| ≤ (|x.1| + |x.2| + qAbsMax m) * stepGrowthFactor m ξ := by
  intro wPlus y
  have hwPlus : |wPlus| ≤ |x.1| + |x.2| + qAbsMax m := by
    dsimp [wPlus]; rw [portfolioWealth_apply]
    calc |x.1 + x.2 - q|
      _ ≤ |x.1 + x.2| + |q| := abs_sub _ _
      _ ≤ |x.1| + |x.2| + qAbsMax m := by
          linarith [abs_add_le x.1 x.2, abs_le_qAbsMax hq]
  have hpost : |p * wPlus| + |(1 - p) * wPlus| = |wPlus| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp.1, abs_of_nonneg (sub_nonneg.mpr hp.2)]; ring
  dsimp [y]
  rw [m.evolveHoldings_apply]; dsimp only
  rw [abs_mul _ (m.stockStepMultiplier ξ), abs_mul _ (m.bondStepMultiplier _ ξ),
    abs_of_pos (m.stockStepMultiplier_pos ξ),
    abs_of_pos (m.bondStepMultiplier_pos ((1 - p) * wPlus) ξ)]
  calc |p * wPlus| * m.stockStepMultiplier ξ +
        |(1 - p) * wPlus| * m.bondStepMultiplier ((1 - p) * wPlus) ξ
    _ ≤ |p * wPlus| * stepGrowthFactor m ξ +
          |(1 - p) * wPlus| * stepGrowthFactor m ξ := by
        gcongr
        · exact stockStepMultiplier_le_stepGrowthFactor m ξ
        · exact bondStepMultiplier_le_stepGrowthFactor m _ ξ
    _ = |wPlus| * stepGrowthFactor m ξ := by rw [← add_mul, hpost]
    _ ≤ (|x.1| + |x.2| + qAbsMax m) * stepGrowthFactor m ξ :=
        mul_le_mul_of_nonneg_right hwPlus (zero_le_one.trans (one_le_stepGrowthFactor m ξ))

private def finPartialProd {d : ℕ} (g : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.induction 1 fun k prev ↦ prev * g k

private theorem one_le_finPartialProd {d : ℕ} {g : Fin d → ℝ} (hg : ∀ j, 1 ≤ g j)
    (i : Fin (d + 1)) : 1 ≤ finPartialProd g i := by
  induction i using Fin.induction with
  | zero => exact le_rfl
  | succ k ih => exact one_le_mul_of_one_le_of_one_le ih (hg k)

private theorem finPartialProd_le_last {d : ℕ} {g : Fin d → ℝ} (hg : ∀ j, 1 ≤ g j)
    (i : Fin (d + 1)) : finPartialProd g i ≤ finPartialProd g (Fin.last d) := by
  induction i using Fin.reverseInduction with
  | last => exact le_rfl
  | cast k ih =>
      exact (le_mul_of_one_le_right
        (zero_le_one.trans (one_le_finPartialProd hg k.castSucc)) (hg k)).trans ih

private theorem finPartialProd_last_eq_prod :
    ∀ {d : ℕ} (g : Fin d → ℝ), finPartialProd g (Fin.last d) = ∏ j : Fin d, g j
  | 0, g => by simp [finPartialProd]
  | d + 1, g => by
      have hcast : ∀ k : Fin (d + 1),
          finPartialProd g k.castSucc =
            finPartialProd (fun j : Fin d ↦ g j.castSucc) k := by
        intro k
        induction k using Fin.induction with
        | zero => rfl
        | succ j ih =>
            change finPartialProd g j.castSucc.castSucc * g j.castSucc = _
            rw [ih]; rfl
      change finPartialProd g (Fin.last d).castSucc * g (Fin.last d) = _
      rw [hcast (Fin.last d), finPartialProd_last_eq_prod, ← Fin.prod_univ_castSucc]

private theorem bounded_step_l1 {d : ℕ} {u : Fin (d + 1) → ℝ × ℝ} {g : Fin d → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hg : ∀ j, 1 ≤ g j)
    (hstep : ∀ k : Fin d,
      |(u k.succ).1| + |(u k.succ).2| ≤
        (|(u k.castSucc).1| + |(u k.castSucc).2| + c) * g k)
    (i : Fin (d + 1)) :
    |(u i).1| + |(u i).2| ≤ (|(u 0).1| + |(u 0).2| + (d : ℝ) * c) * ∏ j : Fin d, g j := by
  have hrec : ∀ k : Fin (d + 1),
      |(u k).1| + |(u k).2| ≤
        (|(u 0).1| + |(u 0).2| + (k.val : ℝ) * c) * finPartialProd g k := by
    intro k
    induction k using Fin.induction with
    | zero => simp [finPartialProd]
    | succ k ih =>
        have hp1 : 1 ≤ finPartialProd g k.castSucc := one_le_finPartialProd hg k.castSucc
        have hgk : 0 ≤ g k := zero_le_one.trans (hg k)
        rw [Fin.val_castSucc] at ih
        calc |(u k.succ).1| + |(u k.succ).2|
          _ ≤ (|(u k.castSucc).1| + |(u k.castSucc).2| + c) * g k := hstep k
          _ ≤ ((|(u 0).1| + |(u 0).2| + (k.val : ℝ) * c) * finPartialProd g k.castSucc +
                c * finPartialProd g k.castSucc) * g k := by
              refine mul_le_mul_of_nonneg_right ?_ hgk
              linarith [ih, le_mul_of_one_le_right hc hp1]
          _ = (|(u 0).1| + |(u 0).2| + (k.succ.val : ℝ) * c) * finPartialProd g k.succ := by
              change _ = _ * (finPartialProd g k.castSucc * g k)
              rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
  have hi_le : (i.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hcoef : |(u 0).1| + |(u 0).2| + (i.val : ℝ) * c ≤
      |(u 0).1| + |(u 0).2| + (d : ℝ) * c := by
    linarith [mul_le_mul_of_nonneg_right hi_le hc]
  have hprod : finPartialProd g i ≤ ∏ j : Fin d, g j := by
    rw [← finPartialProd_last_eq_prod]; exact finPartialProd_le_last hg i
  exact (hrec i).trans (mul_le_mul hcoef hprod
    (zero_le_one.trans (one_le_finPartialProd hg i))
    (by linarith [abs_nonneg (u 0).1, abs_nonneg (u 0).2,
      mul_nonneg (Nat.cast_nonneg d) hc]))

private theorem preHoldings_l1_le
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (i : Fin (m.steps + 1)) (ω : Fin m.steps → StepShock) :
    |(m.preHoldings P x₀ i ω).1| + |(m.preHoldings P x₀ i ω).2| ≤
      (|x₀.1| + |x₀.2| + (m.steps : ℝ) * qAbsMax m) *
        ∏ j : Fin m.steps, stepGrowthFactor m (ω j) := by
  simpa [m.preHoldings_zero] using
    bounded_step_l1 (u := fun k ↦ m.preHoldings P x₀ k ω)
      (g := fun j ↦ stepGrowthFactor m (ω j)) (qAbsMax_nonneg m)
      (fun j ↦ one_le_stepGrowthFactor m (ω j))
      (fun k ↦ by
        rw [m.preHoldings_succ, rebalanceHoldings_apply, postWithdrawalWealth_apply]
        exact evolveHoldings_l1_le m
          (m.withdraw_mem_Icc_of_lt hP (i := k.castSucc) k.isLt _)
          (m.stockFrac_mem_Icc hP k.castSucc _) (ω k)) i

private theorem tailPreHoldings_l1_le
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) (x_n : ℝ × ℝ) (k : Fin (m.steps - n + 1))
    (ω : Fin (m.steps - n) → StepShock) :
    |(m.tailPreHoldings n Pn x_n k ω).1| + |(m.tailPreHoldings n Pn x_n k ω).2| ≤
      (|x_n.1| + |x_n.2| + ((m.steps - n : ℕ) : ℝ) * qAbsMax m) *
        ∏ j : Fin (m.steps - n), stepGrowthFactor m (ω j) := by
  simpa [m.tailPreHoldings_zero] using
    bounded_step_l1 (u := fun j ↦ m.tailPreHoldings n Pn x_n j ω)
      (g := fun j ↦ stepGrowthFactor m (ω j)) (qAbsMax_nonneg m)
      (fun j ↦ one_le_stepGrowthFactor m (ω j))
      (fun j ↦ by
        rw [m.tailPreHoldings_succ]
        exact evolveHoldings_l1_le m
          (m.tailWithdraw_mem_Icc_of_lt hPn (k := j.castSucc) j.isLt _)
          (m.tailStockFrac_mem_Icc hPn j.castSucc _) (ω j)) k

private theorem integrable_prod_stepGrowthFactor (m : TwoFundMarket) :
    Integrable
      (fun ω : Fin m.steps → StepShock ↦ ∏ j : Fin m.steps, stepGrowthFactor m (ω j))
      m.trajectoryMeasure := by
  rw [m.trajectoryMeasure_def]
  exact Integrable.fintype_prod fun _ ↦ integrable_stepGrowthFactor m

private theorem integrable_tailProd_stepGrowthFactor (m : TwoFundMarket) (n : ℕ) :
    Integrable
      (fun ω : Fin (m.steps - n) → StepShock ↦
        ∏ j : Fin (m.steps - n), stepGrowthFactor m (ω j))
      (m.tailTrajectoryMeasure n) := by
  rw [m.tailTrajectoryMeasure_def]
  exact Integrable.fintype_prod fun _ ↦ integrable_stepGrowthFactor m

/-- Control-independent integrable `L¹` envelope dominating
`|(S_i^-, B_i^-).1| + |(S_i^-, B_i^-).2|` across all steps `i` and all admissible controls
`P ∈ m.admissibleControls`. -/
theorem TwoFundMarket.exists_integrable_preHoldings_envelope
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) :
    ∃ Wenv : (Fin m.steps → StepShock) → ℝ,
      Integrable Wenv m.trajectoryMeasure ∧
        (∀ ω, 0 ≤ Wenv ω) ∧
        ∀ P ∈ m.admissibleControls,
          ∀ (i : Fin (m.steps + 1)) (ω : Fin m.steps → StepShock),
            |(m.preHoldings P x₀ i ω).1| + |(m.preHoldings P x₀ i ω).2| ≤ Wenv ω := by
  refine ⟨fun ω ↦ (|x₀.1| + |x₀.2| + (m.steps : ℝ) * qAbsMax m) *
      ∏ j : Fin m.steps, stepGrowthFactor m (ω j),
    (integrable_prod_stepGrowthFactor m).const_mul _, fun ω ↦ ?_, fun P hP i ω ↦
      preHoldings_l1_le hP x₀ i ω⟩
  have h1 : 0 ≤ |x₀.1| + |x₀.2| + (m.steps : ℝ) * qAbsMax m := by
    linarith [abs_nonneg x₀.1, abs_nonneg x₀.2,
      mul_nonneg (Nat.cast_nonneg m.steps) (qAbsMax_nonneg m)]
  have h2 : 0 ≤ ∏ j : Fin m.steps, stepGrowthFactor m (ω j) := by
    rw [← finPartialProd_last_eq_prod]
    exact zero_le_one.trans
      (one_le_finPartialProd (fun j ↦ one_le_stepGrowthFactor m (ω j)) _)
  exact mul_nonneg h1 h2

/-- Control-independent integrable `L¹` envelope dominating `|m.terminalWealth P x₀ ω|`
uniformly across all admissible controls `P ∈ m.admissibleControls`. -/
theorem TwoFundMarket.exists_integrable_terminalWealth_envelope
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) :
    ∃ Wenv : (Fin m.steps → StepShock) → ℝ,
      Integrable Wenv m.trajectoryMeasure ∧
        (∀ ω, 0 ≤ Wenv ω) ∧
        ∀ P ∈ m.admissibleControls, ∀ ω, |m.terminalWealth P x₀ ω| ≤ Wenv ω := by
  obtain ⟨Wenv, hint, hnn, hpre⟩ := m.exists_integrable_preHoldings_envelope x₀
  refine ⟨Wenv, hint, hnn, fun P hP ω ↦ ?_⟩
  rw [m.terminalWealth_apply, postWithdrawalWealth_apply, m.withdraw_last_eq_zero hP _,
    sub_zero, portfolioWealth_apply]
  exact (abs_add_le _ _).trans (hpre P hP (Fin.last m.steps) ω)

/-- Pre-withdrawal holdings `m.preHoldings P x₀ i` are Bochner integrable under
`m.trajectoryMeasure` for every step `i` and admissible control `P`. -/
theorem TwoFundMarket.integrable_preHoldings
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (i : Fin (m.steps + 1)) :
    Integrable (m.preHoldings P x₀ i) m.trajectoryMeasure := by
  obtain ⟨Wenv, hint, _, hpre⟩ := m.exists_integrable_preHoldings_envelope x₀
  refine hint.mono' (m.measurable_preHoldings hP x₀ i).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Prod.norm_def]
  exact max_le
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (hpre P hP i ω))
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (hpre P hP i ω))

/-- Cumulative withdrawals `m.totalWithdrawals P x₀` are Bochner integrable under
`m.trajectoryMeasure` for any admissible control `P`. -/
theorem TwoFundMarket.integrable_totalWithdrawals
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) :
    Integrable (m.totalWithdrawals P x₀) m.trajectoryMeasure := by
  refine (integrable_const ((m.steps : ℝ) * qAbsMax m)).mono'
    (m.measurable_totalWithdrawals hP x₀).aestronglyMeasurable ?_
  filter_upwards with ω
  simpa [Real.norm_eq_abs] using abs_le_mul_qAbsMax (m.totalWithdrawals_mem_Icc hP x₀ ω)

/-- Terminal wealth `m.terminalWealth P x₀` is Bochner integrable under `m.trajectoryMeasure`
for any admissible control `P`. -/
theorem TwoFundMarket.integrable_terminalWealth
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) :
    Integrable (m.terminalWealth P x₀) m.trajectoryMeasure := by
  obtain ⟨Wenv, hint, _, hbound⟩ := m.exists_integrable_terminalWealth_envelope x₀
  refine hint.mono' (m.measurable_terminalWealth hP x₀).aestronglyMeasurable ?_
  filter_upwards with ω; simpa [Real.norm_eq_abs] using hbound P hP ω

/-- Tail cumulative withdrawals `m.tailTotalWithdrawals n Pn x_n` are Bochner integrable under
`m.tailTrajectoryMeasure n` for any admissible tail control `Pn`. -/
theorem TwoFundMarket.integrable_tailTotalWithdrawals
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) (x_n : ℝ × ℝ) :
    Integrable (m.tailTotalWithdrawals n Pn x_n) (m.tailTrajectoryMeasure n) := by
  refine (integrable_const (((m.steps - n : ℕ) : ℝ) * qAbsMax m)).mono'
    (m.measurable_tailTotalWithdrawals hPn x_n).aestronglyMeasurable ?_
  filter_upwards with ω
  simpa [Real.norm_eq_abs] using abs_le_mul_qAbsMax (m.tailTotalWithdrawals_mem_Icc hPn x_n ω)

/-- Tail terminal wealth `m.tailTerminalWealth n Pn x_n` is Bochner integrable under
`m.tailTrajectoryMeasure n` for any admissible tail control `Pn`. -/
theorem TwoFundMarket.integrable_tailTerminalWealth
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) (x_n : ℝ × ℝ) :
    Integrable (m.tailTerminalWealth n Pn x_n) (m.tailTrajectoryMeasure n) := by
  refine ((integrable_tailProd_stepGrowthFactor m n).const_mul
      (|x_n.1| + |x_n.2| + ((m.steps - n : ℕ) : ℝ) * qAbsMax m)).mono'
    (m.measurable_tailTerminalWealth hPn x_n).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, m.tailTerminalWealth_apply, m.tailWithdraw_last_eq_zero hPn _, sub_zero,
    portfolioWealth_apply]
  exact (abs_add_le _ _).trans (tailPreHoldings_l1_le hPn x_n (Fin.last (m.steps - n)) ω)

private theorem abs_min_sub_zero_le (a b : ℝ) : |min (a - b) 0| ≤ |a| + |b| := by
  have hmin : |min (a - b) 0| ≤ |a - b| := by
    rcases le_total (a - b) 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, abs_zero]; exact abs_nonneg _
  exact hmin.trans (abs_sub a b)

/-- Indicator shortfall payoff `ω ↦ payoffPS Wbar (m.terminalWealth P x₀ ω)` is integrable
under `m.trajectoryMeasure` for any admissible control `P`. -/
theorem TwoFundMarket.integrable_payoffPS_terminalWealth
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (Wbar : ℝ) :
    Integrable (fun ω ↦ payoffPS Wbar (m.terminalWealth P x₀ ω)) m.trajectoryMeasure := by
  have hm : Measurable (fun ω ↦ payoffPS Wbar (m.terminalWealth P x₀ ω)) := by
    simp_rw [payoffPS_apply]
    exact (measurable_const.indicator measurableSet_Iio).neg.comp
      (m.measurable_terminalWealth hP x₀)
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, payoffPS_apply, abs_neg, Set.indicator_apply]
  split_ifs <;> norm_num

/-- Linear shortfall payoff `ω ↦ payoffLS Wbar (m.terminalWealth P x₀ ω)` is integrable under
`m.trajectoryMeasure` for any admissible control `P`. -/
theorem TwoFundMarket.integrable_payoffLS_terminalWealth
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (Wbar : ℝ) :
    Integrable (fun ω ↦ payoffLS Wbar (m.terminalWealth P x₀ ω)) m.trajectoryMeasure := by
  have hm : Measurable (fun ω ↦ payoffLS Wbar (m.terminalWealth P x₀ ω)) := by
    simp_rw [payoffLS_apply]
    exact ((m.measurable_terminalWealth hP x₀).sub measurable_const).min measurable_const
  refine ((m.integrable_terminalWealth hP x₀).norm.add (integrable_const |Wbar|)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, payoffLS_apply]
  simpa [Real.norm_eq_abs] using abs_min_sub_zero_le (m.terminalWealth P x₀ ω) Wbar

/-- Integrand of `ewPsObjective` is Bochner integrable under `m.trajectoryMeasure` for any
admissible control `P`. -/
theorem TwoFundMarket.integrable_ewPsIntegrand
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε Wbar κ : ℝ) :
    Integrable
      (fun ω ↦ m.totalWithdrawals P x₀ ω + κ * payoffPS Wbar (m.terminalWealth P x₀ ω) +
        ε * m.terminalWealth P x₀ ω)
      m.trajectoryMeasure :=
  ((m.integrable_totalWithdrawals hP x₀).add
    ((m.integrable_payoffPS_terminalWealth hP x₀ Wbar).const_mul κ)).add
    ((m.integrable_terminalWealth hP x₀).const_mul ε)

/-- Integrand of `ewLsObjective` is Bochner integrable under `m.trajectoryMeasure` for any
admissible control `P`. -/
theorem TwoFundMarket.integrable_ewLsIntegrand
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) :
    Integrable
      (fun ω ↦ m.totalWithdrawals P x₀ ω + κHat * payoffLS Wbar (m.terminalWealth P x₀ ω) +
        ε * m.terminalWealth P x₀ ω)
      m.trajectoryMeasure :=
  ((m.integrable_totalWithdrawals hP x₀).add
    ((m.integrable_payoffLS_terminalWealth hP x₀ Wbar).const_mul κHat)).add
    ((m.integrable_terminalWealth hP x₀).const_mul ε)

/-- Integrand of `ewEsAuxObjective` is Bochner integrable under `m.trajectoryMeasure` for any
admissible control `P`. -/
theorem TwoFundMarket.integrable_ewEsAuxIntegrand
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε α κ Wprime : ℝ) :
    Integrable
      (fun ω ↦ m.totalWithdrawals P x₀ ω +
        κ * (Wprime + α⁻¹ * min (m.terminalWealth P x₀ ω - Wprime) 0) +
        ε * m.terminalWealth P x₀ ω)
      m.trajectoryMeasure := by
  have hls :
      Integrable (fun ω ↦ min (m.terminalWealth P x₀ ω - Wprime) 0) m.trajectoryMeasure := by
    simpa [payoffLS_apply] using m.integrable_payoffLS_terminalWealth hP x₀ Wprime
  have hinner : Integrable
      (fun ω ↦ Wprime + α⁻¹ * min (m.terminalWealth P x₀ ω - Wprime) 0) m.trajectoryMeasure :=
    (integrable_const Wprime).add (hls.const_mul α⁻¹)
  exact ((m.integrable_totalWithdrawals hP x₀).add (hinner.const_mul κ)).add
    ((m.integrable_terminalWealth hP x₀).const_mul ε)

/-- Integrand of `ewLsTailObjective` is Bochner integrable under `m.tailTrajectoryMeasure n`
for any admissible tail control `Pn`. -/
theorem TwoFundMarket.integrable_ewLsTailIntegrand
    {m : TwoFundMarket} {n : ℕ} {hn : n ≤ m.steps} {Pn : TailControl m.steps n}
    (hPn : Pn ∈ m.admissibleTailControls hn) (x_n : ℝ × ℝ) (ε Wbar κHat : ℝ) :
    Integrable
      (fun ω ↦ m.tailTotalWithdrawals n Pn x_n ω +
        κHat * payoffLS Wbar (m.tailTerminalWealth n Pn x_n ω) +
        ε * m.tailTerminalWealth n Pn x_n ω)
      (m.tailTrajectoryMeasure n) := by
  have hm : Measurable (fun ω ↦ payoffLS Wbar (m.tailTerminalWealth n Pn x_n ω)) := by
    simp_rw [payoffLS_apply]
    exact ((m.measurable_tailTerminalWealth hPn x_n).sub measurable_const).min measurable_const
  have hls : Integrable (fun ω ↦ payoffLS Wbar (m.tailTerminalWealth n Pn x_n ω))
      (m.tailTrajectoryMeasure n) := by
    refine ((m.integrable_tailTerminalWealth hPn x_n).norm.add (integrable_const |Wbar|)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, payoffLS_apply]
    simpa [Real.norm_eq_abs] using
      abs_min_sub_zero_le (m.tailTerminalWealth n Pn x_n ω) Wbar
  exact ((m.integrable_tailTotalWithdrawals hPn x_n).add (hls.const_mul κHat)).add
    ((m.integrable_tailTerminalWealth hPn x_n).const_mul ε)

/-- Affine growth bound on `|m.ewLsTailObjective n x_n ε Wbar κHat Pn|` in terms of
`|x_n.1| + |x_n.2|`, uniform over all admissible tail controls `Pn`. -/
theorem TwoFundMarket.exists_affine_bound_ewLsTailObjective
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (ε Wbar κHat : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ Pn ∈ m.admissibleTailControls hn, ∀ x_n : ℝ × ℝ,
        |m.ewLsTailObjective n x_n ε Wbar κHat Pn| ≤ C₁ * (|x_n.1| + |x_n.2|) + C₂ := by
  let G :=
    ∫ ω, (∏ j : Fin (m.steps - n), stepGrowthFactor m (ω j)) ∂m.tailTrajectoryMeasure n
  have hG : 0 ≤ G := integral_nonneg fun ω ↦ by
    rw [← finPartialProd_last_eq_prod]
    exact zero_le_one.trans
      (one_le_finPartialProd (fun j ↦ one_le_stepGrowthFactor m (ω j)) _)
  let R := ((m.steps - n : ℕ) : ℝ) * qAbsMax m
  have hR : 0 ≤ R := mul_nonneg (Nat.cast_nonneg _) (qAbsMax_nonneg m)
  refine ⟨(|κHat| + |ε|) * G, R + |κHat| * |Wbar| + (|κHat| + |ε|) * R * G,
    by positivity, by positivity, fun Pn hPn x_n ↦ ?_⟩
  rw [m.ewLsTailObjective_apply]
  have hnorm := norm_integral_le_integral_norm
    (f := fun ω ↦ m.tailTotalWithdrawals n Pn x_n ω +
      κHat * payoffLS Wbar (m.tailTerminalWealth n Pn x_n ω) +
      ε * m.tailTerminalWealth n Pn x_n ω)
    (μ := m.tailTrajectoryMeasure n)
  rw [Real.norm_eq_abs] at hnorm
  have hmul_int : Integrable
      (fun ω ↦ (|κHat| + |ε|) * ((|x_n.1| + |x_n.2| + R) *
        ∏ j : Fin (m.steps - n), stepGrowthFactor m (ω j)))
      (m.tailTrajectoryMeasure n) :=
    ((integrable_tailProd_stepGrowthFactor m n).const_mul _).const_mul _
  have hdom : Integrable
      (fun ω ↦ (R + |κHat| * |Wbar|) + (|κHat| + |ε|) * ((|x_n.1| + |x_n.2| + R) *
        ∏ j : Fin (m.steps - n), stepGrowthFactor m (ω j)))
      (m.tailTrajectoryMeasure n) :=
    (integrable_const _).add hmul_int
  have hpnt : ∀ ω,
      ‖m.tailTotalWithdrawals n Pn x_n ω +
          κHat * payoffLS Wbar (m.tailTerminalWealth n Pn x_n ω) +
          ε * m.tailTerminalWealth n Pn x_n ω‖ ≤
        (R + |κHat| * |Wbar|) + (|κHat| + |ε|) * ((|x_n.1| + |x_n.2| + R) *
          ∏ j : Fin (m.steps - n), stepGrowthFactor m (ω j)) := by
    intro ω; rw [Real.norm_eq_abs]
    have htw : |m.tailTotalWithdrawals n Pn x_n ω| ≤ R :=
      abs_le_mul_qAbsMax (m.tailTotalWithdrawals_mem_Icc hPn x_n ω)
    have hw : |m.tailTerminalWealth n Pn x_n ω| ≤
        (|x_n.1| + |x_n.2| + R) * ∏ j : Fin (m.steps - n), stepGrowthFactor m (ω j) := by
      rw [m.tailTerminalWealth_apply, m.tailWithdraw_last_eq_zero hPn _, sub_zero,
        portfolioWealth_apply]
      exact (abs_add_le _ _).trans (tailPreHoldings_l1_le hPn x_n (Fin.last (m.steps - n)) ω)
    have hls : |payoffLS Wbar (m.tailTerminalWealth n Pn x_n ω)| ≤
        |m.tailTerminalWealth n Pn x_n ω| + |Wbar| := by
      rw [payoffLS_apply]; exact abs_min_sub_zero_le _ _
    calc |m.tailTotalWithdrawals n Pn x_n ω +
            κHat * payoffLS Wbar (m.tailTerminalWealth n Pn x_n ω) +
            ε * m.tailTerminalWealth n Pn x_n ω|
      _ ≤ |m.tailTotalWithdrawals n Pn x_n ω| +
            |κHat| * |payoffLS Wbar (m.tailTerminalWealth n Pn x_n ω)| +
            |ε| * |m.tailTerminalWealth n Pn x_n ω| := by
          rw [← abs_mul, ← abs_mul]
          linarith [abs_add_le (m.tailTotalWithdrawals n Pn x_n ω +
            κHat * payoffLS Wbar (m.tailTerminalWealth n Pn x_n ω))
            (ε * m.tailTerminalWealth n Pn x_n ω),
            abs_add_le (m.tailTotalWithdrawals n Pn x_n ω)
              (κHat * payoffLS Wbar (m.tailTerminalWealth n Pn x_n ω))]
      _ ≤ R + |κHat| * (|m.tailTerminalWealth n Pn x_n ω| + |Wbar|) +
            |ε| * |m.tailTerminalWealth n Pn x_n ω| := by gcongr
      _ = (R + |κHat| * |Wbar|) + (|κHat| + |ε|) * |m.tailTerminalWealth n Pn x_n ω| := by ring
      _ ≤ _ := by gcongr
  calc |∫ ω, _ ∂m.tailTrajectoryMeasure n|
    _ ≤ ∫ ω, ((R + |κHat| * |Wbar|) + (|κHat| + |ε|) * ((|x_n.1| + |x_n.2| + R) *
          ∏ j : Fin (m.steps - n), stepGrowthFactor m (ω j)))
          ∂m.tailTrajectoryMeasure n :=
        hnorm.trans
          (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hdom (Filter.Eventually.of_forall hpnt))
    _ = (R + |κHat| * |Wbar|) + (|κHat| + |ε|) * ((|x_n.1| + |x_n.2| + R) * G) := by
        rw [integral_add (integrable_const _) hmul_int, integral_const, probReal_univ,
          one_smul, integral_const_mul, integral_const_mul]
    _ = ((|κHat| + |ε|) * G) * (|x_n.1| + |x_n.2|) +
          (R + |κHat| * |Wbar| + (|κHat| + |ε|) * R * G) := by ring

/-- Decomposition of `ewPsObjective` into `expectedWithdrawals`, `probShortfall`, and expected
terminal wealth for any admissible control `P`. -/
theorem TwoFundMarket.ewPsObjective_eq
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε Wbar κ : ℝ) :
    m.ewPsObjective x₀ ε Wbar κ P =
      m.expectedWithdrawals x₀ P - κ * m.probShortfall x₀ Wbar P +
        ε * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure := by
  have h12 : Integrable
      (fun ω ↦ m.totalWithdrawals P x₀ ω + κ * payoffPS Wbar (m.terminalWealth P x₀ ω))
      m.trajectoryMeasure :=
    (m.integrable_totalWithdrawals hP x₀).add
      ((m.integrable_payoffPS_terminalWealth hP x₀ Wbar).const_mul κ)
  rw [m.ewPsObjective_apply, integral_add h12 ((m.integrable_terminalWealth hP x₀).const_mul ε),
    integral_add (m.integrable_totalWithdrawals hP x₀)
      ((m.integrable_payoffPS_terminalWealth hP x₀ Wbar).const_mul κ),
    integral_const_mul, integral_const_mul, ← m.expectedWithdrawals_apply]
  have hset : MeasurableSet {ω | m.terminalWealth P x₀ ω < Wbar} :=
    measurableSet_Iio.preimage (m.measurable_terminalWealth hP x₀)
  have hind : (fun ω ↦ payoffPS Wbar (m.terminalWealth P x₀ ω)) =
      fun ω ↦
        -({ω | m.terminalWealth P x₀ ω < Wbar}.indicator
          (1 : (Fin m.steps → StepShock) → ℝ) ω) := by
    funext ω; rw [payoffPS_apply]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [hind, integral_neg, integral_indicator_one hset, m.probShortfall_apply]; ring

/-- Decomposition of `ewLsObjective` into `expectedWithdrawals`, `linearShortfall`, and expected
terminal wealth for any admissible control `P`. -/
theorem TwoFundMarket.ewLsObjective_eq
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) :
    m.ewLsObjective x₀ ε Wbar κHat P =
      m.expectedWithdrawals x₀ P + κHat * m.linearShortfall x₀ Wbar P +
        ε * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure := by
  have h12 : Integrable
      (fun ω ↦ m.totalWithdrawals P x₀ ω + κHat * payoffLS Wbar (m.terminalWealth P x₀ ω))
      m.trajectoryMeasure :=
    (m.integrable_totalWithdrawals hP x₀).add
      ((m.integrable_payoffLS_terminalWealth hP x₀ Wbar).const_mul κHat)
  rw [m.ewLsObjective_apply, integral_add h12 ((m.integrable_terminalWealth hP x₀).const_mul ε),
    integral_add (m.integrable_totalWithdrawals hP x₀)
      ((m.integrable_payoffLS_terminalWealth hP x₀ Wbar).const_mul κHat),
    integral_const_mul, integral_const_mul, ← m.expectedWithdrawals_apply,
    m.linearShortfall_apply]
  simp_rw [payoffLS_apply]

/-- Decomposition of `ewEsAuxObjective` into `expectedWithdrawals`, `linearShortfall`, and
expected terminal wealth for any admissible control `P`. -/
theorem TwoFundMarket.ewEsAuxObjective_eq
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (ε α κ Wprime : ℝ) :
    m.ewEsAuxObjective x₀ ε α κ Wprime P =
      m.expectedWithdrawals x₀ P + κ * (Wprime + α⁻¹ * m.linearShortfall x₀ Wprime P) +
        ε * ∫ ω, m.terminalWealth P x₀ ω ∂m.trajectoryMeasure := by
  have hls :
      Integrable (fun ω ↦ min (m.terminalWealth P x₀ ω - Wprime) 0) m.trajectoryMeasure := by
    simpa [payoffLS_apply] using m.integrable_payoffLS_terminalWealth hP x₀ Wprime
  have hinner : Integrable
      (fun ω ↦ Wprime + α⁻¹ * min (m.terminalWealth P x₀ ω - Wprime) 0)
      m.trajectoryMeasure :=
    (integrable_const Wprime).add (hls.const_mul α⁻¹)
  have h12 : Integrable
      (fun ω ↦ m.totalWithdrawals P x₀ ω +
        κ * (Wprime + α⁻¹ * min (m.terminalWealth P x₀ ω - Wprime) 0))
      m.trajectoryMeasure :=
    (m.integrable_totalWithdrawals hP x₀).add (hinner.const_mul κ)
  rw [m.ewEsAuxObjective_apply,
    integral_add h12 ((m.integrable_terminalWealth hP x₀).const_mul ε),
    integral_add (m.integrable_totalWithdrawals hP x₀) (hinner.const_mul κ),
    integral_const_mul, integral_add (integrable_const Wprime) (hls.const_mul α⁻¹),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    ← m.expectedWithdrawals_apply, ← m.linearShortfall_apply]

/-- Expected withdrawals of any admissible control lie in `[M qMin, M qMax]`. -/
theorem TwoFundMarket.expectedWithdrawals_mem_Icc
    {m : TwoFundMarket} {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) :
    m.expectedWithdrawals x₀ P ∈
      Set.Icc ((m.steps : ℝ) * m.qMin) ((m.steps : ℝ) * m.qMax) := by
  rw [m.expectedWithdrawals_apply]
  refine ⟨?_, ?_⟩
  · calc (m.steps : ℝ) * m.qMin
      _ = ∫ _ω, (m.steps : ℝ) * m.qMin ∂m.trajectoryMeasure := by simp
      _ ≤ ∫ ω, m.totalWithdrawals P x₀ ω ∂m.trajectoryMeasure :=
          integral_mono (integrable_const _) (m.integrable_totalWithdrawals hP x₀)
            fun ω ↦ (m.totalWithdrawals_mem_Icc hP x₀ ω).1
  · calc ∫ ω, m.totalWithdrawals P x₀ ω ∂m.trajectoryMeasure
      _ ≤ ∫ _ω, (m.steps : ℝ) * m.qMax ∂m.trajectoryMeasure :=
          integral_mono (m.integrable_totalWithdrawals hP x₀) (integrable_const _)
            fun ω ↦ (m.totalWithdrawals_mem_Icc hP x₀ ω).2
      _ = (m.steps : ℝ) * m.qMax := by simp

/-- Uniform `L¹` norm bound on terminal wealth across all admissible controls. -/
theorem TwoFundMarket.exists_uniform_bound_integral_abs_terminalWealth
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ m.admissibleControls,
      ∫ ω, |m.terminalWealth P x₀ ω| ∂m.trajectoryMeasure ≤ C := by
  obtain ⟨Wenv, hint, hnn, hbound⟩ := m.exists_integrable_terminalWealth_envelope x₀
  exact ⟨∫ ω, Wenv ω ∂m.trajectoryMeasure, integral_nonneg hnn, fun P hP ↦
    integral_mono (m.integrable_terminalWealth hP x₀).abs hint (hbound P hP)⟩

end Papers.arxiv_2502_16364
