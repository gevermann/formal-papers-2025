module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihir Rao, "Information Efficiency of
   Scientific Automation", arXiv:2511.15671 (v1), https://arxiv.org/abs/2511.15671v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15671.MeasureUpdateErase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Learning Under a Finite Work Budget

Formalization of Section 3 ("Learning Under a Finite Work Budget") of Mihir Rao,
*Information Efficiency of Scientific Automation* (`arXiv:2511.15671v1`).

## Main declarations

- `Papers.arxiv_2511_15671.avgRoundWork`,
  `Papers.arxiv_2511_15671.tau_mul_avgRoundWork_eq_totalWork`,
  `Papers.arxiv_2511_15671.tau_eq_totalWork_div_avgRoundWork`: average per-round work
  $\langle W_t \rangle = W_{\mathrm{tot}} / \tau$ across $\tau$ rounds.
- `Papers.arxiv_2511_15671.cumulativeMutualInfo_le_budget_sub_outcomeEntropy`,
  `Papers.arxiv_2511_15671.unpartitionedInfoBound`,
  `Papers.arxiv_2511_15671.cumulativeMutualInfo_le_unpartitionedInfoBound`: finite-budget
  information tradeoff $I_{1:\tau} \le \min\{H(\Theta_0), \beta W_{\mathrm{tot}} - \sum_t H(Y_t)\}$.
- `Papers.arxiv_2511_15671.unpartitionedEfficiencyBound`,
  `Papers.arxiv_2511_15671.infoWorkEfficiency_le_unpartitionedEfficiencyBound`,
  `Papers.arxiv_2511_15671.unpartitionedEfficiencyBound_le_one`,
  `Papers.arxiv_2511_15671.unpartitionedEfficiencyBound_eq_priorLimited`,
  `Papers.arxiv_2511_15671.unpartitionedEfficiencyBound_eq_budgetLimited`: unpartitioned
  efficiency bound $\eta_\tau^{(\mathrm{unpart})} \le \min\{H(\Theta_0)/(\beta W_{\mathrm{tot}}),
  1 - (\sum_t H(Y_t))/(\beta W_{\mathrm{tot}})\}$ and its prior-limited vs. budget-limited regimes.

## Source correspondence

In `main.tex` (Section 3, lines 105-140):
- Equations at lines 108 and 113: `avgRoundWork`, `tau_mul_avgRoundWork_eq_totalWork`,
  `tau_eq_totalWork_div_avgRoundWork`.
- : `cumulativeMutualInfo_le_budget_sub_outcomeEntropy`,
  `cumulativeMutualInfo_le_budget_sub_of_roundWork`.
- : `unpartitionedInfoBound`,
  `cumulativeMutualInfo_le_unpartitionedInfoBound`.
-  and regime separation (lines 135-139):
  `unpartitionedEfficiencyBound`, `unpartitionedInfoBound_div_eq_unpartitionedEfficiencyBound`,
  `infoWorkEfficiency_le_unpartitionedEfficiencyBound`, `unpartitionedEfficiencyBound_le_one`,
  `unpartitionedEfficiencyBound_eq_priorLimited`, `unpartitionedEfficiencyBound_eq_budgetLimited`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2511_15671

open MeasureTheory InformationTheory

@[expose] public section
noncomputable section

/-! ### Finite Budget and Average Round Work -/

/-- Average work expended per round `⟨W_t⟩ = W_{tot} / τ` across `τ` rounds. -/
def avgRoundWork (W_tot : ℝ) (τ : ℕ) : ℝ :=
  W_tot / (τ : ℝ)

/-- Definitional unfolding of `avgRoundWork`. -/
lemma avgRoundWork_def (W_tot : ℝ) (τ : ℕ) :
    avgRoundWork W_tot τ = W_tot / (τ : ℝ) := rfl

/-- Total work equals `τ * ⟨W_t⟩` whenever `τ ≠ 0`. -/
theorem tau_mul_avgRoundWork_eq_totalWork {W_tot : ℝ} {τ : ℕ} (hτ : τ ≠ 0) :
    (τ : ℝ) * avgRoundWork W_tot τ = W_tot := by
  have hτ_real : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ
  rw [avgRoundWork_def, mul_div_cancel₀ _ hτ_real]

/-- Number of rounds equals `W_{tot} / ⟨W_t⟩` when `τ ≠ 0` and `W_{tot} ≠ 0`. -/
theorem tau_eq_totalWork_div_avgRoundWork {W_tot : ℝ} {τ : ℕ} (hτ : τ ≠ 0) (hW : W_tot ≠ 0) :
    (τ : ℝ) = W_tot / avgRoundWork W_tot τ := by
  have hτ_real : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ
  rw [avgRoundWork_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ hW]

/-- When `W_{tot} = ∑_{t=1}^τ W_t`, `avgRoundWork W_{tot} τ` equals the arithmetic mean
`(1 / τ) ∑_{t=1}^τ W_t`. -/
theorem avgRoundWork_eq_mean_of_sum {W_tot : ℝ} {τ : ℕ} {W : ℕ → ℝ}
    (hsum : W_tot = ∑ k ∈ Finset.range τ, W k) :
    avgRoundWork W_tot τ = (τ : ℝ)⁻¹ * ∑ k ∈ Finset.range τ, W k := by
  rw [avgRoundWork_def, hsum, div_eq_inv_mul]

/-! ### Budget-Information Tradeoff and Unpartitioned Efficiency Bound -/

/-- Budget-limited upper bound on cumulative mutual information (`eq:budget-upper`):
`I_{1:τ} ≤ β W_{tot} - ∑_{t=1}^τ H(Y_t)`. -/
theorem cumulativeMutualInfo_le_budget_sub_outcomeEntropy {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (P : Measure Ω) {kBT W_tot : ℝ} (hkBT : 0 < kBT)
    (hW : kBT * (cumulativeMutualInfo Θ Y U P + cumulativeOutcomeEntropy Y P) ≤ W_tot) :
    cumulativeMutualInfo Θ Y U P ≤
      invTemp kBT * W_tot - cumulativeOutcomeEntropy Y P := by
  have hmul := mul_le_mul_of_nonneg_left hW (invTemp_pos hkBT).le
  rw [← mul_assoc, invTemp_mul_self hkBT.ne', one_mul] at hmul
  linarith

/-- Budget-limited upper bound deduced directly from per-round Sagawa-Ueda/Landauer work bounds
`W_t ≥ k_B T (I_t + H(Y_t))` and budget exhaustion `W_{tot} = ∑_{t=1}^τ W_t`. -/
theorem cumulativeMutualInfo_le_budget_sub_of_roundWork {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (P : Measure Ω) {kBT W_tot : ℝ} (hkBT : 0 < kBT)
    (W : ℕ → ℝ) (hsum : W_tot = ∑ k ∈ Finset.range τ, W k)
    (hW : ∀ (k : ℕ) (hk : k < τ), kBT * roundEntropyBound Θ Y U P k hk ≤ W k) :
    cumulativeMutualInfo Θ Y U P ≤
      invTemp kBT * W_tot - cumulativeOutcomeEntropy Y P := by
  refine cumulativeMutualInfo_le_budget_sub_outcomeEntropy Θ Y U P hkBT ?_
  rw [hsum]
  exact totalWork_ge_sum_roundEntropyBound Θ Y U P W hW

/-- Unpartitioned information upper bound `min { H(Θ_0), β W_{tot} - ∑_{t=1}^τ H(Y_t) }`. -/
def unpartitionedInfoBound (H_prior beta W_tot H_Y_tot : ℝ) : ℝ :=
  min H_prior (beta * W_tot - H_Y_tot)

/-- Definitional unfolding of `unpartitionedInfoBound`. -/
lemma unpartitionedInfoBound_def (H_prior beta W_tot H_Y_tot : ℝ) :
    unpartitionedInfoBound H_prior beta W_tot H_Y_tot = min H_prior (beta * W_tot - H_Y_tot) := rfl

/-- Fundamental budget-information tradeoff for any unpartitioned strategy (`eq:unpart-I-upper`):
`I_{1:τ} ≤ min { H(Θ_0), β W_{tot} - ∑_{t=1}^τ H(Y_t) }`. -/
theorem cumulativeMutualInfo_le_unpartitionedInfoBound {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (hadapt : IsAdaptedControls Θ Y U P) {kBT W_tot : ℝ} (hkBT : 0 < kBT)
    (hW : kBT * (cumulativeMutualInfo Θ Y U P + cumulativeOutcomeEntropy Y P) ≤ W_tot) :
    cumulativeMutualInfo Θ Y U P ≤
      unpartitionedInfoBound (shannonEntropyRVReal Θ P) (invTemp kBT) W_tot
        (cumulativeOutcomeEntropy Y P) := by
  rw [unpartitionedInfoBound_def]
  exact le_min
    (cumulativeMutualInfo_le_prior hΘ hY hU hadapt)
    (cumulativeMutualInfo_le_budget_sub_outcomeEntropy Θ Y U P hkBT hW)

/-- Unpartitioned efficiency upper bound
`min { H(Θ_0) / (β W_{tot}), 1 - (∑_{t=1}^τ H(Y_t)) / (β W_{tot}) }`. -/
def unpartitionedEfficiencyBound (H_prior beta W_tot H_Y_tot : ℝ) : ℝ :=
  min (H_prior / (beta * W_tot)) (1 - H_Y_tot / (beta * W_tot))

/-- Definitional unfolding of `unpartitionedEfficiencyBound`. -/
lemma unpartitionedEfficiencyBound_def (H_prior beta W_tot H_Y_tot : ℝ) :
    unpartitionedEfficiencyBound H_prior beta W_tot H_Y_tot =
      min (H_prior / (beta * W_tot)) (1 - H_Y_tot / (beta * W_tot)) := rfl

/-- Dividing `unpartitionedInfoBound` by `β W_{tot} > 0` yields `unpartitionedEfficiencyBound`. -/
theorem unpartitionedInfoBound_div_eq_unpartitionedEfficiencyBound
    {H_prior beta W_tot H_Y_tot : ℝ} (hden : 0 < beta * W_tot) :
    unpartitionedInfoBound H_prior beta W_tot H_Y_tot / (beta * W_tot) =
      unpartitionedEfficiencyBound H_prior beta W_tot H_Y_tot := by
  rw [unpartitionedInfoBound_def, unpartitionedEfficiencyBound_def,
    ← min_div_div_right hden.le, sub_div, div_self hden.ne']

/-- Unpartitioned efficiency upper bound (`eq:unpart-eta-upper`):
`η_τ^{(unpart)} = I_{1:τ} / (β W_{tot}) ≤ min { H(Θ_0) / (β W_{tot}),
1 - (∑_{t=1}^τ H(Y_t)) / (β W_{tot}) }`. -/
theorem infoWorkEfficiency_le_unpartitionedEfficiencyBound {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (hadapt : IsAdaptedControls Θ Y U P) {kBT W_tot : ℝ} (hkBT : 0 < kBT) (hW_pos : 0 < W_tot)
    (hW : kBT * (cumulativeMutualInfo Θ Y U P + cumulativeOutcomeEntropy Y P) ≤ W_tot) :
    infoWorkEfficiency (cumulativeMutualInfo Θ Y U P) (invTemp kBT) W_tot ≤
      unpartitionedEfficiencyBound (shannonEntropyRVReal Θ P) (invTemp kBT) W_tot
        (cumulativeOutcomeEntropy Y P) := by
  have hden : 0 < invTemp kBT * W_tot := mul_pos (invTemp_pos hkBT) hW_pos
  rw [infoWorkEfficiency_def, ← unpartitionedInfoBound_div_eq_unpartitionedEfficiencyBound hden]
  exact div_le_div_of_nonneg_right
    (cumulativeMutualInfo_le_unpartitionedInfoBound hΘ hY hU hadapt hkBT hW) hden.le

/-- Whenever outcome entropy is nonnegative and `β W_{tot} > 0`,
`unpartitionedEfficiencyBound ≤ 1`. -/
theorem unpartitionedEfficiencyBound_le_one {H_prior beta W_tot H_Y_tot : ℝ}
    (hden : 0 < beta * W_tot) (hHY : 0 ≤ H_Y_tot) :
    unpartitionedEfficiencyBound H_prior beta W_tot H_Y_tot ≤ 1 := by
  rw [unpartitionedEfficiencyBound_def]
  have hnonneg : 0 ≤ H_Y_tot / (beta * W_tot) := div_nonneg hHY hden.le
  exact le_trans (min_le_right _ _) (by linarith)

/-- **Prior-limited regime** (Section 3, line 137): when `β W_{tot} - ∑_t H(Y_t) ≥ H(Θ_0)`
with `β W_{tot} > 0`, the efficiency bound saturates at `H(Θ_0) / (β W_{tot})`. -/
theorem unpartitionedEfficiencyBound_eq_priorLimited {H_prior beta W_tot H_Y_tot : ℝ}
    (hden : 0 < beta * W_tot) (hregime : H_prior ≤ beta * W_tot - H_Y_tot) :
    unpartitionedEfficiencyBound H_prior beta W_tot H_Y_tot = H_prior / (beta * W_tot) := by
  rw [← unpartitionedInfoBound_div_eq_unpartitionedEfficiencyBound hden,
    unpartitionedInfoBound_def, min_eq_left hregime]

/-- **Budget-limited regime** (Section 3, line 138): when `β W_{tot} - ∑_t H(Y_t) ≤ H(Θ_0)`
with `β W_{tot} > 0`, the efficiency bound equals `1 - (∑_t H(Y_t)) / (β W_{tot})`. -/
theorem unpartitionedEfficiencyBound_eq_budgetLimited {H_prior beta W_tot H_Y_tot : ℝ}
    (hden : 0 < beta * W_tot) (hregime : beta * W_tot - H_Y_tot ≤ H_prior) :
    unpartitionedEfficiencyBound H_prior beta W_tot H_Y_tot = 1 - H_Y_tot / (beta * W_tot) := by
  rw [← unpartitionedInfoBound_div_eq_unpartitionedEfficiencyBound hden,
    unpartitionedInfoBound_def, min_eq_right hregime, sub_div, div_self hden.ne']

end
end

end Papers.arxiv_2511_15671
