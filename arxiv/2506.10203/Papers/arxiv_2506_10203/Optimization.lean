module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisia Medvedeva, Alessio Franci, Fernando
   Castaños, "Formalizing Neuromorphic Control Systems: A General Proposal and A Rhythmic Case
   Study", arXiv:2506.10203 (v1), https://arxiv.org/abs/2506.10203. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10203.SlowDynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimax Parameter Optimization for Neuromorphic Adaptation

This module formalizes Section 4.3 (Parameter Optimization) and the Conclusions remark on
coincidence with the bifurcation gain of Taisia Medvedeva, Alessio Franci, and Fernando Castaños,
*Formalizing Neuromorphic Control Systems: A General Proposal and A Rhythmic Case Study*
(`arXiv:2506.10203v1`), on top of `Papers.«arxiv-2506.10203».SlowDynamics`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2506.10203».costJs`, `Papers.«arxiv-2506.10203».costJu`,
  `Papers.«arxiv-2506.10203».costJ`, `Papers.«arxiv-2506.10203».worstCaseCostJ`, and
  `Papers.«arxiv-2506.10203».gammaOpt`: steady-state and oscillatory slow-dynamics performance
  indices, piecewise performance index $J(\gamma, \beta^\star, c)$, worst-case cost
  $\sup_{\beta^\star \in [\underline{\beta}, \overline{\beta}]} J(\gamma, \beta^\star, c)$, and
  minimax optimal gain $\gamma_{\mathrm{opt}}$.
* `Papers.«arxiv-2506.10203».costJs_eq_coeffs`, `Papers.«arxiv-2506.10203».costJu_eq_coeffs`,
  `Papers.«arxiv-2506.10203».costJs_le_costJs_of_le`, and
  `Papers.«arxiv-2506.10203».costJu_le_costJu_of_le`: algebraic coefficient representations and
  monotonicity with respect to $\beta^\star$.
* `Papers.«arxiv-2506.10203».worstCaseCostJ_of_lt`,
  `Papers.«arxiv-2506.10203».worstCaseCostJ_of_mem_Ioc`, and
  `Papers.«arxiv-2506.10203».worstCaseCostJ_of_le`: exhaustive three-case evaluation of the inner
  supremum over $[\underline{\beta}, \overline{\beta}]$.
* `Papers.«arxiv-2506.10203».prop_optimization`: exact minimax optimality of
  $\gamma_{\mathrm{opt}}$ over $\gamma > 0$.
* `Papers.«arxiv-2506.10203».gammaOpt_eq_gammaBifurcation_of_eq` and
  `Papers.«arxiv-2506.10203».costJ_gammaOpt_eq_zero_of_eq`: coincidence of the minimax optimal gain
  with the bifurcation gain $\gamma^\star$ and vanishing cost when
  $\underline{\beta} = \overline{\beta} = \beta^\star$.
* `Papers.«arxiv-2506.10203».prop_optimization_benchmark_witness`: non-vacuity and exact
  evaluation witnesses on concrete positive parameters, including the benchmark values
  $\omega^\star = 8, \underline{\beta} = 0.0732, \overline{\beta} = 0.2288, c = 1$ and an exact
  rational-value instantiation at $\omega^\star = \pi, \underline{\beta} = 1,
  \overline{\beta} = 4, c = \ln 4$.

## Source correspondence

* Section 4.3, `eq:J`, `eq:optim`, `eq:gamma_opt`, and Proposition 7 (`prop:optimization`)
  (`main.tex:681-748`): `costJs`, `costJu`, `costJ`,
  `worstCaseCostJ`, `gammaOpt`, `costJs_eq_coeffs`, `costJu_eq_coeffs`, `costJs_le_costJs_of_le`,
  `costJu_le_costJu_of_le`, `worstCaseCostJ_of_lt`, `worstCaseCostJ_of_le`,
  `worstCaseCostJ_of_mem_Ioc`, `prop_optimization`
* Section 4.3, Figure 5 (`fig:beta_surface`) (`main.tex:762-770`):
  `prop_optimization_benchmark_witness`
* Section 1 & Section 5, Conclusions remark on coincidence with the bifurcation point
  (`main.tex:71, 781`): `gammaOpt_eq_gammaBifurcation_of_eq`,
  `costJ_gammaOpt_eq_zero_of_eq`
-/

public section

namespace Papers.arxiv_2506_10203

open Set Filter Topology

/-! ### Slow-dynamics performance indices and optimal adaptation gain -/

/-- Steady-state error cost index
$J_{\mathrm{s}}(\gamma, \beta^\star, c) = \beta^\star -
\gamma \frac{e^{-c\pi/(2\omega^\star)}}{1 - e^{-c\pi/\omega^\star}}$ in the stable-equilibrium
regime $g_2 \le g_0$. -/
noncomputable def costJs (ω_star γ β_star c : ℝ) : ℝ :=
  β_star -
    γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
      (1 - Real.exp (-c * (Real.pi / ω_star))))

@[simp]
lemma costJs_apply (ω_star γ β_star c : ℝ) :
    costJs ω_star γ β_star c =
      β_star -
        γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
          (1 - Real.exp (-c * (Real.pi / ω_star)))) := by
  rfl

/-- Ultimate-bound cost index
$J_{\mathrm{u}}(\gamma, \beta^\star, c) =
\frac{(1 - e^{-c\pi/\omega^\star})\beta^\star + \gamma e^{-c\pi/(2\omega^\star)}}{1 +
e^{-c\pi/\omega^\star}}$ in the oscillatory regime $g_2 > g_0$. -/
noncomputable def costJu (ω_star γ β_star c : ℝ) : ℝ :=
  ((1 - Real.exp (-c * (Real.pi / ω_star))) * β_star +
      γ * Real.exp (-c * (Real.pi / (2 * ω_star)))) /
    (1 + Real.exp (-c * (Real.pi / ω_star)))

@[simp]
lemma costJu_apply (ω_star γ β_star c : ℝ) :
    costJu ω_star γ β_star c =
      ((1 - Real.exp (-c * (Real.pi / ω_star))) * β_star +
          γ * Real.exp (-c * (Real.pi / (2 * ω_star)))) /
        (1 + Real.exp (-c * (Real.pi / ω_star))) := by
  rfl

/-- Piecewise slow-dynamics performance index $J(\gamma, \beta^\star, c)$, equal to
$J_{\mathrm{s}}(\gamma, \beta^\star, c)$ when
$\beta^\star \ge \gamma \frac{e^{-c\pi/(2\omega^\star)}}{1 - e^{-c\pi/\omega^\star}}$ and
$J_{\mathrm{u}}(\gamma, \beta^\star, c)$ otherwise. -/
noncomputable def costJ (ω_star γ β_star c : ℝ) : ℝ :=
  if γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
      (1 - Real.exp (-c * (Real.pi / ω_star)))) ≤ β_star then
    costJs ω_star γ β_star c
  else
    costJu ω_star γ β_star c

lemma costJ_def (ω_star γ β_star c : ℝ) :
    costJ ω_star γ β_star c =
      if γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
          (1 - Real.exp (-c * (Real.pi / ω_star)))) ≤ β_star then
        costJs ω_star γ β_star c
      else
        costJu ω_star γ β_star c := by
  rfl

/-- In the stable-equilibrium regime
$\beta^\star \ge \gamma \frac{e^{-c\pi/(2\omega^\star)}}{1 - e^{-c\pi/\omega^\star}}$, the
performance index $J(\gamma, \beta^\star, c)$ equals $J_{\mathrm{s}}(\gamma, \beta^\star, c)$. -/
lemma costJ_of_le {ω_star γ β_star c : ℝ}
    (h :
      γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
        (1 - Real.exp (-c * (Real.pi / ω_star)))) ≤ β_star) :
    costJ ω_star γ β_star c = costJs ω_star γ β_star c := by
  rw [costJ_def]
  exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot h).elim)

/-- In the oscillatory regime
$\beta^\star < \gamma \frac{e^{-c\pi/(2\omega^\star)}}{1 - e^{-c\pi/\omega^\star}}$, the
performance index $J(\gamma, \beta^\star, c)$ equals $J_{\mathrm{u}}(\gamma, \beta^\star, c)$. -/
lemma costJ_of_lt {ω_star γ β_star c : ℝ}
    (h :
      β_star <
        γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
          (1 - Real.exp (-c * (Real.pi / ω_star))))) :
    costJ ω_star γ β_star c = costJu ω_star γ β_star c := by
  rw [costJ_def]
  exact ite_eq_right_iff.mpr (fun hle ↦ by linarith)

/-- Worst-case performance index
$\sup_{\beta^\star \in [\underline{\beta}, \overline{\beta}]} J(\gamma, \beta^\star, c)$ over the
uncertainty interval $[\underline{\beta}, \overline{\beta}]$. -/
noncomputable def worstCaseCostJ (ω_star β_min β_max c γ : ℝ) : ℝ :=
  sSup ((fun β_star ↦ costJ ω_star γ β_star c) '' Icc β_min β_max)

lemma worstCaseCostJ_def (ω_star β_min β_max c γ : ℝ) :
    worstCaseCostJ ω_star β_min β_max c γ =
      sSup ((fun β_star ↦ costJ ω_star γ β_star c) '' Icc β_min β_max) := by
  rfl

/-- Optimal adaptation gain
$\gamma_{\mathrm{opt}} = \max\left\{\overline{\beta}\frac{1 - e^{-2c\pi/\omega^\star}}{3e^{-c\pi/
(2\omega^\star)} - e^{-3c\pi/(2\omega^\star)}},
\underline{\beta}\frac{1 - e^{-c\pi/\omega^\star}}{e^{-c\pi/(2\omega^\star)}}\right\}$ solving the
minimax optimization problem. -/
noncomputable def gammaOpt (ω_star β_min β_max c : ℝ) : ℝ :=
  max
    (β_max * ((1 - Real.exp (-c * (2 * Real.pi / ω_star))) /
      (3 * Real.exp (-c * (Real.pi / (2 * ω_star))) -
        Real.exp (-c * (3 * Real.pi / (2 * ω_star))))))
    (β_min * ((1 - Real.exp (-c * (Real.pi / ω_star))) /
      Real.exp (-c * (Real.pi / (2 * ω_star)))))

lemma gammaOpt_def (ω_star β_min β_max c : ℝ) :
    gammaOpt ω_star β_min β_max c =
      max
        (β_max * ((1 - Real.exp (-c * (2 * Real.pi / ω_star))) /
          (3 * Real.exp (-c * (Real.pi / (2 * ω_star))) -
            Real.exp (-c * (3 * Real.pi / (2 * ω_star))))))
        (β_min * ((1 - Real.exp (-c * (Real.pi / ω_star))) /
          Real.exp (-c * (Real.pi / (2 * ω_star))))) := by
  rfl

/-- Representation of $J_{\mathrm{s}}(\gamma, \beta^\star, c)$ in terms of $g_0, g_1, g_2$:
for $c > 0$ and $\omega^\star > 0$, $J_{\mathrm{s}} = (g_0 - g_2)/(1 - g_1)$. -/
theorem costJs_eq_coeffs {c ω_star : ℝ} (hc : 0 < c) (hω : 0 < ω_star) (γ β_star : ℝ) :
    costJs ω_star γ β_star c =
      (coeffG0 c ω_star β_star - coeffG2 c ω_star γ) / (1 - coeffG1 c ω_star) := by
  have hg1 : coeffG1 c ω_star < 1 := coeffG1_lt_one hc hω
  rw [coeffG1_apply] at hg1
  have h1 : 1 - Real.exp (-c * (Real.pi / ω_star)) ≠ 0 := ne_of_gt (sub_pos.mpr hg1)
  rw [costJs_apply, coeffG0_apply, coeffG1_apply, coeffG2_apply, sub_div,
    mul_div_cancel_left₀ β_star h1, mul_div_assoc]

/-- Representation of $J_{\mathrm{u}}(\gamma, \beta^\star, c)$ in terms of $g_0, g_1, g_2$:
$J_{\mathrm{u}} = (g_0 + g_2)/(1 + g_1)$. -/
theorem costJu_eq_coeffs (c ω_star γ β_star : ℝ) :
    costJu ω_star γ β_star c =
      (coeffG0 c ω_star β_star + coeffG2 c ω_star γ) / (1 + coeffG1 c ω_star) := by
  rw [costJu_apply, coeffG0_apply, coeffG1_apply, coeffG2_apply]

private lemma exp_half_period_powers (c ω_star : ℝ) :
    let a := Real.exp (-c * (Real.pi / (2 * ω_star)))
    Real.exp (-c * (Real.pi / ω_star)) = a ^ 2 ∧
      Real.exp (-c * (3 * Real.pi / (2 * ω_star))) = a ^ 3 ∧
      Real.exp (-c * (2 * Real.pi / ω_star)) = a ^ 4 := by
  intro a
  have h2 : -c * (Real.pi / ω_star) = (2 : ℕ) * (-c * (Real.pi / (2 * ω_star))) := by
    push_cast; ring
  have h3 : -c * (3 * Real.pi / (2 * ω_star)) = (3 : ℕ) * (-c * (Real.pi / (2 * ω_star))) := by
    push_cast; ring
  have h4 : -c * (2 * Real.pi / ω_star) = (4 : ℕ) * (-c * (Real.pi / (2 * ω_star))) := by
    push_cast; ring
  exact ⟨h2 ▸ Real.exp_nat_mul _ 2, h3 ▸ Real.exp_nat_mul _ 3, h4 ▸ Real.exp_nat_mul _ 4⟩

/-- Monotonicity of $J_{\mathrm{s}}(\gamma, \beta^\star, c)$ with respect to $\beta^\star$. -/
lemma costJs_le_costJs_of_le (ω_star γ c : ℝ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    costJs ω_star γ β₁ c ≤ costJs ω_star γ β₂ c := by
  rw [costJs_apply, costJs_apply]
  linarith

/-- Monotonicity of $J_{\mathrm{u}}(\gamma, \beta^\star, c)$ with respect to $\beta^\star$ for
$c > 0$ and $\omega^\star > 0$. -/
lemma costJu_le_costJu_of_le {ω_star c : ℝ} (hc : 0 < c) (hω : 0 < ω_star) (γ : ℝ)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    costJu ω_star γ β₁ c ≤ costJu ω_star γ β₂ c := by
  rw [costJu_apply, costJu_apply]
  have hg1_pos : 0 < Real.exp (-c * (Real.pi / ω_star)) := Real.exp_pos _
  have hg1_lt : Real.exp (-c * (Real.pi / ω_star)) < 1 := by
    simpa [coeffG1_apply] using coeffG1_lt_one hc hω
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith

/-! ### Inner supremum three-case analysis -/

/-- Inner supremum in the oscillatory regime: when
$\overline{\beta} < \gamma \frac{e^{-c\pi/(2\omega^\star)}}{1 - e^{-c\pi/\omega^\star}}$ and
$\underline{\beta} \le \overline{\beta}$, the worst-case cost over
$[\underline{\beta}, \overline{\beta}]$ is $J_{\mathrm{u}}(\gamma, \overline{\beta}, c)$. -/
theorem worstCaseCostJ_of_lt {ω_star β_min β_max c γ : ℝ}
    (hc : 0 < c) (hω : 0 < ω_star) (hβ : β_min ≤ β_max)
    (hcase :
      β_max <
        γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
          (1 - Real.exp (-c * (Real.pi / ω_star))))) :
    worstCaseCostJ ω_star β_min β_max c γ = costJu ω_star γ β_max c := by
  rw [worstCaseCostJ_def]
  have hmax_mem : β_max ∈ Icc β_min β_max := ⟨hβ, le_refl _⟩
  have hmax_val : costJ ω_star γ β_max c = costJu ω_star γ β_max c := costJ_of_lt hcase
  have hub :
      ∀ y ∈ (fun β_star ↦ costJ ω_star γ β_star c) '' Icc β_min β_max,
        y ≤ costJu ω_star γ β_max c := by
    rintro _ ⟨β_star, ⟨_, hhi⟩, rfl⟩
    dsimp only
    rw [costJ_of_lt (lt_of_le_of_lt hhi hcase)]
    exact costJu_le_costJu_of_le hc hω γ hhi
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨β_max, hmax_mem, rfl⟩⟩ hub
  · rw [← hmax_val]
    exact le_csSup ⟨costJu ω_star γ β_max c, hub⟩ ⟨β_max, hmax_mem, rfl⟩

/-- Inner supremum in the stable-equilibrium regime: when
$\gamma \frac{e^{-c\pi/(2\omega^\star)}}{1 - e^{-c\pi/\omega^\star}} \le \underline{\beta}$ and
$\underline{\beta} \le \overline{\beta}$, the worst-case cost over
$[\underline{\beta}, \overline{\beta}]$ is $J_{\mathrm{s}}(\gamma, \overline{\beta}, c)$. -/
theorem worstCaseCostJ_of_le {ω_star β_min β_max c γ : ℝ}
    (hβ : β_min ≤ β_max)
    (hcase :
      γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
        (1 - Real.exp (-c * (Real.pi / ω_star)))) ≤ β_min) :
    worstCaseCostJ ω_star β_min β_max c γ = costJs ω_star γ β_max c := by
  rw [worstCaseCostJ_def]
  have hmax_mem : β_max ∈ Icc β_min β_max := ⟨hβ, le_refl _⟩
  have hmax_val : costJ ω_star γ β_max c = costJs ω_star γ β_max c :=
    costJ_of_le (le_trans hcase hβ)
  have hub :
      ∀ y ∈ (fun β_star ↦ costJ ω_star γ β_star c) '' Icc β_min β_max,
        y ≤ costJs ω_star γ β_max c := by
    rintro _ ⟨β_star, ⟨hlo, hhi⟩, rfl⟩
    dsimp only
    rw [costJ_of_le (le_trans hcase hlo)]
    exact costJs_le_costJs_of_le ω_star γ c hhi
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨β_max, hmax_mem, rfl⟩⟩ hub
  · rw [← hmax_val]
    exact le_csSup ⟨costJs ω_star γ β_max c, hub⟩ ⟨β_max, hmax_mem, rfl⟩

/-- Inner supremum in the mixed regime: when
$\underline{\beta} < \gamma \frac{e^{-c\pi/(2\omega^\star)}}{1 - e^{-c\pi/\omega^\star}} \le
\overline{\beta}$, the worst-case cost over $[\underline{\beta}, \overline{\beta}]$ is
$\max\left\{J_{\mathrm{u}}\left(\gamma,
\gamma \frac{e^{-c\pi/(2\omega^\star)}}{1 - e^{-c\pi/\omega^\star}}, c\right),
J_{\mathrm{s}}(\gamma, \overline{\beta}, c)\right\}$. -/
theorem worstCaseCostJ_of_mem_Ioc {ω_star β_min β_max c γ : ℝ}
    (hc : 0 < c) (hω : 0 < ω_star)
    (hlo_lt :
      β_min <
        γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
          (1 - Real.exp (-c * (Real.pi / ω_star)))))
    (hhi_le :
      γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
        (1 - Real.exp (-c * (Real.pi / ω_star)))) ≤ β_max) :
    let β_th :=
      γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
        (1 - Real.exp (-c * (Real.pi / ω_star))))
    worstCaseCostJ ω_star β_min β_max c γ =
      max (costJu ω_star γ β_th c) (costJs ω_star γ β_max c) := by
  intro β_th
  rw [worstCaseCostJ_def]
  let S := (fun β_star ↦ costJ ω_star γ β_star c) '' Icc β_min β_max
  let M := max (costJu ω_star γ β_th c) (costJs ω_star γ β_max c)
  have hβ : β_min ≤ β_max := le_of_lt (lt_of_lt_of_le hlo_lt hhi_le)
  have hmax_mem : β_max ∈ Icc β_min β_max := ⟨hβ, le_refl _⟩
  have hub : ∀ y ∈ S, y ≤ M := by
    rintro _ ⟨β_star, ⟨_, hhi⟩, rfl⟩
    dsimp only
    rcases le_or_gt β_th β_star with hth | hth
    · rw [costJ_of_le hth]
      exact le_trans (costJs_le_costJs_of_le ω_star γ c hhi) (le_max_right _ _)
    · rw [costJ_of_lt hth]
      exact le_trans (costJu_le_costJu_of_le hc hω γ (le_of_lt hth)) (le_max_left _ _)
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨β_max, hmax_mem, rfl⟩⟩ hub
  · apply max_le
    · by_contra hnot
      push Not at hnot
      let Δ := costJu ω_star γ β_th c - sSup S
      have hΔ_pos : 0 < Δ := sub_pos.mpr hnot
      let β₀ := max β_min (β_th - Δ / 2)
      have hβ₀_lt : β₀ < β_th := max_lt hlo_lt (by linarith)
      have hβ₀_mem : β₀ ∈ Icc β_min β_max :=
        ⟨le_max_left _ _, le_trans (le_of_lt hβ₀_lt) hhi_le⟩
      have hle_sup : costJu ω_star γ β₀ c ≤ sSup S := by
        rw [← costJ_of_lt hβ₀_lt]
        exact le_csSup ⟨M, hub⟩ ⟨β₀, hβ₀_mem, rfl⟩
      have hg1_pos : 0 < Real.exp (-c * (Real.pi / ω_star)) := Real.exp_pos _
      have hg1_lt : Real.exp (-c * (Real.pi / ω_star)) < 1 := by
        simpa [coeffG1_apply] using coeffG1_lt_one hc hω
      have hdiff_β : β_th - β₀ ≤ Δ / 2 := by
        have : β_th - Δ / 2 ≤ β₀ := le_max_right _ _
        linarith
      have hslope : costJu ω_star γ β_th c - costJu ω_star γ β₀ c ≤ β_th - β₀ := by
        rw [costJu_apply, costJu_apply]
        have h1 : 0 < 1 + Real.exp (-c * (Real.pi / ω_star)) := by linarith
        have hsub :
            ((1 - Real.exp (-c * (Real.pi / ω_star))) * β_th +
                γ * Real.exp (-c * (Real.pi / (2 * ω_star)))) /
              (1 + Real.exp (-c * (Real.pi / ω_star))) -
            ((1 - Real.exp (-c * (Real.pi / ω_star))) * β₀ +
                γ * Real.exp (-c * (Real.pi / (2 * ω_star)))) /
              (1 + Real.exp (-c * (Real.pi / ω_star))) =
            ((1 - Real.exp (-c * (Real.pi / ω_star))) * (β_th - β₀)) /
              (1 + Real.exp (-c * (Real.pi / ω_star))) := by ring
        rw [hsub, div_le_iff₀ h1]
        have hpos_diff : 0 < β_th - β₀ := sub_pos.mpr hβ₀_lt
        nlinarith
      dsimp [Δ] at hdiff_β
      linarith
    · rw [← costJ_of_le hhi_le]
      exact le_csSup ⟨M, hub⟩ ⟨β_max, hmax_mem, rfl⟩

/-! ### Main minimax optimization theorem -/

/-- Solution of the minimax parameter optimization problem
$\min_{\gamma > 0} \sup_{\beta^\star \in [\underline{\beta}, \overline{\beta}]}
J(\gamma, \beta^\star, c)$ for $c > 0$, $\omega^\star > 0$,
$\underline{\beta} \le \overline{\beta}$, and $\overline{\beta} > 0$:
1. The optimal gain $\gamma_{\mathrm{opt}} = \mathrm{gammaOpt}(\omega^\star, \underline{\beta},
   \overline{\beta}, c)$ is strictly positive.
2. At $\gamma = \gamma_{\mathrm{opt}}$, the worst-case cost equals
   $J(\gamma_{\mathrm{opt}}, \overline{\beta}, c) =
   J_{\mathrm{s}}(\gamma_{\mathrm{opt}}, \overline{\beta}, c)$.
3. For every $\gamma > 0$, $J(\gamma_{\mathrm{opt}}, \overline{\beta}, c) \le
   \sup_{\beta^\star \in [\underline{\beta}, \overline{\beta}]} J(\gamma, \beta^\star, c)$.
4. Consequently, $\inf_{\gamma > 0} \sup_{\beta^\star \in [\underline{\beta}, \overline{\beta}]}
   J(\gamma, \beta^\star, c) = J(\gamma_{\mathrm{opt}}, \overline{\beta}, c)$. -/
theorem prop_optimization {ω_star β_min β_max c : ℝ}
    (hc : 0 < c) (hω : 0 < ω_star) (hβ_le : β_min ≤ β_max)
    (hβ_pos : 0 < β_max) :
    let γ_opt := gammaOpt ω_star β_min β_max c
    0 < γ_opt ∧
      worstCaseCostJ ω_star β_min β_max c γ_opt = costJ ω_star γ_opt β_max c ∧
      (∀ γ > 0, costJ ω_star γ_opt β_max c ≤ worstCaseCostJ ω_star β_min β_max c γ) ∧
      sInf (worstCaseCostJ ω_star β_min β_max c '' Ioi 0) = costJ ω_star γ_opt β_max c := by
  intro γ_opt
  let a := Real.exp (-c * (Real.pi / (2 * ω_star)))
  rcases exp_half_period_powers c ω_star with ⟨ha2, ha3, ha4⟩
  change Real.exp (-c * (Real.pi / ω_star)) = a ^ 2 at ha2
  change Real.exp (-c * (3 * Real.pi / (2 * ω_star))) = a ^ 3 at ha3
  change Real.exp (-c * (2 * Real.pi / ω_star)) = a ^ 4 at ha4
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 1 := by
    dsimp [a]
    rw [Real.exp_lt_one_iff]
    have : 0 < Real.pi / (2 * ω_star) := div_pos Real.pi_pos (by linarith)
    nlinarith
  have ha2_lt : a ^ 2 < 1 := by nlinarith
  have h1_sub_a2 : 0 < 1 - a ^ 2 := sub_pos.mpr ha2_lt
  have h1_add_a2 : 0 < 1 + a ^ 2 := by nlinarith
  have h3_sub_a2 : 0 < 3 - a ^ 2 := by nlinarith
  have h3a_eq : 3 * a - a ^ 3 = a * (3 - a ^ 2) := by ring
  have h3a_sub_a3 : 0 < 3 * a - a ^ 3 := h3a_eq ▸ mul_pos ha_pos h3_sub_a2
  have h1_sub_a4 : 0 < 1 - a ^ 4 := by
    have : 1 - a ^ 4 = (1 - a ^ 2) * (1 + a ^ 2) := by ring
    rw [this]; exact mul_pos h1_sub_a2 h1_add_a2
  let r := a / (1 - a ^ 2)
  have hr_pos : 0 < r := div_pos ha_pos h1_sub_a2
  have hr_eq :
      Real.exp (-c * (Real.pi / (2 * ω_star))) /
        (1 - Real.exp (-c * (Real.pi / ω_star))) = r := by
    change a / (1 - Real.exp (-c * (Real.pi / ω_star))) = r
    rw [ha2]
  let γ_star := β_max * ((1 - a ^ 4) / (3 * a - a ^ 3))
  let γ_lo := β_min * ((1 - a ^ 2) / a)
  let γ_hi := β_max * ((1 - a ^ 2) / a)
  have hγ_opt_eq : γ_opt = max γ_star γ_lo := by
    dsimp [γ_opt, γ_star, γ_lo]
    rw [gammaOpt_def, ha2, ha3, ha4]
  have hγ_star_pos : 0 < γ_star := mul_pos hβ_pos (div_pos h1_sub_a4 h3a_sub_a3)
  have hγ_opt_pos : 0 < γ_opt :=
    hγ_opt_eq ▸ lt_of_lt_of_le hγ_star_pos (le_max_left _ _)
  have hγ_star_lt_hi : γ_star < γ_hi := by
    dsimp [γ_star, γ_hi]
    apply mul_lt_mul_of_pos_left _ hβ_pos
    rw [div_lt_div_iff₀ h3a_sub_a3 ha_pos]
    have hdiff :
        (1 - a ^ 2) * (3 * a - a ^ 3) - (1 - a ^ 4) * a = 2 * a * (1 - a ^ 2) ^ 2 := by ring
    have hpos : 0 < 2 * a * (1 - a ^ 2) ^ 2 := by positivity
    linarith
  have hγ_lo_le_hi : γ_lo ≤ γ_hi :=
    mul_le_mul_of_nonneg_right hβ_le (div_nonneg (le_of_lt h1_sub_a2) (le_of_lt ha_pos))
  have hγ_opt_le_hi : γ_opt ≤ γ_hi :=
    hγ_opt_eq ▸ max_le (le_of_lt hγ_star_lt_hi) hγ_lo_le_hi
  have hr_hi : γ_hi * r = β_max := by
    dsimp [γ_hi, r]; field_simp [ne_of_gt ha_pos, ne_of_gt h1_sub_a2]
  have hr_lo : γ_lo * r = β_min := by
    dsimp [γ_lo, r]; field_simp [ne_of_gt ha_pos, ne_of_gt h1_sub_a2]
  have hγ_opt_r_le : γ_opt * r ≤ β_max :=
    hr_hi ▸ mul_le_mul_of_nonneg_right hγ_opt_le_hi (le_of_lt hr_pos)
  have hcostJ_opt : costJ ω_star γ_opt β_max c = costJs ω_star γ_opt β_max c := by
    apply costJ_of_le
    rw [hr_eq]; exact hγ_opt_r_le
  have hJu_th_eq :
      ∀ γ : ℝ, costJu ω_star γ (γ * r) c = γ * (2 * a / (1 + a ^ 2)) := by
    intro γ
    rw [costJu_apply]
    change ((1 - Real.exp (-c * (Real.pi / ω_star))) * (γ * r) + γ * a) /
      (1 + Real.exp (-c * (Real.pi / ω_star))) = γ * (2 * a / (1 + a ^ 2))
    rw [ha2]; dsimp [r]
    field_simp [ne_of_gt h1_sub_a2, ne_of_gt h1_add_a2]; ring
  have hJs_eq : ∀ γ β_star : ℝ, costJs ω_star γ β_star c = β_star - γ * r := by
    intro γ β_star; rw [costJs_apply, hr_eq]
  have hbalance : γ_star * (2 * a / (1 + a ^ 2)) = β_max - γ_star * r := by
    dsimp [γ_star, r]
    rw [h3a_eq]
    field_simp [ne_of_gt ha_pos, ne_of_gt h3_sub_a2, ne_of_gt h1_add_a2, ne_of_gt h1_sub_a2]
    ring
  have hworst_opt :
      worstCaseCostJ ω_star β_min β_max c γ_opt = costJ ω_star γ_opt β_max c := by
    rw [hcostJ_opt]
    rcases le_or_gt γ_star γ_lo with hle_lo | hgt_lo
    · have hopt_lo : γ_opt = γ_lo := hγ_opt_eq ▸ max_eq_right hle_lo
      apply worstCaseCostJ_of_le hβ_le
      rw [hr_eq, hopt_lo, hr_lo]
    · have hopt_star : γ_opt = γ_star := hγ_opt_eq ▸ max_eq_left (le_of_lt hgt_lo)
      have hlo_lt :
          β_min <
            γ_opt * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
              (1 - Real.exp (-c * (Real.pi / ω_star)))) := by
        rw [hr_eq, hopt_star, ← hr_lo]
        exact mul_lt_mul_of_pos_right hgt_lo hr_pos
      have hhi_le :
          γ_opt * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
            (1 - Real.exp (-c * (Real.pi / ω_star)))) ≤ β_max := by
        rw [hr_eq]; exact hγ_opt_r_le
      have hcase2 := worstCaseCostJ_of_mem_Ioc hc hω hlo_lt hhi_le
      dsimp only at hcase2
      rw [hcase2]
      apply max_eq_right
      rw [hr_eq, hJu_th_eq, hJs_eq, hopt_star, hbalance]
  have hmin_all :
      ∀ γ > 0, costJ ω_star γ_opt β_max c ≤ worstCaseCostJ ω_star β_min β_max c γ := by
    intro γ hγ
    rw [hcostJ_opt]
    rcases le_or_gt γ γ_opt with hle_opt | hgt_opt
    · have hγ_r_le : γ * r ≤ β_max :=
        le_trans (mul_le_mul_of_nonneg_right hle_opt (le_of_lt hr_pos)) hγ_opt_r_le
      have hJ_γ : costJ ω_star γ β_max c = costJs ω_star γ β_max c := by
        apply costJ_of_le; rw [hr_eq]; exact hγ_r_le
      have hJs_le : costJs ω_star γ_opt β_max c ≤ costJs ω_star γ β_max c := by
        rw [hJs_eq, hJs_eq]
        have h1 : 0 < γ * r := mul_pos hγ hr_pos
        have h2 : γ * r ≤ γ_opt * r := mul_le_mul_of_nonneg_right hle_opt (le_of_lt hr_pos)
        linarith
      apply le_trans hJs_le
      rw [← hJ_γ, worstCaseCostJ_def]
      have hub :
          ∀ y ∈ (fun β_star ↦ costJ ω_star γ β_star c) '' Icc β_min β_max,
            y ≤ max (costJu ω_star γ β_max c) (costJs ω_star γ β_max c) := by
        rintro _ ⟨β_star, ⟨_, hhi⟩, rfl⟩
        dsimp only
        rw [costJ_def]
        split_ifs
        · exact le_trans (costJs_le_costJs_of_le ω_star γ c hhi) (le_max_right _ _)
        · exact le_trans (costJu_le_costJu_of_le hc hω γ hhi) (le_max_left _ _)
      exact le_csSup ⟨_, hub⟩ ⟨β_max, ⟨hβ_le, le_refl _⟩, rfl⟩
    · have hγ_gt_star : γ_star < γ :=
        lt_of_le_of_lt (le_max_left _ _) (hγ_opt_eq ▸ hgt_opt)
      have hγ_gt_lo : γ_lo < γ :=
        lt_of_le_of_lt (le_max_right _ _) (hγ_opt_eq ▸ hgt_opt)
      have hopt_ge_star : γ_star ≤ γ_opt := hγ_opt_eq ▸ le_max_left _ _
      have hJs_opt_le_star : costJs ω_star γ_opt β_max c ≤ costJs ω_star γ_star β_max c := by
        rw [hJs_eq, hJs_eq]
        have : γ_star * r ≤ γ_opt * r := mul_le_mul_of_nonneg_right hopt_ge_star (le_of_lt hr_pos)
        linarith
      rcases le_or_gt γ γ_hi with hle_hi | hgt_hi
      · have hlo_lt :
            β_min <
              γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
                (1 - Real.exp (-c * (Real.pi / ω_star)))) := by
          rw [hr_eq, ← hr_lo]; exact mul_lt_mul_of_pos_right hγ_gt_lo hr_pos
        have hhi_le :
            γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
              (1 - Real.exp (-c * (Real.pi / ω_star)))) ≤ β_max := by
          rw [hr_eq, ← hr_hi]; exact mul_le_mul_of_nonneg_right hle_hi (le_of_lt hr_pos)
        have hcase2 := worstCaseCostJ_of_mem_Ioc hc hω hlo_lt hhi_le
        dsimp only at hcase2
        rw [hcase2]
        apply le_trans hJs_opt_le_star
        apply le_trans _ (le_max_left _ _)
        rw [hr_eq, hJs_eq, ← hbalance, hJu_th_eq]
        have hpos_fac : 0 < 2 * a / (1 + a ^ 2) := div_pos (by linarith) h1_add_a2
        exact mul_le_mul_of_nonneg_right (le_of_lt hγ_gt_star) (le_of_lt hpos_fac)
      · have hhi_lt :
            β_max <
              γ * (Real.exp (-c * (Real.pi / (2 * ω_star))) /
                (1 - Real.exp (-c * (Real.pi / ω_star)))) := by
          rw [hr_eq, ← hr_hi]; exact mul_lt_mul_of_pos_right hgt_hi hr_pos
        rw [worstCaseCostJ_of_lt hc hω hβ_le hhi_lt]
        apply le_trans hJs_opt_le_star
        rw [hJs_eq, ← hbalance]
        have hJu_hi : costJu ω_star γ_hi (γ_hi * r) c ≤ costJu ω_star γ β_max c := by
          rw [hr_hi, costJu_apply, costJu_apply]
          apply div_le_div_of_nonneg_right _ (by linarith [Real.exp_pos (-c * (Real.pi / ω_star))])
          have : γ_hi * a ≤ γ * a := mul_le_mul_of_nonneg_right (le_of_lt hgt_hi) (le_of_lt ha_pos)
          linarith
        apply le_trans _ hJu_hi
        rw [hJu_th_eq]
        have hpos_fac : 0 < 2 * a / (1 + a ^ 2) := div_pos (by linarith) h1_add_a2
        exact mul_le_mul_of_nonneg_right (le_of_lt hγ_star_lt_hi) (le_of_lt hpos_fac)
  refine ⟨hγ_opt_pos, hworst_opt, hmin_all, ?_⟩
  apply le_antisymm
  · rw [← hworst_opt]
    apply csInf_le
    · refine ⟨costJ ω_star γ_opt β_max c, ?_⟩
      rintro _ ⟨γ, hγ, rfl⟩
      exact hmin_all γ hγ
    · exact ⟨γ_opt, hγ_opt_pos, rfl⟩
  · apply le_csInf
    · exact ⟨_, ⟨γ_opt, hγ_opt_pos, rfl⟩⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      exact hmin_all γ hγ

/-! ### Zero-uncertainty coincidence with the bifurcation gain and concrete witnesses -/

/-- When there is no burst-width uncertainty ($\underline{\beta} = \overline{\beta} = \beta^\star >
0$), the minimax optimal adaptation gain $\gamma_{\mathrm{opt}}(\omega^\star, \beta^\star,
\beta^\star, c)$ coincides identically with the bifurcation gain
$\gamma^\star = (e^{c\pi/(2\omega^\star)} - e^{-c\pi/(2\omega^\star)}) \beta^\star$. -/
theorem gammaOpt_eq_gammaBifurcation_of_eq {c ω_star β_star : ℝ}
    (hc : 0 < c) (hω : 0 < ω_star) (hβ : 0 < β_star) :
    gammaOpt ω_star β_star β_star c = gammaBifurcation c ω_star β_star := by
  let a := Real.exp (-c * (Real.pi / (2 * ω_star)))
  rcases exp_half_period_powers c ω_star with ⟨ha2, ha3, ha4⟩
  change Real.exp (-c * (Real.pi / ω_star)) = a ^ 2 at ha2
  change Real.exp (-c * (3 * Real.pi / (2 * ω_star))) = a ^ 3 at ha3
  change Real.exp (-c * (2 * Real.pi / ω_star)) = a ^ 4 at ha4
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 1 := by
    dsimp [a]
    rw [Real.exp_lt_one_iff]
    have : 0 < Real.pi / (2 * ω_star) := div_pos Real.pi_pos (by linarith)
    nlinarith
  have ha2_lt : a ^ 2 < 1 := by nlinarith
  have h3a_eq : 3 * a - a ^ 3 = a * (3 - a ^ 2) := by ring
  have h3a_pos : 0 < 3 * a - a ^ 3 := h3a_eq ▸ mul_pos ha_pos (by nlinarith)
  have hle :
      β_star * ((1 - a ^ 4) / (3 * a - a ^ 3)) ≤ β_star * ((1 - a ^ 2) / a) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hβ)
    rw [div_le_div_iff₀ h3a_pos ha_pos]
    have hdiff :
        (1 - a ^ 2) * (3 * a - a ^ 3) - (1 - a ^ 4) * a = 2 * a * (1 - a ^ 2) ^ 2 := by ring
    have hnonneg : 0 ≤ 2 * a * (1 - a ^ 2) ^ 2 := by positivity
    linarith
  rw [gammaOpt_def, ha2, ha3, ha4, max_eq_right hle, gammaBifurcation_apply]
  have hprod : Real.exp (c * (Real.pi / (2 * ω_star))) * a = 1 := by
    dsimp [a]
    rw [← Real.exp_add]
    have : c * (Real.pi / (2 * ω_star)) + -c * (Real.pi / (2 * ω_star)) = 0 := by ring
    rw [this, Real.exp_zero]
  have hinv : Real.exp (c * (Real.pi / (2 * ω_star))) = a⁻¹ :=
    eq_inv_of_mul_eq_one_left hprod
  rw [hinv]
  change β_star * ((1 - a ^ 2) / a) = (a⁻¹ - a) * β_star
  field_simp [ne_of_gt ha_pos]

/-- In the zero-uncertainty limit ($\underline{\beta} = \overline{\beta} = \beta^\star > 0$),
evaluating the slow-dynamics performance index at the minimax optimal gain
$\gamma_{\mathrm{opt}} = \gamma^\star$ yields zero cost. -/
theorem costJ_gammaOpt_eq_zero_of_eq {c ω_star β_star : ℝ}
    (hc : 0 < c) (hω : 0 < ω_star) (hβ : 0 < β_star) :
    costJ ω_star (gammaOpt ω_star β_star β_star c) β_star c = 0 := by
  let a := Real.exp (-c * (Real.pi / (2 * ω_star)))
  rcases exp_half_period_powers c ω_star with ⟨ha2, _, _⟩
  change Real.exp (-c * (Real.pi / ω_star)) = a ^ 2 at ha2
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 1 := by
    dsimp [a]
    rw [Real.exp_lt_one_iff]
    have : 0 < Real.pi / (2 * ω_star) := div_pos Real.pi_pos (by linarith)
    nlinarith
  have h1_sub_a2 : 0 < 1 - a ^ 2 := by nlinarith
  have hopt_eq : gammaOpt ω_star β_star β_star c = β_star * ((1 - a ^ 2) / a) := by
    rw [gammaOpt_eq_gammaBifurcation_of_eq hc hω hβ, gammaBifurcation_apply]
    have hprod : Real.exp (c * (Real.pi / (2 * ω_star))) * a = 1 := by
      dsimp [a]
      rw [← Real.exp_add]
      have : c * (Real.pi / (2 * ω_star)) + -c * (Real.pi / (2 * ω_star)) = 0 := by ring
      rw [this, Real.exp_zero]
    have hinv : Real.exp (c * (Real.pi / (2 * ω_star))) = a⁻¹ :=
      eq_inv_of_mul_eq_one_left hprod
    rw [hinv]
    change (a⁻¹ - a) * β_star = β_star * ((1 - a ^ 2) / a)
    field_simp [ne_of_gt ha_pos]
  have hprod_eq :
      gammaOpt ω_star β_star β_star c *
        (Real.exp (-c * (Real.pi / (2 * ω_star))) /
          (1 - Real.exp (-c * (Real.pi / ω_star)))) = β_star := by
    rw [hopt_eq, ha2]
    change β_star * ((1 - a ^ 2) / a) * (a / (1 - a ^ 2)) = β_star
    field_simp [ne_of_gt ha_pos, ne_of_gt h1_sub_a2]
  rw [costJ_of_le (le_of_eq hprod_eq), costJs_apply, hprod_eq, sub_self]

/-- Concrete non-vacuity and exact-evaluation benchmark witness for `prop_optimization`:
1. On the pendulum benchmark uncertainty parameters $\omega^\star = 8$,
   $\underline{\beta} = 0.0732$, $\overline{\beta} = 0.2288$, $c = 1$, the optimal gain is strictly
   positive and attains the exact minimax value.
2. On the exact closed-form parameters $\omega^\star = \pi$, $\underline{\beta} = 1$,
   $\overline{\beta} = 4$, $c = \ln 4$ (where $e^{-c\pi/(2\omega^\star)} = 1/2$), the minimax
   optimal gain evaluates explicitly to $\gamma_{\mathrm{opt}} = 30/11 > 0$ and the optimal
   worst-case cost evaluates explicitly to $24/11$. -/
theorem prop_optimization_benchmark_witness :
    (let γ_bench := gammaOpt 8 (732 / 10000) (2288 / 10000) 1
     0 < γ_bench ∧
       worstCaseCostJ 8 (732 / 10000) (2288 / 10000) 1 γ_bench =
         costJ 8 γ_bench (2288 / 10000) 1 ∧
       (∀ γ > 0,
         costJ 8 γ_bench (2288 / 10000) 1 ≤ worstCaseCostJ 8 (732 / 10000) (2288 / 10000) 1 γ) ∧
       sInf (worstCaseCostJ 8 (732 / 10000) (2288 / 10000) 1 '' Ioi 0) =
         costJ 8 γ_bench (2288 / 10000) 1) ∧
    (let c := Real.log 4
     let γ_exact := gammaOpt Real.pi 1 4 c
     0 < c ∧
       γ_exact = 30 / 11 ∧
       0 < γ_exact ∧
       costJ Real.pi γ_exact 4 c = 24 / 11 ∧
       worstCaseCostJ Real.pi 1 4 c γ_exact = 24 / 11 ∧
       (∀ γ > 0, (24 / 11 : ℝ) ≤ worstCaseCostJ Real.pi 1 4 c γ) ∧
       sInf (worstCaseCostJ Real.pi 1 4 c '' Ioi 0) = 24 / 11) := by
  refine ⟨prop_optimization (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  dsimp only
  have hc : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ha : Real.exp (-Real.log 4 * (Real.pi / (2 * Real.pi))) = 1 / 2 := by
    have hnonneg : 0 ≤ Real.exp (-Real.log 4 * (Real.pi / (2 * Real.pi))) :=
      le_of_lt (Real.exp_pos _)
    have hsq : Real.exp (-Real.log 4 * (Real.pi / (2 * Real.pi))) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have harg : (2 : ℕ) * (-Real.log 4 * (Real.pi / (2 * Real.pi))) = -Real.log 4 := by
        push_cast
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi]
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    exact (sq_eq_sq₀ hnonneg (by norm_num)).mp hsq
  rcases exp_half_period_powers (Real.log 4) Real.pi with ⟨ha2, ha3, ha4⟩
  rw [ha] at ha2 ha3 ha4
  have hγ_eq : gammaOpt Real.pi 1 4 (Real.log 4) = 30 / 11 := by
    rw [gammaOpt_def, ha, ha2, ha3, ha4]
    norm_num
  have hcost_eq : costJ Real.pi (gammaOpt Real.pi 1 4 (Real.log 4)) 4 (Real.log 4) = 24 / 11 := by
    rw [hγ_eq, costJ_of_le (by rw [ha, ha2]; norm_num), costJs_apply, ha, ha2]
    norm_num
  rcases prop_optimization (ω_star := Real.pi) (β_min := 1) (β_max := 4) (c := Real.log 4)
      hc Real.pi_pos (by norm_num) (by norm_num) with
    ⟨hpos, hworst, hmin, hinf⟩
  refine ⟨hc, hγ_eq, hpos, hcost_eq, hworst.trans hcost_eq, ?_, hinf.trans hcost_eq⟩
  intro γ hγ
  rw [← hcost_eq]
  exact hmin γ hγ

end Papers.arxiv_2506_10203
