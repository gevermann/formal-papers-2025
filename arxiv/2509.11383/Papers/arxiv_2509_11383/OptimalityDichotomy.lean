module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin (Franklin) Feng, Yue Hu, and Xu Kuang,
   "Prioritizing Recurrent Services", arXiv:2509.11383 (2025-09-14),
   https://arxiv.org/abs/2509.11383v1.
   Original paper copyright (c) 2025 Lin (Franklin) Feng, Yue Hu, and Xu Kuang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2509_11383.AsymptoticCosts
public import Papers.arxiv_2509_11383.LargeLoadCosts
public import Papers.arxiv_2509_11383.PolicyDominance

import Papers.arxiv_2509_11383.TrajectoryIdentities

/-!
# Optimal Scheduling Dichotomy (`\ref{thm:opt_policy}`)

Formalization of Theorem `\ref{thm:opt_policy}` Part (2) ($\kappa_1 > \kappa_2$), the complete
two-regime optimality dichotomy, and concrete parameter non-vacuity witnesses for Lin (Franklin)
Feng, Yue Hu, and Xu Kuang, *Prioritizing Recurrent Services* (`arXiv:2509.11383`, 2025-09-14).

## Main declarations

- `Papers.arxiv_2509_11383.no_fixedPriorityPolicy_isOptimalPolicy`: Theorem `\ref{thm:opt_policy}`
  Part (2) showing no fixed priority policy is optimal when $\kappa_0 > \kappa_1$.
- `Papers.arxiv_2509_11383.optimalPolicy_isStateDependentPolicy`: any optimal policy when
  $\kappa_0 > \kappa_1$ is strictly state-dependent.
- `Papers.arxiv_2509_11383.optimalPolicy_dichotomy`: full two-regime characterization combining
  Part (1) and Part (2) of Theorem `\ref{thm:opt_policy}`.
- `Papers.arxiv_2509_11383.regime1_strict_witness`,
  `Papers.arxiv_2509_11383.regime1_boundary_witness`,
  `Papers.arxiv_2509_11383.regime2_figure2_witness`: concrete parameter witnesses showing joint
  non-vacuity across both regimes (including the Figure 2 and Table 1 boundary parameters).

## Source correspondence

- Section 4 (`\label{thm:opt_policy}`, lines 258–265), Figure 2 (line 276), Table 1 (line 303),
  and Appendix A.2:
  `no_fixedPriorityPolicy_isOptimalPolicy`, `optimalPolicy_isStateDependentPolicy`,
  `optimalPolicy_dichotomy`, `regime1_strict_witness`, `regime1_boundary_witness`,
  `regime2_figure2_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2509_11383

/-- Theorem `\ref{thm:opt_policy}` Part (2) (non-optimality of fixed priority): when
$0 < r_0 < r_1 < 1$, $\gamma_k > 0$, $\mu > 0$, and $\kappa_0 > \kappa_1$, no fixed priority
policy is optimal. -/
theorem no_fixedPriorityPolicy_isOptimalPolicy {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ k, 0 < r k) (hr_lt : r 0 < r 1) (hr₁ : r 1 < 1)
    (hγ : ∀ k, 0 < γ k) (hμ : 0 < μ)
    (hκ : effectiveReturnRate r γ 1 < effectiveReturnRate r γ 0)
    {ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ}
    (hfp : IsFixedPriorityPolicy γ μ ψ) :
    ¬ IsOptimalPolicy r γ μ ψ := by
  intro hopt
  have hr₁' : ∀ k, r k < 1 := fun k ↦ by
    rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
    · exact hr_lt.trans hr₁
    · exact hr₁
  obtain ⟨i, hi⟩ := hfp
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
  · obtain ⟨eps, heps, hlt⟩ := small_load_stageAB_cost_lt hr₀ hr₁' hγ hμ hκ
    obtain ⟨t₀, Δ₁, q₀, u₀, hf₀⟩ := exists_stageAB_formulas hr₀ hr₁' hγ hμ heps 0
    obtain ⟨t₁, Δ₀, q₁, u₁, hf₁⟩ := exists_stageAB_formulas hr₀ hr₁' hγ hμ heps 1
    have hstrict := hlt heps le_rfl hf₀ hf₁
    have hq_init : IsNonnegQueueState (fixedPrioritySymmetricInit eps) :=
      isNonnegQueueState_fixedPrioritySymmetricInit heps.le
    obtain ⟨q, u, hpol_q, hev_opt⟩ := hopt (fixedPrioritySymmetricInit eps) hq_init
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev_opt
    let T : ℝ := max (max (max T₀ 0) (t₀ + Δ₁)) (t₁ + Δ₀)
    have hT₀_le : T₀ ≤ T :=
      (le_max_left T₀ 0).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hT_nn : 0 ≤ T :=
      (le_max_right T₀ 0).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hT_ge0 : t₀ + Δ₁ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
    have hT_ge1 : t₁ + Δ₀ ≤ T := le_max_right _ _
    obtain ⟨qStar, uStar, hpol_star, hdom⟩ :=
      holdingCost_le_of_prioritizesClassAt hr₀ hr₁' hγ hμ 0 hi hq_init
    obtain ⟨qStar', uStar', _, heq⟩ :=
      holdingCost_eq_of_fixedPriorityPolicy hr₀ hr₁' hγ hμ 0 hq_init
    have hq₀_eq_qStar : holdingCost T q₀ = holdingCost T qStar := by
      have ha : holdingCost T q₀ = holdingCost T qStar' :=
        heq T hT_nn q₀ u₀ (hf₀.2.2.1 T hT_nn)
      have hb : holdingCost T qStar = holdingCost T qStar' :=
        heq T hT_nn qStar uStar (hpol_star T hT_nn)
      linarith
    have hcost_qStar_le_q : holdingCost T qStar ≤ holdingCost T q :=
      hdom T hT_nn q u (hpol_q T hT_nn)
    have hcost_q_le_q₁ : holdingCost T q ≤ holdingCost T q₁ :=
      (hT₀ T hT₀_le).2 q₁ u₁ (hf₁.2.2.1 T hT_nn).1
    have htail0 : holdingCost T q₀ = holdingCost (t₀ + Δ₁) q₀ :=
      holdingCost_eq_of_zero_after (by linarith [hf₀.1, hf₀.2.1]) hT_ge0
        (hf₀.2.2.1 T hT_nn).1 hf₀.2.2.2.1
    have htail1 : holdingCost T q₁ = holdingCost (t₁ + Δ₀) q₁ :=
      holdingCost_eq_of_zero_after (by linarith [hf₁.1, hf₁.2.1]) hT_ge1
        (hf₁.2.2.1 T hT_nn).1 hf₁.2.2.2.1
    linarith only [hstrict, hq₀_eq_qStar, hcost_qStar_le_q, hcost_q_le_q₁, htail0, htail1]
  · obtain ⟨eps, heps, hlt⟩ := large_load_stageAB_cost_lt hr₀ hr_lt hr₁ hγ hμ
    obtain ⟨t₀, Δ₁, q₀, u₀, hf₀⟩ := exists_stageAB_formulas hr₀ hr₁' hγ hμ heps 0
    obtain ⟨t₁, Δ₀, q₁, u₁, hf₁⟩ := exists_stageAB_formulas hr₀ hr₁' hγ hμ heps 1
    have hstrict := hlt le_rfl hf₀ hf₁
    have hq_init : IsNonnegQueueState (fixedPrioritySymmetricInit eps) :=
      isNonnegQueueState_fixedPrioritySymmetricInit heps.le
    obtain ⟨q, u, hpol_q, hev_opt⟩ := hopt (fixedPrioritySymmetricInit eps) hq_init
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev_opt
    let T : ℝ := max (max (max T₀ 0) (t₀ + Δ₁)) (t₁ + Δ₀)
    have hT₀_le : T₀ ≤ T :=
      (le_max_left T₀ 0).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hT_nn : 0 ≤ T :=
      (le_max_right T₀ 0).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hT_ge0 : t₀ + Δ₁ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
    have hT_ge1 : t₁ + Δ₀ ≤ T := le_max_right _ _
    obtain ⟨qStar, uStar, hpol_star, hdom⟩ :=
      holdingCost_le_of_prioritizesClassAt hr₀ hr₁' hγ hμ 1 hi hq_init
    obtain ⟨qStar', uStar', _, heq⟩ :=
      holdingCost_eq_of_fixedPriorityPolicy hr₀ hr₁' hγ hμ 1 hq_init
    have hq₁_eq_qStar : holdingCost T q₁ = holdingCost T qStar := by
      have ha : holdingCost T q₁ = holdingCost T qStar' :=
        heq T hT_nn q₁ u₁ (hf₁.2.2.1 T hT_nn)
      have hb : holdingCost T qStar = holdingCost T qStar' :=
        heq T hT_nn qStar uStar (hpol_star T hT_nn)
      linarith
    have hcost_qStar_le_q : holdingCost T qStar ≤ holdingCost T q :=
      hdom T hT_nn q u (hpol_q T hT_nn)
    have hcost_q_le_q₀ : holdingCost T q ≤ holdingCost T q₀ :=
      (hT₀ T hT₀_le).2 q₀ u₀ (hf₀.2.2.1 T hT_nn).1
    have htail0 : holdingCost T q₀ = holdingCost (t₀ + Δ₁) q₀ :=
      holdingCost_eq_of_zero_after (by linarith [hf₀.1, hf₀.2.1]) hT_ge0
        (hf₀.2.2.1 T hT_nn).1 hf₀.2.2.2.1
    have htail1 : holdingCost T q₁ = holdingCost (t₁ + Δ₀) q₁ :=
      holdingCost_eq_of_zero_after (by linarith [hf₁.1, hf₁.2.1]) hT_ge1
        (hf₁.2.2.1 T hT_nn).1 hf₁.2.2.2.1
    linarith only [hstrict, hq₁_eq_qStar, hcost_qStar_le_q, hcost_q_le_q₀, htail0, htail1]

/-- Theorem `\ref{thm:opt_policy}` Part (2) (state-dependence of optimal policies): when
$\kappa_0 > \kappa_1$, every optimal policy is strictly state-dependent. -/
theorem optimalPolicy_isStateDependentPolicy {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ k, 0 < r k) (hr_lt : r 0 < r 1) (hr₁ : r 1 < 1)
    (hγ : ∀ k, 0 < γ k) (hμ : 0 < μ)
    (hκ : effectiveReturnRate r γ 1 < effectiveReturnRate r γ 0)
    {ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ}
    (hopt : IsOptimalPolicy r γ μ ψ) :
    IsStateDependentPolicy γ μ ψ :=
  fun hfp ↦ no_fixedPriorityPolicy_isOptimalPolicy hr₀ hr_lt hr₁ hγ hμ hκ hfp hopt

/-- Theorem `\ref{thm:opt_policy}` (complete two-regime characterization):
1. If $\kappa_0 \le \kappa_1$, the fixed priority policy `fixedPriorityPolicy γ μ 0` is optimal.
2. If $\kappa_0 > \kappa_1$, no fixed priority policy is optimal, and any optimal policy is strictly
   state-dependent. -/
theorem optimalPolicy_dichotomy {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ k, 0 < r k) (hr_lt : r 0 < r 1) (hr₁ : r 1 < 1)
    (hγ : ∀ k, 0 < γ k) (hμ : 0 < μ) :
    (effectiveReturnRate r γ 0 ≤ effectiveReturnRate r γ 1 →
      IsOptimalPolicy r γ μ (fixedPriorityPolicy γ μ 0)) ∧
    (effectiveReturnRate r γ 1 < effectiveReturnRate r γ 0 →
      (∀ ψ, IsFixedPriorityPolicy γ μ ψ → ¬ IsOptimalPolicy r γ μ ψ) ∧
      (∀ ψ, IsOptimalPolicy r γ μ ψ → IsStateDependentPolicy γ μ ψ)) :=
  ⟨fun hκ ↦ fixedPriorityPolicy_zero_isOptimalPolicy hr₀ hr_lt hr₁ hγ hμ hκ,
   fun hκ ↦ ⟨fun _ hfp ↦ no_fixedPriorityPolicy_isOptimalPolicy hr₀ hr_lt hr₁ hγ hμ hκ hfp,
             fun _ hopt ↦ optimalPolicy_isStateDependentPolicy hr₀ hr_lt hr₁ hγ hμ hκ hopt⟩⟩

/-- Non-vacuity witness in strict Regime 1 ($\kappa_0 < \kappa_1$):
$r = (1/5, 4/5)$, $\gamma = (1, 1)$, $\mu = 2$. -/
theorem regime1_strict_witness :
    let r : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    let γ : Fin 2 → ℝ := ![1, 1]
    let μ : ℝ := 2
    (∀ k, 0 < r k) ∧ r 0 < r 1 ∧ r 1 < 1 ∧ (∀ k, 0 < γ k) ∧ 0 < μ ∧
      effectiveReturnRate r γ 0 ≤ effectiveReturnRate r γ 1 ∧
      IsAdmissiblePolicy r γ μ (fixedPriorityPolicy γ μ 0) ∧
      IsFixedPriorityPolicy γ μ (fixedPriorityPolicy γ μ 0) ∧
      IsOptimalPolicy r γ μ (fixedPriorityPolicy γ μ 0) := by
  intro r γ μ
  have hr₀ : ∀ k, 0 < r k := fun k ↦ by fin_cases k <;> dsimp [r] <;> norm_num
  have hr_lt : r 0 < r 1 := by dsimp [r]; norm_num
  have hr₁ : r 1 < 1 := by dsimp [r]; norm_num
  have hr₁' : ∀ k, r k < 1 := fun k ↦ by fin_cases k <;> dsimp [r] <;> norm_num
  have hγ : ∀ k, 0 < γ k := fun k ↦ by fin_cases k <;> dsimp [γ] <;> norm_num
  have hμ : 0 < μ := by dsimp [μ]; norm_num
  have hκ : effectiveReturnRate r γ 0 ≤ effectiveReturnRate r γ 1 := by
    simp only [effectiveReturnRate_apply, r, γ]; norm_num
  exact ⟨hr₀, hr_lt, hr₁, hγ, hμ, hκ,
    fixedPriorityPolicy_isAdmissiblePolicy (fun k ↦ (hr₀ k).le) hr₁' hγ hμ 0,
    fixedPriorityPolicy_isFixedPriorityPolicy γ μ 0,
    (optimalPolicy_dichotomy hr₀ hr_lt hr₁ hγ hμ).1 hκ⟩

/-- Non-vacuity witness on the Regime 1 boundary ($\kappa_0 = \kappa_1 = 2/5$, Table 1 with
$\gamma_2 = 0.50$): $r = (1/5, 4/5)$, $\gamma = (2, 1/2)$, $\mu = 2$. -/
theorem regime1_boundary_witness :
    let r : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    let γ : Fin 2 → ℝ := ![2, 1 / 2]
    let μ : ℝ := 2
    (∀ k, 0 < r k) ∧ r 0 < r 1 ∧ r 1 < 1 ∧ (∀ k, 0 < γ k) ∧ 0 < μ ∧
      effectiveReturnRate r γ 0 = effectiveReturnRate r γ 1 ∧
      IsOptimalPolicy r γ μ (fixedPriorityPolicy γ μ 0) := by
  intro r γ μ
  have hr₀ : ∀ k, 0 < r k := fun k ↦ by fin_cases k <;> dsimp [r] <;> norm_num
  have hr_lt : r 0 < r 1 := by dsimp [r]; norm_num
  have hr₁ : r 1 < 1 := by dsimp [r]; norm_num
  have hγ : ∀ k, 0 < γ k := fun k ↦ by fin_cases k <;> dsimp [γ] <;> norm_num
  have hμ : 0 < μ := by dsimp [μ]; norm_num
  have hκ_eq : effectiveReturnRate r γ 0 = effectiveReturnRate r γ 1 := by
    simp only [effectiveReturnRate_apply, r, γ]; norm_num
  exact ⟨hr₀, hr_lt, hr₁, hγ, hμ, hκ_eq,
    (optimalPolicy_dichotomy hr₀ hr_lt hr₁ hγ hμ).1 hκ_eq.le⟩

/-- Non-vacuity witness in Regime 2 ($\kappa_0 > \kappa_1$, Figure 2 parameters):
$r = (1/5, 4/5)$, $\gamma = (2, 1/5)$, $\mu = 2$. -/
theorem regime2_figure2_witness :
    let r : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    let γ : Fin 2 → ℝ := ![2, 1 / 5]
    let μ : ℝ := 2
    (∀ k, 0 < r k) ∧ r 0 < r 1 ∧ r 1 < 1 ∧ (∀ k, 0 < γ k) ∧ 0 < μ ∧
      effectiveReturnRate r γ 1 < effectiveReturnRate r γ 0 ∧
      IsAdmissiblePolicy r γ μ (fixedPriorityPolicy γ μ 0) ∧
      IsAdmissiblePolicy r γ μ (fixedPriorityPolicy γ μ 1) ∧
      (∀ ψ, IsFixedPriorityPolicy γ μ ψ → ¬ IsOptimalPolicy r γ μ ψ) ∧
      (∀ ψ, IsOptimalPolicy r γ μ ψ → IsStateDependentPolicy γ μ ψ) := by
  intro r γ μ
  have hr₀ : ∀ k, 0 < r k := fun k ↦ by fin_cases k <;> dsimp [r] <;> norm_num
  have hr_lt : r 0 < r 1 := by dsimp [r]; norm_num
  have hr₁ : r 1 < 1 := by dsimp [r]; norm_num
  have hr₁' : ∀ k, r k < 1 := fun k ↦ by fin_cases k <;> dsimp [r] <;> norm_num
  have hγ : ∀ k, 0 < γ k := fun k ↦ by fin_cases k <;> dsimp [γ] <;> norm_num
  have hμ : 0 < μ := by dsimp [μ]; norm_num
  have hκ : effectiveReturnRate r γ 1 < effectiveReturnRate r γ 0 := by
    simp only [effectiveReturnRate_apply, r, γ]; norm_num
  have hdich := (optimalPolicy_dichotomy hr₀ hr_lt hr₁ hγ hμ).2 hκ
  exact ⟨hr₀, hr_lt, hr₁, hγ, hμ, hκ,
    fixedPriorityPolicy_isAdmissiblePolicy (fun k ↦ (hr₀ k).le) hr₁' hγ hμ 0,
    fixedPriorityPolicy_isAdmissiblePolicy (fun k ↦ (hr₀ k).le) hr₁' hγ hμ 1,
    hdich.1, hdich.2⟩

end Papers.arxiv_2509_11383
