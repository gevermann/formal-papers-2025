module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gokberk Yaylali, Ahmad Ali Khan, Dionysios
   S. Kalogerias, "Waterfilling at the Edge: Optimal Percentile Resource Allocation via
   Risk-Averse Reduction", arXiv:2507.10838 (v1), https://arxiv.org/abs/2507.10838. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10838.OptimalPolicy
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Value-at-Risk Level (Theorem 2)

Empirical CDF bridge to `ProbabilityTheory.cdf`, concavity supergradient analysis for the VaR
subproblem `varSubObj`, Theorem 2 (`\label{theorem:t_solution}`, Equation (13)) over all
$t \in \mathbb{R}$, uniqueness and continuity of the canonical VaR maximizer `optimalVar`,
two-sided exponential bounds on `optimalVar`, and the non-degenerate 2-terminal boundary
counterexample for large $\mu$.

## Main declarations

- `empCdf`, `empCdf_eq_cdf_map`: empirical CDF $F_{\sigma^2}(\tau)$ and identity with
  `ProbabilityTheory.cdf ((terminalMeasure N_U).map σSq) τ`.
- `varStationarityLhs`, `varStationarityLhs_eq_empExpect_max`: Equation (13) stationarity
  functional $\Phi(t) = \mathbb{E}[\max(1 - \sigma^2 \mu \alpha e^t, 0)]$.
- `varSubObj_le_zero_of_nonpos`, `varSubObj_le_tangent`: global nonpositive dominance and
  supergradient inequality for `varSubObj`.
- `exists_optimal_var_eq_one_sub_alpha`, `exists_optimal_var_kkt`: **Theorem 2**
  (`\label{theorem:t_solution}`) globally maximizing `varSubObj` over all $t \in \mathbb{R}$.
- `optimalVar`, `optimalVar_nonneg`, `optimalVar_is_maximizer`, `optimalVar_kkt`,
  `unique_optimal_var_kkt_of_lt_one`, `continuousOn_optimalVar_of_lt_one`: canonical VaR
  maximizer $t^*(\mu)$, uniqueness, and continuity on $(0, \infty)$.
- `exp_optimalVar_le`, `inv_mul_sup_le_exp_optimalVar`: two-sided exponential bounds on
  $e^{t^*(\mu)}$.
- `varStationarityLhs_no_nonneg_root_of_large_mu`: non-degenerate 2-terminal boundary
  counterexample to Equation (13) when $\mu$ exceeds the zero-power threshold.

## Source correspondence

- `main.tex` (`arXiv:2507.10838v1`), Section 3.2 Theorem 2
  (`\label{theorem:t_solution}`, Equation (13)).
-/

public section

namespace Papers.arxiv_2507_10838

open MeasureTheory ProbabilityTheory

/-! ### Empirical CDF and Stationarity Functional (Equation (13)) -/

/-- Empirical cumulative distribution function $F_{\sigma^2}(\tau) = \frac{1}{N_U}
\sum_{i=1}^{N_U} \mathbf{1}_{\{\sigma_i^2 \le \tau\}}$. -/
noncomputable def empCdf {N_U : ℕ} (σSq : Fin N_U → ℝ) (τ : ℝ) : ℝ :=
  empExpect fun i ↦ if σSq i ≤ τ then 1 else 0

theorem empCdf_def {N_U : ℕ} (σSq : Fin N_U → ℝ) (τ : ℝ) :
    empCdf σSq τ = empExpect fun i ↦ if σSq i ≤ τ then 1 else 0 := by
  rw [empCdf]

/-- Canonical CDF bridge: `empCdf σSq τ` equals Mathlib's `ProbabilityTheory.cdf` of the
pushforward of the uniform terminal measure `terminalMeasure N_U` along `σSq`. -/
theorem empCdf_eq_cdf_map {N_U : ℕ} (hN : 0 < N_U) (σSq : Fin N_U → ℝ) (τ : ℝ) :
    empCdf σSq τ = ProbabilityTheory.cdf ((terminalMeasure N_U).map σSq) τ := by
  have : IsProbabilityMeasure (terminalMeasure N_U) := isProbabilityMeasure_terminalMeasure hN
  have hMeas : Measurable σSq := measurable_of_finite σSq
  have : IsProbabilityMeasure ((terminalMeasure N_U).map σSq) :=
    ⟨by rw [Measure.map_apply hMeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [ProbabilityTheory.cdf_eq_real, Measure.real_def,
    Measure.map_apply hMeas measurableSet_Iic, ← Measure.real_def]
  have hInd : (terminalMeasure N_U).real (σSq ⁻¹' Set.Iic τ) =
      ∫ i, (σSq ⁻¹' Set.Iic τ).indicator (1 : Fin N_U → ℝ) i ∂(terminalMeasure N_U) := by
    rw [integral_indicator_one (hMeas measurableSet_Iic)]
  rw [hInd, integral_terminalMeasure hN, empCdf_def]
  refine congrArg empExpect (funext fun i ↦ ?_)
  by_cases h : σSq i ≤ τ <;> simp [h]

/-- Left-hand side $F_{\sigma^2}\!\left(\frac{e^{-t}}{\mu\alpha}\right) -
\frac{\mu\alpha}{e^{-t}}\mathbb{E}\!\left[\sigma^2 \mathbf{1}_{\{\sigma^2 \le
e^{-t}/(\mu\alpha)\}}\right]$ of the VaR stationarity condition (Equation (13)). -/
noncomputable def varStationarityLhs {N_U : ℕ} (α μ : ℝ) (σSq : Fin N_U → ℝ) (t : ℝ) : ℝ :=
  let τ := Real.exp (-t) / (μ * α)
  empCdf σSq τ - (μ * α / Real.exp (-t)) * empExpect fun i ↦ if σSq i ≤ τ then σSq i else 0

theorem varStationarityLhs_def {N_U : ℕ} (α μ : ℝ) (σSq : Fin N_U → ℝ) (t : ℝ) :
    varStationarityLhs α μ σSq t =
      empCdf σSq (Real.exp (-t) / (μ * α)) -
        (μ * α / Real.exp (-t)) *
          empExpect fun i ↦ if σSq i ≤ Real.exp (-t) / (μ * α) then σSq i else 0 := by
  rw [varStationarityLhs]

/-- Continuous hinge identity for Equation (13): despite the jump discontinuities of
$F_{\sigma^2}$ at atoms $\sigma_i^2$, the stationarity left-hand side equals the continuous
hinge expectation $\mathbb{E}[\max(1 - \sigma^2 \mu \alpha e^t, 0)]$. -/
theorem varStationarityLhs_eq_empExpect_max {N_U : ℕ} {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (σSq : Fin N_U → ℝ) (t : ℝ) :
    varStationarityLhs α μ σSq t =
      empExpect fun i ↦ max (1 - σSq i * (μ * α * Real.exp t)) 0 := by
  have hμα : 0 < μ * α := mul_pos hμ hα
  rw [varStationarityLhs_def, empCdf_def, ← empExpect_smul, ← empExpect_sub]
  refine congrArg empExpect (funext fun i ↦ ?_)
  have hCoeff : μ * α / Real.exp (-t) = μ * α * Real.exp t := by
    rw [Real.exp_neg, div_inv_eq_mul]
  have hCutIff : σSq i ≤ Real.exp (-t) / (μ * α) ↔ σSq i * (μ * α * Real.exp t) ≤ 1 := by
    rw [le_div_iff₀ hμα]
    constructor
    · intro h
      have h1 : σSq i * (μ * α) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos t).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
      linarith [show σSq i * (μ * α * Real.exp t) = σSq i * (μ * α) * Real.exp t by ring]
    · intro h
      have h1 : σSq i * (μ * α * Real.exp t) * Real.exp (-t) ≤ 1 * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos (-t)).le
      have h2 : σSq i * (μ * α * Real.exp t) * Real.exp (-t) = σSq i * (μ * α) := by
        calc σSq i * (μ * α * Real.exp t) * Real.exp (-t)
            = σSq i * (μ * α) * (Real.exp t * Real.exp (-t)) := by ring
          _ = σSq i * (μ * α) * Real.exp (t + -t) := by rw [← Real.exp_add]
          _ = σSq i * (μ * α) := by simp
      linarith [show 1 * Real.exp (-t) = Real.exp (-t) by ring]
  split_ifs with hLe
  · have hLe1 : σSq i * (μ * α * Real.exp t) ≤ 1 := hCutIff.mp hLe
    rw [max_eq_left (sub_nonneg.mpr hLe1), hCoeff]
    ring
  · have hGt1 : 1 < σSq i * (μ * α * Real.exp t) := lt_of_not_ge (fun h ↦ hLe (hCutIff.mpr h))
    rw [mul_zero, sub_zero, max_eq_right (sub_nonpos.mpr hGt1.le)]

theorem continuous_varStationarityLhs {N_U : ℕ} {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (σSq : Fin N_U → ℝ) :
    Continuous (varStationarityLhs α μ σSq) := by
  have hEq : varStationarityLhs α μ σSq =
      fun t ↦ (1 / (N_U : ℝ)) * ∑ i : Fin N_U, max (1 - σSq i * (μ * α * Real.exp t)) 0 := by
    ext t
    rw [varStationarityLhs_eq_empExpect_max hα hμ, empExpect_def]
  rw [hEq]
  fun_prop

theorem antitone_varStationarityLhs {N_U : ℕ} {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    Antitone (varStationarityLhs α μ σSq) := by
  intro t₁ t₂ ht
  rw [varStationarityLhs_eq_empExpect_max hα hμ, varStationarityLhs_eq_empExpect_max hα hμ]
  refine empExpect_mono fun i ↦ ?_
  have hExp : Real.exp t₁ ≤ Real.exp t₂ := Real.exp_le_exp.mpr ht
  have hMul : σSq i * (μ * α * Real.exp t₁) ≤ σSq i * (μ * α * Real.exp t₂) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (mul_nonneg hμ.le hα.le)) (hσ i).le
  exact max_le_max_right 0 (sub_le_sub_left hMul 1)

/-! ### Global Nonpositive Dominance and Supergradient Inequality -/

/-- Any nonpositive VaR level $t \le 0$ is dominated by $t = 0$ in the VaR subproblem
`varSubObj α μ σSq`. -/
theorem varSubObj_le_zero_of_nonpos {N_U : ℕ} (hN : 0 < N_U) {α μ : ℝ} (hα : 0 < α)
    (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) {t : ℝ} (ht : t ≤ 0) :
    varSubObj α μ σSq t ≤ varSubObj α μ σSq 0 := by
  rw [varSubObj_def, varSubObj_def]
  have h0 : empExpect (fun i ↦ policySubSup α 0 μ (σSq i)) = 0 := by
    have hFun : (fun i : Fin N_U ↦ policySubSup α 0 μ (σSq i)) = fun _ ↦ 0 := by
      ext i
      rw [policySubSup_eq_optimalPolicy hα hμ (hσ i) le_rfl]
      have hp0 : optimalPolicy α 0 μ (σSq i) = 0 := by
        rw [optimalPolicy_def, Real.exp_zero, sub_self, mul_zero]
        exact min_eq_right (le_max_right _ _)
      rw [hp0, policySubObj_def, linkRate_zero, sub_self, max_self, mul_zero, mul_zero, sub_zero]
    rw [hFun, empExpect_const hN]
  have hLe : empExpect (fun i ↦ policySubSup α t μ (σSq i)) ≤ 0 := by
    rw [empExpect_def]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun i _ ↦ ?_)
    rw [policySubSup_eq_optimalPolicyGeneral hα hμ (hσ i), policySubObj_def]
    have h1 : 0 ≤ α⁻¹ * max (t - linkRate (optimalPolicyGeneral α t μ (σSq i)) (σSq i)) 0 :=
      mul_nonneg (by positivity) (le_max_right _ _)
    have h2 : 0 ≤ μ * optimalPolicyGeneral α t μ (σSq i) :=
      mul_nonneg hμ.le (optimalPolicyGeneral_nonneg _ _ _ _)
    linarith
  linarith

/-- Concavity supergradient inequality for `varSubObj α μ σSq`: for any $t^* \ge 0$ and any
$t \ge 0$, `varSubObj α μ σSq t - varSubObj α μ σSq t^* ≤
(1 - α⁻¹ * (1 - varStationarityLhs α μ σSq t^*)) * (t - t^*)`. -/
theorem varSubObj_le_tangent {N_U : ℕ} (hN : 0 < N_U) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) {tStar t : ℝ} (htStar : 0 ≤ tStar) (ht : 0 ≤ t) :
    varSubObj α μ σSq t - varSubObj α μ σSq tStar ≤
      (1 - α⁻¹ * (1 - varStationarityLhs α μ σSq tStar)) * (t - tStar) := by
  have hμα : 0 < μ * α := mul_pos hμ hα
  let ΦStar : Fin N_U → ℝ := fun i ↦ max (1 - σSq i * (μ * α * Real.exp tStar)) 0
  have hTerm : ∀ i : Fin N_U,
      policySubSup α t μ (σSq i) - policySubSup α tStar μ (σSq i) ≤
        -α⁻¹ * (1 - ΦStar i) * (t - tStar) := by
    intro i
    let s := σSq i
    have hs : 0 < s := hσ i
    rw [policySubSup_eq_optimalPolicy hα hμ hs ht,
      policySubSup_eq_optimalPolicy hα hμ hs htStar]
    by_cases hCutStar : s ≤ Real.exp (-tStar) / (μ * α)
    · obtain ⟨hpStar, _⟩ := optimalPolicy_rate_eq_var_of_le_cutoff hα hμ hs hCutStar
      rw [hpStar]
      have hObjStar : policySubObj α tStar μ s (s * (Real.exp tStar - 1)) =
          -μ * (s * (Real.exp tStar - 1)) := by
        rw [policySubObj_def, linkRate_exp_sub_one hs, sub_self, max_self, mul_zero, zero_sub]
        ring
      rw [hObjStar]
      have hLe1 : s * (μ * α * Real.exp tStar) ≤ 1 := by
        have h1 : s * (μ * α) ≤ Real.exp (-tStar) := (le_div_iff₀ hμα).mp hCutStar
        calc s * (μ * α * Real.exp tStar) = (s * (μ * α)) * Real.exp tStar := by ring
          _ ≤ Real.exp (-tStar) * Real.exp tStar :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hΦi : ΦStar i = 1 - s * (μ * α * Real.exp tStar) :=
        max_eq_left (sub_nonneg.mpr hLe1)
      have hSlope : -α⁻¹ * (1 - ΦStar i) = -μ * s * Real.exp tStar := by
        rw [hΦi]
        field_simp [hα.ne']
        ring
      rw [hSlope]
      by_cases hCutT : s ≤ Real.exp (-t) / (μ * α)
      · obtain ⟨hpT, _⟩ := optimalPolicy_rate_eq_var_of_le_cutoff hα hμ hs hCutT
        rw [hpT, policySubObj_def, linkRate_exp_sub_one hs, sub_self, max_self, mul_zero, zero_sub]
        have hExp : (t - tStar) + 1 ≤ Real.exp (t - tStar) := Real.add_one_le_exp (t - tStar)
        have hMulExp : Real.exp tStar * ((t - tStar) + 1) ≤ Real.exp t := by
          calc Real.exp tStar * ((t - tStar) + 1)
              ≤ Real.exp tStar * Real.exp (t - tStar) :=
                mul_le_mul_of_nonneg_left hExp (Real.exp_pos _).le
            _ = Real.exp (tStar + (t - tStar)) := (Real.exp_add _ _).symm
            _ = Real.exp t := by ring_nf
        nlinarith [mul_pos hμ hs]
      · push Not at hCutT
        rw [optimalPolicy_eq_waterfilling_of_gt_cutoff hα hμ hs ht hCutT]
        have hInvGe : s ≤ (μ * α)⁻¹ := by
          have h1 : s * (μ * α) ≤ Real.exp (-tStar) := (le_div_iff₀ hμα).mp hCutStar
          have h2 : Real.exp (-tStar) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have h3 : s * (μ * α) ≤ (μ * α)⁻¹ * (μ * α) := by
            rw [inv_mul_cancel₀ hμα.ne']
            exact h1.trans h2
          exact le_of_mul_le_mul_right h3 hμα
        have hWfNonneg : 0 ≤ (μ * α)⁻¹ - s := sub_nonneg.mpr hInvGe
        rw [max_eq_left hWfNonneg, policySubObj_def]
        have hRateLeT : linkRate ((μ * α)⁻¹ - s) s ≤ t := by
          have hLt : (μ * α)⁻¹ - s < s * (Real.exp t - 1) := by
            have h1 : Real.exp (-t) < s * (μ * α) := (div_lt_iff₀ hμα).mp hCutT
            have h2 : 1 < s * Real.exp t * (μ * α) := by
              calc 1 = Real.exp (-t) * Real.exp t := by
                    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
                _ < (s * (μ * α)) * Real.exp t := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
                _ = s * Real.exp t * (μ * α) := by ring
            have h3 : (μ * α)⁻¹ < s * Real.exp t := (inv_lt_iff_one_lt_mul₀ hμα).mpr h2
            have hExpand : s * (Real.exp t - 1) = s * Real.exp t - s := by ring
            linarith
          rw [← linkRate_exp_sub_one (t := t) hs]
          exact linkRate_mono hLt.le hWfNonneg hs
        rw [max_eq_left (sub_nonneg.mpr hRateLeT)]
        have hRateVal : linkRate ((μ * α)⁻¹ - s) s = -Real.log (μ * α * s) := by
          rw [linkRate_def]
          have hArg : 1 + ((μ * α)⁻¹ - s) / s = (μ * α * s)⁻¹ := by
            field_simp [hs.ne', hμα.ne']
            ring
          rw [hArg, Real.log_inv]
        rw [hRateVal]
        let u := s * (μ * α * Real.exp tStar)
        have huPos : 0 < u := by dsimp [u]; positivity
        have hLogBounds : -Real.log (μ * α * s) ≤ t := by
          rw [← Real.exp_le_exp, Real.exp_neg, Real.exp_log (mul_pos hμα hs)]
          have h1 : Real.exp (-t) < s * (μ * α) := (div_lt_iff₀ hμα).mp hCutT
          have h2 : (s * (μ * α))⁻¹ < (Real.exp (-t))⁻¹ :=
            inv_strictAnti₀ (Real.exp_pos _) h1
          rw [← Real.exp_neg, neg_neg, mul_comm] at h2
          exact h2.le
        have hLogU : Real.log u = Real.log (μ * α * s) + tStar := by
          dsimp [u]
          have hEq : s * (μ * α * Real.exp tStar) = (μ * α * s) * Real.exp tStar := by ring
          rw [hEq, Real.log_mul (mul_pos hμα hs).ne' (Real.exp_pos _).ne', Real.log_exp]
        have huSub : u - 1 ≤ 0 := by dsimp [u]; linarith
        have hProd : (t - tStar) * (u - 1) ≤ (-Real.log (μ * α * s) - tStar) * (u - 1) :=
          mul_le_mul_of_nonpos_right (by linarith) huSub
        have hQuad : (-Real.log u) * (u - 1) + (u - 1 - Real.log u) ≤ 0 := by
          have hInvLog : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr huPos)
          rw [Real.log_inv] at hInvLog
          have hMulU : u * (-Real.log u) ≤ u * (u⁻¹ - 1) :=
            mul_le_mul_of_nonneg_left hInvLog huPos.le
          have hUU : u * (u⁻¹ - 1) = 1 - u := by field_simp [huPos.ne']
          linarith
        have hMainAlg : -α⁻¹ * (t - -Real.log (μ * α * s)) - μ * ((μ * α)⁻¹ - s) -
            (-μ * (s * (Real.exp tStar - 1))) ≤ -μ * s * Real.exp tStar * (t - tStar) := by
          have hRewrite : -α⁻¹ * (t - -Real.log (μ * α * s)) - μ * ((μ * α)⁻¹ - s) -
              (-μ * (s * (Real.exp tStar - 1))) - (-μ * s * Real.exp tStar * (t - tStar)) =
              α⁻¹ * ((t - tStar) * (u - 1) + (u - 1 - Real.log u)) := by
            dsimp [u]
            rw [hLogU]
            field_simp [hα.ne']
            ring
          have hNonpos : (t - tStar) * (u - 1) + (u - 1 - Real.log u) ≤ 0 := by
            have h1 : -Real.log (μ * α * s) - tStar = -Real.log u := by linarith
            rw [h1] at hProd
            linarith
          have hMulNonpos : α⁻¹ * ((t - tStar) * (u - 1) + (u - 1 - Real.log u)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hNonpos
          linarith
        linarith
    · push Not at hCutStar
      rw [optimalPolicy_eq_waterfilling_of_gt_cutoff hα hμ hs htStar hCutStar]
      have hGt1 : 1 < s * (μ * α * Real.exp tStar) := by
        have h1 : Real.exp (-tStar) < s * (μ * α) := (div_lt_iff₀ hμα).mp hCutStar
        calc 1 = Real.exp (-tStar) * Real.exp tStar := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          _ < (s * (μ * α)) * Real.exp tStar := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
          _ = s * (μ * α * Real.exp tStar) := by ring
      have hΦi : ΦStar i = 0 := max_eq_right (sub_nonpos.mpr hGt1.le)
      have hSlope : -α⁻¹ * (1 - ΦStar i) = -α⁻¹ := by rw [hΦi]; ring
      rw [hSlope]
      have hStarBound : -α⁻¹ * tStar ≤
          policySubObj α tStar μ s (max ((μ * α)⁻¹ - s) 0) := by
        rcases le_total ((μ * α)⁻¹ - s) 0 with hNeg | hPos
        · rw [max_eq_right hNeg, policySubObj_def, linkRate_zero, sub_zero,
            max_eq_left htStar, mul_zero, sub_zero]
        · rw [max_eq_left hPos, policySubObj_def]
          have hRateVal : linkRate ((μ * α)⁻¹ - s) s = -Real.log (μ * α * s) := by
            rw [linkRate_def]
            have hArg : 1 + ((μ * α)⁻¹ - s) / s = (μ * α * s)⁻¹ := by
              field_simp [hs.ne', hμα.ne']
              ring
            rw [hArg, Real.log_inv]
          have hLogLe : Real.log (μ * α * s) ≤ μ * α * s - 1 :=
            Real.log_le_sub_one_of_pos (mul_pos hμα hs)
          have hRateLtStar : linkRate ((μ * α)⁻¹ - s) s ≤ tStar := by
            rw [hRateVal, ← Real.exp_le_exp, Real.exp_neg, Real.exp_log (mul_pos hμα hs)]
            have h1 : Real.exp (-tStar) < s * (μ * α) := (div_lt_iff₀ hμα).mp hCutStar
            have h2 : (s * (μ * α))⁻¹ < (Real.exp (-tStar))⁻¹ :=
              inv_strictAnti₀ (Real.exp_pos _) h1
            rw [← Real.exp_neg, neg_neg, mul_comm] at h2
            exact h2.le
          rw [max_eq_left (sub_nonneg.mpr hRateLtStar), hRateVal]
          have hDiff : α⁻¹ * (μ * α * s - 1 - Real.log (μ * α * s)) ≥ 0 :=
            mul_nonneg (by positivity) (by linarith)
          have hEq : -α⁻¹ * (tStar - -Real.log (μ * α * s)) - μ * ((μ * α)⁻¹ - s) -
              (-α⁻¹ * tStar) = α⁻¹ * (μ * α * s - 1 - Real.log (μ * α * s)) := by
            field_simp [hα.ne']
            ring
          linarith
      by_cases hCutT : s ≤ Real.exp (-t) / (μ * α)
      · obtain ⟨hpT, _⟩ := optimalPolicy_rate_eq_var_of_le_cutoff hα hμ hs hCutT
        rw [hpT, policySubObj_def, linkRate_exp_sub_one hs, sub_self, max_self, mul_zero, zero_sub]
        rcases le_total ((μ * α)⁻¹ - s) 0 with hNeg | hPos
        · have hxGe1 : 1 ≤ μ * α * s := by
            have hsGe : (μ * α)⁻¹ ≤ s := sub_nonpos.mp hNeg
            calc 1 = (μ * α) * (μ * α)⁻¹ := (mul_inv_cancel₀ hμα.ne').symm
              _ ≤ (μ * α) * s := mul_le_mul_of_nonneg_left hsGe hμα.le
              _ = μ * α * s := by ring
          have hExpSub : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
          have hExpNonneg : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht]
          have hProdLe : t ≤ μ * α * s * (Real.exp t - 1) := by
            calc t ≤ 1 * (Real.exp t - 1) := by linarith
              _ ≤ (μ * α * s) * (Real.exp t - 1) :=
                  mul_le_mul_of_nonneg_right hxGe1 hExpNonneg
          have hTopBound : -μ * (s * (Real.exp t - 1)) ≤ -α⁻¹ * t := by
            have h1 : α⁻¹ * (t - μ * α * s * (Real.exp t - 1)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
            have hEq : -μ * (s * (Real.exp t - 1)) - (-α⁻¹ * t) =
                α⁻¹ * (t - μ * α * s * (Real.exp t - 1)) := by
              field_simp [hα.ne']
              ring
            linarith
          linarith
        · have hStarVal : policySubObj α tStar μ s (max ((μ * α)⁻¹ - s) 0) =
              -α⁻¹ * (tStar - -Real.log (μ * α * s)) - μ * ((μ * α)⁻¹ - s) := by
            rw [max_eq_left hPos, policySubObj_def]
            have hRateVal : linkRate ((μ * α)⁻¹ - s) s = -Real.log (μ * α * s) := by
              rw [linkRate_def]
              have hArg : 1 + ((μ * α)⁻¹ - s) / s = (μ * α * s)⁻¹ := by
                field_simp [hs.ne', hμα.ne']
                ring
              rw [hArg, Real.log_inv]
            have hRateLtStar : linkRate ((μ * α)⁻¹ - s) s ≤ tStar := by
              rw [hRateVal, ← Real.exp_le_exp, Real.exp_neg, Real.exp_log (mul_pos hμα hs)]
              have h1 : Real.exp (-tStar) < s * (μ * α) := (div_lt_iff₀ hμα).mp hCutStar
              have h2 : (s * (μ * α))⁻¹ < (Real.exp (-tStar))⁻¹ :=
                inv_strictAnti₀ (Real.exp_pos _) h1
              rw [← Real.exp_neg, neg_neg, mul_comm] at h2
              exact h2.le
            rw [max_eq_left (sub_nonneg.mpr hRateLtStar), hRateVal]
          rw [hStarVal]
          have hLogMul : Real.log (μ * α * s) + t ≤ μ * α * s * Real.exp t - 1 := by
            have h1 : Real.log ((μ * α * s) * Real.exp t) ≤ (μ * α * s) * Real.exp t - 1 :=
              Real.log_le_sub_one_of_pos (mul_pos (mul_pos hμα hs) (Real.exp_pos t))
            rw [Real.log_mul (mul_pos hμα hs).ne' (Real.exp_pos t).ne', Real.log_exp] at h1
            exact h1
          have h1 : α⁻¹ * (Real.log (μ * α * s) + t + 1 - μ * α * s * Real.exp t) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          have hEq : -μ * (s * (Real.exp t - 1)) -
              (-α⁻¹ * (tStar - -Real.log (μ * α * s)) - μ * ((μ * α)⁻¹ - s)) -
              -α⁻¹ * (t - tStar) =
              α⁻¹ * (Real.log (μ * α * s) + t + 1 - μ * α * s * Real.exp t) := by
            field_simp [hα.ne']
            ring
          linarith
      · push Not at hCutT
        rw [optimalPolicy_eq_waterfilling_of_gt_cutoff hα hμ hs ht hCutT]
        rcases le_total ((μ * α)⁻¹ - s) 0 with hNeg | hPos
        · rw [max_eq_right hNeg] at hStarBound ⊢
          rw [policySubObj_def, linkRate_zero, sub_zero, max_eq_left ht, mul_zero, sub_zero]
          linarith
        · rw [max_eq_left hPos]
          have hRateLtStar : linkRate ((μ * α)⁻¹ - s) s ≤ tStar := by
            have hRateVal : linkRate ((μ * α)⁻¹ - s) s = -Real.log (μ * α * s) := by
              rw [linkRate_def]
              have hArg : 1 + ((μ * α)⁻¹ - s) / s = (μ * α * s)⁻¹ := by
                field_simp [hs.ne', hμα.ne']
                ring
              rw [hArg, Real.log_inv]
            rw [hRateVal, ← Real.exp_le_exp, Real.exp_neg, Real.exp_log (mul_pos hμα hs)]
            have h1 : Real.exp (-tStar) < s * (μ * α) := (div_lt_iff₀ hμα).mp hCutStar
            have h2 : (s * (μ * α))⁻¹ < (Real.exp (-tStar))⁻¹ :=
              inv_strictAnti₀ (Real.exp_pos _) h1
            rw [← Real.exp_neg, neg_neg, mul_comm] at h2
            exact h2.le
          have hStarVal : policySubObj α tStar μ s ((μ * α)⁻¹ - s) =
              -α⁻¹ * (tStar - linkRate ((μ * α)⁻¹ - s) s) - μ * ((μ * α)⁻¹ - s) := by
            rw [policySubObj_def, max_eq_left (sub_nonneg.mpr hRateLtStar)]
          rw [hStarVal, policySubObj_def]
          have hMaxGe : t - linkRate ((μ * α)⁻¹ - s) s ≤
              max (t - linkRate ((μ * α)⁻¹ - s) s) 0 := le_max_left _ _
          have h1 : -α⁻¹ * max (t - linkRate ((μ * α)⁻¹ - s) s) 0 ≤
              -α⁻¹ * (t - linkRate ((μ * α)⁻¹ - s) s) := by nlinarith [inv_pos.mpr hα]
          have hExpand : -α⁻¹ * (t - linkRate ((μ * α)⁻¹ - s) s) -
              (-α⁻¹ * (tStar - linkRate ((μ * α)⁻¹ - s) s)) = -α⁻¹ * (t - tStar) := by ring
          linarith
  rw [varSubObj_def, varSubObj_def]
  have hExpTerm : empExpect (fun i ↦ policySubSup α t μ (σSq i)) -
      empExpect (fun i ↦ policySubSup α tStar μ (σSq i)) ≤
      -α⁻¹ * (1 - varStationarityLhs α μ σSq tStar) * (t - tStar) := by
    rw [← empExpect_sub, varStationarityLhs_eq_empExpect_max hα hμ]
    calc empExpect (fun i ↦ policySubSup α t μ (σSq i) - policySubSup α tStar μ (σSq i))
        ≤ empExpect (fun i ↦ -α⁻¹ * (1 - ΦStar i) * (t - tStar)) := empExpect_mono hTerm
      _ = (-α⁻¹ * (t - tStar)) * empExpect (fun i ↦ 1 - ΦStar i) := by
          rw [← empExpect_smul]
          refine congrArg empExpect (funext fun i ↦ by ring)
      _ = (-α⁻¹ * (t - tStar)) * (1 - empExpect ΦStar) := by
          rw [empExpect_sub, empExpect_const hN]
      _ = -α⁻¹ * (1 - empExpect ΦStar) * (t - tStar) := by ring
  linarith

/-! ### Theorem 2: Global Optimal Value-at-Risk Level -/

private lemma exists_high_varStationarityLhs_eq_zero {N_U : ℕ} (hN : 0 < N_U) {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    ∃ tHi : ℝ, 0 ≤ tHi ∧ varStationarityLhs α μ σSq tHi = 0 := by
  have : Nonempty (Fin N_U) := Fin.pos_iff_nonempty.mp hN
  have hμα : 0 < μ * α := mul_pos hμ hα
  let σMin := Finset.univ.inf' Finset.univ_nonempty σSq
  have hσMinPos : 0 < σMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hσ i
  let tHi := max 0 (Real.log ((μ * α * σMin)⁻¹) + 1)
  refine ⟨tHi, le_max_left _ _, ?_⟩
  rw [varStationarityLhs_eq_empExpect_max hα hμ]
  have hZero : ∀ i : Fin N_U, max (1 - σSq i * (μ * α * Real.exp tHi)) 0 = 0 := by
    intro i
    refine max_eq_right (sub_nonpos.mpr ?_)
    have hMinLe : σMin ≤ σSq i := Finset.inf'_le _ (Finset.mem_univ i)
    have hLogLt : Real.log ((μ * α * σMin)⁻¹) < tHi :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hInvLt : (μ * α * σMin)⁻¹ < Real.exp tHi := by
      rw [← Real.exp_log (inv_pos.mpr (mul_pos hμα hσMinPos))]
      exact Real.exp_lt_exp.mpr hLogLt
    have h1 : 1 ≤ σMin * (μ * α * Real.exp tHi) := by
      have h2 : 1 < Real.exp tHi * (μ * α * σMin) :=
        (inv_lt_iff_one_lt_mul₀ (mul_pos hμα hσMinPos)).mp hInvLt
      linarith [show σMin * (μ * α * Real.exp tHi) = Real.exp tHi * (μ * α * σMin) by ring]
    exact h1.trans (mul_le_mul_of_nonneg_right hMinLe (by positivity))
  have hFun : (fun i : Fin N_U ↦ max (1 - σSq i * (μ * α * Real.exp tHi)) 0) =
      fun _ ↦ 0 := funext hZero
  rw [hFun, empExpect_const hN]

/-- **Theorem 2 (Optimal Value-at-Risk, `\label{theorem:t_solution}`, Equation (13))**:
When $0 < \alpha < 1$, $\mu > 0$, $\sigma_i^2 > 0$, and the interior condition
$1 - \alpha \le \Phi(0)$ holds (satisfied at every optimal dual multiplier when $P_0 > 0$),
there exists $t^* \ge 0$ globally maximizing `varSubObj α μ σSq` over all $t \in \mathbb{R}$
and satisfying Equation (13):
$F_{\sigma^2}(e^{-t^*}/(\mu\alpha)) - \frac{\mu\alpha}{e^{-t^*}}\mathbb{E}[\sigma^2
\mathbf{1}_{\{\sigma^2 \le e^{-t^*}/(\mu\alpha)\}}] = 1 - \alpha$. -/
theorem exists_optimal_var_eq_one_sub_alpha {N_U : ℕ} (hN : 0 < N_U) {α μ : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    (hInt : 1 - α ≤ varStationarityLhs α μ σSq 0) :
    ∃ tStar : ℝ, 0 ≤ tStar ∧
      (∀ t : ℝ, varSubObj α μ σSq t ≤ varSubObj α μ σSq tStar) ∧
      varStationarityLhs α μ σSq tStar = 1 - α := by
  obtain ⟨tHi, htHi0, htHiEq⟩ := exists_high_varStationarityLhs_eq_zero hN hα hμ hσ
  have hHiLe : varStationarityLhs α μ σSq tHi ≤ 1 - α := by linarith
  have hMem : 1 - α ∈ Set.Icc (varStationarityLhs α μ σSq tHi) (varStationarityLhs α μ σSq 0) :=
    ⟨hHiLe, hInt⟩
  obtain ⟨tStar, htStarMem, htStarEq⟩ := intermediate_value_Icc' htHi0
    (continuous_varStationarityLhs hα hμ σSq).continuousOn hMem
  have hMaxNonneg : ∀ t : ℝ, 0 ≤ t → varSubObj α μ σSq t ≤ varSubObj α μ σSq tStar := by
    intro t ht
    have hTan := varSubObj_le_tangent hN hα hμ hσ htStarMem.1 ht
    rw [htStarEq, sub_sub_cancel, inv_mul_cancel₀ hα.ne', sub_self, zero_mul] at hTan
    linarith
  refine ⟨tStar, htStarMem.1, fun t ↦ ?_, htStarEq⟩
  rcases le_total t 0 with ht | ht
  · exact (varSubObj_le_zero_of_nonpos hN hα hμ hσ ht).trans (hMaxNonneg 0 le_rfl)
  · exact hMaxNonneg t ht

/-- Complete KKT characterization for Theorem 2 valid for all $\mu > 0$ and $\alpha \in (0, 1]$:
there exists $t^* \ge 0$ globally maximizing `varSubObj α μ σSq` over all $t \in \mathbb{R}$
such that $\Phi(t^*) \le 1 - \alpha$ with equality whenever $t^* > 0$. -/
theorem exists_optimal_var_kkt {N_U : ℕ} (hN : 0 < N_U) {α μ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    ∃ tStar : ℝ, 0 ≤ tStar ∧
      (∀ t : ℝ, varSubObj α μ σSq t ≤ varSubObj α μ σSq tStar) ∧
      varStationarityLhs α μ σSq tStar ≤ 1 - α ∧
      (tStar = 0 ∨ varStationarityLhs α μ σSq tStar = 1 - α) := by
  by_cases hInt : 1 - α ≤ varStationarityLhs α μ σSq 0
  · by_cases hαLt : α < 1
    · obtain ⟨tStar, ht0, hMax, hEq⟩ :=
        exists_optimal_var_eq_one_sub_alpha hN hα hαLt hμ hσ hInt
      exact ⟨tStar, ht0, hMax, hEq.le, Or.inr hEq⟩
    · have hαEq : α = 1 := le_antisymm hα1 (not_lt.mp hαLt)
      subst hαEq
      obtain ⟨tHi, htHi0, hHiZero⟩ :=
        exists_high_varStationarityLhs_eq_zero hN (zero_lt_one : (0 : ℝ) < 1) hμ hσ
      have hMaxNonneg : ∀ t : ℝ, 0 ≤ t → varSubObj 1 μ σSq t ≤ varSubObj 1 μ σSq tHi := by
        intro t ht
        have hTan := varSubObj_le_tangent hN (zero_lt_one : (0 : ℝ) < 1) hμ hσ htHi0 ht
        rw [hHiZero] at hTan
        norm_num at hTan
        linarith
      refine ⟨tHi, htHi0, fun t ↦ ?_, by linarith, Or.inr (by linarith)⟩
      rcases le_total t 0 with ht | ht
      · exact (varSubObj_le_zero_of_nonpos hN zero_lt_one hμ hσ ht).trans (hMaxNonneg 0 le_rfl)
      · exact hMaxNonneg t ht
  · push Not at hInt
    have hMaxNonneg : ∀ t : ℝ, 0 ≤ t → varSubObj α μ σSq t ≤ varSubObj α μ σSq 0 := by
      intro t ht
      have hTan := varSubObj_le_tangent hN hα hμ hσ le_rfl ht
      have hCoeffNonpos : 1 - α⁻¹ * (1 - varStationarityLhs α μ σSq 0) ≤ 0 := by
        have h1 : α < 1 - varStationarityLhs α μ σSq 0 := by linarith
        have h2 : 1 ≤ α⁻¹ * (1 - varStationarityLhs α μ σSq 0) := by
          calc 1 = α⁻¹ * α := (inv_mul_cancel₀ hα.ne').symm
            _ ≤ α⁻¹ * (1 - varStationarityLhs α μ σSq 0) :=
                mul_le_mul_of_nonneg_left h1.le (by positivity)
        linarith
      have hProdNonpos : (1 - α⁻¹ * (1 - varStationarityLhs α μ σSq 0)) * (t - 0) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hCoeffNonpos (by linarith)
      linarith
    refine ⟨0, le_rfl, fun t ↦ ?_, hInt.le, Or.inl rfl⟩
    rcases le_total t 0 with ht | ht
    · exact varSubObj_le_zero_of_nonpos hN hα hμ hσ ht
    · exact hMaxNonneg t ht

/-! ### Uniqueness, Continuity, and Canonical `optimalVar` with Two-Sided Bounds -/

private lemma exists_pos_of_finset_sum_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra hNot
  push Not at hNot
  linarith [Finset.sum_nonpos hNot]

/-- Uniqueness of the optimal VaR root $t^* \ge 0$ when $\alpha \in (0, 1)$ and $\mu > 0$. -/
theorem unique_optimal_var_kkt_of_lt_one {N_U : ℕ} (hN : 0 < N_U) {α μ : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hLe₁ : varStationarityLhs α μ σSq t₁ ≤ 1 - α)
    (hOr₁ : t₁ = 0 ∨ varStationarityLhs α μ σSq t₁ = 1 - α)
    (hLe₂ : varStationarityLhs α μ σSq t₂ ≤ 1 - α)
    (hOr₂ : t₂ = 0 ∨ varStationarityLhs α μ σSq t₂ = 1 - α) :
    t₁ = t₂ := by
  have hStrict : ∀ a b : ℝ, a < b → 0 < varStationarityLhs α μ σSq a →
      varStationarityLhs α μ σSq b < varStationarityLhs α μ σSq a := by
    intro a b hab haPos
    simp only [varStationarityLhs_eq_empExpect_max hα hμ, empExpect_def] at haPos ⊢
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have hSumPos : 0 < ∑ i : Fin N_U, max (1 - σSq i * (μ * α * Real.exp a)) 0 := by
      by_contra hNot
      push Not at hNot
      have : (1 / (N_U : ℝ)) * ∑ i : Fin N_U, max (1 - σSq i * (μ * α * Real.exp a)) 0 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hNot
      linarith
    obtain ⟨i₀, _, hi₀Pos⟩ := exists_pos_of_finset_sum_pos Finset.univ _ hSumPos
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hMul : σSq i * (μ * α * Real.exp a) ≤ σSq i * (μ * α * Real.exp b) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab.le) (by positivity)) (hσ i).le
      exact max_le_max_right 0 (sub_le_sub_left hMul 1)
    · have hi₀Lt1 : σSq i₀ * (μ * α * Real.exp a) < 1 := by
        by_contra hGe
        push Not at hGe
        rw [max_eq_right (sub_nonpos.mpr hGe)] at hi₀Pos
        exact lt_irrefl 0 hi₀Pos
      have hMulLt : σSq i₀ * (μ * α * Real.exp a) < σSq i₀ * (μ * α * Real.exp b) :=
        mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hab) (by positivity)) (hσ i₀)
      exact max_lt_iff.mpr ⟨(sub_lt_sub_left hMulLt 1).trans_le (le_max_left _ _), hi₀Pos⟩
  rcases lt_trichotomy t₁ t₂ with hLt | rfl | hGt
  · have ht₂Pos : 0 < t₂ := lt_of_le_of_lt ht₁ hLt
    have hEq₂ : varStationarityLhs α μ σSq t₂ = 1 - α :=
      hOr₂.resolve_left ht₂Pos.ne'
    have hPos₁ : 0 < varStationarityLhs α μ σSq t₁ := by
      have hMono := antitone_varStationarityLhs hα hμ hσ hLt.le
      linarith
    have := hStrict t₁ t₂ hLt hPos₁
    linarith
  · rfl
  · have ht₁Pos : 0 < t₁ := lt_of_le_of_lt ht₂ hGt
    have hEq₁ : varStationarityLhs α μ σSq t₁ = 1 - α :=
      hOr₁.resolve_left ht₁Pos.ne'
    have hPos₂ : 0 < varStationarityLhs α μ σSq t₂ := by
      have hMono := antitone_varStationarityLhs hα hμ hσ hGt.le
      linarith
    have := hStrict t₂ t₁ hGt hPos₂
    linarith

/-- Continuity of the unique optimal VaR function $\mu \mapsto t^*(\mu)$ on $(0, \infty)$
when $0 < \alpha < 1$. -/
theorem continuousOn_unique_var_of_lt_one {N_U : ℕ} (hN : 0 < N_U) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    (tOf : ℝ → ℝ)
    (htNonneg : ∀ μ, 0 < μ → 0 ≤ tOf μ)
    (htLe : ∀ μ, 0 < μ → varStationarityLhs α μ σSq (tOf μ) ≤ 1 - α)
    (htOr : ∀ μ, 0 < μ → tOf μ = 0 ∨ varStationarityLhs α μ σSq (tOf μ) = 1 - α) :
    ContinuousOn tOf (Set.Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro μ₀ hμ₀ ε hε
  have hContMu : ∀ t : ℝ, ContinuousOn (fun μ ↦ varStationarityLhs α μ σSq t) (Set.Ioi 0) := by
    intro t
    have hBase : Continuous (fun μ : ℝ ↦
        (1 / (N_U : ℝ)) * ∑ i : Fin N_U, max (1 - σSq i * (μ * α * Real.exp t)) 0) := by fun_prop
    refine hBase.continuousOn.congr fun μ hμ ↦ ?_
    rw [varStationarityLhs_eq_empExpect_max hα hμ, empExpect_def]
  by_cases ht₀Pos : 0 < tOf μ₀
  · let δt := min (ε / 2) (tOf μ₀ / 2)
    have hδtPos : 0 < δt := lt_min (half_pos hε) (half_pos ht₀Pos)
    let tLo := tOf μ₀ - δt
    let tHi := tOf μ₀ + δt
    have htLoPos : 0 < tLo := by
      have : δt ≤ tOf μ₀ / 2 := min_le_right _ _
      dsimp [tLo]
      linarith
    have htLoLt : tLo < tOf μ₀ := by dsimp [tLo]; linarith
    have htHiGt : tOf μ₀ < tHi := by dsimp [tHi]; linarith
    have hEq₀ : varStationarityLhs α μ₀ σSq (tOf μ₀) = 1 - α :=
      (htOr μ₀ hμ₀).resolve_left ht₀Pos.ne'
    have hLoGt : 1 - α < varStationarityLhs α μ₀ σSq tLo := by
      by_contra hNot
      push Not at hNot
      have hMono := antitone_varStationarityLhs hα hμ₀ hσ htLoLt.le
      have hLoEq : varStationarityLhs α μ₀ σSq tLo = 1 - α := by linarith
      have hUniq := unique_optimal_var_kkt_of_lt_one hN hα hα1 hμ₀ hσ htLoPos.le
        (htNonneg μ₀ hμ₀) hLoEq.le (Or.inr hLoEq) (htLe μ₀ hμ₀) (htOr μ₀ hμ₀)
      linarith
    have hHiLt : varStationarityLhs α μ₀ σSq tHi < 1 - α := by
      by_contra hNot
      push Not at hNot
      have hMono := antitone_varStationarityLhs hα hμ₀ hσ htHiGt.le
      have hHiEq : varStationarityLhs α μ₀ σSq tHi = 1 - α := by linarith
      have hUniq := unique_optimal_var_kkt_of_lt_one hN hα hα1 hμ₀ hσ
        ((htNonneg μ₀ hμ₀).trans htHiGt.le) (htNonneg μ₀ hμ₀) hHiEq.le (Or.inr hHiEq)
        (htLe μ₀ hμ₀) (htOr μ₀ hμ₀)
      linarith
    obtain ⟨δ₁, hδ₁Pos, hδ₁Spec⟩ :=
      Metric.continuousAt_iff.mp ((hContMu tLo).continuousAt (isOpen_Ioi.mem_nhds hμ₀)) _
        (sub_pos.mpr hLoGt)
    obtain ⟨δ₂, hδ₂Pos, hδ₂Spec⟩ :=
      Metric.continuousAt_iff.mp ((hContMu tHi).continuousAt (isOpen_Ioi.mem_nhds hμ₀)) _
        (sub_pos.mpr hHiLt)
    refine ⟨min δ₁ δ₂, lt_min hδ₁Pos hδ₂Pos, fun μ hμ hDist ↦ ?_⟩
    have hDist₁ : dist μ μ₀ < δ₁ := lt_of_lt_of_le hDist (min_le_left _ _)
    have hDist₂ : dist μ μ₀ < δ₂ := lt_of_lt_of_le hDist (min_le_right _ _)
    have hLoMu : 1 - α < varStationarityLhs α μ σSq tLo := by
      have := Real.dist_eq _ _ ▸ hδ₁Spec hDist₁
      linarith [(abs_lt.mp this).1]
    have hHiMu : varStationarityLhs α μ σSq tHi < 1 - α := by
      have := Real.dist_eq _ _ ▸ hδ₂Spec hDist₂
      linarith [(abs_lt.mp this).2]
    obtain ⟨t', ht'Mem, ht'Eq⟩ := intermediate_value_Icc' (htLoLt.le.trans htHiGt.le)
      (continuous_varStationarityLhs hα hμ σSq).continuousOn ⟨hHiMu.le, hLoMu.le⟩
    have ht'Nonneg : 0 ≤ t' := htLoPos.le.trans ht'Mem.1
    have hUniq := unique_optimal_var_kkt_of_lt_one hN hα hα1 hμ hσ (htNonneg μ hμ) ht'Nonneg
      (htLe μ hμ) (htOr μ hμ) ht'Eq.le (Or.inr ht'Eq)
    rw [Real.dist_eq, abs_lt]
    have hδtLe : δt ≤ ε / 2 := min_le_left _ _
    dsimp [tLo, tHi] at ht'Mem
    constructor <;> linarith [ht'Mem.1, ht'Mem.2]
  · push Not at ht₀Pos
    have ht₀Eq : tOf μ₀ = 0 := le_antisymm ht₀Pos (htNonneg μ₀ hμ₀)
    let tHi := ε / 2
    have hHiLt : varStationarityLhs α μ₀ σSq tHi < 1 - α := by
      have hLe0 : varStationarityLhs α μ₀ σSq 0 ≤ 1 - α := by
        have := htLe μ₀ hμ₀
        rwa [ht₀Eq] at this
      have hMono := antitone_varStationarityLhs hα hμ₀ hσ (show (0 : ℝ) ≤ tHi by positivity)
      by_cases hPos0 : 0 < varStationarityLhs α μ₀ σSq 0
      · rw [varStationarityLhs_eq_empExpect_max hα hμ₀, empExpect_def] at hPos0
        have hSumPos : 0 < ∑ i : Fin N_U, max (1 - σSq i * (μ₀ * α * Real.exp 0)) 0 := by
          by_contra hS
          push Not at hS
          have : (1 / (N_U : ℝ)) *
              ∑ i : Fin N_U, max (1 - σSq i * (μ₀ * α * Real.exp 0)) 0 ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hS
          linarith
        obtain ⟨i₀, _, hi₀⟩ := exists_pos_of_finset_sum_pos Finset.univ _ hSumPos
        have hi₀Lt : σSq i₀ * (μ₀ * α * Real.exp 0) < 1 := by
          by_contra hGe
          push Not at hGe
          rw [max_eq_right (sub_nonpos.mpr hGe)] at hi₀
          exact lt_irrefl 0 hi₀
        have hStrict : varStationarityLhs α μ₀ σSq tHi < varStationarityLhs α μ₀ σSq 0 := by
          simp only [varStationarityLhs_eq_empExpect_max hα hμ₀, empExpect_def]
          have htHiPos : 0 < tHi := by dsimp [tHi]; positivity
          have hμα₀ : 0 < μ₀ * α := mul_pos hμ₀ hα
          refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun i _ ↦ ?_)
            ⟨i₀, Finset.mem_univ i₀, ?_⟩) (by positivity)
          · have hMul : σSq i * (μ₀ * α * Real.exp 0) ≤ σSq i * (μ₀ * α * Real.exp tHi) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htHiPos.le) hμα₀.le)
                (hσ i).le
            exact max_le_max_right 0 (sub_le_sub_left hMul 1)
          · have hMulLt : σSq i₀ * (μ₀ * α * Real.exp 0) < σSq i₀ * (μ₀ * α * Real.exp tHi) :=
              mul_lt_mul_of_pos_left
                (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr htHiPos) hμα₀) (hσ i₀)
            exact max_lt_iff.mpr ⟨(sub_lt_sub_left hMulLt 1).trans_le (le_max_left _ _), hi₀⟩
        linarith
      · push Not at hPos0
        linarith
    obtain ⟨δ₁, hδ₁Pos, hδ₁Spec⟩ :=
      Metric.continuousAt_iff.mp ((hContMu tHi).continuousAt (isOpen_Ioi.mem_nhds hμ₀)) _
        (sub_pos.mpr hHiLt)
    refine ⟨δ₁, hδ₁Pos, fun μ hμ hDist ↦ ?_⟩
    have hHiMu : varStationarityLhs α μ σSq tHi < 1 - α := by
      have := Real.dist_eq _ _ ▸ hδ₁Spec hDist
      linarith [(abs_lt.mp this).2]
    have htLeHi : tOf μ ≤ tHi := by
      by_contra hGt
      push Not at hGt
      have hEq := (htOr μ hμ).resolve_left (lt_trans (by positivity) hGt).ne'
      have hMono := antitone_varStationarityLhs hα hμ hσ hGt.le
      linarith
    rw [Real.dist_eq, ht₀Eq, sub_zero, abs_of_nonneg (htNonneg μ hμ)]
    dsimp [tHi] at htLeHi
    linarith

/-- Canonical optimal VaR level $t^*(\mu)$ for Theorem 2: the unique KKT solution when
$0 < \alpha < 1$, and the minimal waterfilling ceiling
$\max(0, \max_i \log((\mu \sigma_i^2)^{-1}))$ when $\alpha = 1$. -/
noncomputable def optimalVar {N_U : ℕ} (α μ : ℝ) (σSq : Fin N_U → ℝ) : ℝ := by
  classical
  exact if h : 0 < N_U ∧ 0 < α ∧ α < 1 ∧ 0 < μ ∧ ∀ i, 0 < σSq i then
    Classical.choose (exists_optimal_var_kkt h.1 h.2.1 h.2.2.1.le h.2.2.2.1 h.2.2.2.2)
  else if h1 : 0 < N_U ∧ α = 1 ∧ 0 < μ ∧ ∀ i, 0 < σSq i then
    max 0 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h1.1))
      fun i : Fin N_U ↦ Real.log ((μ * σSq i)⁻¹))
  else 0

theorem optimalVar_nonneg {N_U : ℕ} (α μ : ℝ) (σSq : Fin N_U → ℝ) :
    0 ≤ optimalVar α μ σSq := by
  classical
  rw [optimalVar]
  split_ifs with h h1
  · exact (Classical.choose_spec
      (exists_optimal_var_kkt h.1 h.2.1 h.2.2.1.le h.2.2.2.1 h.2.2.2.2)).1
  · exact le_max_left _ _
  · exact le_rfl

/-- KKT optimality of `optimalVar α μ σSq` for all $N_U > 0$, $\alpha \in (0, 1]$, $\mu > 0$,
and $\sigma_i^2 > 0$. -/
theorem optimalVar_kkt {N_U : ℕ} (hN : 0 < N_U) {α μ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    (∀ t : ℝ, varSubObj α μ σSq t ≤ varSubObj α μ σSq (optimalVar α μ σSq)) ∧
      varStationarityLhs α μ σSq (optimalVar α μ σSq) ≤ 1 - α ∧
      (optimalVar α μ σSq = 0 ∨ varStationarityLhs α μ σSq (optimalVar α μ σSq) = 1 - α) := by
  classical
  by_cases hαLt : α < 1
  · have hDef : optimalVar α μ σSq =
        Classical.choose (exists_optimal_var_kkt hN hα hαLt.le hμ hσ) := by
      rw [optimalVar]
      split_ifs with h
      · rfl
      · exact (h ⟨hN, hα, hαLt, hμ, hσ⟩).elim
      · exact (h ⟨hN, hα, hαLt, hμ, hσ⟩).elim
    rw [hDef]
    have hSpec := Classical.choose_spec (exists_optimal_var_kkt hN hα hαLt.le hμ hσ)
    exact ⟨hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2⟩
  · have hαEq : α = 1 := le_antisymm hα1 (not_lt.mp hαLt)
    subst hαEq
    have hDef : optimalVar 1 μ σSq =
        max 0 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
          fun i : Fin N_U ↦ Real.log ((μ * σSq i)⁻¹)) := by
      rw [optimalVar]
      split_ifs with h h1
      · exact (lt_irrefl 1 h.2.2.1).elim
      · rfl
      · exact (h1 ⟨hN, rfl, hμ, hσ⟩).elim
    have hZero : varStationarityLhs 1 μ σSq (optimalVar 1 μ σSq) = 0 := by
      rw [varStationarityLhs_eq_empExpect_max zero_lt_one hμ]
      have hFun : (fun i : Fin N_U ↦
          max (1 - σSq i * (μ * 1 * Real.exp (optimalVar 1 μ σSq))) 0) = fun _ ↦ 0 := by
        ext i
        refine max_eq_right (sub_nonpos.mpr ?_)
        have hLogLe : Real.log ((μ * σSq i)⁻¹) ≤ optimalVar 1 μ σSq := by
          rw [hDef]
          exact (Finset.le_sup' (fun j : Fin N_U ↦ Real.log ((μ * σSq j)⁻¹))
            (Finset.mem_univ i)).trans (le_max_right 0 _)
        have hInvLe : (μ * σSq i)⁻¹ ≤ Real.exp (optimalVar 1 μ σSq) := by
          rw [← Real.exp_log (inv_pos.mpr (mul_pos hμ (hσ i)))]
          exact Real.exp_le_exp.mpr hLogLe
        have h1 : 1 ≤ (μ * σSq i) * Real.exp (optimalVar 1 μ σSq) := by
          calc 1 = (μ * σSq i) * (μ * σSq i)⁻¹ :=
                (mul_inv_cancel₀ (mul_pos hμ (hσ i)).ne').symm
            _ ≤ (μ * σSq i) * Real.exp (optimalVar 1 μ σSq) :=
                mul_le_mul_of_nonneg_left hInvLe (mul_pos hμ (hσ i)).le
        linarith [show σSq i * (μ * 1 * Real.exp (optimalVar 1 μ σSq)) =
          (μ * σSq i) * Real.exp (optimalVar 1 μ σSq) by ring]
      rw [hFun, empExpect_const hN]
    have hMaxNonneg : ∀ t : ℝ, 0 ≤ t →
        varSubObj 1 μ σSq t ≤ varSubObj 1 μ σSq (optimalVar 1 μ σSq) := by
      intro t ht
      have hTan := varSubObj_le_tangent hN zero_lt_one hμ hσ (optimalVar_nonneg 1 μ σSq) ht
      rw [hZero] at hTan
      norm_num at hTan
      linarith
    refine ⟨fun t ↦ ?_, by linarith, Or.inr (by linarith)⟩
    rcases le_total t 0 with ht | ht
    · exact (varSubObj_le_zero_of_nonpos hN zero_lt_one hμ hσ ht).trans (hMaxNonneg 0 le_rfl)
    · exact hMaxNonneg t ht

theorem optimalVar_eq_of_kkt_of_lt_one {N_U : ℕ} (hN : 0 < N_U) {α μ tStar : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    (htStar : 0 ≤ tStar) (hLe : varStationarityLhs α μ σSq tStar ≤ 1 - α)
    (hOr : tStar = 0 ∨ varStationarityLhs α μ σSq tStar = 1 - α) :
    tStar = optimalVar α μ σSq := by
  obtain ⟨_, hOptLe, hOptOr⟩ := optimalVar_kkt hN hα hα1.le hμ hσ
  exact unique_optimal_var_kkt_of_lt_one hN hα hα1 hμ hσ htStar (optimalVar_nonneg α μ σSq)
    hLe hOr hOptLe hOptOr

theorem continuousOn_optimalVar_of_lt_one {N_U : ℕ} (hN : 0 < N_U) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    ContinuousOn (fun μ ↦ optimalVar α μ σSq) (Set.Ioi 0) :=
  continuousOn_unique_var_of_lt_one hN hα hα1 hσ (fun μ ↦ optimalVar α μ σSq)
    (fun μ _ ↦ optimalVar_nonneg α μ σSq)
    (fun _ hμ ↦ (optimalVar_kkt hN hα hα1.le hμ hσ).2.1)
    (fun _ hμ ↦ (optimalVar_kkt hN hα hα1.le hμ hσ).2.2)

/-- Exact closed form of `optimalVar` at $\alpha = 1$:
`optimalVar 1 μ σSq = max 0 (log ((μ * σMin)⁻¹))` where `σMin = min_i σSq i`. -/
theorem optimalVar_one_eq {N_U : ℕ} (hN : 0 < N_U) {μ : ℝ} (hμ : 0 < μ)
    {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    optimalVar 1 μ σSq =
      max 0 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        fun i : Fin N_U ↦ Real.log ((μ * σSq i)⁻¹)) := by
  classical
  rw [optimalVar]
  split_ifs with h h1
  · exact (lt_irrefl 1 h.2.2.1).elim
  · rfl
  · exact (h1 ⟨hN, rfl, hμ, hσ⟩).elim

/-- Upper exponential bound on `optimalVar α μ σSq`:
$e^{t^*(\mu)} \le \max\bigl(1, (\mu \alpha \min_i \sigma_i^2)^{-1}\bigr)$. -/
theorem exp_optimalVar_le {N_U : ℕ} (hN : 0 < N_U) {α μ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    let σMin := Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) σSq
    Real.exp (optimalVar α μ σSq) ≤ max 1 ((μ * α * σMin)⁻¹) := by
  intro σMin
  have hσMinPos : 0 < σMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hσ i
  have hμα : 0 < μ * α := mul_pos hμ hα
  by_cases hαLt : α < 1
  · obtain ⟨_, _, hOr⟩ := optimalVar_kkt hN hα hα1 hμ hσ
    rcases hOr with hZero | hEq
    · rw [hZero, Real.exp_zero]
      exact le_max_left _ _
    · have hPos : 0 < varStationarityLhs α μ σSq (optimalVar α μ σSq) := by linarith
      rw [varStationarityLhs_eq_empExpect_max hα hμ, empExpect_def] at hPos
      have hSumPos : 0 < ∑ i : Fin N_U,
          max (1 - σSq i * (μ * α * Real.exp (optimalVar α μ σSq))) 0 := by
        by_contra hS
        push Not at hS
        have : (1 / (N_U : ℝ)) * ∑ i : Fin N_U,
            max (1 - σSq i * (μ * α * Real.exp (optimalVar α μ σSq))) 0 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hS
        linarith
      obtain ⟨i₀, _, hi₀Pos⟩ := exists_pos_of_finset_sum_pos Finset.univ _ hSumPos
      have hLt1 : σSq i₀ * (μ * α * Real.exp (optimalVar α μ σSq)) < 1 := by
        by_contra hGe
        push Not at hGe
        rw [max_eq_right (sub_nonpos.mpr hGe)] at hi₀Pos
        exact lt_irrefl 0 hi₀Pos
      have hMinLe : σMin ≤ σSq i₀ := Finset.inf'_le _ (Finset.mem_univ i₀)
      have hMinLt1 : σMin * (μ * α * Real.exp (optimalVar α μ σSq)) < 1 :=
        (mul_le_mul_of_nonneg_right hMinLe (by positivity)).trans_lt hLt1
      have hExpLe : Real.exp (optimalVar α μ σSq) ≤ (μ * α * σMin)⁻¹ := by
        have h1 : Real.exp (optimalVar α μ σSq) * (μ * α * σMin) ≤
            (μ * α * σMin)⁻¹ * (μ * α * σMin) := by
          rw [inv_mul_cancel₀ (mul_pos hμα hσMinPos).ne']
          linarith [show Real.exp (optimalVar α μ σSq) * (μ * α * σMin) =
            σMin * (μ * α * Real.exp (optimalVar α μ σSq)) by ring]
        exact le_of_mul_le_mul_right h1 (mul_pos hμα hσMinPos)
      exact hExpLe.trans (le_max_right _ _)
  · have hαEq : α = 1 := le_antisymm hα1 (not_lt.mp hαLt)
    subst hαEq
    rw [optimalVar_one_eq hN hμ hσ, mul_one]
    rcases le_total 0 (Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        fun i : Fin N_U ↦ Real.log ((μ * σSq i)⁻¹)) with hGe0 | hLe0
    · rw [max_eq_right hGe0]
      have hSupLe : Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
          (fun i : Fin N_U ↦ Real.log ((μ * σSq i)⁻¹)) ≤ Real.log ((μ * σMin)⁻¹) := by
        refine Finset.sup'_le _ _ fun i _ ↦ ?_
        refine Real.log_le_log (inv_pos.mpr (mul_pos hμ (hσ i))) ?_
        have hMinLe : σMin ≤ σSq i := Finset.inf'_le _ (Finset.mem_univ i)
        have hProd : μ * σMin ≤ μ * σSq i := mul_le_mul_of_nonneg_left hMinLe hμ.le
        have h1 : (μ * σSq i)⁻¹ * (μ * σMin) ≤ (μ * σMin)⁻¹ * (μ * σMin) := by
          rw [inv_mul_cancel₀ (mul_pos hμ hσMinPos).ne']
          calc (μ * σSq i)⁻¹ * (μ * σMin) ≤ (μ * σSq i)⁻¹ * (μ * σSq i) :=
                mul_le_mul_of_nonneg_left hProd (inv_nonneg.mpr (mul_pos hμ (hσ i)).le)
            _ = 1 := inv_mul_cancel₀ (mul_pos hμ (hσ i)).ne'
        exact le_of_mul_le_mul_right h1 (mul_pos hμ hσMinPos)
      have hExpLe : Real.exp (Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
          (fun i : Fin N_U ↦ Real.log ((μ * σSq i)⁻¹))) ≤ (μ * σMin)⁻¹ := by
        calc Real.exp _ ≤ Real.exp (Real.log ((μ * σMin)⁻¹)) := Real.exp_le_exp.mpr hSupLe
          _ = (μ * σMin)⁻¹ := Real.exp_log (inv_pos.mpr (mul_pos hμ hσMinPos))
      exact hExpLe.trans (le_max_right _ _)
    · rw [max_eq_left hLe0, Real.exp_zero]
      exact le_max_left _ _

/-- Lower exponential bound on `optimalVar α μ σSq`:
$(\mu \max_i \sigma_i^2)^{-1} \le e^{t^*(\mu)}$ for all $\alpha \in (0, 1]$ and $\mu > 0$. -/
theorem inv_mul_sup_le_exp_optimalVar {N_U : ℕ} (hN : 0 < N_U) {α μ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    let σMax := Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) σSq
    (μ * σMax)⁻¹ ≤ Real.exp (optimalVar α μ σSq) := by
  intro σMax
  have hσMaxPos : 0 < σMax := lt_of_lt_of_le (hσ ⟨0, hN⟩)
    (Finset.le_sup' σSq (Finset.mem_univ ⟨0, hN⟩))
  obtain ⟨_, hStatLe, _⟩ := optimalVar_kkt hN hα hα1 hμ hσ
  rw [varStationarityLhs_eq_empExpect_max hα hμ] at hStatLe
  have hLower : 1 - σMax * (μ * α * Real.exp (optimalVar α μ σSq)) ≤
      empExpect fun i ↦ max (1 - σSq i * (μ * α * Real.exp (optimalVar α μ σSq))) 0 := by
    calc 1 - σMax * (μ * α * Real.exp (optimalVar α μ σSq))
        = empExpect (fun _ : Fin N_U ↦
            1 - σMax * (μ * α * Real.exp (optimalVar α μ σSq))) := (empExpect_const hN _).symm
      _ ≤ empExpect fun i ↦ max (1 - σSq i * (μ * α * Real.exp (optimalVar α μ σSq))) 0 := by
          refine empExpect_mono fun i ↦ ?_
          have hLeMax : σSq i ≤ σMax := Finset.le_sup' σSq (Finset.mem_univ i)
          have hMul : σSq i * (μ * α * Real.exp (optimalVar α μ σSq)) ≤
              σMax * (μ * α * Real.exp (optimalVar α μ σSq)) :=
            mul_le_mul_of_nonneg_right hLeMax (by positivity)
          exact (sub_le_sub_left hMul 1).trans (le_max_left _ _)
  have hAlphaLe : α ≤ σMax * (μ * α * Real.exp (optimalVar α μ σSq)) := by linarith
  have hOneLe : 1 ≤ (μ * σMax) * Real.exp (optimalVar α μ σSq) := by
    have h1 : 1 * α ≤ ((μ * σMax) * Real.exp (optimalVar α μ σSq)) * α := by
      linarith [show ((μ * σMax) * Real.exp (optimalVar α μ σSq)) * α =
        σMax * (μ * α * Real.exp (optimalVar α μ σSq)) by ring]
    exact le_of_mul_le_mul_right h1 hα
  have h2 : (μ * σMax)⁻¹ * (μ * σMax) ≤ Real.exp (optimalVar α μ σSq) * (μ * σMax) := by
    rw [inv_mul_cancel₀ (mul_pos hμ hσMaxPos).ne']
    linarith [show Real.exp (optimalVar α μ σSq) * (μ * σMax) =
      (μ * σMax) * Real.exp (optimalVar α μ σSq) by ring]
  exact le_of_mul_le_mul_right h2 (mul_pos hμ hσMaxPos)

/-! ### Boundary Counterexample to Equation (13) for Large Dual Multiplier $\mu$ -/

/-- Non-degenerate 2-terminal noise variance vector $\sigma^2 = (1, 2)$ for boundary
counterexamples. -/
def twoTerminalNoiseVar : Fin 2 → ℝ
  | 0 => 1
  | 1 => 2

/-- Value of `twoTerminalNoiseVar` at terminal `0`. -/
@[simp]
theorem twoTerminalNoiseVar_zero : twoTerminalNoiseVar 0 = 1 := by
  simp [twoTerminalNoiseVar]

/-- Value of `twoTerminalNoiseVar` at terminal `1`. -/
@[simp]
theorem twoTerminalNoiseVar_one : twoTerminalNoiseVar 1 = 2 := by
  simp [twoTerminalNoiseVar]

theorem twoTerminalNoiseVar_pos (i : Fin 2) : 0 < twoTerminalNoiseVar i := by
  fin_cases i <;> norm_num [twoTerminalNoiseVar]

/-- Boundary counterexample to Equation (13) when $\mu$ exceeds
$(\alpha \min_i \sigma_i^2)^{-1}$: on the non-degenerate 2-terminal network
$\sigma^2 = (1, 2)$ with $\alpha = 1/2$ and $\mu = 4$, the stationarity left-hand side is
identically $0 \ne 1/2 = 1 - \alpha$ for every $t \ge 0$, while $t^* = 0$ uniquely maximizes
`varSubObj` over all $t \in \mathbb{R}$. -/
theorem varStationarityLhs_no_nonneg_root_of_large_mu :
    (∀ t : ℝ, 0 ≤ t → varStationarityLhs (1 / 2) 4 twoTerminalNoiseVar t ≠ 1 - (1 / 2)) ∧
      (∀ t : ℝ, varSubObj (1 / 2) 4 twoTerminalNoiseVar t ≤
        varSubObj (1 / 2) 4 twoTerminalNoiseVar 0) := by
  have hN : 0 < (2 : ℕ) := by norm_num
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hμ : (0 : ℝ) < 4 := by norm_num
  have hZeroAll : ∀ t : ℝ, 0 ≤ t → varStationarityLhs (1 / 2) 4 twoTerminalNoiseVar t = 0 := by
    intro t ht
    rw [varStationarityLhs_eq_empExpect_max hα hμ]
    have hExp : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hFun : (fun i : Fin 2 ↦
        max (1 - twoTerminalNoiseVar i * (4 * (1 / 2) * Real.exp t)) 0) = fun _ ↦ 0 := by
      ext i
      fin_cases i <;>
        exact max_eq_right (by dsimp [twoTerminalNoiseVar]; nlinarith)
    rw [hFun, empExpect_const hN]
  refine ⟨fun t ht ↦ ?_, fun t ↦ ?_⟩
  · rw [hZeroAll t ht]
    norm_num
  · have hStat0 : varStationarityLhs (1 / 2) 4 twoTerminalNoiseVar 0 = 0 := hZeroAll 0 le_rfl
    have hOpt0 : optimalVar (1 / 2) 4 twoTerminalNoiseVar = 0 :=
      (optimalVar_eq_of_kkt_of_lt_one hN hα hα1 hμ twoTerminalNoiseVar_pos le_rfl
        (by linarith) (Or.inl rfl)).symm
    have hMax := (optimalVar_kkt hN hα hα1.le hμ twoTerminalNoiseVar_pos).1 t
    rwa [hOpt0] at hMax

end Papers.arxiv_2507_10838
