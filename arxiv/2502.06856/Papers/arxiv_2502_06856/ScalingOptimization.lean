module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tania Daiana Tobares, Margarita Miguelina
   Mieras, Fabricio Orlando Sanchez Varretti, José Luis Iguain, Antonio José Ramirez-Pastor, "A
   physical model approach to order lot sizing", arXiv:2502.06856 (v1),
   https://arxiv.org/abs/2502.06856. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06856.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Minimization, Superscaling, and Discrete Balanced Optimality

Global continuous minimization of the fixed-order-count cost `minCostFixedOrders`, dimensionless
control parameter `costRatio` (`\gamma = 2 C_O / C_H`), optimal order count `optOrderCount`,
normalized optimal cost factor `optCostFactor`, intensive superscaling laws in `orderDensity`
(`\theta = N / M`) and `intensiveMinCost`, exact discrete optimality of `balancedComp` among all
integer compositions of fixed length `N`, and a counterexample to the Conclusion formula
`\gamma^{-1} M` (`arXiv:2502.06856v1`).

## Main declarations

- **Continuous optimization**: `minCostFixedOrders_ge_of_costRatio_le_one`,
  `minCostFixedOrders_gt_of_costRatio_le_one`, `minCostFixedOrders_ge_of_costRatio_gt_one`,
  `minCostFixedOrders_gt_of_costRatio_gt_one`, `minCostFixedOrders_optOrderCount`,
  `minCostFixedOrders_ge_optTotalCost`, `optOrderCount_le_horizon`, `optOrderCount_lt_horizon`,
  `optCostFactor_pos`, `optCostFactor_le_one`, `optCostFactor_lt_one_iff`.
- **Rescaling & superscaling**: `minCostFixedOrders_div_co`, `minCostFixedOrders_div_mul_co_eq`,
  `minCostFixedOrders_superscaling`, `intensiveMinCost_antitone_in_gamma`,
  `intensiveMinCost_ge_optCostFactor`.
- **Discrete integer-partition optimality**: `sum_sq_balancedComp`, `sum_sq_balancedComp_le`,
  `totalCost_balancedComp_le`, `balancedComp_twelve_eight`.
- **Conclusion discrepancy counterexample**: `errata_conclusion_inv_gamma_counterexample`.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2502.06856v1`):

- Section `MBD` (`template.tex:183-220`, Eqs. `minct`, `func-por-partes`, `func-gamma`, `ctop`,
  `func-partes`): global minimization of `C_{T,0}(N, M)` over `N`, piecewise optimal `N_{\tt op}`
  and `f(\gamma)`.
- Subsection `primerparte` (`\label{primerparte}`, `template.tex:250-334`, Figs. 2–5, Eqs.
  `minctnot`, `minctita`): rescaling by `C_O` and `M C_O`, superscaling collapse in `\theta = N/M`
  and `\gamma`, monotonicity in `\gamma`, and balanced two-value integer partitions for `M = 12,
  N = 8`.
- Section `conclu` (`\label{conclu}`, `template.tex:419`): discrepancy between `\gamma^{-1} M` in
  the Conclusions and `\gamma^{-1/2} M` in Eq. `func-por-partes`.
-/

public section

namespace Papers.arxiv_2502_06856

/-! ### Continuous minimization of `minCostFixedOrders` over `N` -/

section ContinuousMinimization

/-- Exact factorization of `minCostFixedOrders co ch N M - minCostFixedOrders co ch M M`
comparing an arbitrary order count `N` against the single-period ordering policy `N = M`. -/
private lemma minCostFixedOrders_sub_horizon (co : ℝ) {ch N M : ℝ}
    (hch : ch ≠ 0) (hN : N ≠ 0) (hM : M ≠ 0) :
    minCostFixedOrders co ch N M - minCostFixedOrders co ch M M =
      (M - N) * ch / (2 * N) * (M - N * costRatio co ch) := by
  rw [minCostFixedOrders_def, minCostFixedOrders_def, costRatio_def]
  field_simp
  ring

/-- For `\gamma = 2 C_O / C_H \le 1`, placing an order in every period (`N = M`) minimizes
`C_{T,0}(N, M)` over all `0 < N \le M` (`template.tex:190-192, 235`, Eq. `func-por-partes`). -/
theorem minCostFixedOrders_ge_of_costRatio_le_one {co ch N M : ℝ}
    (hco : 0 < co) (hch : 0 < ch) (hγ : costRatio co ch ≤ 1) (hN : 0 < N) (hNM : N ≤ M) :
    minCostFixedOrders co ch M M ≤ minCostFixedOrders co ch N M := by
  have hM : 0 < M := lt_of_lt_of_le hN hNM
  have hγ_pos : 0 < costRatio co ch := costRatio_pos hco hch
  have hdiff := minCostFixedOrders_sub_horizon co hch.ne' hN.ne' hM.ne'
  have h1 : 0 ≤ M - N := sub_nonneg.mpr hNM
  have h2 : 0 ≤ ch / (2 * N) := by positivity
  have h3 : 0 ≤ M - N * costRatio co ch := by nlinarith
  have hprod : 0 ≤ (M - N) * ch / (2 * N) * (M - N * costRatio co ch) := by
    rw [mul_div_assoc]
    exact mul_nonneg (mul_nonneg h1 h2) h3
  linarith

/-- Strict boundary optimality of `N = M` when `\gamma \le 1` and `0 < N < M`. -/
theorem minCostFixedOrders_gt_of_costRatio_le_one {co ch N M : ℝ}
    (hco : 0 < co) (hch : 0 < ch) (hγ : costRatio co ch ≤ 1) (hN : 0 < N) (hNM : N < M) :
    minCostFixedOrders co ch M M < minCostFixedOrders co ch N M := by
  have hM : 0 < M := lt_trans hN hNM
  have hγ_pos : 0 < costRatio co ch := costRatio_pos hco hch
  have hdiff := minCostFixedOrders_sub_horizon co hch.ne' hN.ne' hM.ne'
  have h1 : 0 < M - N := sub_pos.mpr hNM
  have h2 : 0 < ch / (2 * N) := by positivity
  have h3 : 0 < M - N * costRatio co ch := by nlinarith
  have hprod : 0 < (M - N) * ch / (2 * N) * (M - N * costRatio co ch) := by
    rw [mul_div_assoc]
    exact mul_pos (mul_pos h1 h2) h3
  linarith

/-- Sum-of-squares identity around `N_{\tt op} = M / \sqrt{\gamma}` for `\gamma > 1`:
`C_{T,0}(N, M) - C_{T,0}(M / \sqrt{\gamma}, M) = (C_H / (2 N)) (N \sqrt{\gamma} - M)^2`. -/
private lemma minCostFixedOrders_sub_sqrt_opt {co ch N M : ℝ}
    (hch : 0 < ch) (hγ : 1 < costRatio co ch) (hM : 0 < M) (hN : 0 < N) :
    minCostFixedOrders co ch N M - minCostFixedOrders co ch (M / Real.sqrt (costRatio co ch)) M =
      ch / (2 * N) * (N * Real.sqrt (costRatio co ch) - M) ^ 2 := by
  set γ := costRatio co ch
  set s := Real.sqrt γ
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hγ_pos
  have hs_sq : s ^ 2 = γ := Real.sq_sqrt hγ_pos.le
  have hco_eq : co = ch * s ^ 2 / 2 := by
    have hdef : γ = 2 * co / ch := costRatio_def co ch
    rw [← hs_sq] at hdef
    have hch_ne : ch ≠ 0 := hch.ne'
    field_simp at hdef
    linarith
  rw [minCostFixedOrders_def, minCostFixedOrders_def, hco_eq]
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hN_ne : N ≠ 0 := hN.ne'
  have hM_ne : M ≠ 0 := hM.ne'
  field_simp
  ring

/-- For `\gamma = 2 C_O / C_H > 1`, `N_{\tt op} = M / \sqrt{\gamma}` globally minimizes
`C_{T,0}(N, M)` over all `N > 0` (`template.tex:190-194`, Eq. `func-por-partes`). -/
theorem minCostFixedOrders_ge_of_costRatio_gt_one {co ch N M : ℝ}
    (hco : 0 < co) (hch : 0 < ch) (hγ : 1 < costRatio co ch) (hM : 0 < M) (hN : 0 < N) :
    minCostFixedOrders co ch (optOrderCount (costRatio co ch) M) M ≤
      minCostFixedOrders co ch N M := by
  have hγ_pos : 0 < costRatio co ch := costRatio_pos hco hch
  rw [optOrderCount_of_gt_one hγ]
  have hdiff := minCostFixedOrders_sub_sqrt_opt hch hγ hM hN
  have hnonneg : 0 ≤ ch / (2 * N) * (N * Real.sqrt (costRatio co ch) - M) ^ 2 := by positivity
  linarith

/-- Strict global optimality of `N_{\tt op} = M / \sqrt{\gamma}` when `\gamma > 1` and
`N \neq N_{\tt op}`. -/
theorem minCostFixedOrders_gt_of_costRatio_gt_one {co ch N M : ℝ}
    (hco : 0 < co) (hch : 0 < ch) (hγ : 1 < costRatio co ch) (hM : 0 < M) (hN : 0 < N)
    (hne : N ≠ optOrderCount (costRatio co ch) M) :
    minCostFixedOrders co ch (optOrderCount (costRatio co ch) M) M <
      minCostFixedOrders co ch N M := by
  have hγ_pos : 0 < costRatio co ch := costRatio_pos hco hch
  rw [optOrderCount_of_gt_one hγ] at hne ⊢
  have hdiff := minCostFixedOrders_sub_sqrt_opt hch hγ hM hN
  have hs_ne : Real.sqrt (costRatio co ch) ≠ 0 := (Real.sqrt_pos.mpr hγ_pos).ne'
  have hsub_ne : N * Real.sqrt (costRatio co ch) - M ≠ 0 := by
    intro h0
    apply hne
    rw [eq_div_iff hs_ne]
    linarith
  have hpos : 0 < ch / (2 * N) * (N * Real.sqrt (costRatio co ch) - M) ^ 2 := by
    exact mul_pos (by positivity) (sq_pos_of_ne_zero hsub_ne)
  linarith

/-- Evaluation of `C_{T,0}(N_{\tt op}, M) = M C_O f(\gamma)` (`template.tex:205`, Eq. `ctop`). -/
theorem minCostFixedOrders_optOrderCount {co ch M : ℝ} (hco : 0 < co) (hch : 0 < ch) (hM : 0 < M) :
    minCostFixedOrders co ch (optOrderCount (costRatio co ch) M) M = optTotalCost co ch M := by
  set γ := costRatio co ch
  rw [optTotalCost_def]
  by_cases hγ : γ ≤ 1
  · rw [optOrderCount_of_le_one hγ, optCostFactor_of_le_one hγ, minCostFixedOrders_def]
    have hM_ne : M ≠ 0 := hM.ne'
    field_simp
    ring
  · push Not at hγ
    rw [optOrderCount_of_gt_one hγ, optCostFactor_of_gt_one hγ, minCostFixedOrders_def]
    set s := Real.sqrt γ
    have hγ_pos : 0 < γ := costRatio_pos hco hch
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hγ_pos
    have hs_sq : s ^ 2 = γ := Real.sq_sqrt hγ_pos.le
    have hch_eq : ch = 2 * co / s ^ 2 := by
      have hdef : γ = 2 * co / ch := costRatio_def co ch
      rw [← hs_sq] at hdef
      have hch_ne : ch ≠ 0 := hch.ne'
      have hs_ne : s ≠ 0 := hs_pos.ne'
      field_simp at hdef ⊢
      linarith
    rw [hch_eq]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hM_ne : M ≠ 0 := hM.ne'
    field_simp
    rw [← hs_sq]
    ring

/-- Global lower bound `C_T^{\tt op} \le C_{T,0}(N, M)` for all `0 < N \le M`. -/
theorem minCostFixedOrders_ge_optTotalCost {co ch N M : ℝ}
    (hco : 0 < co) (hch : 0 < ch) (hM : 0 < M) (hN : 0 < N) (hNM : N ≤ M) :
    optTotalCost co ch M ≤ minCostFixedOrders co ch N M := by
  rw [← minCostFixedOrders_optOrderCount hco hch hM]
  by_cases hγ : costRatio co ch ≤ 1
  · rw [optOrderCount_of_le_one hγ]
    exact minCostFixedOrders_ge_of_costRatio_le_one hco hch hγ hN hNM
  · push Not at hγ
    exact minCostFixedOrders_ge_of_costRatio_gt_one hco hch hγ hM hN

/-- The optimal continuous order count never exceeds the planning horizon `M`
(`template.tex:190-196`, Eq. `func-por-partes`). -/
theorem optOrderCount_le_horizon {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) :
    optOrderCount γ M ≤ M := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt γ := by
    rw [← Real.sqrt_zero]
    exact Real.sqrt_le_sqrt hγ
  by_cases hγ1 : γ ≤ 1
  · rw [optOrderCount_of_le_one hγ1]
  · push Not at hγ1
    rw [optOrderCount_of_gt_one hγ1]
    have hsqrt_ge : 1 ≤ Real.sqrt γ := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [hsqrt_nonneg, hγ1])
    exact div_le_self hM hsqrt_ge

/-- For `\gamma > 1` and `M > 0`, the optimal continuous order count is strictly smaller than `M`
(`template.tex:250, 419`). -/
theorem optOrderCount_lt_horizon {γ M : ℝ} (hγ : 1 < γ) (hM : 0 < M) :
    optOrderCount γ M < M := by
  rw [optOrderCount_of_gt_one hγ]
  have hsqrt_gt : 1 < Real.sqrt γ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hγ
  exact div_lt_self hM hsqrt_gt

/-- Positivity `0 < f(\gamma)` of the normalized optimal cost factor (`template.tex:210-216`,
Eq. `func-partes`). -/
theorem optCostFactor_pos {γ : ℝ} (hγ : 0 < γ) : 0 < optCostFactor γ := by
  by_cases hγ1 : γ ≤ 1
  · rw [optCostFactor_of_le_one hγ1]
    exact zero_lt_one
  · push Not at hγ1
    rw [optCostFactor_of_gt_one hγ1]
    have hsqrt_gt : 1 < Real.sqrt γ := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hγ1
    exact div_pos (by linarith) hγ

/-- Upper bound `f(\gamma) \le 1`: storage never increases optimal cost above the no-storage
baseline `M C_O` (`template.tex:210-218`, Eq. `func-partes`). -/
theorem optCostFactor_le_one {γ : ℝ} (hγ : 0 < γ) : optCostFactor γ ≤ 1 := by
  by_cases hγ1 : γ ≤ 1
  · rw [optCostFactor_of_le_one hγ1]
  · push Not at hγ1
    rw [optCostFactor_of_gt_one hγ1, div_le_one hγ]
    set s := Real.sqrt γ
    have hs_sq : s ^ 2 = γ := Real.sq_sqrt hγ.le
    have hsq : 0 ≤ (s - 1) ^ 2 := sq_nonneg (s - 1)
    nlinarith

/-- Strict cost reduction `f(\gamma) < 1` holds if and only if `\gamma > 1`
(`template.tex:210-218`). -/
theorem optCostFactor_lt_one_iff {γ : ℝ} (hγ : 0 < γ) : optCostFactor γ < 1 ↔ 1 < γ := by
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    rw [optCostFactor_of_le_one hle] at hlt
    exact lt_irrefl 1 hlt
  · intro hgt
    rw [optCostFactor_of_gt_one hgt, div_lt_one hγ]
    set s := Real.sqrt γ
    have hs_sq : s ^ 2 = γ := Real.sq_sqrt hγ.le
    have hs_gt : 1 < s := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hgt
    have hsq : 0 < (s - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    nlinarith

end ContinuousMinimization

/-! ### Rescaling and superscaling laws (`template.tex:277-334`, Figs. 2–5) -/

section Superscaling

/-- Rescaling `C_{T,0}(N, M)` by `C_O` eliminates separate `(C_O, C_H)` dependence at fixed
`\gamma = 2 C_O / C_H` and `M` (`template.tex:280`, Fig. 3(b)). -/
theorem minCostFixedOrders_div_co {co ch N M : ℝ} (hco : co ≠ 0) (hch : ch ≠ 0) (hN : N ≠ 0) :
    minCostFixedOrders co ch N M / co = N + 1 / costRatio co ch * M * (M / N - 1) := by
  have hγ_ne : costRatio co ch ≠ 0 := by
    rw [costRatio_def]
    exact div_ne_zero (mul_ne_zero two_ne_zero hco) hch
  rw [minCostFixedOrders_def, costRatio_def]
  field_simp

/-- Normalization of `C_{T,0}(N, M)` by `M C_O` (`template.tex:318`, Eq. `minctnot`). -/
theorem minCostFixedOrders_div_mul_co_eq {co ch N M : ℝ} (hco : co ≠ 0) (hN : N ≠ 0) (hM : M ≠ 0) :
    minCostFixedOrders co ch N M / (M * co) = N / M + ch / (2 * co) * (M / N - 1) := by
  rw [minCostFixedOrders_def]
  field_simp

/-- Superscaling collapse `C_{T,0}(N, M) / (M C_O) = \widetilde{C}_{T,0}(\theta)` with
`\theta = N / M` and `\gamma = 2 C_O / C_H` (`template.tex:323-333`, Eq. `minctita`, Fig. 5). -/
theorem minCostFixedOrders_superscaling {co ch N M : ℝ}
    (hco : co ≠ 0) (hch : ch ≠ 0) (hN : N ≠ 0) (hM : M ≠ 0) :
    minCostFixedOrders co ch N M / (M * co) =
      intensiveMinCost (costRatio co ch) (orderDensity N M) := by
  have hγ_ne : costRatio co ch ≠ 0 := by
    rw [costRatio_def]
    exact div_ne_zero (mul_ne_zero two_ne_zero hco) hch
  rw [minCostFixedOrders_div_mul_co_eq hco hN hM, intensiveMinCost_def, orderDensity_def,
    costRatio_def]
  field_simp

/-- Antitonicity of `\widetilde{C}_{T,0}(\theta)` in `\gamma > 0` for `\theta \in (0, 1]`,
explaining the vertical ordering of curves across `\gamma` in Fig. 5 (`template.tex:330-332`). -/
theorem intensiveMinCost_antitone_in_gamma {γ₁ γ₂ θ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    intensiveMinCost γ₂ θ ≤ intensiveMinCost γ₁ θ := by
  rw [intensiveMinCost_def, intensiveMinCost_def]
  have h1 : 0 ≤ 1 / γ₁ - 1 / γ₂ := sub_nonneg.mpr (one_div_le_one_div_of_le hγ₁ hγ)
  have h2 : 0 ≤ 1 / θ - 1 := sub_nonneg.mpr (one_le_one_div hθ₀ hθ₁)
  have hprod : 0 ≤ (1 / γ₁ - 1 / γ₂) * (1 / θ - 1) := mul_nonneg h1 h2
  linarith

/-- Global intensive lower bound `f(\gamma) \le \widetilde{C}_{T,0}(\theta)` for all `\gamma > 0`
and `\theta \in (0, 1]`. -/
theorem intensiveMinCost_ge_optCostFactor {γ θ : ℝ}
    (hγ : 0 < γ) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    optCostFactor γ ≤ intensiveMinCost γ θ := by
  by_cases hγ1 : γ ≤ 1
  · rw [optCostFactor_of_le_one hγ1, intensiveMinCost_def]
    have hγθ_pos : 0 < γ * θ := mul_pos hγ hθ₀
    have hγθ_le : γ * θ ≤ 1 := by
      calc
        γ * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right hγ1 hθ₀.le
        _ ≤ 1 := by linarith
    have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
    have h2 : 0 ≤ 1 / (γ * θ) - 1 := sub_nonneg.mpr (one_le_one_div hγθ_pos hγθ_le)
    have hprod : 0 ≤ (1 - θ) * (1 / (γ * θ) - 1) := mul_nonneg h1 h2
    have hid : (1 - θ) * (1 / (γ * θ) - 1) = θ + 1 / γ * (1 / θ - 1) - 1 := by
      have hγ_ne : γ ≠ 0 := hγ.ne'
      have hθ_ne : θ ≠ 0 := hθ₀.ne'
      field_simp
      ring
    linarith
  · push Not at hγ1
    rw [optCostFactor_of_gt_one hγ1, intensiveMinCost_def]
    set s := Real.sqrt γ
    have hs_sq : s ^ 2 = γ := Real.sq_sqrt hγ.le
    have hid : θ + 1 / γ * (1 / θ - 1) - (2 * s - 1) / γ =
        (θ * s - 1) ^ 2 / (γ * θ) := by
      rw [← hs_sq]
      have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
      have hθ_ne : θ ≠ 0 := hθ₀.ne'
      field_simp
      ring
    have hnonneg : 0 ≤ (θ * s - 1) ^ 2 / (γ * θ) :=
      div_nonneg (sq_nonneg (θ * s - 1)) (mul_pos hγ hθ₀).le
    linarith

end Superscaling

/-! ### Discrete integer-partition optimality for fixed order count `N` -/

section DiscreteOptimality

/-- Rewriting a `Fin c.length` sum over `c.blocksFun` as a `List.sum` over `c.blocks.map f`. -/
private lemma sum_blocksFun_apply {M : ℕ} (c : Composition M) (f : ℕ → ℝ) :
    (∑ r : Fin c.length, f (c.blocksFun r)) = (c.blocks.map f).sum := by
  have hlist : List.ofFn (fun r : Fin c.length ↦ f (c.blocksFun r)) = c.blocks.map f := by
    refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
    · simp only [List.length_ofFn, List.length_map, Composition.length]
    · simp only [List.getElem_ofFn, List.getElem_map, Composition.blocksFun, List.get_eq_getElem]
  rw [← List.sum_ofFn, hlist]

/-- Sum of squared block sizes for the balanced composition `balancedComp M N`:
`(N - M % N) * (M / N)^2 + (M % N) * (M / N + 1)^2` (`template.tex:220, 258-261, 356-361`). -/
theorem sum_sq_balancedComp (M N : ℕ) (hN : 0 < N) (hNM : N ≤ M) :
    ∑ r : Fin (balancedComp M N hN hNM).length, ((balancedComp M N hN hNM).blocksFun r : ℝ) ^ 2 =
      ((N - M % N : ℕ) : ℝ) * ((M / N : ℕ) : ℝ) ^ 2 +
        ((M % N : ℕ) : ℝ) * (((M / N + 1 : ℕ) : ℝ)) ^ 2 := by
  rw [sum_blocksFun_apply _ (fun k : ℕ ↦ (k : ℝ) ^ 2)]
  change ((List.replicate (N - M % N) (M / N) ++
      List.replicate (M % N) (M / N + 1)).map (fun k : ℕ ↦ (k : ℝ) ^ 2)).sum = _
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    nsmul_eq_mul]

/-- Closed-form expression `(2 q + 1) M - N q (q + 1)` (where `q = M / N`) for the sum of squares
of `balancedComp M N`. -/
private lemma sum_sq_balancedComp_eq_linear (M N : ℕ) (hN : 0 < N) (hNM : N ≤ M) :
    ∑ r : Fin (balancedComp M N hN hNM).length, ((balancedComp M N hN hNM).blocksFun r : ℝ) ^ 2 =
      (2 * ((M / N : ℕ) : ℝ) + 1) * (M : ℝ) -
        (N : ℝ) * ((M / N : ℕ) : ℝ) * (((M / N : ℕ) : ℝ) + 1) := by
  rw [sum_sq_balancedComp]
  have hmod_le : M % N ≤ N := (Nat.mod_lt M hN).le
  have hsub : ((N - M % N : ℕ) : ℝ) = (N : ℝ) - ((M % N : ℕ) : ℝ) := Nat.cast_sub hmod_le
  have hdiv_nat : (M / N) * N + M % N = M := by
    simpa [Nat.mul_comm] using Nat.div_add_mod M N
  have hdiv : ((M / N : ℕ) : ℝ) * (N : ℝ) + ((M % N : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast hdiv_nat
  rw [hsub, Nat.cast_add, Nat.cast_one, ← hdiv]
  ring

/-- Among all integer compositions `c : Composition M` with `N` orders (`c.length = N`), the
balanced composition `balancedComp M N` minimizes the sum of squared block sizes `∑ n_i^2`
(`template.tex:220, 258-261`). -/
theorem sum_sq_balancedComp_le {M N : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    (c : Composition M) (hc : c.length = N) :
    ∑ r : Fin (balancedComp M N hN hNM).length, ((balancedComp M N hN hNM).blocksFun r : ℝ) ^ 2 ≤
      ∑ r : Fin c.length, (c.blocksFun r : ℝ) ^ 2 := by
  rw [sum_sq_balancedComp_eq_linear]
  set q : ℤ := ((M / N : ℕ) : ℤ)
  have hterm : ∀ r : Fin c.length,
      (2 * q + 1) * (c.blocksFun r : ℤ) - q * (q + 1) ≤ (c.blocksFun r : ℤ) ^ 2 := by
    intro r
    set x : ℤ := (c.blocksFun r : ℤ)
    have hquad : 0 ≤ (x - q) * (x - q - 1) := by
      rcases le_or_gt x q with hxq | hxq
      · nlinarith
      · have hxq1 : q + 1 ≤ x := by omega
        nlinarith
    linarith
  have hsum_int :
      ∑ r : Fin c.length, ((2 * q + 1) * (c.blocksFun r : ℤ) - q * (q + 1)) ≤
        ∑ r : Fin c.length, (c.blocksFun r : ℤ) ^ 2 :=
    Finset.sum_le_sum fun r _ ↦ hterm r
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, sum_blocksFun_cast, nsmul_eq_mul] at hsum_int
  rw (occs := .pos [1]) [hc] at hsum_int
  have hsum_real :
      (((2 * q + 1) * (M : ℤ) - (N : ℤ) * (q * (q + 1)) : ℤ) : ℝ) ≤
      ∑ r : Fin c.length, (c.blocksFun r : ℝ) ^ 2 := by
    exact_mod_cast hsum_int
  simp only [q, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one] at hsum_real
  linarith

/-- Discrete optimality of the balanced schedule: for any holding cost `C_H \ge 0` and any
composition `c : Composition M` with `c.length = N`, `totalCost co ch (balancedComp M N) \le
totalCost co ch c` (`template.tex:220, 258-261, 356-361`). -/
theorem totalCost_balancedComp_le {M N : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    (co : ℝ) {ch : ℝ} (hch : 0 ≤ ch) (c : Composition M) (hc : c.length = N) :
    totalCost co ch (balancedComp M N hN hNM) ≤ totalCost co ch c := by
  rw [totalCost_eq_quadSum, totalCost_eq_quadSum]
  rw (occs := .pos [1]) [balancedComp_length]
  rw (occs := .pos [1]) [hc]
  have hsq : ∑ r : Fin (balancedComp M N hN hNM).length,
      ((balancedComp M N hN hNM).blocksFun r : ℝ) ^ 2 ≤
      ∑ r : Fin c.length, (c.blocksFun r : ℝ) ^ 2 :=
    sum_sq_balancedComp_le hN hNM c hc
  have hmul : ch / 2 * ∑ r : Fin (balancedComp M N hN hNM).length,
      ((balancedComp M N hN hNM).blocksFun r : ℝ) ^ 2 ≤
      ch / 2 * ∑ r : Fin c.length, (c.blocksFun r : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by linarith)
  linarith

/-- Illustrative balanced integer partition for `M = 12, N = 8` (`\gamma = 2`): four orders of
size `1` and four orders of size `2` (`template.tex:254-261`). -/
theorem balancedComp_twelve_eight :
    (balancedComp 12 8 (by decide) (by decide)).blocks = [1, 1, 1, 1, 2, 2, 2, 2] := by
  decide

end DiscreteOptimality

/-! ### Compiled statement discrepancy in Conclusions (`template.tex:419`) -/

section ErrataCounterexample

/-- Evaluation of `optOrderCount 4 12 = 6` (`template.tex:250`). -/
theorem optOrderCount_four_twelve : optOrderCount 4 12 = 6 := by
  rw [optOrderCount_of_gt_one (by norm_num)]
  have hsqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- Counterexample to the Conclusions formula `N_{\tt op} = \gamma^{-1} M` (`template.tex:419`,
which drops the `1/2` exponent from Eq. `func-por-partes` `N_{\tt op} = \gamma^{-1/2} M`): at
`\gamma = 4` and `M = 12`, `\gamma^{-1} M = 3 \neq 6 = N_{\tt op}`. -/
theorem errata_conclusion_inv_gamma_counterexample :
    (4 : ℝ)⁻¹ * 12 ≠ optOrderCount 4 12 := by
  rw [optOrderCount_four_twelve]
  norm_num

end ErrataCounterexample

end Papers.arxiv_2502_06856
