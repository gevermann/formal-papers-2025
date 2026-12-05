module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Schönenberger and Hans-Georg Beyer,
   "Optimal Restart Strategies for Parameter-dependent Optimization Algorithms",
   arXiv:2501.10173 (v1), https://arxiv.org/abs/2501.10173v1. Original paper copyright (c) 2025
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2501_10173.MultiplicativeLoss

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity

/-!
# Relative Loss and Optimal Multiplier $\hat{\rho} = 2$ for Multiplicative Strategies

Asymptotic upper and lower bounds and optimal restart-parameter analysis for the multiplicative
restart strategies $\mathcal{R}^\times$ ($\lambda_k = \lceil \lambda_0 \rho^k \rceil$) and
$\mathcal{R}^*$ ($\lambda_{k+1} = \lceil \lambda_k \rho \rceil$), following Subsection 4.2 of
Lisa Schönenberger and Hans-Georg Beyer, *Optimal Restart Strategies for Parameter-dependent
Optimization Algorithms* (`arXiv:2501.10173v1`).

For both multiplicative families ($\rho > 1$, $\lambda_0 > 0$), we establish the closed-form
relative loss upper and lower bounds $\ell^\times_{\mathrm{up}}$, $\ell^\times_{\mathrm{low}}$,
$\ell^*_{\mathrm{up}}$, and $\ell^*_{\mathrm{low}}$, prove that both $\mathcal{R}^\times$ and
$\mathcal{R}^*$ are bounded with exact tight asymptotic upper bound
$\overline{\ell}_{\mathrm{up}}(\rho) = \rho + \frac{1}{\rho - 1}$ and exact tight asymptotic
lower bound $\overline{\ell}_{\mathrm{low}}(\rho) = \frac{1}{\rho - 1}$. Minimizing
$\overline{\ell}_{\mathrm{up}}(\rho)$ over $\rho > 1$ via calculus yields the unique optimal
multiplier $\hat{\rho} = 2$ with minimal worst-case asymptotic relative loss
$\overline{\ell}_{\mathrm{up}}(2) = 3$, whereas the tight asymptotic lower bound
$\frac{1}{\rho - 1}$ is strictly decreasing on $(1, \infty)$ and admits no minimizer.

## Main declarations

- `Papers.arxiv_2501_10173.relLossTimesUp`,
  `Papers.arxiv_2501_10173.relLossTimesUp_eq_expanded`,
  `Papers.arxiv_2501_10173.relLossTimes_lt_relLossTimesUp`,
  `Papers.arxiv_2501_10173.relLossTimes_le_relLossTimesUp`,
  `Papers.arxiv_2501_10173.tendsto_relLossTimesUp_atTop`,
  `Papers.arxiv_2501_10173.isAsymptoticUpperBound_seqTimes`,
  `Papers.arxiv_2501_10173.isBoundedRS_seqTimes`,
  `Papers.arxiv_2501_10173.tendsto_relLossTimes_peak_atTop`,
  `Papers.arxiv_2501_10173.isTightAsymptoticUpperBound_seqTimes`: relative loss upper bound
  $\ell^\times_{\mathrm{up}}$, boundedness of $\mathcal{R}^\times$, and tightness of
  $\rho + \frac{1}{\rho - 1}$.
- `Papers.arxiv_2501_10173.relLossTimesLow`,
  `Papers.arxiv_2501_10173.relLossTimesLow_lt_relLossTimes`,
  `Papers.arxiv_2501_10173.relLossTimesLow_le_relLossTimes`,
  `Papers.arxiv_2501_10173.tendsto_relLossTimesLow_atTop`,
  `Papers.arxiv_2501_10173.isAsymptoticLowerBound_seqTimes`,
  `Papers.arxiv_2501_10173.tendsto_relLossTimes_trough_atTop`,
  `Papers.arxiv_2501_10173.isTightAsymptoticLowerBound_seqTimes`: relative loss lower bound
  $\ell^\times_{\mathrm{low}}$ and tightness of $\frac{1}{\rho - 1}$.
- `Papers.arxiv_2501_10173.asympUpperBoundMult`,
  `Papers.arxiv_2501_10173.hasDerivAt_asympUpperBoundMult`,
  `Papers.arxiv_2501_10173.deriv_asympUpperBoundMult`,
  `Papers.arxiv_2501_10173.deriv_asympUpperBoundMult_eq_zero_iff`,
  `Papers.arxiv_2501_10173.asympUpperBoundMult_two`,
  `Papers.arxiv_2501_10173.three_lt_asympUpperBoundMult`,
  `Papers.arxiv_2501_10173.three_le_asympUpperBoundMult`: derivative and unique global
  minimum of $\overline{\ell}_{\mathrm{up}}(\rho) = \rho + \frac{1}{\rho - 1}$ on $(1, \infty)$
  at $\hat{\rho} = 2$ with value $3$.
- `Papers.arxiv_2501_10173.isOptimalRestartParam_seqTimes`,
  `Papers.arxiv_2501_10173.isAsymptoticallyOptimalFamily_seqTimes`,
  `Papers.arxiv_2501_10173.not_exists_isOptimalLowerRestartParam_seqTimes`: asymptotic
  optimality of $\mathcal{R}^\times$ at $\hat{\rho} = 2$ with asymptotic upper bound $3$, and
  non-existence of an optimal multiplier with respect to the asymptotic lower bound.
- `Papers.arxiv_2501_10173.relLossStarUp`,
  `Papers.arxiv_2501_10173.relLossStarUp_eq_relLossTimesUp`,
  `Papers.arxiv_2501_10173.relLossStar_nat_eq_relLossTimes`,
  `Papers.arxiv_2501_10173.isBoundedRS_seqStar`,
  `Papers.arxiv_2501_10173.isTightAsymptoticUpperBound_seqStar`,
  `Papers.arxiv_2501_10173.relLossStarLow`,
  `Papers.arxiv_2501_10173.isTightAsymptoticLowerBound_seqStar`,
  `Papers.arxiv_2501_10173.isOptimalRestartParam_seqStar`,
  `Papers.arxiv_2501_10173.isAsymptoticallyOptimalFamily_seqStar`,
  `Papers.arxiv_2501_10173.not_exists_isOptimalLowerRestartParam_seqStar`: relative loss bounds,
  integer-multiplier coincidence, tight asymptotic bounds, asymptotic optimality at
  $\hat{\rho} = 2$ with value $3$, and non-existence of a lower-bound minimizer for
  $\mathcal{R}^*$.

## Source correspondence

- Direct multiplicative relative loss upper bound and limit (`\label{eq:rlMod}`, Subsection 4.2):
  `Papers.arxiv_2501_10173.relLossTimesUp`,
  `Papers.arxiv_2501_10173.relLossTimesUp_eq_expanded`,
  `Papers.arxiv_2501_10173.relLossTimes_lt_relLossTimesUp`,
  `Papers.arxiv_2501_10173.tendsto_relLossTimesUp_atTop`,
  `Papers.arxiv_2501_10173.isBoundedRS_seqTimes`,
  `Papers.arxiv_2501_10173.isTightAsymptoticUpperBound_seqTimes`.
- Optimal multiplier $\hat{\rho} = 2$ and minimal asymptotic upper bound $3$ for
  $\mathcal{R}^\times$ (`\label{th:rlMod}`, Subsection 4.2):
  `Papers.arxiv_2501_10173.asympUpperBoundMult`,
  `Papers.arxiv_2501_10173.deriv_asympUpperBoundMult_eq_zero_iff`,
  `Papers.arxiv_2501_10173.asympUpperBoundMult_two`,
  `Papers.arxiv_2501_10173.isOptimalRestartParam_seqTimes`,
  `Papers.arxiv_2501_10173.isAsymptoticallyOptimalFamily_seqTimes`.
- Asymptotic lower bound $\frac{1}{\rho - 1}$ and absence of lower-bound minimizer for
  $\mathcal{R}^\times$ (Subsection 4.2): `Papers.arxiv_2501_10173.relLossTimesLow`,
  `Papers.arxiv_2501_10173.tendsto_relLossTimesLow_atTop`,
  `Papers.arxiv_2501_10173.isTightAsymptoticLowerBound_seqTimes`,
  `Papers.arxiv_2501_10173.not_exists_isOptimalLowerRestartParam_seqTimes`.
- Iteratively rounded multiplicative relative loss, asymptotic upper and lower bounds, and
  optimal multiplier $\hat{\rho} = 2$ (`\label{eq:rlM}`,
  Subsection 4.2): `Papers.arxiv_2501_10173.relLossStarUp`,
  `Papers.arxiv_2501_10173.relLossStarUp_eq_relLossTimesUp`,
  `Papers.arxiv_2501_10173.relLossStar_nat_eq_relLossTimes`,
  `Papers.arxiv_2501_10173.isBoundedRS_seqStar`,
  `Papers.arxiv_2501_10173.isTightAsymptoticUpperBound_seqStar`,
  `Papers.arxiv_2501_10173.relLossStarLow`,
  `Papers.arxiv_2501_10173.isTightAsymptoticLowerBound_seqStar`,
  `Papers.arxiv_2501_10173.isOptimalRestartParam_seqStar`,
  `Papers.arxiv_2501_10173.isAsymptoticallyOptimalFamily_seqStar`,
  `Papers.arxiv_2501_10173.not_exists_isOptimalLowerRestartParam_seqStar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_10173

/-! ### Elementary asymptotic helper lemmas -/

private lemma log_div_le_two_div_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x / x ≤ 2 / Real.sqrt x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hs_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hs_sq]
    rw [Real.log_pow]
    ring
  have hlog_le : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos hs_pos
  rw [div_le_div_iff₀ hx_pos hs_pos, hlog_eq]
  nlinarith

private lemma tendsto_log_div_const_div_atTop {lam0 : ℕ} (hlam0 : 0 < lam0) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / (lam0 : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  let M : ℝ := max 1 (2 / (ε * (lam0 : ℝ)))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 2 / (ε * (lam0 : ℝ)) ≤ M := le_max_right _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  obtain ⟨N, hN⟩ := exists_nat_gt ((lam0 : ℝ) * M ^ 2)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_gt : (lam0 : ℝ) * M ^ 2 < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hprod_pos : 0 < (lam0 : ℝ) * M ^ 2 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans hprod_pos hn_gt
  set x : ℝ := (n : ℝ) / (lam0 : ℝ)
  have hx_gt_M2 : M ^ 2 < x := (lt_div_iff₀' hlam0_pos).mpr hn_gt
  have hx_ge_one : 1 ≤ x := by nlinarith
  have hs_gt_M : M < Real.sqrt x := by
    rw [← Real.sqrt_sq hM_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg M) hx_gt_M2
  have hs_pos : 0 < Real.sqrt x := lt_trans hM_pos hs_gt_M
  have hquot_nn : 0 ≤ Real.log x / (n : ℝ) :=
    div_nonneg (Real.log_nonneg hx_ge_one) hn_pos.le
  have hquot_eq : Real.log x / (n : ℝ) = (Real.log x / x) / (lam0 : ℝ) := by
    dsimp [x]
    have hlam0_ne : (lam0 : ℝ) ≠ 0 := hlam0_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  have hbound1 : (Real.log x / x) / (lam0 : ℝ) ≤ (2 / Real.sqrt x) / (lam0 : ℝ) :=
    div_le_div_of_nonneg_right (log_div_le_two_div_sqrt hx_ge_one) hlam0_pos.le
  have hstrict : (2 / Real.sqrt x) / (lam0 : ℝ) < ε := by
    rw [div_div, div_lt_iff₀ (mul_pos hs_pos hlam0_pos)]
    have hmul : 2 ≤ M * (ε * (lam0 : ℝ)) := (div_le_iff₀ (mul_pos hε hlam0_pos)).mp hM2
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hquot_nn, hquot_eq]
  exact hbound1.trans_lt hstrict

private lemma one_add_quad_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1d_nn : 0 ≤ 1 + δ := by linarith
    have hmul :
        (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) ≤
          (1 + δ) ^ (k + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih h1d_nn
    have hquad_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by
      cases k with
      | zero => simp
      | succ m =>
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hcast : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
        rw [hcast]
        positivity
    have hexpand :
        (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) =
          1 + ((k + 1 : ℕ) : ℝ) * δ + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * δ ^ 2 +
            (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by
      push_cast
      ring
    linarith

private lemma tendsto_natCast_div_pow_atTop {rho : ℝ} (hrho : 1 < rho) :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / rho ^ k) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := rho - 1
  have hδ : 0 < δ := sub_pos.mpr hrho
  have hrho_eq : 1 + δ = rho := by dsimp [δ]; ring
  have hrho_pos : 0 < rho := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (2 / (ε * δ ^ 2) + 1))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_gt : max 2 (2 / (ε * δ ^ 2) + 1) < (k : ℝ) := hN.trans_le (by exact_mod_cast hk)
  have hk_gt2 : (2 : ℝ) < (k : ℝ) := (le_max_left _ _).trans_lt hk_gt
  have hk_gt_eps : 2 / (ε * δ ^ 2) + 1 < (k : ℝ) := (le_max_right _ _).trans_lt hk_gt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hpow_ge : (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ rho ^ k := by
    rw [← hrho_eq]
    have hq := one_add_quad_le_pow hδ.le k
    have h1k_nn : 0 ≤ 1 + (k : ℝ) * δ := by positivity
    linarith
  have hden_pos : 0 < (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 := by positivity
  have hquot_nn : 0 ≤ (k : ℝ) / rho ^ k := div_nonneg hk_pos.le (pow_pos hrho_pos k).le
  have hquot_le : (k : ℝ) / rho ^ k ≤ (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) :=
    div_le_div_of_nonneg_left hk_pos.le hden_pos hpow_ge
  have hsimp :
      (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) = 2 / (((k : ℝ) - 1) * δ ^ 2) := by
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
    have hδ_ne : δ ≠ 0 := hδ.ne'
    field_simp
  have hlt_eps : 2 / (((k : ℝ) - 1) * δ ^ 2) < ε := by
    rw [div_lt_iff₀ (mul_pos hk1_pos (sq_pos_of_pos hδ))]
    have hmul : 2 < ((k : ℝ) - 1) * (ε * δ ^ 2) :=
      (div_lt_iff₀ (mul_pos hε (sq_pos_of_pos hδ))).mp (by linarith)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hquot_nn]
  exact (hquot_le.trans_eq hsimp).trans_lt hlt_eps

private lemma tendsto_inv_pow_atTop {rho : ℝ} (hrho : 1 < rho) :
    Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / rho ^ k) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := rho - 1
  have hδ : 0 < δ := sub_pos.mpr hrho
  have hrho_eq : 1 + δ = rho := by dsimp [δ]; ring
  have hrho_pos : 0 < rho := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1 / (ε * δ)))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_gt : max 1 (1 / (ε * δ)) < (k : ℝ) := hN.trans_le (by exact_mod_cast hk)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := (le_max_left _ _).trans_lt hk_gt
  have hk_gt_eps : 1 / (ε * δ) < (k : ℝ) := (le_max_right _ _).trans_lt hk_gt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hpow_ge : (k : ℝ) * δ ≤ rho ^ k := by
    rw [← hrho_eq]
    have hq := one_add_quad_le_pow hδ.le k
    have hquad_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 := by positivity
    linarith
  have hden_pos : 0 < (k : ℝ) * δ := mul_pos hk_pos hδ
  have hquot_nn : 0 ≤ (1 : ℝ) / rho ^ k := one_div_nonneg.mpr (pow_pos hrho_pos k).le
  have hquot_le : (1 : ℝ) / rho ^ k ≤ 1 / ((k : ℝ) * δ) :=
    one_div_le_one_div_of_le hden_pos hpow_ge
  have hlt_eps : 1 / ((k : ℝ) * δ) < ε := by
    rw [div_lt_iff₀ hden_pos]
    have hmul : 1 < (k : ℝ) * (ε * δ) := (div_lt_iff₀ (mul_pos hε hδ)).mp hk_gt_eps
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hquot_nn]
  exact hquot_le.trans_lt hlt_eps

private lemma tendsto_const_div_natCast_atTop (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) := by
  have h := tendsto_const_nhds (x := c).mul tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  simpa [div_eq_mul_inv] using h

private lemma tendsto_const_div_pow_atTop {rho : ℝ} (hrho : 1 < rho) (c : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ c / rho ^ k) Filter.atTop (nhds 0) := by
  have h := tendsto_const_nhds (x := c).mul (tendsto_inv_pow_atTop hrho)
  simpa [div_eq_mul_inv] using h

/-! ### Direct multiplicative strategy $\mathcal{R}^\times$: relative loss bounds and limits -/

/-- Closed-form relative loss upper bound
$\ell^\times_{\mathrm{up}}(\hat{\lambda}, \rho) =
\frac{\mathcal{L}^\times_{\mathrm{up}}(\hat{\lambda}, \rho)}{\hat{\lambda}}$
for the direct multiplicative restart strategy $\mathcal{R}^\times$. -/
noncomputable def relLossTimesUp (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) : ℝ :=
  lossTimesUp lam0 rho lopt / (lopt : ℝ)

theorem relLossTimesUp_def (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    relLossTimesUp lam0 rho lopt = lossTimesUp lam0 rho lopt / (lopt : ℝ) := by
  rfl

/-- Expanded form of `relLossTimesUp` for `0 < lopt`:
$\ell^\times_{\mathrm{up}}(\hat{\lambda}, \rho) = \rho + \frac{1}{\rho - 1} -
\frac{\lambda_0}{\hat{\lambda}(\rho - 1)} + \frac{\ln(\hat{\lambda}/\lambda_0)}{\hat{\lambda}
\ln(\rho)}$. -/
theorem relLossTimesUp_eq_expanded {lam0 lopt : ℕ} (hlopt : 0 < lopt) (rho : ℝ) :
    relLossTimesUp lam0 rho lopt =
      rho + 1 / (rho - 1) - (lam0 : ℝ) / ((lopt : ℝ) * (rho - 1)) +
        Real.log ((lopt : ℝ) / (lam0 : ℝ)) / ((lopt : ℝ) * Real.log rho) := by
  have hlopt_ne : (lopt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlopt.ne'
  rw [relLossTimesUp_def, lossTimesUp_def]
  field_simp

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `relLossTimesUp lam0 rho lopt` strictly bounds
`relLossTimes lam0 rho lopt` from above. -/
theorem relLossTimes_lt_relLossTimesUp {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    relLossTimes lam0 rho lopt < relLossTimesUp lam0 rho lopt := by
  have hlopt_pos : (0 : ℝ) < (lopt : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hlam0 hlopt)
  rw [relLossTimes_def, relLoss_def, ← lossTimes_def, relLossTimesUp_def]
  exact div_lt_div_of_pos_right (lossTimes_lt_lossTimesUp hlam0 hrho hlopt) hlopt_pos

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `relLossTimesUp lam0 rho lopt` bounds
`relLossTimes lam0 rho lopt` from above. -/
theorem relLossTimes_le_relLossTimesUp {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    relLossTimes lam0 rho lopt ≤ relLossTimesUp lam0 rho lopt :=
  (relLossTimes_lt_relLossTimesUp hlam0 hrho hlopt).le

/-- Asymptotic limit of the relative loss upper bound for $\mathcal{R}^\times$ (`0 < lam0`,
`1 < rho`):
$\lim_{\hat{\lambda} \to \infty} \ell^\times_{\mathrm{up}}(\hat{\lambda}, \rho) =
\rho + \frac{1}{\rho - 1}$. -/
theorem tendsto_relLossTimesUp_atTop {lam0 : ℕ} (hlam0 : 0 < lam0) (rho : ℝ) :
    Filter.Tendsto (relLossTimesUp lam0 rho) Filter.atTop (nhds (rho + 1 / (rho - 1))) := by
  have hev :
      relLossTimesUp lam0 rho =ᶠ[Filter.atTop]
        fun lopt : ℕ ↦
          rho + 1 / (rho - 1) - ((lam0 : ℝ) / (rho - 1)) / (lopt : ℝ) +
            (Real.log ((lopt : ℝ) / (lam0 : ℝ)) / (lopt : ℝ)) / Real.log rho := by
    filter_upwards [Filter.eventually_gt_atTop 0] with lopt hlopt
    rw [relLossTimesUp_eq_expanded hlopt rho, div_div, div_div, mul_comm (rho - 1) (lopt : ℝ)]
  rw [Filter.tendsto_congr' hev]
  have h1 := tendsto_const_div_natCast_atTop ((lam0 : ℝ) / (rho - 1))
  have h2 := (tendsto_log_div_const_div_atTop hlam0).div_const (Real.log rho)
  have hlim :
      Filter.Tendsto
        (fun lopt : ℕ ↦
          rho + 1 / (rho - 1) - ((lam0 : ℝ) / (rho - 1)) / (lopt : ℝ) +
            (Real.log ((lopt : ℝ) / (lam0 : ℝ)) / (lopt : ℝ)) / Real.log rho)
        Filter.atTop (nhds (rho + 1 / (rho - 1) - 0 + 0 / Real.log rho)) :=
    ((tendsto_const_nhds.sub h1).add h2)
  simpa using hlim

/-- For `0 < lam0` and `1 < rho`, $\rho + \frac{1}{\rho - 1}$ is an asymptotic upper bound of the
direct multiplicative strategy `seqTimes lam0 rho`. -/
theorem isAsymptoticUpperBound_seqTimes {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    IsAsymptoticUpperBound (seqTimes lam0 rho) (rho + 1 / (rho - 1)) := by
  rw [isAsymptoticUpperBound_def]
  refine ⟨relLossTimesUp lam0 rho, fun lopt hlopt ↦ ?_, tendsto_relLossTimesUp_atTop hlam0 rho⟩
  rw [seqTimes_zero] at hlopt
  rw [← relLossTimes_def]
  exact relLossTimes_le_relLossTimesUp hlam0 hrho hlopt

/-- Every direct multiplicative restart strategy `seqTimes lam0 rho` with `0 < lam0` and `1 < rho`
is bounded. -/
theorem isBoundedRS_seqTimes {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    IsBoundedRS (seqTimes lam0 rho) := by
  rw [isBoundedRS_def]
  exact ⟨rho + 1 / (rho - 1), isAsymptoticUpperBound_seqTimes hlam0 hrho⟩

private lemma relLossTimes_peak_ge {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (k : ℕ) :
    ((lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (lam0 : ℝ) * rho ^ (k + 1) - 1) /
        ((lam0 : ℝ) * rho ^ k + 2) ≤
      relLossTimes lam0 rho (seqTimes lam0 rho k + 1) := by
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have hrho_pos : 0 < rho := by linarith
  have hMono := monotone_seqTimes lam0 hrho.le
  set p : ℕ := seqTimes lam0 rho k + 1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  set m : ℕ := minRestarts (seqTimes lam0 rho) p
  have hm_ge : k + 1 ≤ m := by
    by_contra! hlt
    have hm_le : m ≤ k := Nat.lt_succ_iff.mp hlt
    have hle_p : p ≤ seqTimes lam0 rho m := le_apply_minRestarts (exists_le_seqTimes hlam0 hrho p)
    have hle_k : seqTimes lam0 rho m ≤ seqTimes lam0 rho k := hMono hm_le
    dsimp [p] at hle_p
    omega
  have hsub_range : Finset.range (k + 2) ⊆ Finset.range (m + 1) :=
    Finset.range_mono (Nat.succ_le_succ hm_ge)
  have hsum_ge :
      (∑ j ∈ Finset.range (k + 2), (seqTimes lam0 rho j : ℝ)) ≤
        ∑ j ∈ Finset.range (m + 1), (seqTimes lam0 rho j : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ Nat.cast_nonneg _
  have hsplit :
      (∑ j ∈ Finset.range (k + 2), (seqTimes lam0 rho j : ℝ)) =
        (∑ j ∈ Finset.range k, (seqTimes lam0 rho j : ℝ)) +
          (seqTimes lam0 rho k : ℝ) + (seqTimes lam0 rho (k + 1) : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hgeom_sum :
      (lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) ≤
        ∑ j ∈ Finset.range k, (seqTimes lam0 rho j : ℝ) := by
    rw [← geom_sum_eq hrho.ne' k, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _hj ↦ geom_le_seqTimes lam0 rho j
  have hloss_ge :
      (lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (lam0 : ℝ) * rho ^ (k + 1) - 1 ≤
        lossTimes lam0 rho p := by
    rw [lossTimes_def, loss_def]
    have hp_cast : (p : ℝ) = (seqTimes lam0 rho k : ℝ) + 1 := by
      dsimp [p]
      push_cast
      ring
    have hk1_ge := geom_le_seqTimes lam0 rho (k + 1)
    linarith
  have hp_lt : (p : ℝ) < (lam0 : ℝ) * rho ^ k + 2 := by
    have hk_lt := seqTimes_lt_geom_add_one lam0 hrho_pos.le k
    have hp_cast : (p : ℝ) = (seqTimes lam0 rho k : ℝ) + 1 := by
      dsimp [p]
      push_cast
      ring
    linarith
  have hnum_nn :
      0 ≤ (lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (lam0 : ℝ) * rho ^ (k + 1) - 1 := by
    have hlam0_one : (1 : ℝ) ≤ (lam0 : ℝ) := by exact_mod_cast hlam0
    have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
    have hpow_ge1 : 1 ≤ rho ^ k := one_le_pow₀ hrho.le
    have hpow1_ge1 : 1 ≤ rho ^ (k + 1) := one_le_pow₀ hrho.le
    have hterm1_nn : 0 ≤ (lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) := by positivity
    nlinarith
  rw [relLossTimes_def, relLoss_def, ← lossTimes_def]
  calc
    ((lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (lam0 : ℝ) * rho ^ (k + 1) - 1) /
        ((lam0 : ℝ) * rho ^ k + 2)
      ≤ ((lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (lam0 : ℝ) * rho ^ (k + 1) - 1) / (p : ℝ) :=
        div_le_div_of_nonneg_left hnum_nn hp_pos hp_lt.le
    _ ≤ lossTimes lam0 rho p / (p : ℝ) := div_le_div_of_nonneg_right hloss_ge hp_pos.le

/-- Along the post-restart jump sequence $\hat{\lambda} = \lceil \lambda_0 \rho^k \rceil + 1$, the
relative loss of $\mathcal{R}^\times$ converges to $\rho + \frac{1}{\rho - 1}$. -/
theorem tendsto_relLossTimes_peak_atTop {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    Filter.Tendsto (fun k : ℕ ↦ relLossTimes lam0 rho (seqTimes lam0 rho k + 1))
      Filter.atTop (nhds (rho + 1 / (rho - 1))) := by
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have hlam0_ne : (lam0 : ℝ) ≠ 0 := hlam0_pos.ne'
  have hrho_pos : 0 < rho := by linarith
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  have hsub_ne : rho - 1 ≠ 0 := hsub_pos.ne'
  let low : ℕ → ℝ := fun k ↦
    (rho + 1 / (rho - 1) - ((lam0 : ℝ) / (rho - 1) + 1) / ((lam0 : ℝ) * rho ^ k)) /
      (1 + 2 / ((lam0 : ℝ) * rho ^ k))
  let up : ℕ → ℝ := fun k ↦ relLossTimesUp lam0 rho (seqTimes lam0 rho k + 1)
  have hlow_eq :
      ∀ k : ℕ,
        low k =
          ((lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (lam0 : ℝ) * rho ^ (k + 1) - 1) /
            ((lam0 : ℝ) * rho ^ k + 2) := by
    intro k
    dsimp [low]
    have hpow_ne : rho ^ k ≠ 0 := (pow_pos hrho_pos k).ne'
    have hden1 : (lam0 : ℝ) * rho ^ k ≠ 0 := mul_ne_zero hlam0_ne hpow_ne
    have hden2 : (lam0 : ℝ) * rho ^ k + 2 ≠ 0 := by positivity
    have hden3 : 1 + 2 / ((lam0 : ℝ) * rho ^ k) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
    ring
  have hlow_tendsto : Filter.Tendsto low Filter.atTop (nhds (rho + 1 / (rho - 1))) := by
    have hnum_lim :
        Filter.Tendsto
          (fun k : ℕ ↦
            rho + 1 / (rho - 1) - (((lam0 : ℝ) / (rho - 1) + 1) / (lam0 : ℝ)) / rho ^ k)
          Filter.atTop (nhds (rho + 1 / (rho - 1) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_pow_atTop hrho _)
    have hden_lim :
        Filter.Tendsto (fun k : ℕ ↦ 1 + (2 / (lam0 : ℝ)) / rho ^ k) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_pow_atTop hrho _)
    have hdiv := hnum_lim.div hden_lim (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have hfun :
        ((fun k : ℕ ↦
            rho + 1 / (rho - 1) - (((lam0 : ℝ) / (rho - 1) + 1) / (lam0 : ℝ)) / rho ^ k) /
          fun k : ℕ ↦ 1 + (2 / (lam0 : ℝ)) / rho ^ k) = low := by
      ext k
      dsimp [Pi.div_apply, low]
      ring
    rw [hfun] at hdiv
    simpa using hdiv
  have hp_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ seqTimes lam0 rho k + 1) Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_nat 1).comp (tendsto_seqTimes_atTop hlam0 hrho)
  have hup_tendsto : Filter.Tendsto up Filter.atTop (nhds (rho + 1 / (rho - 1))) :=
    (tendsto_relLossTimesUp_atTop hlam0 rho).comp hp_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tendsto hup_tendsto
    (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [hlow_eq k]
    exact relLossTimes_peak_ge hlam0 hrho k
  · have hlopt : lam0 ≤ seqTimes lam0 rho k + 1 :=
      le_trans (by simpa using monotone_seqTimes lam0 hrho.le (Nat.zero_le k))
        (Nat.le_add_right _ 1)
    exact relLossTimes_le_relLossTimesUp hlam0 hrho hlopt

/-- For `0 < lam0` and `1 < rho`, $\rho + \frac{1}{\rho - 1}$ is the tight asymptotic upper bound
of `seqTimes lam0 rho`. -/
theorem isTightAsymptoticUpperBound_seqTimes {lam0 : ℕ} {rho : ℝ}
    (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    IsTightAsymptoticUpperBound (seqTimes lam0 rho) (rho + 1 / (rho - 1)) := by
  rw [isTightAsymptoticUpperBound_iff]
  refine ⟨isAsymptoticUpperBound_seqTimes hlam0 hrho, ?_⟩
  intro B' hB'
  rw [Set.mem_ofPred_eq, isAsymptoticUpperBound_iff] at hB'
  obtain ⟨ellUp, hle, htend⟩ := hB'
  have hp_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ seqTimes lam0 rho k + 1) Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_nat 1).comp (tendsto_seqTimes_atTop hlam0 hrho)
  have hcomp :
      Filter.Tendsto (fun k : ℕ ↦ ellUp (seqTimes lam0 rho k + 1)) Filter.atTop (nhds B') :=
    htend.comp hp_tendsto
  refine le_of_tendsto_of_tendsto (tendsto_relLossTimes_peak_atTop hlam0 hrho) hcomp ?_
  filter_upwards with k
  have hlopt : seqTimes lam0 rho 0 ≤ seqTimes lam0 rho k + 1 :=
    (monotone_seqTimes lam0 hrho.le (Nat.zero_le k)).trans (Nat.le_add_right _ 1)
  rw [relLossTimes_def]
  exact hle (seqTimes lam0 rho k + 1) hlopt

/-- Closed-form relative loss lower bound
$\ell^\times_{\mathrm{low}}(\hat{\lambda}, \rho) =
\frac{\mathcal{L}^\times_{\mathrm{low}}(\hat{\lambda}, \rho)}{\hat{\lambda}}$
for the direct multiplicative restart strategy $\mathcal{R}^\times$. -/
noncomputable def relLossTimesLow (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) : ℝ :=
  lossTimesLow lam0 rho lopt / (lopt : ℝ)

theorem relLossTimesLow_def (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    relLossTimesLow lam0 rho lopt = lossTimesLow lam0 rho lopt / (lopt : ℝ) := by
  rfl

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `relLossTimesLow lam0 rho lopt` strictly bounds
`relLossTimes lam0 rho lopt` from below. -/
theorem relLossTimesLow_lt_relLossTimes {lam0 lopt : ℕ} {rho : ℝ}
    (hlam0 : 0 < lam0) (hrho : 1 < rho) (hlopt : lam0 ≤ lopt) :
    relLossTimesLow lam0 rho lopt < relLossTimes lam0 rho lopt := by
  have hlopt_pos : (0 : ℝ) < (lopt : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hlam0 hlopt)
  rw [relLossTimesLow_def, relLossTimes_def, relLoss_def, ← lossTimes_def]
  exact div_lt_div_of_pos_right (lossTimesLow_lt_lossTimes hlam0 hrho hlopt) hlopt_pos

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `relLossTimesLow lam0 rho lopt` bounds
`relLossTimes lam0 rho lopt` from below. -/
theorem relLossTimesLow_le_relLossTimes {lam0 lopt : ℕ} {rho : ℝ}
    (hlam0 : 0 < lam0) (hrho : 1 < rho) (hlopt : lam0 ≤ lopt) :
    relLossTimesLow lam0 rho lopt ≤ relLossTimes lam0 rho lopt :=
  (relLossTimesLow_lt_relLossTimes hlam0 hrho hlopt).le

/-- Asymptotic limit of the relative loss lower bound for $\mathcal{R}^\times$:
$\lim_{\hat{\lambda} \to \infty} \ell^\times_{\mathrm{low}}(\hat{\lambda}, \rho) =
\frac{1}{\rho - 1}$. -/
theorem tendsto_relLossTimesLow_atTop (lam0 : ℕ) (rho : ℝ) :
    Filter.Tendsto (relLossTimesLow lam0 rho) Filter.atTop (nhds (1 / (rho - 1))) := by
  have hev :
      relLossTimesLow lam0 rho =ᶠ[Filter.atTop]
        fun lopt : ℕ ↦ 1 / (rho - 1) - ((1 + (lam0 : ℝ)) / (rho - 1)) / (lopt : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with lopt hlopt
    have hlopt_ne : (lopt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlopt.ne'
    rw [relLossTimesLow_def, lossTimesLow_def]
    by_cases hrho1 : rho - 1 = 0
    · simp [hrho1]
    · field_simp
      ring
  rw [Filter.tendsto_congr' hev]
  have hlim :
      Filter.Tendsto
        (fun lopt : ℕ ↦ 1 / (rho - 1) - ((1 + (lam0 : ℝ)) / (rho - 1)) / (lopt : ℝ))
        Filter.atTop (nhds (1 / (rho - 1) - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_natCast_atTop ((1 + (lam0 : ℝ)) / (rho - 1)))
  simpa using hlim

/-- For `0 < lam0` and `1 < rho`, $\frac{1}{\rho - 1}$ is an asymptotic lower bound of
`seqTimes lam0 rho`. -/
theorem isAsymptoticLowerBound_seqTimes {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    IsAsymptoticLowerBound (seqTimes lam0 rho) (1 / (rho - 1)) := by
  rw [isAsymptoticLowerBound_def]
  refine ⟨relLossTimesLow lam0 rho, fun lopt hlopt ↦ ?_, tendsto_relLossTimesLow_atTop lam0 rho⟩
  rw [seqTimes_zero] at hlopt
  rw [← relLossTimes_def]
  exact relLossTimesLow_le_relLossTimes hlam0 hrho hlopt

/-- Along the strategy grid $\hat{\lambda} = \lceil \lambda_0 \rho^k \rceil$, the relative loss of
$\mathcal{R}^\times$ converges to $\frac{1}{\rho - 1}$. -/
theorem tendsto_relLossTimes_trough_atTop {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    Filter.Tendsto (fun k : ℕ ↦ relLossTimes lam0 rho (seqTimes lam0 rho k))
      Filter.atTop (nhds (1 / (rho - 1))) := by
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have hlam0_ne : (lam0 : ℝ) ≠ 0 := hlam0_pos.ne'
  have hrho_pos : 0 < rho := by linarith
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  have hsub_ne : rho - 1 ≠ 0 := hsub_pos.ne'
  let low : ℕ → ℝ := fun k ↦ relLossTimesLow lam0 rho (seqTimes lam0 rho k)
  let up : ℕ → ℝ := fun k ↦
    1 / (rho - 1) - (1 / (rho - 1)) / rho ^ k + (1 / (lam0 : ℝ)) * ((k : ℝ) / rho ^ k)
  have hlow_tendsto : Filter.Tendsto low Filter.atTop (nhds (1 / (rho - 1))) :=
    (tendsto_relLossTimesLow_atTop lam0 rho).comp (tendsto_seqTimes_atTop hlam0 hrho)
  have hup_tendsto : Filter.Tendsto up Filter.atTop (nhds (1 / (rho - 1))) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ) / (rho - 1))).sub
      (tendsto_const_div_pow_atTop hrho (1 / (rho - 1)))
    have h2 := (tendsto_const_nhds (x := (1 : ℝ) / (lam0 : ℝ))).mul
      (tendsto_natCast_div_pow_atTop hrho)
    simpa [up] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tendsto hup_tendsto
    (fun k ↦ ?_) (fun k ↦ ?_)
  · have hlopt : lam0 ≤ seqTimes lam0 rho k := by
      simpa using monotone_seqTimes lam0 hrho.le (Nat.zero_le k)
    exact relLossTimesLow_le_relLossTimes hlam0 hrho hlopt
  · set m : ℕ := minRestarts (seqTimes lam0 rho) (seqTimes lam0 rho k)
    have hm_le : m ≤ k := minRestarts_le_of_le le_rfl
    have hRm_eq : seqTimes lam0 rho m = seqTimes lam0 rho k :=
      le_antisymm (monotone_seqTimes lam0 hrho.le hm_le)
        (le_apply_minRestarts (exists_le_seqTimes hlam0 hrho _))
    have hloss_le :
        lossTimes lam0 rho (seqTimes lam0 rho k) ≤
          (lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (k : ℝ) := by
      rw [lossTimes_def, loss_def, Finset.sum_range_succ, hRm_eq, add_sub_cancel_right]
      calc
        ∑ j ∈ Finset.range m, (seqTimes lam0 rho j : ℝ)
          ≤ ∑ j ∈ Finset.range k, (seqTimes lam0 rho j : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_le)
              fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ ∑ j ∈ Finset.range k, ((lam0 : ℝ) * rho ^ j + 1) :=
            Finset.sum_le_sum fun j _hj ↦ (seqTimes_lt_geom_add_one lam0 hrho_pos.le j).le
        _ = (lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (k : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              geom_sum_eq hrho.ne' k]
            ring
    have hden_pos : 0 < (lam0 : ℝ) * rho ^ k := mul_pos hlam0_pos (pow_pos hrho_pos k)
    have hRk_ge : (lam0 : ℝ) * rho ^ k ≤ (seqTimes lam0 rho k : ℝ) := geom_le_seqTimes lam0 rho k
    have hnum_nn : 0 ≤ (lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (k : ℝ) := by
      have hpow_ge1 : 1 ≤ rho ^ k := one_le_pow₀ hrho.le
      positivity
    have hup_eq :
        ((lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (k : ℝ)) / ((lam0 : ℝ) * rho ^ k) = up k := by
      dsimp [up]
      have hpow_ne : rho ^ k ≠ 0 := (pow_pos hrho_pos k).ne'
      field_simp
    rw [relLossTimes_def, relLoss_def, ← lossTimes_def, ← hup_eq]
    calc
      lossTimes lam0 rho (seqTimes lam0 rho k) / (seqTimes lam0 rho k : ℝ)
        ≤ ((lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (k : ℝ)) / (seqTimes lam0 rho k : ℝ) :=
          div_le_div_of_nonneg_right hloss_le (Nat.cast_nonneg _)
      _ ≤ ((lam0 : ℝ) * ((rho ^ k - 1) / (rho - 1)) + (k : ℝ)) / ((lam0 : ℝ) * rho ^ k) :=
          div_le_div_of_nonneg_left hnum_nn hden_pos hRk_ge

/-- For `0 < lam0` and `1 < rho`, $\frac{1}{\rho - 1}$ is the tight asymptotic lower bound of
`seqTimes lam0 rho`. -/
theorem isTightAsymptoticLowerBound_seqTimes {lam0 : ℕ} {rho : ℝ}
    (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    IsTightAsymptoticLowerBound (seqTimes lam0 rho) (1 / (rho - 1)) := by
  rw [isTightAsymptoticLowerBound_iff]
  refine ⟨isAsymptoticLowerBound_seqTimes hlam0 hrho, ?_⟩
  intro B' hB'
  rw [Set.mem_ofPred_eq, isAsymptoticLowerBound_iff] at hB'
  obtain ⟨ellLow, hle, htend⟩ := hB'
  have hcomp :
      Filter.Tendsto (fun k : ℕ ↦ ellLow (seqTimes lam0 rho k)) Filter.atTop (nhds B') :=
    htend.comp (tendsto_seqTimes_atTop hlam0 hrho)
  refine le_of_tendsto_of_tendsto hcomp (tendsto_relLossTimes_trough_atTop hlam0 hrho) ?_
  filter_upwards with k
  have hlopt : seqTimes lam0 rho 0 ≤ seqTimes lam0 rho k :=
    monotone_seqTimes lam0 hrho.le (Nat.zero_le k)
  rw [relLossTimes_def]
  exact hle (seqTimes lam0 rho k) hlopt

/-! ### Calculus minimization of $\overline{\ell}_{\mathrm{up}}(\rho) = \rho + \frac{1}{\rho - 1}$
-/

/-- Common asymptotic relative-loss upper bound function
$\overline{\ell}_{\mathrm{up}}(\rho) = \rho + \frac{1}{\rho - 1}$ of the multiplicative
strategy types $\mathcal{R}^\times$ and $\mathcal{R}^*$. -/
noncomputable def asympUpperBoundMult (rho : ℝ) : ℝ :=
  rho + 1 / (rho - 1)

theorem asympUpperBoundMult_def (rho : ℝ) :
    asympUpperBoundMult rho = rho + 1 / (rho - 1) := by
  rfl

/-- Derivative of `asympUpperBoundMult` at any `rho ≠ 1`:
$\frac{\mathrm{d}}{\mathrm{d}\rho}\overline{\ell}_{\mathrm{up}}(\rho) = 1 - \frac{1}{(\rho - 1)^2}$.
-/
theorem hasDerivAt_asympUpperBoundMult {rho : ℝ} (hrho : rho ≠ 1) :
    HasDerivAt asympUpperBoundMult (1 - 1 / (rho - 1) ^ 2) rho := by
  have hsub : rho - 1 ≠ 0 := sub_ne_zero.mpr hrho
  have hsub_deriv : HasDerivAt (fun x : ℝ ↦ x - 1) 1 rho :=
    (hasDerivAt_id rho).sub_const 1
  have hd :
      HasDerivAt (fun x : ℝ ↦ x + (x - 1)⁻¹) (1 + -((rho - 1) ^ 2)⁻¹ * 1) rho :=
    (hasDerivAt_id rho).add ((hasDerivAt_inv hsub).comp rho hsub_deriv)
  have hfun : (fun x : ℝ ↦ x + (x - 1)⁻¹) = asympUpperBoundMult := by
    ext x
    rw [asympUpperBoundMult_def, one_div]
  rw [hfun] at hd
  convert hd using 1
  ring

/-- Closed-form `deriv` of `asympUpperBoundMult` at any `rho ≠ 1`. -/
theorem deriv_asympUpperBoundMult {rho : ℝ} (hrho : rho ≠ 1) :
    deriv asympUpperBoundMult rho = 1 - 1 / (rho - 1) ^ 2 :=
  (hasDerivAt_asympUpperBoundMult hrho).deriv

/-- For `1 < rho`, the derivative of `asympUpperBoundMult` vanishes at `rho` if and only if
`rho = 2`. -/
theorem deriv_asympUpperBoundMult_eq_zero_iff {rho : ℝ} (hrho : 1 < rho) :
    deriv asympUpperBoundMult rho = 0 ↔ rho = 2 := by
  rw [deriv_asympUpperBoundMult hrho.ne']
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  have hsq_ne : (rho - 1) ^ 2 ≠ 0 := by positivity
  constructor
  · intro hderiv
    have hdiv : 1 / (rho - 1) ^ 2 = 1 := by linarith
    have hsq : (rho - 1) ^ 2 = 1 := by
      have hmul := (div_eq_iff hsq_ne).mp hdiv
      linarith
    nlinarith
  · rintro rfl
    norm_num

/-- At $\hat{\rho} = 2$, the asymptotic upper bound evaluates to
$\overline{\ell}_{\mathrm{up}}(2) = 3$. -/
@[simp, grind =]
theorem asympUpperBoundMult_two :
    asympUpperBoundMult 2 = 3 := by
  rw [asympUpperBoundMult_def]
  norm_num

/-- Exact sum-of-squares excess $\overline{\ell}_{\mathrm{up}}(\rho) - 3 =
\frac{(\rho - 2)^2}{\rho - 1}$ for `rho ≠ 1`. -/
theorem asympUpperBoundMult_sub_three {rho : ℝ} (hrho : rho ≠ 1) :
    asympUpperBoundMult rho - 3 = (rho - 2) ^ 2 / (rho - 1) := by
  have hsub : rho - 1 ≠ 0 := sub_ne_zero.mpr hrho
  rw [asympUpperBoundMult_def]
  field_simp
  ring

/-- For every `1 < rho` with `rho ≠ 2`, $3 < \overline{\ell}_{\mathrm{up}}(\rho)$. -/
theorem three_lt_asympUpperBoundMult {rho : ℝ} (hrho : 1 < rho) (hne : rho ≠ 2) :
    3 < asympUpperBoundMult rho := by
  rw [← sub_pos, asympUpperBoundMult_sub_three hrho.ne']
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (sub_pos.mpr hrho)

/-- For every `1 < rho`, $3 \le \overline{\ell}_{\mathrm{up}}(\rho)$. -/
theorem three_le_asympUpperBoundMult {rho : ℝ} (hrho : 1 < rho) :
    3 ≤ asympUpperBoundMult rho := by
  by_cases hne : rho = 2
  · rw [hne, asympUpperBoundMult_two]
  · exact (three_lt_asympUpperBoundMult hrho hne).le

/-- For `0 < lam0`, $\hat{\rho} = 2$ with tight asymptotic upper bound $3$ is the optimal restart
parameter for the direct multiplicative strategy family $\mathcal{R}^\times$ indexed by
`rho : {r : ℝ // 1 < r}`. -/
theorem isOptimalRestartParam_seqTimes {lam0 : ℕ} (hlam0 : 0 < lam0) :
    IsOptimalRestartParam (fun rho : {r : ℝ // 1 < r} ↦ seqTimes lam0 rho.1)
      ⟨2, by norm_num⟩ 3 := by
  rw [isOptimalRestartParam_def]
  refine ⟨fun rho ↦ isBoundedRS_seqTimes hlam0 rho.2, ?_, ?_⟩
  · convert isTightAsymptoticUpperBound_seqTimes hlam0 (by norm_num : (1 : ℝ) < 2) using 1
    norm_num
  · intro rho B hB
    have htight := (isTightAsymptoticUpperBound_iff.mp
      (isTightAsymptoticUpperBound_seqTimes hlam0 rho.2)).2 hB
    have hle := three_le_asympUpperBoundMult rho.2
    rw [asympUpperBoundMult_def] at hle
    exact hle.trans htight

/-- For `0 < lam0`, the direct multiplicative strategy family $\mathcal{R}^\times$ indexed by
`rho : {r : ℝ // 1 < r}` is asymptotically optimal. -/
theorem isAsymptoticallyOptimalFamily_seqTimes {lam0 : ℕ} (hlam0 : 0 < lam0) :
    IsAsymptoticallyOptimalFamily (fun rho : {r : ℝ // 1 < r} ↦ seqTimes lam0 rho.1) := by
  rw [isAsymptoticallyOptimalFamily_def]
  exact ⟨⟨2, by norm_num⟩, 3, isOptimalRestartParam_seqTimes hlam0⟩

/-- For `0 < lam0`, no multiplier `rho > 1` minimizes the tight asymptotic lower bound
$\frac{1}{\rho - 1}$ of $\mathcal{R}^\times$. -/
theorem not_exists_isOptimalLowerRestartParam_seqTimes {lam0 : ℕ} (hlam0 : 0 < lam0) :
    ¬ ∃ pHat bHat,
        IsOptimalLowerRestartParam (fun rho : {r : ℝ // 1 < r} ↦ seqTimes lam0 rho.1)
          pHat bHat := by
  rintro ⟨pHat, bHat, hOpt⟩
  rw [isOptimalLowerRestartParam_def] at hOpt
  have hbHat_eq : bHat = 1 / (pHat.1 - 1) :=
    (isTightAsymptoticLowerBound_iff.mp hOpt.1).unique
      (isTightAsymptoticLowerBound_iff.mp (isTightAsymptoticLowerBound_seqTimes hlam0 pHat.2))
  let pNext : {r : ℝ // 1 < r} := ⟨pHat.1 + 1, by linarith [pHat.2]⟩
  have hle := hOpt.2 pNext (1 / (pNext.1 - 1)) (isTightAsymptoticLowerBound_seqTimes hlam0 pNext.2)
  rw [hbHat_eq] at hle
  have hsub1 : 0 < pHat.1 - 1 := sub_pos.mpr pHat.2
  have hlt : 1 / (pNext.1 - 1) < 1 / (pHat.1 - 1) := by
    dsimp [pNext]
    exact one_div_lt_one_div_of_lt hsub1 (by linarith)
  linarith

/-! ### Iteratively rounded multiplicative strategy $\mathcal{R}^*$: relative loss and optimality -/

/-- Closed-form relative loss upper bound
$\ell^*_{\mathrm{up}}(\hat{\lambda}, \rho) =
\frac{\mathcal{L}^*_{\mathrm{up}}(\hat{\lambda}, \rho)}{\hat{\lambda}}$
for the iteratively rounded multiplicative restart strategy $\mathcal{R}^*$. -/
noncomputable def relLossStarUp (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) : ℝ :=
  lossStarUp lam0 rho lopt / (lopt : ℝ)

theorem relLossStarUp_def (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    relLossStarUp lam0 rho lopt = lossStarUp lam0 rho lopt / (lopt : ℝ) := by
  rfl

/-- Exact equality $\ell^*_{\mathrm{up}}(\hat{\lambda}, \rho) =
\ell^\times_{\mathrm{up}}(\hat{\lambda}, \rho)$ between the relative loss upper bounds of
$\mathcal{R}^*$ and $\mathcal{R}^\times$. -/
theorem relLossStarUp_eq_relLossTimesUp (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    relLossStarUp lam0 rho lopt = relLossTimesUp lam0 rho lopt := by
  rw [relLossStarUp_def, relLossTimesUp_def, lossStarUp_eq_lossTimesUp]

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `relLossStarUp lam0 rho lopt` strictly bounds
`relLossStar lam0 rho lopt` from above. -/
theorem relLossStar_lt_relLossStarUp {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    relLossStar lam0 rho lopt < relLossStarUp lam0 rho lopt := by
  have hlopt_pos : (0 : ℝ) < (lopt : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hlam0 hlopt)
  rw [relLossStar_def, relLoss_def, ← lossStar_def, relLossStarUp_def]
  exact div_lt_div_of_pos_right (lossStar_lt_lossStarUp hlam0 hrho hlopt) hlopt_pos

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `relLossStarUp lam0 rho lopt` bounds
`relLossStar lam0 rho lopt` from above. -/
theorem relLossStar_le_relLossStarUp {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    relLossStar lam0 rho lopt ≤ relLossStarUp lam0 rho lopt :=
  (relLossStar_lt_relLossStarUp hlam0 hrho hlopt).le

/-- For an integer multiplier `m : ℕ`, the relative loss of $\mathcal{R}^*$ coincides identically
with the relative loss of $\mathcal{R}^\times$. -/
theorem relLossStar_nat_eq_relLossTimes (lam0 m lopt : ℕ) :
    relLossStar lam0 (m : ℝ) lopt = relLossTimes lam0 (m : ℝ) lopt := by
  have hseq : seqStar lam0 (m : ℝ) = seqTimes lam0 (m : ℝ) :=
    funext (seqStar_nat_eq_seqTimes lam0 m)
  rw [relLossStar_def, relLossTimes_def, hseq]

/-- Asymptotic limit of the relative loss upper bound for $\mathcal{R}^*$ (`0 < lam0`, `1 < rho`):
$\lim_{\hat{\lambda} \to \infty} \ell^*_{\mathrm{up}}(\hat{\lambda}, \rho) =
\rho + \frac{1}{\rho - 1}$. -/
theorem tendsto_relLossStarUp_atTop {lam0 : ℕ} (hlam0 : 0 < lam0) (rho : ℝ) :
    Filter.Tendsto (relLossStarUp lam0 rho) Filter.atTop (nhds (rho + 1 / (rho - 1))) := by
  have hfun : relLossStarUp lam0 rho = relLossTimesUp lam0 rho :=
    funext (relLossStarUp_eq_relLossTimesUp lam0 rho)
  rw [hfun]
  exact tendsto_relLossTimesUp_atTop hlam0 rho

/-- For `0 < lam0` and `1 < rho`, $\rho + \frac{1}{\rho - 1}$ is an asymptotic upper bound of the
iteratively rounded multiplicative strategy `seqStar lam0 rho`. -/
theorem isAsymptoticUpperBound_seqStar {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    IsAsymptoticUpperBound (seqStar lam0 rho) (rho + 1 / (rho - 1)) := by
  rw [isAsymptoticUpperBound_def]
  refine ⟨relLossStarUp lam0 rho, fun lopt hlopt ↦ ?_, tendsto_relLossStarUp_atTop hlam0 rho⟩
  rw [seqStar_zero] at hlopt
  rw [← relLossStar_def]
  exact relLossStar_le_relLossStarUp hlam0 hrho hlopt

/-- Every iteratively rounded multiplicative restart strategy `seqStar lam0 rho` with `0 < lam0`
and `1 < rho` is bounded. -/
theorem isBoundedRS_seqStar {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    IsBoundedRS (seqStar lam0 rho) := by
  rw [isBoundedRS_def]
  exact ⟨rho + 1 / (rho - 1), isAsymptoticUpperBound_seqStar hlam0 hrho⟩

private lemma relLossStar_peak_ge {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    {k : ℕ} (hk : 1 ≤ k) :
    ((rho + 1 / (rho - 1)) * (seqStar lam0 rho k : ℝ) - ((lam0 : ℝ) + (k : ℝ)) / (rho - 1) - 1) /
        ((seqStar lam0 rho k : ℝ) + 1) ≤
      relLossStar lam0 rho (seqStar lam0 rho k + 1) := by
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  have hsub_ne : rho - 1 ≠ 0 := hsub_pos.ne'
  have haux := starAuxLow_lt_starTroughLoss lam0 hrho hk
  rw [starAuxLow_def, starTroughLoss_def, Finset.sum_range_succ, add_sub_cancel_right] at haux
  have hnext := mul_le_seqStar_succ lam0 rho k
  have hpeak :
      starPeakLoss lam0 rho k =
        (∑ j ∈ Finset.range k, (seqStar lam0 rho j : ℝ)) +
          (seqStar lam0 rho (k + 1) : ℝ) - 1 := by
    rw [starPeakLoss_def, Finset.sum_range_succ, Finset.sum_range_succ]
    ring
  have hlow_expr :
      (rho + 1 / (rho - 1)) * (seqStar lam0 rho k : ℝ) - ((lam0 : ℝ) + (k : ℝ)) / (rho - 1) - 1 =
        1 / (rho - 1) * ((seqStar lam0 rho k : ℝ) - (lam0 : ℝ) - (k : ℝ)) +
          (seqStar lam0 rho k : ℝ) * rho - 1 := by
    field_simp
    ring
  have hp_cast : ((seqStar lam0 rho k + 1 : ℕ) : ℝ) = (seqStar lam0 rho k : ℝ) + 1 := by
    push_cast
    ring
  have hp_pos : (0 : ℝ) < (seqStar lam0 rho k : ℝ) + 1 := by positivity
  rw [relLossStar_def, relLoss_def, ← lossStar_def, lossStar_add_one_eq_starPeakLoss hlam0 hrho k,
    hpeak, hp_cast]
  exact div_le_div_of_nonneg_right (by linarith) hp_pos.le

/-- Along the post-restart jump sequence $\hat{\lambda} = \lambda_k + 1$ of $\mathcal{R}^*$, the
relative loss converges to $\rho + \frac{1}{\rho - 1}$. -/
theorem tendsto_relLossStar_peak_atTop {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    Filter.Tendsto (fun k : ℕ ↦ relLossStar lam0 rho (seqStar lam0 rho k + 1))
      Filter.atTop (nhds (rho + 1 / (rho - 1))) := by
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have hrho_pos : 0 < rho := by linarith
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  let low : ℕ → ℝ := fun k ↦
    ((rho + 1 / (rho - 1)) * (seqStar lam0 rho k : ℝ) - ((lam0 : ℝ) + (k : ℝ)) / (rho - 1) - 1) /
      ((seqStar lam0 rho k : ℝ) + 1)
  let up : ℕ → ℝ := fun k ↦ relLossStarUp lam0 rho (seqStar lam0 rho k + 1)
  have hRk_atTop :
      Filter.Tendsto (fun k : ℕ ↦ (seqStar lam0 rho k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_iff.mpr (tendsto_seqStar_atTop hlam0 hrho)
  have hk_div_Rk :
      Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / (seqStar lam0 rho k : ℝ)) Filter.atTop (nhds 0) := by
    have hupper :=
      (tendsto_const_nhds (x := (1 : ℝ) / (lam0 : ℝ))).mul (tendsto_natCast_div_pow_atTop hrho)
    rw [mul_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _)) (fun k ↦ ?_)
    have hden_pos : 0 < (lam0 : ℝ) * rho ^ k := mul_pos hlam0_pos (pow_pos hrho_pos k)
    have hge := geom_le_seqStar lam0 hrho_pos.le k
    calc
      (k : ℝ) / (seqStar lam0 rho k : ℝ)
        ≤ (k : ℝ) / ((lam0 : ℝ) * rho ^ k) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg k) hden_pos hge
      _ = 1 / (lam0 : ℝ) * ((k : ℝ) / rho ^ k) := by ring
  have hconst_div_Rk (c : ℝ) :
      Filter.Tendsto (fun k : ℕ ↦ c / (seqStar lam0 rho k : ℝ)) Filter.atTop (nhds 0) := by
    have h := tendsto_const_nhds (x := c).mul hRk_atTop.inv_tendsto_atTop
    simpa [div_eq_mul_inv] using h
  have hlow_tendsto : Filter.Tendsto low Filter.atTop (nhds (rho + 1 / (rho - 1))) := by
    have hev :
        low =ᶠ[Filter.atTop]
          fun k : ℕ ↦
            (rho + 1 / (rho - 1) - ((lam0 : ℝ) / (rho - 1) + 1) / (seqStar lam0 rho k : ℝ) -
                (1 / (rho - 1)) * ((k : ℝ) / (seqStar lam0 rho k : ℝ))) /
              (1 + 1 / (seqStar lam0 rho k : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k _hk
      have hRk_pos : (0 : ℝ) < (seqStar lam0 rho k : ℝ) :=
        Nat.cast_pos.mpr (seqStar_pos hlam0 hrho k)
      have hRk_ne : (seqStar lam0 rho k : ℝ) ≠ 0 := hRk_pos.ne'
      have hden_ne : (seqStar lam0 rho k : ℝ) + 1 ≠ 0 := by positivity
      dsimp [low]
      field_simp
      ring
    rw [Filter.tendsto_congr' hev]
    have hnum_lim :
        Filter.Tendsto
          (fun k : ℕ ↦
            rho + 1 / (rho - 1) - ((lam0 : ℝ) / (rho - 1) + 1) / (seqStar lam0 rho k : ℝ) -
              (1 / (rho - 1)) * ((k : ℝ) / (seqStar lam0 rho k : ℝ)))
          Filter.atTop (nhds (rho + 1 / (rho - 1) - 0 - (1 / (rho - 1)) * 0)) :=
      (tendsto_const_nhds.sub (hconst_div_Rk _)).sub (tendsto_const_nhds.mul hk_div_Rk)
    have hden_lim :
        Filter.Tendsto (fun k : ℕ ↦ 1 + 1 / (seqStar lam0 rho k : ℝ)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (hconst_div_Rk 1)
    have hdiv := hnum_lim.div hden_lim (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [Pi.div_def] at hdiv
    simpa using hdiv
  have hp_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ seqStar lam0 rho k + 1) Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_nat 1).comp (tendsto_seqStar_atTop hlam0 hrho)
  have hup_tendsto : Filter.Tendsto up Filter.atTop (nhds (rho + 1 / (rho - 1))) :=
    (tendsto_relLossStarUp_atTop hlam0 rho).comp hp_tendsto
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hlow_tendsto.comp (Filter.tendsto_add_atTop_nat 1))
    (hup_tendsto.comp (Filter.tendsto_add_atTop_nat 1))
    (fun k ↦ relLossStar_peak_ge hlam0 hrho (Nat.succ_pos k)) (fun k ↦ ?_)
  have hlopt : lam0 ≤ seqStar lam0 rho (k + 1) + 1 :=
    le_trans (by simpa using (strictMono_seqStar hlam0 hrho).monotone (Nat.zero_le (k + 1)))
      (Nat.le_add_right _ 1)
  exact relLossStar_le_relLossStarUp hlam0 hrho hlopt

/-- For `0 < lam0` and `1 < rho`, $\rho + \frac{1}{\rho - 1}$ is the tight asymptotic upper bound
of `seqStar lam0 rho`. -/
theorem isTightAsymptoticUpperBound_seqStar {lam0 : ℕ} {rho : ℝ}
    (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    IsTightAsymptoticUpperBound (seqStar lam0 rho) (rho + 1 / (rho - 1)) := by
  rw [isTightAsymptoticUpperBound_iff]
  refine ⟨isAsymptoticUpperBound_seqStar hlam0 hrho, ?_⟩
  intro B' hB'
  rw [Set.mem_ofPred_eq, isAsymptoticUpperBound_iff] at hB'
  obtain ⟨ellUp, hle, htend⟩ := hB'
  have hp_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ seqStar lam0 rho k + 1) Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_nat 1).comp (tendsto_seqStar_atTop hlam0 hrho)
  have hcomp :
      Filter.Tendsto (fun k : ℕ ↦ ellUp (seqStar lam0 rho k + 1)) Filter.atTop (nhds B') :=
    htend.comp hp_tendsto
  refine le_of_tendsto_of_tendsto (tendsto_relLossStar_peak_atTop hlam0 hrho) hcomp ?_
  filter_upwards with k
  have hlopt : seqStar lam0 rho 0 ≤ seqStar lam0 rho k + 1 :=
    ((strictMono_seqStar hlam0 hrho).monotone (Nat.zero_le k)).trans (Nat.le_add_right _ 1)
  rw [relLossStar_def]
  exact hle (seqStar lam0 rho k + 1) hlopt

/-- Closed-form relative loss lower bound
$\ell^*_{\mathrm{low}}(\hat{\lambda}, \rho) =
\frac{\mathcal{L}^*_{\mathrm{low}}(\hat{\lambda}, \rho)}{\hat{\lambda}}$
for the iteratively rounded multiplicative restart strategy $\mathcal{R}^*$. -/
noncomputable def relLossStarLow (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) : ℝ :=
  lossStarLow lam0 rho lopt / (lopt : ℝ)

theorem relLossStarLow_def (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    relLossStarLow lam0 rho lopt = lossStarLow lam0 rho lopt / (lopt : ℝ) := by
  rfl

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `relLossStarLow lam0 rho lopt` strictly bounds
`relLossStar lam0 rho lopt` from below. -/
theorem relLossStarLow_lt_relLossStar {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    relLossStarLow lam0 rho lopt < relLossStar lam0 rho lopt := by
  have hlopt_pos : (0 : ℝ) < (lopt : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hlam0 hlopt)
  rw [relLossStarLow_def, relLossStar_def, relLoss_def, ← lossStar_def]
  exact div_lt_div_of_pos_right (lossStarLow_lt_lossStar hlam0 hrho hlopt) hlopt_pos

/-- For `0 < lam0`, `1 < rho`, and `lam0 ≤ lopt`, `relLossStarLow lam0 rho lopt` bounds
`relLossStar lam0 rho lopt` from below. -/
theorem relLossStarLow_le_relLossStar {lam0 lopt : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (hlopt : lam0 ≤ lopt) :
    relLossStarLow lam0 rho lopt ≤ relLossStar lam0 rho lopt :=
  (relLossStarLow_lt_relLossStar hlam0 hrho hlopt).le

/-- Asymptotic limit of the relative loss lower bound for $\mathcal{R}^*$ (`0 < lam0`, `1 < rho`):
$\lim_{\hat{\lambda} \to \infty} \ell^*_{\mathrm{low}}(\hat{\lambda}, \rho) =
\frac{1}{\rho - 1}$. -/
theorem tendsto_relLossStarLow_atTop {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    Filter.Tendsto (relLossStarLow lam0 rho) Filter.atTop (nhds (1 / (rho - 1))) := by
  have hsub_ne : rho - 1 ≠ 0 := (sub_pos.mpr hrho).ne'
  have hlog_ne : Real.log rho ≠ 0 := (Real.log_pos hrho).ne'
  have hev :
      relLossStarLow lam0 rho =ᶠ[Filter.atTop]
        fun lopt : ℕ ↦
          1 / (rho - 1) - (((lam0 : ℝ) + 1) / (rho - 1)) / (lopt : ℝ) -
            (Real.log ((lopt : ℝ) / (lam0 : ℝ)) / (lopt : ℝ)) / ((rho - 1) * Real.log rho) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with lopt hlopt
    have hlopt_ne : (lopt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlopt.ne'
    rw [relLossStarLow_def, lossStarLow_def]
    field_simp
    ring
  rw [Filter.tendsto_congr' hev]
  have h1 := tendsto_const_div_natCast_atTop (((lam0 : ℝ) + 1) / (rho - 1))
  have h2 := (tendsto_log_div_const_div_atTop hlam0).div_const ((rho - 1) * Real.log rho)
  have hlim :
      Filter.Tendsto
        (fun lopt : ℕ ↦
          1 / (rho - 1) - (((lam0 : ℝ) + 1) / (rho - 1)) / (lopt : ℝ) -
            (Real.log ((lopt : ℝ) / (lam0 : ℝ)) / (lopt : ℝ)) / ((rho - 1) * Real.log rho))
        Filter.atTop (nhds (1 / (rho - 1) - 0 - 0 / ((rho - 1) * Real.log rho))) :=
    (tendsto_const_nhds.sub h1).sub h2
  simpa using hlim

/-- For `0 < lam0` and `1 < rho`, $\frac{1}{\rho - 1}$ is an asymptotic lower bound of
`seqStar lam0 rho`. -/
theorem isAsymptoticLowerBound_seqStar {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    IsAsymptoticLowerBound (seqStar lam0 rho) (1 / (rho - 1)) := by
  rw [isAsymptoticLowerBound_def]
  refine ⟨relLossStarLow lam0 rho, fun lopt hlopt ↦ ?_, tendsto_relLossStarLow_atTop hlam0 hrho⟩
  rw [seqStar_zero] at hlopt
  rw [← relLossStar_def]
  exact relLossStarLow_le_relLossStar hlam0 hrho hlopt

/-- Along the strategy grid $\hat{\lambda} = \lambda_k$ of $\mathcal{R}^*$, the relative loss
converges to $\frac{1}{\rho - 1}$. -/
theorem tendsto_relLossStar_trough_atTop {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    Filter.Tendsto (fun k : ℕ ↦ relLossStar lam0 rho (seqStar lam0 rho k))
      Filter.atTop (nhds (1 / (rho - 1))) := by
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have hsub_pos : 0 < rho - 1 := sub_pos.mpr hrho
  let low : ℕ → ℝ := fun k ↦ relLossStarLow lam0 rho (seqStar lam0 rho k)
  have hlow_tendsto : Filter.Tendsto low Filter.atTop (nhds (1 / (rho - 1))) :=
    (tendsto_relLossStarLow_atTop hlam0 hrho).comp (tendsto_seqStar_atTop hlam0 hrho)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tendsto tendsto_const_nhds
    (fun k ↦ ?_) (fun k ↦ ?_)
  · have hlopt : lam0 ≤ seqStar lam0 rho k := by
      simpa using (strictMono_seqStar hlam0 hrho).monotone (Nat.zero_le k)
    exact relLossStarLow_le_relLossStar hlam0 hrho hlopt
  · have hRk_pos : (0 : ℝ) < (seqStar lam0 rho k : ℝ) :=
      Nat.cast_pos.mpr (seqStar_pos hlam0 hrho k)
    rw [relLossStar_def, relLoss_def, ← lossStar_def,
      lossStar_apply_eq_starTroughLoss hlam0 hrho k]
    have htrough := starTroughLoss_le_div_sub (lam0 := lam0) hrho (k := k)
    have hdiv :
        ((seqStar lam0 rho k : ℝ) - (lam0 : ℝ)) / (rho - 1) ≤
          (seqStar lam0 rho k : ℝ) / (rho - 1) :=
      div_le_div_of_nonneg_right (by linarith) hsub_pos.le
    calc
      starTroughLoss lam0 rho k / (seqStar lam0 rho k : ℝ)
        ≤ ((seqStar lam0 rho k : ℝ) / (rho - 1)) / (seqStar lam0 rho k : ℝ) :=
          div_le_div_of_nonneg_right (htrough.trans hdiv) hRk_pos.le
      _ = 1 / (rho - 1) := by
          have hRk_ne : (seqStar lam0 rho k : ℝ) ≠ 0 := hRk_pos.ne'
          field_simp

/-- For `0 < lam0` and `1 < rho`, $\frac{1}{\rho - 1}$ is the tight asymptotic lower bound of
`seqStar lam0 rho`. -/
theorem isTightAsymptoticLowerBound_seqStar {lam0 : ℕ} {rho : ℝ}
    (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    IsTightAsymptoticLowerBound (seqStar lam0 rho) (1 / (rho - 1)) := by
  rw [isTightAsymptoticLowerBound_iff]
  refine ⟨isAsymptoticLowerBound_seqStar hlam0 hrho, ?_⟩
  intro B' hB'
  rw [Set.mem_ofPred_eq, isAsymptoticLowerBound_iff] at hB'
  obtain ⟨ellLow, hle, htend⟩ := hB'
  have hcomp :
      Filter.Tendsto (fun k : ℕ ↦ ellLow (seqStar lam0 rho k)) Filter.atTop (nhds B') :=
    htend.comp (tendsto_seqStar_atTop hlam0 hrho)
  refine le_of_tendsto_of_tendsto hcomp (tendsto_relLossStar_trough_atTop hlam0 hrho) ?_
  filter_upwards with k
  have hlopt : seqStar lam0 rho 0 ≤ seqStar lam0 rho k :=
    (strictMono_seqStar hlam0 hrho).monotone (Nat.zero_le k)
  rw [relLossStar_def]
  exact hle (seqStar lam0 rho k) hlopt

/-- For `0 < lam0`, $\hat{\rho} = 2$ with tight asymptotic upper bound $3$ is the optimal restart
parameter for the iteratively rounded multiplicative strategy family $\mathcal{R}^*$ indexed by
`rho : {r : ℝ // 1 < r}`. -/
theorem isOptimalRestartParam_seqStar {lam0 : ℕ} (hlam0 : 0 < lam0) :
    IsOptimalRestartParam (fun rho : {r : ℝ // 1 < r} ↦ seqStar lam0 rho.1)
      ⟨2, by norm_num⟩ 3 := by
  rw [isOptimalRestartParam_def]
  refine ⟨fun rho ↦ isBoundedRS_seqStar hlam0 rho.2, ?_, ?_⟩
  · convert isTightAsymptoticUpperBound_seqStar hlam0 (by norm_num : (1 : ℝ) < 2) using 1
    norm_num
  · intro rho B hB
    have htight := (isTightAsymptoticUpperBound_iff.mp
      (isTightAsymptoticUpperBound_seqStar hlam0 rho.2)).2 hB
    have hle := three_le_asympUpperBoundMult rho.2
    rw [asympUpperBoundMult_def] at hle
    exact hle.trans htight

/-- For `0 < lam0`, the iteratively rounded multiplicative strategy family $\mathcal{R}^*$ indexed
by `rho : {r : ℝ // 1 < r}` is asymptotically optimal. -/
theorem isAsymptoticallyOptimalFamily_seqStar {lam0 : ℕ} (hlam0 : 0 < lam0) :
    IsAsymptoticallyOptimalFamily (fun rho : {r : ℝ // 1 < r} ↦ seqStar lam0 rho.1) := by
  rw [isAsymptoticallyOptimalFamily_def]
  exact ⟨⟨2, by norm_num⟩, 3, isOptimalRestartParam_seqStar hlam0⟩

/-- For `0 < lam0`, no multiplier `rho > 1` minimizes the tight asymptotic lower bound
$\frac{1}{\rho - 1}$ of $\mathcal{R}^*$. -/
theorem not_exists_isOptimalLowerRestartParam_seqStar {lam0 : ℕ} (hlam0 : 0 < lam0) :
    ¬ ∃ pHat bHat,
        IsOptimalLowerRestartParam (fun rho : {r : ℝ // 1 < r} ↦ seqStar lam0 rho.1)
          pHat bHat := by
  rintro ⟨pHat, bHat, hOpt⟩
  rw [isOptimalLowerRestartParam_def] at hOpt
  have hbHat_eq : bHat = 1 / (pHat.1 - 1) :=
    (isTightAsymptoticLowerBound_iff.mp hOpt.1).unique
      (isTightAsymptoticLowerBound_iff.mp (isTightAsymptoticLowerBound_seqStar hlam0 pHat.2))
  let pNext : {r : ℝ // 1 < r} := ⟨pHat.1 + 1, by linarith [pHat.2]⟩
  have hle := hOpt.2 pNext (1 / (pNext.1 - 1)) (isTightAsymptoticLowerBound_seqStar hlam0 pNext.2)
  rw [hbHat_eq] at hle
  have hsub1 : 0 < pHat.1 - 1 := sub_pos.mpr pHat.2
  have hlt : 1 / (pNext.1 - 1) < 1 / (pHat.1 - 1) := by
    dsimp [pNext]
    exact one_div_lt_one_div_of_lt hsub1 (by linarith)
  linarith

end Papers.arxiv_2501_10173

end
