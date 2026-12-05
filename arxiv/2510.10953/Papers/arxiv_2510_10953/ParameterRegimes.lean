module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhu, Xian Yu, Yu-Li Huang,
   "Distributionally Robust Optimization for Chemotherapy Scheduling under Asymmetric and
   Multi-Modal Uncertainty", arXiv:2510.10953, https://arxiv.org/abs/2510.10953. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_10953.OptimalityAnalysis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv

/-!
# Section 3.1 Parameter Thresholds and Asymptotic Cost Regimes (`arXiv:2510.10953`)

Closed-form boundary optimality criteria for $t_g^* = 0$ and $t_g^* = T$
(`prop:parameter analysis pieces`), asymptotic regimes $q = 0$, $b \to +\infty$, $b = 0$, and
$q \to +\infty$ (`coro:parameter`), positivity of $H_l(T)$, and compiling counterexamples to omitted
side conditions for Zhu, Yu, and Huang (`arXiv:2510.10953`).

## Main declarations

- **Piece-5 slope functions**: `piece5SVal`, `piece5HVal`, `piece5SVal_eq_radicand`,
  `piece5SVal_nonneg`, `innerPiece5Deriv_eq_piece5HVal`, `piece5HVal_nonneg`,
  `piece5HVal_pos_of_strict_feasible`, `piece5HVal_pos_of_lt_kink`.
- **Proposition 3.1 (`prop:parameter analysis pieces`)**: `prop_parameter_analysis_zero`,
  `prop_parameter_analysis_T`, `prop_parameter_analysis_T_lt_b4_counterexample`.
- **Corollary 3.1 (`coro:parameter`)**: `coro_parameter_q_eq_zero`, `coro_parameter_large_b`,
  `coro_parameter_b_eq_zero`, `coro_parameter_large_q`,
  `coro_parameter_large_q_of_not_corner`, `coro_parameter_large_q_boundary_counterexample`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.1 (`\label{prop:parameter analysis pieces}`, `\label{coro:parameter}`, lines 603–742).
- Appendices A.5–A.6 (lines 4223–4373).

## Formalization notes

1. In Proposition `\ref{prop:parameter analysis pieces}` (lines 603–610, 4246–4293), the criterion
   $2b/(b+q) \le \sum p_l H_l(T) \implies t_g^* = T$ requires the horizon condition
   $T \ge \max_{l : x_{lg} = 1} b_{l4}$ and $S_l(T) > 0$; when $T < b_{l4}$, the inequality can hold
   while $t_g^* \neq T$ (`prop_parameter_analysis_T_lt_b4_counterexample`).
2. In Corollary `\ref{coro:parameter}` (lines 740–742, 4312–4353), Appendix A.6 asserts
   $A_l'(\Delta) < 0$ (nonincreasing) while locating its minimum at an interior point
   $2 \Delta_l^{\min}$, and reverses an inequality step while proving $H_l(T) \ge 0$ (which holds
   unconditionally via `piece5HVal_nonneg`). Moreover, obtaining $t_g^* = T$ as $q \to +\infty$
   requires $\sum p_l H_l(T) > 0$, because at the lower boundary $s_l = (\sigma_l^2 - m_l^2)/
   (\sigma_l^2 + m_l^2)$ with $T > m_l + m_l(1+s_l)/(1-s_l)$, $H_l(T) = 0$ and the overtime cost
   vanishes for $t \ge m_l + m_l(1+s_l)/(1-s_l)$ (`coro_parameter_large_q_boundary_counterexample`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2510_10953

/-! ### 1. Piece-5 Slope Functions $S_l(T)$ and $H_l(T)$ -/

section Piece5Parameters

/-- Discriminant factor $S_l(T) = \beta_l (\beta_l + \frac{(1+s)\sigma^2}{2(T-m)^2} -
\frac{(1-s)\sigma^2}{m(T-m)})$ in Proposition `prop:parameter analysis pieces`. -/
noncomputable def piece5SVal (m σ s T : ℝ) : ℝ :=
  betaVal m σ s *
    (betaVal m σ s + (1 + s) * σ ^ 2 / (2 * (T - m) ^ 2) - (1 - s) * σ ^ 2 / (m * (T - m)))

/-- Definitional equation for `piece5SVal`. -/
lemma piece5SVal_def (m σ s T : ℝ) :
    piece5SVal m σ s T = betaVal m σ s * (betaVal m σ s +
      (1 + s) * σ ^ 2 / (2 * (T - m) ^ 2) - (1 - s) * σ ^ 2 / (m * (T - m))) := by
  unfold piece5SVal; rfl

/-- Evaluation lemma for `piece5SVal`. -/
@[simp, grind =] lemma piece5SVal_apply (m σ s T : ℝ) :
    piece5SVal m σ s T = betaVal m σ s * (betaVal m σ s +
      (1 + s) * σ ^ 2 / (2 * (T - m) ^ 2) - (1 - s) * σ ^ 2 / (m * (T - m))) :=
  piece5SVal_def m σ s T

/-- Normalized piece-5 right-endpoint slope quantity $H_l(T)$ in Proposition
`prop:parameter analysis pieces`. -/
noncomputable def piece5HVal (m σ s T : ℝ) : ℝ :=
  betaVal m σ s - Real.sqrt (piece5SVal m σ s T) +
    betaVal m σ s / Real.sqrt (piece5SVal m σ s T) *
      ((1 + s) * σ ^ 2 / (2 * (T - m) ^ 2) - (1 - s) * σ ^ 2 / (2 * m * (T - m)))

/-- Definitional equation for `piece5HVal`. -/
lemma piece5HVal_def (m σ s T : ℝ) :
    piece5HVal m σ s T = betaVal m σ s - Real.sqrt (piece5SVal m σ s T) +
      betaVal m σ s / Real.sqrt (piece5SVal m σ s T) *
        ((1 + s) * σ ^ 2 / (2 * (T - m) ^ 2) - (1 - s) * σ ^ 2 / (2 * m * (T - m))) := by
  unfold piece5HVal; rfl

/-- Evaluation lemma for `piece5HVal`. -/
@[simp, grind =] lemma piece5HVal_apply (m σ s T : ℝ) :
    piece5HVal m σ s T = betaVal m σ s - Real.sqrt (piece5SVal m σ s T) +
      betaVal m σ s / Real.sqrt (piece5SVal m σ s T) *
        ((1 + s) * σ ^ 2 / (2 * (T - m) ^ 2) - (1 - s) * σ ^ 2 / (2 * m * (T - m))) :=
  piece5HVal_def m σ s T

/-- Equivalence between `piece5SVal` and the `innerPiece5Deriv` radicand when `m ≠ 0` and
`T ≠ m`. -/
theorem piece5SVal_eq_radicand {m σ s T : ℝ} (hm : m ≠ 0) (hTm : T ≠ m) :
    piece5SVal m σ s T = betaVal m σ s *
      (betaVal m σ s + (m * w1Val σ s - 2 * w2Val σ s * (T - m)) / (m * (T - m) ^ 2)) := by
  have hsub : T - m ≠ 0 := sub_ne_zero.mpr hTm
  rw [piece5SVal_def, w1Val_def, w2Val_def]
  field_simp [hm, hsub]; ring

/-- Sum-of-squares decomposition of `piece5SVal` for `m ≠ 0` and `T ≠ m`. -/
theorem piece5SVal_eq_sq_add {m σ s T : ℝ} (hm : m ≠ 0) (hTm : T ≠ m) :
    piece5SVal m σ s T =
      (betaVal m σ s - w2Val σ s / (m * (T - m))) ^ 2 +
        (m ^ 2 * w1Val σ s - w2Val σ s * (w1Val σ s + w2Val σ s)) / (m * (T - m)) ^ 2 := by
  have hsub : T - m ≠ 0 := sub_ne_zero.mpr hTm
  rw [piece5SVal_def, betaVal_eq_one_sub_w2Val_div, w1Val_def, w2Val_def]
  field_simp [hm, hsub]; ring

/-- Nonnegativity of `piece5SVal m σ s T` under Assumption 1 for every `T ≠ m`. -/
theorem piece5SVal_nonneg {m σ s T : ℝ} (h : IsAsymmetricMomentFeasible m σ s) (hTm : T ≠ m) :
    0 ≤ piece5SVal m σ s T := by
  rw [piece5SVal_eq_sq_add h.1.ne' hTm]
  exact add_nonneg (sq_nonneg _)
    (div_nonneg (sub_nonneg.mpr (w2_mul_sum_le_m_sq_w1 h)) (sq_nonneg _))

/-- Evaluation `piece5SVal m σ s (innerBreakpoint4 m s) = (betaVal m σ s) ^ 2 > 0`. -/
theorem piece5SVal_at_b4 {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) :
    piece5SVal m σ s (innerBreakpoint4 m s) = betaVal m σ s ^ 2 := by
  have hlt := (mean_lt_innerBreakpoint3 h).trans_le (innerBreakpoint3_le_innerBreakpoint4 h)
  have h1m : 1 - s ≠ 0 := (sub_pos.mpr h.2.2.2).ne'
  rw [piece5SVal_eq_radicand h.1.ne' hlt.ne', innerBreakpoint4_def, w1Val_def, w2Val_def]
  have hzero : m * ((1 + s) * σ ^ 2 / 2) -
      2 * ((1 - s) * σ ^ 2 / 2) * (m + m * (1 + s) / (2 * (1 - s)) - m) = 0 := by
    field_simp [h1m]; ring
  rw [hzero, zero_div, add_zero, sq]

/-- Derivative identity `innerPiece5Deriv = b - (b + q) / 2 * piece5HVal` when `m ≠ 0`, `T ≠ m`,
and `0 < piece5SVal m σ s T`. -/
theorem innerPiece5Deriv_eq_piece5HVal {m σ s b q T : ℝ} (hm : m ≠ 0) (hTm : T ≠ m)
    (hS : 0 < piece5SVal m σ s T) :
    innerPiece5Deriv m σ s b q T = b - (b + q) / 2 * piece5HVal m σ s T := by
  have hsub : T - m ≠ 0 := sub_ne_zero.mpr hTm
  have hr_pos : 0 < Real.sqrt (piece5SVal m σ s T) := Real.sqrt_pos_of_pos hS
  have hr_sq : Real.sqrt (piece5SVal m σ s T) ^ 2 = piece5SVal m σ s T := Real.sq_sqrt hS.le
  rw [innerPiece5Deriv_def, piece5HVal_def, ← piece5SVal_eq_radicand hm hTm]
  congr 1; congr 1
  have hclear : betaVal m σ s * (betaVal m σ s * (T - m) - w2Val σ s / m) /
      ((T - m) * Real.sqrt (piece5SVal m σ s T)) =
      Real.sqrt (piece5SVal m σ s T) - betaVal m σ s / Real.sqrt (piece5SVal m σ s T) *
        ((1 + s) * σ ^ 2 / (2 * (T - m) ^ 2) - (1 - s) * σ ^ 2 / (2 * m * (T - m))) := by
    rw [eq_sub_iff_add_eq, div_mul_eq_mul_div,
      div_add_div _ _ (mul_ne_zero hsub hr_pos.ne') hr_pos.ne']
    have hmul_ne : (T - m) * Real.sqrt (piece5SVal m σ s T) *
        Real.sqrt (piece5SVal m σ s T) ≠ 0 := by positivity
    rw [div_eq_iff hmul_ne]
    calc (betaVal m σ s * (betaVal m σ s * (T - m) - w2Val σ s / m) *
            Real.sqrt (piece5SVal m σ s T) +
          (T - m) * Real.sqrt (piece5SVal m σ s T) *
            (betaVal m σ s * ((1 + s) * σ ^ 2 / (2 * (T - m) ^ 2) -
              (1 - s) * σ ^ 2 / (2 * m * (T - m)))))
        = Real.sqrt (piece5SVal m σ s T) * (betaVal m σ s *
            (betaVal m σ s * (T - m) - w2Val σ s / m +
              (T - m) * ((1 + s) * σ ^ 2 / (2 * (T - m) ^ 2) -
                (1 - s) * σ ^ 2 / (2 * m * (T - m))))) := by ring
      _ = Real.sqrt (piece5SVal m σ s T) * ((T - m) * piece5SVal m σ s T) := by
            rw [piece5SVal_def, w2Val_def]; field_simp [hm, hsub]; ring
      _ = Real.sqrt (piece5SVal m σ s T) *
            ((T - m) * Real.sqrt (piece5SVal m σ s T) ^ 2) := by rw [hr_sq]
      _ = Real.sqrt (piece5SVal m σ s T) *
            ((T - m) * Real.sqrt (piece5SVal m σ s T) * Real.sqrt (piece5SVal m σ s T)) := by ring
  rw [hclear]; ring

private lemma sqrt_mul_piece5HVal_eq {m σ s T : ℝ} (hm : m ≠ 0) (hTm : T ≠ m)
    (hS : 0 < piece5SVal m σ s T) :
    Real.sqrt (piece5SVal m σ s T) * piece5HVal m σ s T =
      betaVal m σ s *
        (Real.sqrt (piece5SVal m σ s T) - (betaVal m σ s - w2Val σ s / (m * (T - m)))) := by
  have hsub : T - m ≠ 0 := sub_ne_zero.mpr hTm
  have hr_pos : 0 < Real.sqrt (piece5SVal m σ s T) := Real.sqrt_pos_of_pos hS
  rw [piece5HVal_def]
  field_simp [hm, hsub, hr_pos.ne']
  rw [mul_sub (Real.sqrt (piece5SVal m σ s T)), Real.mul_self_sqrt hS.le, piece5SVal_def,
    w2Val_def]
  field_simp [hm, hsub]; ring

/-- Nonnegativity `0 ≤ piece5HVal m σ s T` under Assumption 1 for every `T ≠ m`. -/
theorem piece5HVal_nonneg {m σ s T : ℝ} (h : IsAsymmetricMomentFeasible m σ s) (hTm : T ≠ m) :
    0 ≤ piece5HVal m σ s T := by
  have hβ := betaVal_pos h
  rcases eq_or_lt_of_le (piece5SVal_nonneg h hTm) with hS0 | hS_pos
  · rw [piece5HVal_def, ← hS0, Real.sqrt_zero, sub_zero, div_zero, zero_mul, add_zero]
    exact hβ.le
  · have hr_pos : 0 < Real.sqrt (piece5SVal m σ s T) := Real.sqrt_pos_of_pos hS_pos
    have hle_sq : (betaVal m σ s - w2Val σ s / (m * (T - m))) ^ 2 ≤ piece5SVal m σ s T := by
      rw [piece5SVal_eq_sq_add h.1.ne' hTm]
      exact le_add_of_nonneg_right
        (div_nonneg (sub_nonneg.mpr (w2_mul_sum_le_m_sq_w1 h)) (sq_nonneg _))
    have hle : betaVal m σ s - w2Val σ s / (m * (T - m)) ≤ Real.sqrt (piece5SVal m σ s T) :=
      le_trans (le_abs_self _) (Real.abs_le_sqrt hle_sq)
    have hprod : 0 ≤ Real.sqrt (piece5SVal m σ s T) * piece5HVal m σ s T := by
      rw [sqrt_mul_piece5HVal_eq h.1.ne' hTm hS_pos]
      exact mul_nonneg hβ.le (sub_nonneg.mpr hle)
    exact nonneg_of_mul_nonneg_right hprod hr_pos

/-- Strict positivity of `piece5SVal` and `piece5HVal` in the strict-feasibility interior
`(σ^2 - m^2) / (σ^2 + m^2) < s` for all `T ≠ m`. -/
theorem piece5HVal_pos_of_strict_feasible {m σ s T : ℝ} (h : IsAsymmetricMomentFeasible m σ s)
    (hs_gt : (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) < s) (hTm : T ≠ m) :
    0 < piece5SVal m σ s T ∧ 0 < piece5HVal m σ s T := by
  have hβ := betaVal_pos h
  have hsub : T - m ≠ 0 := sub_ne_zero.mpr hTm
  have hden : 0 < σ ^ 2 + m ^ 2 := add_pos (sq_pos_of_pos h.2.1) (sq_pos_of_pos h.1)
  have hnum : 0 < m ^ 2 * w1Val σ s - w2Val σ s * (w1Val σ s + w2Val σ s) := by
    have hpoly : σ ^ 2 - m ^ 2 < s * (σ ^ 2 + m ^ 2) := (div_lt_iff₀ hden).mp hs_gt
    rw [w1Val_def, w2Val_def]; nlinarith [sq_pos_of_pos h.2.1]
  have hgap : 0 < (m ^ 2 * w1Val σ s - w2Val σ s * (w1Val σ s + w2Val σ s)) /
      (m * (T - m)) ^ 2 := div_pos hnum (sq_pos_of_ne_zero (mul_ne_zero h.1.ne' hsub))
  have hlt_sq : (betaVal m σ s - w2Val σ s / (m * (T - m))) ^ 2 < piece5SVal m σ s T := by
    rw [piece5SVal_eq_sq_add h.1.ne' hTm]; linarith
  have hS_pos : 0 < piece5SVal m σ s T := lt_of_le_of_lt (sq_nonneg _) hlt_sq
  have hr_pos : 0 < Real.sqrt (piece5SVal m σ s T) := Real.sqrt_pos_of_pos hS_pos
  have hlt : betaVal m σ s - w2Val σ s / (m * (T - m)) < Real.sqrt (piece5SVal m σ s T) := by
    rcases le_or_gt (betaVal m σ s - w2Val σ s / (m * (T - m))) 0 with hle0 | hgt0
    · exact hle0.trans_lt hr_pos
    · rw [← Real.sqrt_sq hgt0.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
  have hprod : 0 < Real.sqrt (piece5SVal m σ s T) * piece5HVal m σ s T := by
    rw [sqrt_mul_piece5HVal_eq h.1.ne' hTm hS_pos]
    exact mul_pos hβ (sub_pos.mpr hlt)
  exact ⟨hS_pos, pos_of_mul_pos_right hprod hr_pos.le⟩

/-- Strict positivity of `piece5SVal` and `piece5HVal` for `m < T < m + m (1 + s) / (1 - s)`
(including at the lower boundary $s = (\sigma^2 - m^2)/(\sigma^2 + m^2)$). -/
theorem piece5HVal_pos_of_lt_kink {m σ s T : ℝ} (h : IsAsymmetricMomentFeasible m σ s)
    (hmT : m < T) (hTk : T < m + m * (1 + s) / (1 - s)) :
    0 < piece5SVal m σ s T ∧ 0 < piece5HVal m σ s T := by
  rcases eq_or_lt_of_le h.2.2.1 with hs_eq | hs_gt
  · have hβ := betaVal_pos h
    have hTm : T ≠ m := hmT.ne'
    have hsub : T - m ≠ 0 := (sub_pos.mpr hmT).ne'
    have hS_pos : 0 < piece5SVal m σ s T := by
      rw [piece5SVal_eq_radicand h.1.ne' hTm]
      have hdisc : case5Disc m σ s T ≠ 0 := fun h0 ↦
        hTk.ne ((case5Disc_eq_zero_iff h T).mp h0).2
      have hdisc_pos : 0 < case5Disc m σ s T := lt_of_le_of_ne (case5Disc_nonneg h T) hdisc.symm
      have hrew : betaVal m σ s *
          (betaVal m σ s + (m * w1Val σ s - 2 * w2Val σ s * (T - m)) / (m * (T - m) ^ 2)) =
          betaVal m σ s * case5Disc m σ s T / (T - m) ^ 2 := by
        rw [case5Disc_def]; field_simp [h.1.ne', hsub]; ring
      rw [hrew]; exact div_pos (mul_pos hβ hdisc_pos) (sq_pos_of_ne_zero hsub)
    have h1m : 0 < 1 - s := sub_pos.mpr h.2.2.2
    have hden : σ ^ 2 + m ^ 2 ≠ 0 :=
      (add_pos (sq_pos_of_pos h.2.1) (sq_pos_of_pos h.1)).ne'
    have hrel : (1 - s) * σ ^ 2 = (1 + s) * m ^ 2 := by
      linarith [(div_eq_iff hden).mp hs_eq]
    have hw2_gt : betaVal m σ s < w2Val σ s / (m * (T - m)) := by
      rw [lt_div_iff₀ (mul_pos h.1 (sub_pos.mpr hmT)), betaVal_def, w2Val_def]
      have htm_lt : T - m < m * (1 + s) / (1 - s) := by linarith
      have hβ_eq : 1 - (1 - s) * σ ^ 2 / (2 * m ^ 2) = (1 - s) / 2 := by
        rw [hrel]; field_simp [h.1.ne']; ring
      have hw2_eq : (1 - s) * σ ^ 2 / 2 = (1 + s) * m ^ 2 / 2 := by rw [hrel]
      rw [hβ_eq, hw2_eq]
      calc (1 - s) / 2 * (m * (T - m))
          < (1 - s) / 2 * (m * (m * (1 + s) / (1 - s))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left htm_lt h.1) (by positivity)
        _ = (1 + s) * m ^ 2 / 2 := by field_simp [h1m.ne']
    have hr_pos : 0 < Real.sqrt (piece5SVal m σ s T) := Real.sqrt_pos_of_pos hS_pos
    have hprod : 0 < Real.sqrt (piece5SVal m σ s T) * piece5HVal m σ s T := by
      rw [sqrt_mul_piece5HVal_eq h.1.ne' hTm hS_pos]
      exact mul_pos hβ (by linarith)
    exact ⟨hS_pos, pos_of_mul_pos_right hprod hr_pos.le⟩
  · exact piece5HVal_pos_of_strict_feasible h hs_gt hmT.ne'

end Piece5Parameters

/-! ### 2. Proposition `prop:parameter analysis pieces` -/

section PropParameterAnalysis

/-- **Proposition 3.1 (`prop:parameter analysis pieces`, $t_g^* = 0$ criterion)**: when
$\sum_{l} p_l (1 - s_l)(\sigma_l / m_l)^2 \ge 2q / (b + q)$ with `0 ≤ b, q, T` and `0 < b + q`,
$t_g^* = 0$ minimizes `rhoZeroGroupCost (Set.Ici 0)` on `[0, T]`. -/
theorem prop_parameter_analysis_zero {L : ℕ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hpHat : ∀ l, 0 ≤ pHat l) (hS : 0 < ∑ k : Fin L, boolIndicator (x k) * pHat k)
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {b q T : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hbq : 0 < b + q) (hT : 0 ≤ T)
    (hcrit : 2 * q / (b + q) ≤
      ∑ l : Fin L, nominalGroupProb pHat x l * (1 - s l) * (σ l / m l) ^ 2) :
    (0 : ℝ) ∈ Set.Icc 0 T ∧
      IsMinOn (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) (Set.Icc 0 T) 0 := by
  refine ⟨⟨le_rfl, hT⟩, ?_⟩
  have hslope_nn : 0 ≤ ∑ l : Fin L,
      nominalGroupProb pHat x l * innerPiece1Deriv (m l) (σ l) (s l) b q := by
    have hsplit : ∑ l : Fin L, nominalGroupProb pHat x l * innerPiece1Deriv (m l) (σ l) (s l) b q =
        ((b + q) / 2) * (∑ l : Fin L, nominalGroupProb pHat x l * (1 - s l) * (σ l / m l) ^ 2) -
          q := by
      have hid : ∀ l : Fin L,
          nominalGroupProb pHat x l * innerPiece1Deriv (m l) (σ l) (s l) b q =
            ((b + q) / 2) * (nominalGroupProb pHat x l * (1 - s l) * (σ l / m l) ^ 2) -
              q * nominalGroupProb pHat x l := fun l ↦ by
        cases hl : x l
        · rw [nominalGroupProb_eq_zero_of_false pHat hl]; ring
        · rw [innerPiece1Deriv_def, div_pow]; field_simp [(hfeas l hl).1.ne']
      simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_nominalGroupProb hS, mul_one]
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left hcrit (div_nonneg hbq.le two_pos.le)
    have hcancel : (b + q) / 2 * (2 * q / (b + q)) = q := by field_simp [hbq.ne']
    linarith
  let act : Finset (Fin L) := Finset.univ.filter (fun l ↦ x l = true)
  obtain ⟨l₀, hl₀⟩ := exists_true_of_sum_nominal_pos hS
  have hact_ne : act.Nonempty := ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀⟩⟩
  let bmin : ℝ := act.inf' hact_ne (fun l ↦ innerBreakpoint1 (m l))
  have hbmin_pos : 0 < bmin := by
    rw [Finset.lt_inf'_iff]; intro l hl
    exact innerBreakpoint1_pos (hfeas l (Finset.mem_filter.mp hl).2).1
  have hsmall : ∀ u ∈ Set.Icc (0 : ℝ) bmin,
      rhoZeroClosedFormCost m σ s pHat x b q 0 ≤ rhoZeroClosedFormCost m σ s pHat x b q u := by
    intro u hu
    have hdiff : rhoZeroClosedFormCost m σ s pHat x b q u -
        rhoZeroClosedFormCost m σ s pHat x b q 0 =
        (∑ l : Fin L, nominalGroupProb pHat x l * innerPiece1Deriv (m l) (σ l) (s l) b q) * u := by
      rw [rhoZeroClosedFormCost_def, rhoZeroClosedFormCost_def, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      cases hl : x l
      · rw [nominalGroupProb_eq_zero_of_false pHat hl]; ring
      · have hu1 : u ≤ innerBreakpoint1 (m l) :=
          hu.2.trans (Finset.inf'_le (fun l ↦ innerBreakpoint1 (m l))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩))
        rw [closedFormInnerCost_eq_innerPiece1 (le_of_lt (innerBreakpoint1_pos (hfeas l hl).1)),
          closedFormInnerCost_eq_innerPiece1 hu1, innerPiece1_def, innerPiece1_def,
          innerPiece1Deriv_def]
        ring
    have hprod : 0 ≤ (∑ l : Fin L,
        nominalGroupProb pHat x l * innerPiece1Deriv (m l) (σ l) (s l) b q) * u :=
      mul_nonneg hslope_nn hu.1
    linarith
  have hconv := convexOn_rhoZeroClosedFormCost_Ici hpHat hb hq hfeas
  intro t ht
  change rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q 0 ≤
    rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q t
  rw [rhoZeroGroupCost_Ici_eq_closedForm hfeas hb hq (le_refl 0),
    rhoZeroGroupCost_Ici_eq_closedForm hfeas hb hq ht.1]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact le_rfl
  · let u : ℝ := min bmin t
    have hu_pos : 0 < u := lt_min hbmin_pos ht_pos
    have hu_mem : u ∈ Set.Icc 0 bmin := ⟨hu_pos.le, min_le_left bmin t⟩
    let θ : ℝ := u / t
    have hθ_pos : 0 < θ := div_pos hu_pos ht_pos
    have hθ_le : θ ≤ 1 := (div_le_one ht_pos).mpr (min_le_right bmin t)
    have hcomb : (1 - θ) • (0 : ℝ) + θ • t = u := by
      dsimp only [θ]; rw [smul_zero, zero_add, smul_eq_mul, div_mul_cancel₀ _ ht_pos.ne']
    have hconv_u := hconv.2 Set.self_mem_Ici ht.1 (sub_nonneg.mpr hθ_le) hθ_pos.le (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv_u
    have hf0_le : rhoZeroClosedFormCost m σ s pHat x b q 0 ≤
        (1 - θ) * rhoZeroClosedFormCost m σ s pHat x b q 0 +
          θ * rhoZeroClosedFormCost m σ s pHat x b q t :=
      (hsmall u hu_mem).trans hconv_u
    have hθ_mul : θ * rhoZeroClosedFormCost m σ s pHat x b q 0 ≤
        θ * rhoZeroClosedFormCost m σ s pHat x b q t := by linarith
    exact le_of_mul_le_mul_left hθ_mul hθ_pos

private lemma innerPiece4Deriv_at_b4 {m σ s b q : ℝ} (h : IsAsymmetricMomentFeasible m σ s) :
    innerPiece4Deriv m σ s b q (innerBreakpoint4 m s) =
      innerPiece5Deriv m σ s b q (innerBreakpoint4 m s) := by
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := sub_pos.mpr h.2.2.2
  have hβ := betaVal_pos h
  have hS : piece5SVal m σ s (innerBreakpoint4 m s) = betaVal m σ s ^ 2 := piece5SVal_at_b4 h
  rw [innerPiece5Deriv_eq_piece5HVal h.1.ne'
      ((mean_lt_innerBreakpoint3 h).trans_le (innerBreakpoint3_le_innerBreakpoint4 h)).ne'
      (hS ▸ sq_pos_of_pos hβ)]
  rw [innerPiece4Deriv_def, piece5HVal_def, hS, Real.sqrt_sq hβ.le, sub_self, zero_add,
    div_self hβ.ne', one_mul, innerBreakpoint4_def]
  field_simp [h.1.ne', h1p.ne', h1m.ne']; ring

private lemma innerPiece3Deriv_at_b4_of_eq {m σ s b q : ℝ} (h : IsAsymmetricMomentFeasible m σ s)
    (heq : innerBreakpoint3 m σ s = innerBreakpoint4 m s) :
    innerPiece3Deriv s b q = innerPiece5Deriv m σ s b q (innerBreakpoint4 m s) := by
  have hs_eq : s = (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) := by
    have hnot : ¬ (innerBreakpoint3 m σ s < innerBreakpoint4 m s) := by rw [heq]; exact lt_irrefl _
    have hle : s ≤ (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) :=
      not_lt.mp ((innerBreakpoint3_lt_innerBreakpoint4_iff h).not.mp hnot)
    exact le_antisymm hle h.2.2.1
  have hrel : (1 - s) * σ ^ 2 = (1 + s) * m ^ 2 := by
    have hden : σ ^ 2 + m ^ 2 ≠ 0 :=
      (add_pos (sq_pos_of_pos h.2.1) (sq_pos_of_pos h.1)).ne'
    linarith [(div_eq_iff hden).mp hs_eq.symm]
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := sub_pos.mpr h.2.2.2
  rw [← innerPiece4Deriv_at_b4 h, innerPiece3Deriv_def, innerPiece4Deriv_def, innerBreakpoint4_def]
  have hfrac : (1 + s) * σ ^ 2 / (8 * (m + m * (1 + s) / (2 * (1 - s)) - m) ^ 2) =
      (1 - s) / 2 := by
    have hpart : (1 - s) ^ 2 * σ ^ 2 = (1 - s) * ((1 + s) * m ^ 2) := by rw [← hrel]; ring
    have hden_ne : 8 * (m * (1 + s) / (2 * (1 - s))) ^ 2 ≠ 0 := by have := h.1; positivity
    rw [show m + m * (1 + s) / (2 * (1 - s)) - m = m * (1 + s) / (2 * (1 - s)) by ring,
      div_eq_iff hden_ne]
    field_simp [h1m.ne']; linarith
  rw [show b - (b + q) * (1 + s) * σ ^ 2 / (8 * (m + m * (1 + s) / (2 * (1 - s)) - m) ^ 2) =
      b - (b + q) * ((1 + s) * σ ^ 2 / (8 * (m + m * (1 + s) / (2 * (1 - s)) - m) ^ 2)) by ring,
    hfrac]
  ring

private lemma closedFormInnerCost_hasDerivWithinAt_Iic {m σ s b q T : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (hb4 : innerBreakpoint4 m s ≤ T)
    (hS : 0 < piece5SVal m σ s T) :
    HasDerivWithinAt (closedFormInnerCost m σ s b q) (innerPiece5Deriv m σ s b q T)
      (Set.Iic T) T := by
  have hm_ne : m ≠ 0 := h.1.ne'
  have hTm : T ≠ m :=
    (lt_of_lt_of_le
      ((mean_lt_innerBreakpoint3 h).trans_le (innerBreakpoint3_le_innerBreakpoint4 h)) hb4).ne'
  rcases eq_or_lt_of_le hb4 with hb4_eq | hb4_lt
  · rw [← hb4_eq]
    rcases eq_or_lt_of_le (innerBreakpoint3_le_innerBreakpoint4 h) with hb34_eq | hb34_lt
    · have h23 : innerBreakpoint2 m σ s < innerBreakpoint4 m s :=
        hb34_eq ▸ (innerBreakpoint2_lt_mean h).trans (mean_lt_innerBreakpoint3 h)
      refine ((hasDerivAt_innerPiece3 m σ s b q (innerBreakpoint4 m s)).hasDerivWithinAt.congr_deriv
        (innerPiece3Deriv_at_b4_of_eq h hb34_eq)).congr_of_eventuallyEq ?_ ?_
      · have hmem : Set.Icc (innerBreakpoint2 m σ s) (innerBreakpoint4 m s) ∈
            𝓝[≤] (innerBreakpoint4 m s) :=
          inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds h23)) self_mem_nhdsWithin
        filter_upwards [hmem] with u hu
        exact closedFormInnerCost_eq_innerPiece3 h hu.1 (hb34_eq.symm ▸ hu.2)
      · exact closedFormInnerCost_eq_innerPiece3 h h23.le hb34_eq.symm.le
    · refine ((hasDerivAt_innerPiece4
          ((mean_lt_innerBreakpoint3 h).trans hb34_lt).ne').hasDerivWithinAt.congr_deriv
          (innerPiece4Deriv_at_b4 h)).congr_of_eventuallyEq ?_ ?_
      · have hmem : Set.Icc (innerBreakpoint3 m σ s) (innerBreakpoint4 m s) ∈
            𝓝[≤] (innerBreakpoint4 m s) :=
          inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds hb34_lt)) self_mem_nhdsWithin
        filter_upwards [hmem] with u hu
        exact closedFormInnerCost_eq_innerPiece4 h hu.1 hu.2
      · exact closedFormInnerCost_eq_innerPiece4 h hb34_lt.le le_rfl
  · have hrad : 0 < betaVal m σ s *
        (betaVal m σ s + (m * w1Val σ s - 2 * w2Val σ s * (T - m)) / (m * (T - m) ^ 2)) := by
      rwa [← piece5SVal_eq_radicand hm_ne hTm]
    refine (hasDerivAt_innerPiece5 hm_ne hTm hrad).hasDerivWithinAt.congr_of_eventuallyEq
      ?_ (closedFormInnerCost_eq_innerPiece5 h hb4)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hb4_lt)] with u hu
    exact closedFormInnerCost_eq_innerPiece5 h hu.le

/-- **Proposition 3.1 (`prop:parameter analysis pieces`, $t_g^* = T$ criterion)**: when
$T \ge \max_{l : x_{lg} = 1} b_{l4}$, $S_l(T) > 0$ for all active modes, and
$2b / (b + q) \le \sum_l p_l H_l(T)$ with `0 ≤ b, q` and `0 < b + q`,
$t_g^* = T$ minimizes `rhoZeroGroupCost (Set.Ici 0)` on `[0, T]`. -/
theorem prop_parameter_analysis_T {L : ℕ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hpHat : ∀ l, 0 ≤ pHat l) (hS : 0 < ∑ k : Fin L, boolIndicator (x k) * pHat k)
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {b q T : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hbq : 0 < b + q)
    (hb4 : ∀ l, x l = true → innerBreakpoint4 (m l) (s l) ≤ T)
    (hS_pos : ∀ l, x l = true → 0 < piece5SVal (m l) (σ l) (s l) T)
    (hcrit : 2 * b / (b + q) ≤
      ∑ l : Fin L, nominalGroupProb pHat x l * piece5HVal (m l) (σ l) (s l) T) :
    T ∈ Set.Icc 0 T ∧
      IsMinOn (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) (Set.Icc 0 T) T := by
  obtain ⟨l₀, hl₀⟩ := exists_true_of_sum_nominal_pos hS
  have hT0 : 0 ≤ T :=
    (hfeas l₀ hl₀).1.le.trans
      ((mean_lt_innerBreakpoint3 (hfeas l₀ hl₀)).trans_le
        (innerBreakpoint3_le_innerBreakpoint4 (hfeas l₀ hl₀))).le |>.trans (hb4 l₀ hl₀)
  refine ⟨⟨hT0, le_rfl⟩, ?_⟩
  have hterm : ∀ l : Fin L, HasDerivWithinAt
      (fun u ↦ nominalGroupProb pHat x l * closedFormInnerCost (m l) (σ l) (s l) b q u)
      (if x l then nominalGroupProb pHat x l * innerPiece5Deriv (m l) (σ l) (s l) b q T else 0)
      (Set.Iic T) T := fun l ↦ by
    cases hl : x l
    · simp only [nominalGroupProb_eq_zero_of_false pHat hl, zero_mul, Bool.false_eq_true,
        ↓reduceIte]
      exact (hasDerivAt_const T 0).hasDerivWithinAt
    · simp only [↓reduceIte]
      exact (closedFormInnerCost_hasDerivWithinAt_Iic (hfeas l hl) (hb4 l hl)
        (hS_pos l hl)).const_mul _
  have hsum : HasDerivWithinAt (rhoZeroClosedFormCost m σ s pHat x b q)
      (∑ l : Fin L,
        if x l then nominalGroupProb pHat x l * innerPiece5Deriv (m l) (σ l) (s l) b q T else 0)
      (Set.Iic T) T := by
    convert HasDerivWithinAt.fun_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin L))) ↦
      hterm l using 1
    ext u; rw [rhoZeroClosedFormCost_def]
  have hd_le : (∑ l : Fin L,
      if x l then nominalGroupProb pHat x l * innerPiece5Deriv (m l) (σ l) (s l) b q T else 0) ≤
      0 := by
    have hsplit : (∑ l : Fin L,
        if x l then nominalGroupProb pHat x l * innerPiece5Deriv (m l) (σ l) (s l) b q T else 0) =
        b - (b + q) / 2 *
          (∑ l : Fin L, nominalGroupProb pHat x l * piece5HVal (m l) (σ l) (s l) T) := by
      have hid : ∀ l : Fin L,
          (if x l then nominalGroupProb pHat x l * innerPiece5Deriv (m l) (σ l) (s l) b q T
            else 0) =
            b * nominalGroupProb pHat x l -
              ((b + q) / 2) *
                (nominalGroupProb pHat x l * piece5HVal (m l) (σ l) (s l) T) := fun l ↦ by
        cases hl : x l
        · rw [nominalGroupProb_eq_zero_of_false pHat hl]; simp
        · have hTm : T ≠ m l :=
            ((mean_lt_innerBreakpoint3 (hfeas l hl)).trans_le
              (innerBreakpoint3_le_innerBreakpoint4 (hfeas l hl)) |>.trans_le (hb4 l hl)).ne'
          simp only [↓reduceIte]
          rw [innerPiece5Deriv_eq_piece5HVal (hfeas l hl).1.ne' hTm (hS_pos l hl)]
          ring
      simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_nominalGroupProb hS, mul_one]
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left hcrit (div_nonneg hbq.le two_pos.le)
    have hcancel : (b + q) / 2 * (2 * b / (b + q)) = b := by field_simp [hbq.ne']
    linarith
  have hconv := convexOn_rhoZeroClosedFormCost_Ici hpHat hb hq hfeas
  intro t ht
  change rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q T ≤
    rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q t
  rw [rhoZeroGroupCost_Ici_eq_closedForm hfeas hb hq hT0,
    rhoZeroGroupCost_Ici_eq_closedForm hfeas hb hq ht.1]
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · exact le_rfl
  · have hslope := hconv.slope_le_of_hasDerivWithinAt_Iio ht.1 hT0 ht_lt
      (hsum.mono Iio_subset_Iic_self)
    have hslope_le : slope (rhoZeroClosedFormCost m σ s pHat x b q) t T ≤ 0 := hslope.trans hd_le
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr ht_lt), zero_mul] at hslope_le
    linarith

/-- **Erratum witness for Proposition 3.1 (`prop:parameter analysis pieces`)**: for
`(m, σ, s, b, q, T) = (9, 8, 0, 11, 10, 417/46)`, Assumption 1 holds, $0 \le T < b_4 = 27/2$,
$S(T) = (5425/81)^2 > 0$, and $2b / (b + q) = 22/21 \le 7616/6975 = H(T)$, yet
$\Pi(9) = 84 < 84 + 3/92 = \Pi(T)$, so $T$ is not a minimizer on $[0, T]$. -/
theorem prop_parameter_analysis_T_lt_b4_counterexample :
    let m : Fin 1 → ℝ := fun _ ↦ 9
    let σ : Fin 1 → ℝ := fun _ ↦ 8
    let s : Fin 1 → ℝ := fun _ ↦ 0
    let pHat : Fin 1 → ℝ := fun _ ↦ 1
    let x : Fin 1 → Bool := fun _ ↦ true
    let b : ℝ := 11
    let q : ℝ := 10
    let T : ℝ := 417 / 46
    IsAsymmetricMomentFeasible 9 8 0 ∧
      0 ≤ T ∧ T < innerBreakpoint4 9 0 ∧
      0 < piece5SVal 9 8 0 T ∧
      2 * b / (b + q) ≤ ∑ l : Fin 1, nominalGroupProb pHat x l * piece5HVal (m l) (σ l) (s l) T ∧
      (9 : ℝ) ∈ Set.Icc 0 T ∧
      rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q 9 <
        rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q T := by
  intro m σ s pHat x b q T
  have hfeas : IsAsymmetricMomentFeasible 9 8 0 := by
    rw [isAsymmetricMomentFeasible_iff]; norm_num
  have hp : nominalGroupProb pHat x 0 = 1 := by
    rw [nominalGroupProb_def]; simp [pHat, x]
  have hS_eq : piece5SVal 9 8 0 T = (5425 / 81) ^ 2 := by
    rw [piece5SVal_def, betaVal_def]; dsimp only [T]; norm_num
  have hS_pos : 0 < piece5SVal 9 8 0 T := by rw [hS_eq]; positivity
  have hr_eq : Real.sqrt (piece5SVal 9 8 0 T) = 5425 / 81 := by
    rw [hS_eq, Real.sqrt_sq (by positivity)]
  have hH_eq : piece5HVal 9 8 0 T = 7616 / 6975 := by
    rw [piece5HVal_def, hr_eq, betaVal_def]; dsimp only [T]; norm_num
  have h9_val : rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q 9 = 84 := by
    rw [rhoZeroGroupCost_Ici_eq_closedForm (fun _ _ ↦ hfeas) (by norm_num) (by norm_num)
        (by norm_num),
      rhoZeroClosedFormCost_def, Fin.sum_univ_one, hp, one_mul,
      closedFormInnerCost_eq_innerPiece3 hfeas
        (by rw [innerBreakpoint2_def]; norm_num) (by rw [innerBreakpoint3_def]; norm_num),
      innerPiece3_def]
    norm_num [b, q]
  have hT_val : rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q T = 84 + 3 / 92 := by
    rw [rhoZeroGroupCost_Ici_eq_closedForm (fun _ _ ↦ hfeas) (by norm_num) (by norm_num)
        (by norm_num [T]),
      rhoZeroClosedFormCost_def, Fin.sum_univ_one, hp, one_mul,
      closedFormInnerCost_eq_innerPiece3 hfeas
        (by rw [innerBreakpoint2_def]; norm_num [T]) (by rw [innerBreakpoint3_def]; norm_num [T]),
      innerPiece3_def]
    norm_num [b, q, T]
  refine ⟨hfeas, by norm_num [T], by rw [innerBreakpoint4_def]; norm_num [T], hS_pos, ?_,
    ⟨by norm_num, by norm_num [T]⟩, ?_⟩
  · rw [Fin.sum_univ_one, hp, one_mul]; dsimp only [m, σ, s]; rw [hH_eq]; norm_num [b, q]
  · rw [h9_val, hT_val]; norm_num

end PropParameterAnalysis

/-! ### 3. Corollary `coro:parameter` -/

section CoroParameterRegimes

/-- **Corollary 3.1 ($q = 0$)**: when the unit overtime penalty vanishes (`q = 0`), `t_g^* = 0`
minimizes `rhoZeroGroupCost (Set.Ici 0)` on `[0, T]` for all `0 ≤ b, T`. -/
theorem coro_parameter_q_eq_zero {L : ℕ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hpHat : ∀ l, 0 ≤ pHat l) (hS : 0 < ∑ k : Fin L, boolIndicator (x k) * pHat k)
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {b T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) :
    (0 : ℝ) ∈ Set.Icc 0 T ∧
      IsMinOn (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b 0) (Set.Icc 0 T) 0 := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · refine ⟨⟨le_rfl, hT⟩, fun t ht ↦ ?_⟩
    have hzero : ∀ u, rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 0 0 u = 0 := fun u ↦ by
      rw [rhoZeroGroupCost_def]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hnv : ∀ ξ, newsvendorCost 0 0 u ξ = 0 := fun ξ ↦ by
        rw [newsvendorCost_def]; ring
      rw [innerModeCost_def]
      simp_rw [hnv, integral_zero]
      by_cases hne : (modeAmbiguitySet (Set.Ici 0) (m l) (σ l) (s l)).Nonempty
      · rw [hne.image_const, csSup_singleton, mul_zero]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty, mul_zero]
    change rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 0 0 0 ≤
      rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 0 0 t
    rw [hzero 0, hzero t]
  · refine prop_parameter_analysis_zero hpHat hS hfeas hb le_rfl (by linarith) hT ?_
    rw [mul_zero, zero_div]
    refine Finset.sum_nonneg fun l _ ↦ ?_
    cases hl : x l
    · rw [nominalGroupProb_eq_zero_of_false pHat hl]; norm_num
    · have h1m : 0 ≤ 1 - s l := (sub_pos.mpr (hfeas l hl).2.2.2).le
      exact mul_nonneg (mul_nonneg (nominalGroupProb_nonneg hpHat x l) h1m) (sq_nonneg _)

/-- **Corollary 3.1 ($b \to +\infty$)**: for fixed `q ≥ 0` and active nominal weights,
`t_g^* = 0` minimizes `rhoZeroGroupCost (Set.Ici 0)` on `[0, T]` for all sufficiently large
idle-time penalties `b`. -/
theorem coro_parameter_large_b {L : ℕ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hpHat : ∀ l, 0 ≤ pHat l) (hS : 0 < ∑ k : Fin L, boolIndicator (x k) * pHat k)
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {q T : ℝ} (hq : 0 ≤ q) (hT : 0 ≤ T) :
    ∀ᶠ b in Filter.atTop,
      (0 : ℝ) ∈ Set.Icc 0 T ∧
        IsMinOn (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) (Set.Icc 0 T) 0 := by
  let C : ℝ := ∑ l : Fin L, nominalGroupProb pHat x l * (1 - s l) * (σ l / m l) ^ 2
  have hC_pos : 0 < C := by
    have hsum1 := sum_nominalGroupProb hS
    have hex : ∃ l₀ : Fin L, 0 < nominalGroupProb pHat x l₀ := by
      by_contra hall; push Not at hall
      have hle0 : ∑ l : Fin L, nominalGroupProb pHat x l ≤ 0 := Finset.sum_nonpos fun l _ ↦ hall l
      linarith
    obtain ⟨l₀, hl₀_pos⟩ := hex
    have hl₀_true : x l₀ = true := by
      by_contra hf
      have hf' : x l₀ = false := Bool.eq_false_iff.mpr hf
      rw [nominalGroupProb_eq_zero_of_false pHat hf'] at hl₀_pos
      exact lt_irrefl 0 hl₀_pos
    have hfl₀ := hfeas l₀ hl₀_true
    have hterm_pos : 0 < nominalGroupProb pHat x l₀ * (1 - s l₀) * (σ l₀ / m l₀) ^ 2 :=
      mul_pos (mul_pos hl₀_pos (sub_pos.mpr hfl₀.2.2.2))
        (sq_pos_of_pos (div_pos hfl₀.2.1 hfl₀.1))
    refine hterm_pos.trans_le (Finset.single_le_sum
      (f := fun l ↦ nominalGroupProb pHat x l * (1 - s l) * (σ l / m l) ^ 2)
      (fun l _ ↦ ?_) (Finset.mem_univ l₀))
    cases hl : x l
    · rw [nominalGroupProb_eq_zero_of_false pHat hl]; norm_num
    · exact mul_nonneg (mul_nonneg (nominalGroupProb_nonneg hpHat x l)
        (sub_pos.mpr (hfeas l hl).2.2.2).le) (sq_nonneg _)
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (2 * q / C), fun b hb ↦ ?_⟩
  have hb0 : 0 ≤ b := le_trans zero_le_one (le_trans (le_max_left 1 _) hb)
  have hbq : 0 < b + q := by linarith [le_trans (le_max_left 1 _) hb]
  have hcrit : 2 * q / (b + q) ≤ C := by
    have h1 : 2 * q / C ≤ b := le_trans (le_max_right _ _) hb
    have h2 : 2 * q ≤ b * C := (div_le_iff₀ hC_pos).mp h1
    rw [div_le_iff₀ hbq]
    nlinarith [mul_nonneg hq hC_pos.le]
  exact prop_parameter_analysis_zero hpHat hS hfeas hb0 hq hbq hT hcrit

/-- **Corollary 3.1 ($b = 0$)**: when the unit idle-time penalty vanishes (`b = 0`), `t_g^* = T`
minimizes `rhoZeroGroupCost Ξ m σ s pHat x 0 q` on `[0, T]` unconditionally for any `q ≥ 0`,
`T ≥ 0`, and `pHat ≥ 0`. -/
theorem coro_parameter_b_eq_zero {L : ℕ} {Ξ : Set ℝ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hpHat : ∀ l, 0 ≤ pHat l)
    (hU : ∀ l, x l = true → (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty)
    {q T : ℝ} (hq : 0 ≤ q) (hT : 0 ≤ T) :
    T ∈ Set.Icc 0 T ∧ IsMinOn (rhoZeroGroupCost Ξ m σ s pHat x 0 q) (Set.Icc 0 T) T := by
  refine ⟨⟨hT, le_rfl⟩, fun t ht ↦ ?_⟩
  change rhoZeroGroupCost Ξ m σ s pHat x 0 q T ≤ rhoZeroGroupCost Ξ m σ s pHat x 0 q t
  rw [rhoZeroGroupCost_def, rhoZeroGroupCost_def]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  cases hl : x l
  · rw [nominalGroupProb_eq_zero_of_false pHat hl]; norm_num
  · refine mul_le_mul_of_nonneg_left ?_ (nominalGroupProb_nonneg hpHat x l)
    rw [innerModeCost_def]
    refine csSup_le ((hU l hl).image _) fun _ ⟨μ, hμ, h_eq⟩ ↦ ?_
    rw [← h_eq, innerModeCost_def]
    have hint_le : ∫ ξ, newsvendorCost 0 q T ξ ∂μ ≤ ∫ ξ, newsvendorCost 0 q t ξ ∂μ := by
      refine integral_mono (integrable_newsvendorCost_of_mem_modeAmbiguitySet hμ 0 q T)
        (integrable_newsvendorCost_of_mem_modeAmbiguitySet hμ 0 q t) fun ξ ↦ ?_
      rw [newsvendorCost_def, newsvendorCost_def, zero_mul, zero_mul, add_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_left ht.2 ξ)) hq
    exact hint_le.trans (le_csSup (bddAbove_innerModeCost (m l) (σ l) (s l) le_rfl hq t)
      (Set.mem_image_of_mem _ hμ))

/-- **Corollary 3.1 ($q \to +\infty$, general horizon criterion)**: when `T ≥ max b_{l4}`,
`piece5SVal (m l) (σ l) (s l) T > 0` on active modes, and the weighted sum
$\sum_l p_l H_l(T) > 0$, `t_g^* = T` minimizes `rhoZeroGroupCost (Set.Ici 0)` on `[0, T]`
for all sufficiently large overtime penalties `q`. -/
theorem coro_parameter_large_q {L : ℕ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hpHat : ∀ l, 0 ≤ pHat l) (hS : 0 < ∑ k : Fin L, boolIndicator (x k) * pHat k)
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {b T : ℝ} (hb : 0 ≤ b)
    (hb4 : ∀ l, x l = true → innerBreakpoint4 (m l) (s l) ≤ T)
    (hS_pos : ∀ l, x l = true → 0 < piece5SVal (m l) (σ l) (s l) T)
    (hH_pos : 0 < ∑ l : Fin L, nominalGroupProb pHat x l * piece5HVal (m l) (σ l) (s l) T) :
    ∀ᶠ q in Filter.atTop,
      T ∈ Set.Icc 0 T ∧
        IsMinOn (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) (Set.Icc 0 T) T := by
  let H : ℝ := ∑ l : Fin L, nominalGroupProb pHat x l * piece5HVal (m l) (σ l) (s l) T
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (2 * b / H), fun q hq ↦ ?_⟩
  have hq0 : 0 ≤ q := le_trans zero_le_one (le_trans (le_max_left 1 _) hq)
  have hbq : 0 < b + q := by linarith [le_trans (le_max_left 1 _) hq]
  have hcrit : 2 * b / (b + q) ≤ H := by
    have h1 : 2 * b / H ≤ q := le_trans (le_max_right _ _) hq
    have h2 : 2 * b ≤ q * H := (div_le_iff₀ hH_pos).mp h1
    rw [div_le_iff₀ hbq]
    nlinarith [mul_nonneg hb hH_pos.le]
  exact prop_parameter_analysis_T hpHat hS hfeas hb hq0 hbq hb4 hS_pos hcrit

/-- **Corollary 3.1 ($q \to +\infty$, strict interior/pre-kink sufficient condition)**: if at
least one positively weighted active mode satisfies either $(\sigma_l^2 - m_l^2)/(\sigma_l^2 +
m_l^2) < s_l$ or $T < m_l + m_l(1+s_l)/(1-s_l)$, and all active modes have `b_{l4} ≤ T` and
`0 < piece5SVal`, then `0 < ∑ p_l H_l(T)` holds automatically, so `t_g^* = T` for all large `q`. -/
theorem coro_parameter_large_q_of_not_corner {L : ℕ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hpHat : ∀ l, 0 ≤ pHat l) (hS : 0 < ∑ k : Fin L, boolIndicator (x k) * pHat k)
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {b T : ℝ} (hb : 0 ≤ b)
    (hb4 : ∀ l, x l = true → innerBreakpoint4 (m l) (s l) ≤ T)
    (hS_pos : ∀ l, x l = true → 0 < piece5SVal (m l) (σ l) (s l) T)
    (hnot : ∃ l₀ : Fin L, x l₀ = true ∧ 0 < nominalGroupProb pHat x l₀ ∧
      (((σ l₀) ^ 2 - (m l₀) ^ 2) / ((σ l₀) ^ 2 + (m l₀) ^ 2) < s l₀ ∨
        T < m l₀ + m l₀ * (1 + s l₀) / (1 - s l₀))) :
    ∀ᶠ q in Filter.atTop,
      T ∈ Set.Icc 0 T ∧
        IsMinOn (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) (Set.Icc 0 T) T := by
  obtain ⟨l₀, hl₀, hp₀, hcase⟩ := hnot
  have hTm₀ : m l₀ < T := (mean_lt_innerBreakpoint3 (hfeas l₀ hl₀)).trans_le
    ((innerBreakpoint3_le_innerBreakpoint4 (hfeas l₀ hl₀)).trans (hb4 l₀ hl₀))
  have hH₀_pos : 0 < piece5HVal (m l₀) (σ l₀) (s l₀) T := by
    rcases hcase with hs_gt | hT_lt
    · exact (piece5HVal_pos_of_strict_feasible (hfeas l₀ hl₀) hs_gt hTm₀.ne').2
    · exact (piece5HVal_pos_of_lt_kink (hfeas l₀ hl₀) hTm₀ hT_lt).2
  have hH_sum : 0 < ∑ l : Fin L, nominalGroupProb pHat x l * piece5HVal (m l) (σ l) (s l) T := by
    refine (mul_pos hp₀ hH₀_pos).trans_le (Finset.single_le_sum
      (f := fun l ↦ nominalGroupProb pHat x l * piece5HVal (m l) (σ l) (s l) T)
      (fun l _ ↦ ?_) (Finset.mem_univ l₀))
    cases hl : x l
    · rw [nominalGroupProb_eq_zero_of_false pHat hl]; norm_num
    · have hTm : m l < T := (mean_lt_innerBreakpoint3 (hfeas l hl)).trans_le
        ((innerBreakpoint3_le_innerBreakpoint4 (hfeas l hl)).trans (hb4 l hl))
      exact mul_nonneg (nominalGroupProb_nonneg hpHat x l)
        (piece5HVal_nonneg (hfeas l hl) hTm.ne')
  exact coro_parameter_large_q hpHat hS hfeas hb hb4 hS_pos hH_sum

/-- **Erratum witness for Corollary 3.1 (`coro:parameter`, $q \to +\infty$ boundary)**: for
`(m, σ, s, b, T) = (10, 10, 0, 1, 30)`, Assumption 1 holds, $b_4 = 15 \le T$, $S(30) = 1/16 > 0$,
yet $H(30) = 0$ and for every $q \ge 0$, $\Pi(20) = 10 < 20 = \Pi(30)$, so $t_g^* = T$ fails for
arbitrarily large $q$. -/
theorem coro_parameter_large_q_boundary_counterexample :
    let m : Fin 1 → ℝ := fun _ ↦ 10
    let σ : Fin 1 → ℝ := fun _ ↦ 10
    let s : Fin 1 → ℝ := fun _ ↦ 0
    let pHat : Fin 1 → ℝ := fun _ ↦ 1
    let x : Fin 1 → Bool := fun _ ↦ true
    IsAsymmetricMomentFeasible 10 10 0 ∧
      innerBreakpoint4 10 0 ≤ 30 ∧
      0 < piece5SVal 10 10 0 30 ∧
      piece5HVal 10 10 0 30 = 0 ∧
      ∀ q : ℝ, 0 ≤ q →
        (20 : ℝ) ∈ Set.Icc 0 30 ∧
          rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 1 q 20 <
            rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 1 q 30 := by
  intro m σ s pHat x
  have hfeas : IsAsymmetricMomentFeasible 10 10 0 := by
    rw [isAsymmetricMomentFeasible_iff]; norm_num
  have hp : nominalGroupProb pHat x 0 = 1 := by
    rw [nominalGroupProb_def]; simp [pHat, x]
  have hb4_20 : innerBreakpoint4 (10 : ℝ) 0 ≤ 20 := by rw [innerBreakpoint4_def]; norm_num
  have hb4_30 : innerBreakpoint4 (10 : ℝ) 0 ≤ 30 := by rw [innerBreakpoint4_def]; norm_num
  have hS_eq : piece5SVal 10 10 0 30 = (1 / 4 : ℝ) ^ 2 := by
    rw [piece5SVal_def, betaVal_def]; norm_num
  have hS_pos : 0 < piece5SVal 10 10 0 30 := by rw [hS_eq]; positivity
  have hH_eq : piece5HVal 10 10 0 30 = 0 := by
    rw [piece5HVal_def, hS_eq, Real.sqrt_sq (by norm_num), betaVal_def]; norm_num
  refine ⟨hfeas, hb4_30, hS_pos, hH_eq, fun q hq ↦ ⟨⟨by norm_num, by norm_num⟩, ?_⟩⟩
  have hval20 : rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 1 q 20 = 10 := by
    rw [rhoZeroGroupCost_Ici_eq_closedForm (fun _ _ ↦ hfeas) zero_le_one hq (by norm_num),
      rhoZeroClosedFormCost_def, Fin.sum_univ_one, hp, one_mul,
      closedFormInnerCost_eq_innerPiece5 hfeas hb4_20, innerPiece5_def, betaVal_def, w1Val_def,
      w2Val_def]
    norm_num; ring
  have hval30 : rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 1 q 30 = 20 := by
    rw [rhoZeroGroupCost_Ici_eq_closedForm (fun _ _ ↦ hfeas) zero_le_one hq (by norm_num),
      rhoZeroClosedFormCost_def, Fin.sum_univ_one, hp, one_mul,
      closedFormInnerCost_eq_innerPiece5 hfeas hb4_30, innerPiece5_def, betaVal_def, w1Val_def,
      w2Val_def]
    have hrad : (1 - (1 - (0 : ℝ)) * 10 ^ 2 / (2 * 10 ^ 2)) *
        ((1 - (1 - 0) * 10 ^ 2 / (2 * 10 ^ 2)) +
          (10 * ((1 + 0) * 10 ^ 2 / 2) - 2 * ((1 - 0) * 10 ^ 2 / 2) * (30 - 10)) /
            (10 * (30 - 10) ^ 2)) = (1 / 4 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]; norm_num; ring
  rw [hval20, hval30]; norm_num

end CoroParameterRegimes

end Papers.arxiv_2510_10953
