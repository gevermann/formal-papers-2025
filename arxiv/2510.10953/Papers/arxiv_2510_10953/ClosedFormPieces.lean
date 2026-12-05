module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu, Xian Yu, and Yu-Li Huang, "Distributionally Robust Optimization for Chemotherapy
Scheduling under Asymmetric and Multi-Modal Uncertainty", arXiv:2510.10953 (2025),
https://arxiv.org/abs/2510.10953. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2510.10953/README.md. -/

public import Papers.arxiv_2510_10953.InnerDuality
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Closed-Form Inner Cost Breakpoints, Pieces, and Derivatives (`arXiv:2510.10953`)

Breakpoints $\tau_1,\dots,\tau_4$, five-piece closed-form function `closedFormInnerCost` for
$\Pi_l(t_g)$ on $[0, \infty)$, boundary continuity, Case 5 discriminant nonnegativity, and
piecewise derivatives for Zhu, Yu, and Huang (`arXiv:2510.10953`).

## Main declarations

- **Breakpoints & ordering**: `innerBreakpoint1`, `innerBreakpoint2`, `innerBreakpoint3`,
  `innerBreakpoint4`, `innerBreakpoint2_eq_w`, `innerBreakpoint3_eq_w`, `innerBreakpoint4_eq_w`,
  `innerBreakpoint1_pos`, `innerBreakpoint1_le_innerBreakpoint2`,
  `innerBreakpoint1_lt_innerBreakpoint2_iff`, `innerBreakpoint2_lt_mean`,
  `mean_lt_innerBreakpoint3`, `innerBreakpoint3_le_innerBreakpoint4`,
  `innerBreakpoint3_lt_innerBreakpoint4_iff`.
- **Closed-form pieces & continuity**: `innerPiece1`, `innerPiece2`, `innerPiece3`, `innerPiece4`,
  `innerPiece5`, `closedFormInnerCost`, `innerPiece1_eq_innerPiece2_at_b1`,
  `innerPiece2_eq_innerPiece3_at_b2`, `innerPiece3_eq_innerPiece4_at_b3`,
  `innerPiece4_eq_innerPiece5_at_b4`, `closedFormInnerCost_eq_innerPiece1`–`5`.
- **Discriminant & derivatives**: `w1_add_w2`, `w1_sub_w2`, `w2_mul_sum_le_m_sq_w1`, `case5Disc`,
  `case5Disc_nonneg`, `case5Disc_eq_zero_iff`, `innerPiece1Deriv`–`5Deriv`,
  `innerPiece5_radicand_pos`, `hasDerivAt_innerPiece1`–`5`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3 (`\label{thm:thm1}`, lines 524–554) and Section 3.1 (`\label{prop:parameter analysis
  pieces}`, lines 603–742): `innerBreakpoint1`–`innerBreakpoint4`, `innerPiece1`–`innerPiece5`,
  `closedFormInnerCost`, `innerPiece1Deriv`–`innerPiece5Deriv`, `hasDerivAt_innerPiece1`–`5`.
- Appendix A.3 (`\label{proof: thm1}`, lines 2921–4063): `case5Disc` and boundary continuity.

## Formalization notes

At the boundary $s = (\sigma^2 - m^2) / (\sigma^2 + m^2)$ and $t = m + m(1+s)/(1-s)$,
`case5Disc` vanishes (`case5Disc_eq_zero_iff`), producing a nondifferentiable kink inside piece 5
when $b + q > 0$ (`innerPiece5_radicand_pos` isolates the smooth locus).
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_10953

/-! ### 1. Inner Cost Breakpoints and Ordering -/

section Breakpoints

/-- First breakpoint $m / 2$ separating Cases 1a and 1b. -/
noncomputable def innerBreakpoint1 (m : ℝ) : ℝ := m / 2
/-- Definitional equation for `innerBreakpoint1`. -/
lemma innerBreakpoint1_def (m : ℝ) : innerBreakpoint1 m = m / 2 := by
  unfold innerBreakpoint1; rfl
/-- Evaluation lemma for `innerBreakpoint1`. -/
@[simp, grind =] lemma innerBreakpoint1_apply (m : ℝ) : innerBreakpoint1 m = m / 2 :=
  innerBreakpoint1_def m

/-- Second breakpoint $m - (\sigma / 2) \sqrt{(1 - s) / (1 + s)}$ separating Cases 1b and 1c. -/
noncomputable def innerBreakpoint2 (m σ s : ℝ) : ℝ :=
  m - (σ / 2) * Real.sqrt ((1 - s) / (1 + s))
/-- Definitional equation for `innerBreakpoint2`. -/
lemma innerBreakpoint2_def (m σ s : ℝ) :
    innerBreakpoint2 m σ s = m - (σ / 2) * Real.sqrt ((1 - s) / (1 + s)) := by
  unfold innerBreakpoint2; rfl
/-- Evaluation lemma for `innerBreakpoint2`. -/
@[simp, grind =] lemma innerBreakpoint2_apply (m σ s : ℝ) :
    innerBreakpoint2 m σ s = m - (σ / 2) * Real.sqrt ((1 - s) / (1 + s)) :=
  innerBreakpoint2_def m σ s

/-- Third breakpoint $m + (\sigma / 2) \sqrt{(1 + s) / (1 - s)}$ separating Cases 2a and 2b. -/
noncomputable def innerBreakpoint3 (m σ s : ℝ) : ℝ :=
  m + (σ / 2) * Real.sqrt ((1 + s) / (1 - s))
/-- Definitional equation for `innerBreakpoint3`. -/
lemma innerBreakpoint3_def (m σ s : ℝ) :
    innerBreakpoint3 m σ s = m + (σ / 2) * Real.sqrt ((1 + s) / (1 - s)) := by
  unfold innerBreakpoint3; rfl
/-- Evaluation lemma for `innerBreakpoint3`. -/
@[simp, grind =] lemma innerBreakpoint3_apply (m σ s : ℝ) :
    innerBreakpoint3 m σ s = m + (σ / 2) * Real.sqrt ((1 + s) / (1 - s)) :=
  innerBreakpoint3_def m σ s

/-- Fourth breakpoint $m + m (1 + s) / (2 (1 - s))$ separating Cases 2b and 2c. -/
noncomputable def innerBreakpoint4 (m s : ℝ) : ℝ :=
  m + m * (1 + s) / (2 * (1 - s))
/-- Definitional equation for `innerBreakpoint4`. -/
lemma innerBreakpoint4_def (m s : ℝ) :
    innerBreakpoint4 m s = m + m * (1 + s) / (2 * (1 - s)) := by
  unfold innerBreakpoint4; rfl
/-- Evaluation lemma for `innerBreakpoint4`. -/
@[simp, grind =] lemma innerBreakpoint4_apply (m s : ℝ) :
    innerBreakpoint4 m s = m + m * (1 + s) / (2 * (1 - s)) :=
  innerBreakpoint4_def m s

/-- Semivariance form $m - \frac{1}{2}\sqrt{w_2 (w_1 + w_2) / w_1}$ of `innerBreakpoint2`. -/
theorem innerBreakpoint2_eq_w (m : ℝ) {σ s : ℝ} (hσ : 0 < σ) (hs1 : -1 < s) (hs2 : s < 1) :
    innerBreakpoint2 m σ s =
      m - Real.sqrt (w2Val σ s * (w1Val σ s + w2Val σ s) / w1Val σ s) / 2 := by
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  have hquot : w2Val σ s * (w1Val σ s + w2Val σ s) / w1Val σ s =
      σ ^ 2 * ((1 - s) / (1 + s)) := by
    rw [w1Val_def, w2Val_def]; field_simp [hσ.ne', h1p.ne', h1m.ne']; ring
  rw [innerBreakpoint2_def, hquot, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]; ring

/-- Semivariance form $m + \frac{1}{2}\sqrt{w_1 (w_1 + w_2) / w_2}$ of `innerBreakpoint3`. -/
theorem innerBreakpoint3_eq_w (m : ℝ) {σ s : ℝ} (hσ : 0 < σ) (hs1 : -1 < s) (hs2 : s < 1) :
    innerBreakpoint3 m σ s =
      m + Real.sqrt (w1Val σ s * (w1Val σ s + w2Val σ s) / w2Val σ s) / 2 := by
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  have hquot : w1Val σ s * (w1Val σ s + w2Val σ s) / w2Val σ s =
      σ ^ 2 * ((1 + s) / (1 - s)) := by
    rw [w1Val_def, w2Val_def]; field_simp [hσ.ne', h1p.ne', h1m.ne']; ring
  rw [innerBreakpoint3_def, hquot, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]; ring

/-- Semivariance form $m + m w_1 / (2 w_2)$ of `innerBreakpoint4`. -/
theorem innerBreakpoint4_eq_w (m : ℝ) {σ s : ℝ} (hσ : σ ≠ 0) :
    innerBreakpoint4 m s = m + m * w1Val σ s / (2 * w2Val σ s) := by
  rw [innerBreakpoint4_def, w1Val_def, w2Val_def]; field_simp [hσ]

/-- Positivity of `innerBreakpoint1 m` when `0 < m`. -/
theorem innerBreakpoint1_pos {m : ℝ} (hm : 0 < m) : 0 < innerBreakpoint1 m := by
  rw [innerBreakpoint1_def]; linarith

private lemma sq_sub_le_m_sq_of_feasible {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) :
    (σ * Real.sqrt ((1 - s) / (1 + s))) ^ 2 ≤ m ^ 2 := by
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  have hpoly := one_sub_mul_sq_le_one_add_mul_sq h
  obtain ⟨_, _, _, hs2⟩ := h
  have h1p : 0 < 1 + s := by linarith
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) h1p.le), ← mul_div_assoc, div_le_iff₀ h1p]
  nlinarith

private lemma sq_sub_lt_m_sq_iff_of_feasible {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) :
    (σ * Real.sqrt ((1 - s) / (1 + s))) ^ 2 < m ^ 2 ↔ (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) < s := by
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  obtain ⟨hm, hσ, _, hs2⟩ := h
  have h1p : 0 < 1 + s := by linarith
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) h1p.le), ← mul_div_assoc, div_lt_iff₀ h1p,
    div_lt_iff₀ (by positivity)]
  constructor <;> intro hlt <;> nlinarith

/-- Ordering `innerBreakpoint1 m ≤ innerBreakpoint2 m σ s` under Assumption 1. -/
theorem innerBreakpoint1_le_innerBreakpoint2 {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) :
    innerBreakpoint1 m ≤ innerBreakpoint2 m σ s := by
  rw [innerBreakpoint1_def, innerBreakpoint2_def]
  have hle := le_of_sq_le_sq (sq_sub_le_m_sq_of_feasible h) h.1.le; linarith

/-- Strict inequality `innerBreakpoint1 m < innerBreakpoint2 m σ s` holds iff
$(\sigma^2 - m^2) / (\sigma^2 + m^2) < s$. -/
theorem innerBreakpoint1_lt_innerBreakpoint2_iff {m σ s : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) :
    innerBreakpoint1 m < innerBreakpoint2 m σ s ↔ (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) < s := by
  rw [innerBreakpoint1_def, innerBreakpoint2_def, ← sq_sub_lt_m_sq_iff_of_feasible h]
  have hm := h.1
  have hnn : 0 ≤ σ * Real.sqrt ((1 - s) / (1 + s)) :=
    mul_nonneg h.2.1.le (Real.sqrt_nonneg _)
  constructor
  · intro hlt; have : σ * Real.sqrt ((1 - s) / (1 + s)) < m := by linarith
    nlinarith
  · intro hlt; have : σ * Real.sqrt ((1 - s) / (1 + s)) < m := by nlinarith
    linarith

/-- Strict ordering `innerBreakpoint2 m σ s < m` under Assumption 1. -/
theorem innerBreakpoint2_lt_mean {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) :
    innerBreakpoint2 m σ s < m := by
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  obtain ⟨_, hσ, _, hs2⟩ := h
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  have hpos : 0 < (σ / 2) * Real.sqrt ((1 - s) / (1 + s)) := by positivity
  rw [innerBreakpoint2_def]; linarith

/-- Strict ordering `m < innerBreakpoint3 m σ s` under Assumption 1. -/
theorem mean_lt_innerBreakpoint3 {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) :
    m < innerBreakpoint3 m σ s := by
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  obtain ⟨_, hσ, _, hs2⟩ := h
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  have hpos : 0 < (σ / 2) * Real.sqrt ((1 + s) / (1 - s)) := by positivity
  rw [innerBreakpoint3_def]; linarith

/-- Ordering `innerBreakpoint3 m σ s ≤ innerBreakpoint4 m s` under Assumption 1. -/
theorem innerBreakpoint3_le_innerBreakpoint4 {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) :
    innerBreakpoint3 m σ s ≤ innerBreakpoint4 m s := by
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  have hpoly := one_sub_mul_sq_le_one_add_mul_sq h
  obtain ⟨hm, hσ, _, hs2⟩ := h
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  rw [innerBreakpoint3_def, innerBreakpoint4_def,
    show m * (1 + s) / (2 * (1 - s)) = m * ((1 + s) / (1 - s)) / 2 by field_simp [h1m.ne']]
  have hsq : (σ * Real.sqrt ((1 + s) / (1 - s))) ^ 2 ≤ (m * ((1 + s) / (1 - s))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg h1p.le h1m.le), mul_pow, div_pow, ← mul_div_assoc,
      ← mul_div_assoc, div_le_div_iff₀ h1m (sq_pos_of_pos h1m)]
    have hmul : (1 + s) * (1 - s) ^ 2 * σ ^ 2 ≤ (1 + s) ^ 2 * (1 - s) * m ^ 2 := by
      calc (1 + s) * (1 - s) ^ 2 * σ ^ 2 = (1 + s) * (1 - s) * ((1 - s) * σ ^ 2) := by ring
        _ ≤ (1 + s) * (1 - s) * ((1 + s) * m ^ 2) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = (1 + s) ^ 2 * (1 - s) * m ^ 2 := by ring
    linarith
  have hle := le_of_sq_le_sq hsq (by positivity); linarith

/-- Strict inequality `innerBreakpoint3 m σ s < innerBreakpoint4 m s` holds iff
$(\sigma^2 - m^2) / (\sigma^2 + m^2) < s$. -/
theorem innerBreakpoint3_lt_innerBreakpoint4_iff {m σ s : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) :
    innerBreakpoint3 m σ s < innerBreakpoint4 m s ↔ (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) < s := by
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  obtain ⟨hm, hσ, _, hs2⟩ := h
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  rw [innerBreakpoint3_def, innerBreakpoint4_def, div_lt_iff₀ (by positivity),
    show m * (1 + s) / (2 * (1 - s)) = m * ((1 + s) / (1 - s)) / 2 by field_simp [h1m.ne']]
  have hnn1 : 0 ≤ σ * Real.sqrt ((1 + s) / (1 - s)) := by positivity
  have hnn2 : 0 ≤ m * ((1 + s) / (1 - s)) := by positivity
  constructor
  · intro hlt
    have hlt' : σ * Real.sqrt ((1 + s) / (1 - s)) < m * ((1 + s) / (1 - s)) := by linarith
    have hsq : (σ * Real.sqrt ((1 + s) / (1 - s))) ^ 2 < (m * ((1 + s) / (1 - s))) ^ 2 := by
      nlinarith
    rw [mul_pow, Real.sq_sqrt (div_nonneg h1p.le h1m.le), mul_pow, div_pow, ← mul_div_assoc,
      ← mul_div_assoc, div_lt_div_iff₀ h1m (sq_pos_of_pos h1m)] at hsq
    have hfac : 0 < (1 + s) * (1 - s) * ((1 + s) * m ^ 2 - (1 - s) * σ ^ 2) := by linarith
    by_contra hle; push Not at hle
    have : (1 + s) * (1 - s) * ((1 + s) * m ^ 2 - (1 - s) * σ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  · intro hlt
    have hsq : (σ * Real.sqrt ((1 + s) / (1 - s))) ^ 2 < (m * ((1 + s) / (1 - s))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg h1p.le h1m.le), mul_pow, div_pow, ← mul_div_assoc,
        ← mul_div_assoc, div_lt_div_iff₀ h1m (sq_pos_of_pos h1m)]
      have : 0 < (1 + s) * (1 - s) * ((1 + s) * m ^ 2 - (1 - s) * σ ^ 2) :=
        mul_pos (by positivity) (by linarith)
      linarith
    have hlt' : σ * Real.sqrt ((1 + s) / (1 - s)) < m * ((1 + s) / (1 - s)) := by nlinarith
    linarith

end Breakpoints

/-! ### 2. Closed-Form Inner Cost Pieces and Boundary Continuity -/

section ClosedFormPieces

/-- First closed-form piece $f_{l1}(t)$ on $[0, b_1]$. -/
noncomputable def innerPiece1 (m σ s b q t : ℝ) : ℝ :=
  ((b + q) * (1 - s) * σ ^ 2 / (2 * m ^ 2) - q) * t + q * m
/-- Definitional equation for `innerPiece1`. -/
lemma innerPiece1_def (m σ s b q t : ℝ) :
    innerPiece1 m σ s b q t = ((b + q) * (1 - s) * σ ^ 2 / (2 * m ^ 2) - q) * t + q * m := by
  unfold innerPiece1; rfl
/-- Evaluation lemma for `innerPiece1`. -/
@[simp, grind =] lemma innerPiece1_apply (m σ s b q t : ℝ) :
    innerPiece1 m σ s b q t = ((b + q) * (1 - s) * σ ^ 2 / (2 * m ^ 2) - q) * t + q * m :=
  innerPiece1_def m σ s b q t

/-- Second closed-form piece $f_{l2}(t)$ on $[b_1, b_2]$. -/
noncomputable def innerPiece2 (m σ s b q t : ℝ) : ℝ :=
  (b + q) * (1 - s) * σ ^ 2 / (8 * (m - t)) - q * t + q * m
/-- Definitional equation for `innerPiece2`. -/
lemma innerPiece2_def (m σ s b q t : ℝ) :
    innerPiece2 m σ s b q t = (b + q) * (1 - s) * σ ^ 2 / (8 * (m - t)) - q * t + q * m := by
  unfold innerPiece2; rfl
/-- Evaluation lemma for `innerPiece2`. -/
@[simp, grind =] lemma innerPiece2_apply (m σ s b q t : ℝ) :
    innerPiece2 m σ s b q t = (b + q) * (1 - s) * σ ^ 2 / (8 * (m - t)) - q * t + q * m :=
  innerPiece2_def m σ s b q t

/-- Third closed-form piece $f_{l3}(t)$ on $[b_2, b_3]$. -/
noncomputable def innerPiece3 (m σ s b q t : ℝ) : ℝ :=
  (b + q) * σ / 2 * Real.sqrt (1 - s ^ 2) + (m - t) * ((q - b) - (q + b) * s) / 2
/-- Definitional equation for `innerPiece3`. -/
lemma innerPiece3_def (m σ s b q t : ℝ) :
    innerPiece3 m σ s b q t =
      (b + q) * σ / 2 * Real.sqrt (1 - s ^ 2) + (m - t) * ((q - b) - (q + b) * s) / 2 := by
  unfold innerPiece3; rfl
/-- Evaluation lemma for `innerPiece3`. -/
@[simp, grind =] lemma innerPiece3_apply (m σ s b q t : ℝ) :
    innerPiece3 m σ s b q t =
      (b + q) * σ / 2 * Real.sqrt (1 - s ^ 2) + (m - t) * ((q - b) - (q + b) * s) / 2 :=
  innerPiece3_def m σ s b q t

/-- Fourth closed-form piece $f_{l4}(t)$ on $[b_3, b_4]$. -/
noncomputable def innerPiece4 (m σ s b q t : ℝ) : ℝ :=
  (b + q) * (1 + s) * σ ^ 2 / (8 * (t - m)) + b * t - b * m
/-- Definitional equation for `innerPiece4`. -/
lemma innerPiece4_def (m σ s b q t : ℝ) :
    innerPiece4 m σ s b q t = (b + q) * (1 + s) * σ ^ 2 / (8 * (t - m)) + b * t - b * m := by
  unfold innerPiece4; rfl
/-- Evaluation lemma for `innerPiece4`. -/
@[simp, grind =] lemma innerPiece4_apply (m σ s b q t : ℝ) :
    innerPiece4 m σ s b q t = (b + q) * (1 + s) * σ ^ 2 / (8 * (t - m)) + b * t - b * m :=
  innerPiece4_def m σ s b q t

/-- Fifth closed-form piece $f_{l5}(t)$ on $[b_4, \infty)$. -/
noncomputable def innerPiece5 (m σ s b q t : ℝ) : ℝ :=
  b * t + q * m - (b + q) / 2 *
    (m + betaVal m σ s * t - (t - m) *
      Real.sqrt (betaVal m σ s *
        (betaVal m σ s + (m * w1Val σ s - 2 * w2Val σ s * (t - m)) / (m * (t - m) ^ 2))))
/-- Definitional equation for `innerPiece5`. -/
lemma innerPiece5_def (m σ s b q t : ℝ) :
    innerPiece5 m σ s b q t =
      b * t + q * m - (b + q) / 2 *
        (m + betaVal m σ s * t - (t - m) *
          Real.sqrt (betaVal m σ s *
            (betaVal m σ s + (m * w1Val σ s - 2 * w2Val σ s * (t - m)) / (m * (t - m) ^ 2)))) := by
  unfold innerPiece5; rfl
/-- Evaluation lemma for `innerPiece5`. -/
@[simp, grind =] lemma innerPiece5_apply (m σ s b q t : ℝ) :
    innerPiece5 m σ s b q t =
      b * t + q * m - (b + q) / 2 *
        (m + betaVal m σ s * t - (t - m) *
          Real.sqrt (betaVal m σ s *
            (betaVal m σ s + (m * w1Val σ s - 2 * w2Val σ s * (t - m)) / (m * (t - m) ^ 2)))) :=
  innerPiece5_def m σ s b q t

/-- Five-piece closed-form expression for $\Pi_l(t)$ on $[0, \infty)$. -/
noncomputable def closedFormInnerCost (m σ s b q t : ℝ) : ℝ :=
  if t ≤ innerBreakpoint1 m then innerPiece1 m σ s b q t
  else if t ≤ innerBreakpoint2 m σ s then innerPiece2 m σ s b q t
  else if t ≤ innerBreakpoint3 m σ s then innerPiece3 m σ s b q t
  else if t ≤ innerBreakpoint4 m s then innerPiece4 m σ s b q t
  else innerPiece5 m σ s b q t

/-- Definitional equation for `closedFormInnerCost`. -/
lemma closedFormInnerCost_def (m σ s b q t : ℝ) :
    closedFormInnerCost m σ s b q t =
      if t ≤ innerBreakpoint1 m then innerPiece1 m σ s b q t
      else if t ≤ innerBreakpoint2 m σ s then innerPiece2 m σ s b q t
      else if t ≤ innerBreakpoint3 m σ s then innerPiece3 m σ s b q t
      else if t ≤ innerBreakpoint4 m s then innerPiece4 m σ s b q t
      else innerPiece5 m σ s b q t := by
  unfold closedFormInnerCost; rfl

/-- Evaluation lemma for `closedFormInnerCost`. -/
@[simp, grind =] lemma closedFormInnerCost_apply (m σ s b q t : ℝ) :
    closedFormInnerCost m σ s b q t =
      if t ≤ innerBreakpoint1 m then innerPiece1 m σ s b q t
      else if t ≤ innerBreakpoint2 m σ s then innerPiece2 m σ s b q t
      else if t ≤ innerBreakpoint3 m σ s then innerPiece3 m σ s b q t
      else if t ≤ innerBreakpoint4 m s then innerPiece4 m σ s b q t
      else innerPiece5 m σ s b q t :=
  closedFormInnerCost_def m σ s b q t

/-- Boundary continuity between `innerPiece1` and `innerPiece2` at `innerBreakpoint1 m`. -/
theorem innerPiece1_eq_innerPiece2_at_b1 {m : ℝ} (hm : m ≠ 0) (σ s b q : ℝ) :
    innerPiece1 m σ s b q (innerBreakpoint1 m) = innerPiece2 m σ s b q (innerBreakpoint1 m) := by
  rw [innerPiece1_def, innerPiece2_def, innerBreakpoint1_def]; field_simp [hm]; ring

/-- Boundary continuity between `innerPiece2` and `innerPiece3` at `innerBreakpoint2 m σ s`. -/
theorem innerPiece2_eq_innerPiece3_at_b2 {m σ s : ℝ} (hσ : 0 < σ) (hs1 : -1 < s) (hs2 : s < 1)
    (b q : ℝ) :
    innerPiece2 m σ s b q (innerBreakpoint2 m σ s) =
      innerPiece3 m σ s b q (innerBreakpoint2 m σ s) := by
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  let r : ℝ := Real.sqrt ((1 - s) / (1 + s))
  have hr_pos : 0 < r := Real.sqrt_pos_of_pos (div_pos h1m h1p)
  have hr_sq : r ^ 2 = (1 - s) / (1 + s) := Real.sq_sqrt (div_nonneg h1m.le h1p.le)
  have hsqrt : Real.sqrt (1 - s ^ 2) = (1 + s) * r := by
    rw [show 1 - s ^ 2 = (1 + s) ^ 2 * ((1 - s) / (1 + s)) by field_simp [h1p.ne']; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1p.le]
  rw [innerPiece2_def, innerPiece3_def, innerBreakpoint2_def]
  change (b + q) * (1 - s) * σ ^ 2 / (8 * (m - (m - (σ / 2) * r))) -
      q * (m - (σ / 2) * r) + q * m =
    (b + q) * σ / 2 * Real.sqrt (1 - s ^ 2) +
      (m - (m - (σ / 2) * r)) * ((q - b) - (q + b) * s) / 2
  rw [hsqrt, show 1 - s = (1 + s) * r ^ 2 by rw [hr_sq]; field_simp [h1p.ne']]
  field_simp [hσ.ne', hr_pos.ne', h1p.ne']; ring

/-- Boundary continuity between `innerPiece3` and `innerPiece4` at `innerBreakpoint3 m σ s`. -/
theorem innerPiece3_eq_innerPiece4_at_b3 {m σ s : ℝ} (hσ : 0 < σ) (hs1 : -1 < s) (hs2 : s < 1)
    (b q : ℝ) :
    innerPiece3 m σ s b q (innerBreakpoint3 m σ s) =
      innerPiece4 m σ s b q (innerBreakpoint3 m σ s) := by
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  let r : ℝ := Real.sqrt ((1 + s) / (1 - s))
  have hr_pos : 0 < r := Real.sqrt_pos_of_pos (div_pos h1p h1m)
  have hr_sq : r ^ 2 = (1 + s) / (1 - s) := Real.sq_sqrt (div_nonneg h1p.le h1m.le)
  have hsqrt : Real.sqrt (1 - s ^ 2) = (1 - s) * r := by
    rw [show 1 - s ^ 2 = (1 - s) ^ 2 * ((1 + s) / (1 - s)) by field_simp [h1m.ne']; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1m.le]
  rw [innerPiece3_def, innerPiece4_def, innerBreakpoint3_def]
  change (b + q) * σ / 2 * Real.sqrt (1 - s ^ 2) +
      (m - (m + (σ / 2) * r)) * ((q - b) - (q + b) * s) / 2 =
    (b + q) * (1 + s) * σ ^ 2 / (8 * ((m + (σ / 2) * r) - m)) +
      b * (m + (σ / 2) * r) - b * m
  rw [hsqrt, show 1 + s = (1 - s) * r ^ 2 by rw [hr_sq]; field_simp [h1m.ne']]
  field_simp [hσ.ne', hr_pos.ne', h1m.ne']; ring

/-- Boundary continuity between `innerPiece4` and `innerPiece5` at `innerBreakpoint4 m s`. -/
theorem innerPiece4_eq_innerPiece5_at_b4 {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s)
    (b q : ℝ) :
    innerPiece4 m σ s b q (innerBreakpoint4 m s) =
      innerPiece5 m σ s b q (innerBreakpoint4 m s) := by
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  have hβ_pos := betaVal_pos h
  obtain ⟨hm, _, _, hs2⟩ := h
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  have hsub : innerBreakpoint4 m s - m = m * (1 + s) / (2 * (1 - s)) := by
    rw [innerBreakpoint4_def]; ring
  have hzero : m * w1Val σ s - 2 * w2Val σ s * (innerBreakpoint4 m s - m) = 0 := by
    rw [hsub, w1Val_def, w2Val_def]; field_simp [h1m.ne']; ring
  have hp4 : innerPiece4 m σ s b q (innerBreakpoint4 m s) =
      b * (innerBreakpoint4 m s - m) +
        (b + q) * (1 + s) * σ ^ 2 / (8 * (innerBreakpoint4 m s - m)) := by
    rw [innerPiece4_def]; ring
  have hp5 : innerPiece5 m σ s b q (innerBreakpoint4 m s) =
      b * (innerBreakpoint4 m s - m) + (b + q) * (1 - s) * σ ^ 2 / (4 * m) := by
    rw [innerPiece5_def, hzero, zero_div, add_zero, ← sq, Real.sqrt_sq hβ_pos.le, betaVal_def]
    have hlin : m + (1 - (1 - s) * σ ^ 2 / (2 * m ^ 2)) * innerBreakpoint4 m s -
        (innerBreakpoint4 m s - m) * (1 - (1 - s) * σ ^ 2 / (2 * m ^ 2)) =
        2 * m - (1 - s) * σ ^ 2 / (2 * m) := by field_simp [hm.ne']; ring
    rw [hlin]; field_simp [hm.ne']; ring
  rw [hp4, hp5, hsub]; field_simp [hm.ne', h1p.ne', h1m.ne']; ring

/-- Reduction of `closedFormInnerCost` on `(-∞, innerBreakpoint1 m]`. -/
theorem closedFormInnerCost_eq_innerPiece1 {m σ s b q t : ℝ} (ht : t ≤ innerBreakpoint1 m) :
    closedFormInnerCost m σ s b q t = innerPiece1 m σ s b q t := by
  rw [closedFormInnerCost_def]; split_ifs; rfl

/-- Reduction of `closedFormInnerCost` on `[innerBreakpoint1 m, innerBreakpoint2 m σ s]`. -/
theorem closedFormInnerCost_eq_innerPiece2 {m σ s b q t : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (ht1 : innerBreakpoint1 m ≤ t)
    (ht2 : t ≤ innerBreakpoint2 m σ s) :
    closedFormInnerCost m σ s b q t = innerPiece2 m σ s b q t := by
  rw [closedFormInnerCost_def]
  split_ifs with h1
  · have heq : t = innerBreakpoint1 m := le_antisymm h1 ht1
    subst heq; exact innerPiece1_eq_innerPiece2_at_b1 h.1.ne' σ s b q
  · rfl

/-- Reduction of `closedFormInnerCost` on `[innerBreakpoint2 m σ s, innerBreakpoint3 m σ s]`. -/
theorem closedFormInnerCost_eq_innerPiece3 {m σ s b q t : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (ht1 : innerBreakpoint2 m σ s ≤ t)
    (ht2 : t ≤ innerBreakpoint3 m σ s) :
    closedFormInnerCost m σ s b q t = innerPiece3 m σ s b q t := by
  have hb12 := innerBreakpoint1_le_innerBreakpoint2 h
  rw [closedFormInnerCost_def]
  split_ifs with h1 h2
  · have hb2_eq : innerBreakpoint2 m σ s = innerBreakpoint1 m := le_antisymm (ht1.trans h1) hb12
    have ht_eq : t = innerBreakpoint2 m σ s := le_antisymm (h1.trans hb2_eq.symm.le) ht1
    subst ht_eq
    have hp23 := innerPiece2_eq_innerPiece3_at_b2 (m := m) h.2.1
      (neg_one_lt_of_isAsymmetricMomentFeasible h) h.2.2.2 b q
    rw [hb2_eq] at hp23 ⊢
    exact (innerPiece1_eq_innerPiece2_at_b1 h.1.ne' σ s b q).trans hp23
  · have ht_eq : t = innerBreakpoint2 m σ s := le_antisymm h2 ht1
    subst ht_eq
    exact innerPiece2_eq_innerPiece3_at_b2 (m := m) h.2.1
      (neg_one_lt_of_isAsymmetricMomentFeasible h) h.2.2.2 b q
  · rfl

/-- Reduction of `closedFormInnerCost` on `[innerBreakpoint3 m σ s, innerBreakpoint4 m s]`. -/
theorem closedFormInnerCost_eq_innerPiece4 {m σ s b q t : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (ht1 : innerBreakpoint3 m σ s ≤ t)
    (ht2 : t ≤ innerBreakpoint4 m s) :
    closedFormInnerCost m σ s b q t = innerPiece4 m σ s b q t := by
  have hb12 := innerBreakpoint1_le_innerBreakpoint2 h
  have hb23 : innerBreakpoint2 m σ s < innerBreakpoint3 m σ s :=
    (innerBreakpoint2_lt_mean h).trans (mean_lt_innerBreakpoint3 h)
  rw [closedFormInnerCost_def]
  split_ifs with h1 h2 h3
  · exfalso; linarith
  · exfalso; linarith
  · have ht_eq : t = innerBreakpoint3 m σ s := le_antisymm h3 ht1
    subst ht_eq
    exact innerPiece3_eq_innerPiece4_at_b3 (m := m) h.2.1
      (neg_one_lt_of_isAsymmetricMomentFeasible h) h.2.2.2 b q
  · rfl

/-- Reduction of `closedFormInnerCost` on `[innerBreakpoint4 m s, ∞)`. -/
theorem closedFormInnerCost_eq_innerPiece5 {m σ s b q t : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (ht : innerBreakpoint4 m s ≤ t) :
    closedFormInnerCost m σ s b q t = innerPiece5 m σ s b q t := by
  have hb12 := innerBreakpoint1_le_innerBreakpoint2 h
  have hb23 : innerBreakpoint2 m σ s < innerBreakpoint3 m σ s :=
    (innerBreakpoint2_lt_mean h).trans (mean_lt_innerBreakpoint3 h)
  have hb34 := innerBreakpoint3_le_innerBreakpoint4 h
  rw [closedFormInnerCost_def]
  split_ifs with h1 h2 h3 h4
  · exfalso; linarith
  · exfalso; linarith
  · have hb4_eq : innerBreakpoint4 m s = innerBreakpoint3 m σ s := le_antisymm (ht.trans h3) hb34
    have ht_eq : t = innerBreakpoint4 m s := le_antisymm (h3.trans hb4_eq.symm.le) ht
    subst ht_eq
    have hp34 := innerPiece3_eq_innerPiece4_at_b3 (m := m) h.2.1
      (neg_one_lt_of_isAsymmetricMomentFeasible h) h.2.2.2 b q
    rw [← hb4_eq] at hp34
    exact hp34.trans (innerPiece4_eq_innerPiece5_at_b4 h b q)
  · have ht_eq : t = innerBreakpoint4 m s := le_antisymm h4 ht
    subst ht_eq
    exact innerPiece4_eq_innerPiece5_at_b4 h b q
  · rfl

end ClosedFormPieces

/-! ### 3. Semivariance Identities and Case 5 Discriminant -/

section SemivarianceAndDiscriminant

/-- Sum identity $w_1 + w_2 = \sigma^2$. -/
theorem w1_add_w2 (σ s : ℝ) : w1Val σ s + w2Val σ s = σ ^ 2 := by
  rw [w1Val_def, w2Val_def]; ring

/-- Difference identity $w_1 - w_2 = s \sigma^2$. -/
theorem w1_sub_w2 (σ s : ℝ) : w1Val σ s - w2Val σ s = s * σ ^ 2 := by
  rw [w1Val_def, w2Val_def]; ring

/-- Moment feasibility inequality $w_2 (w_1 + w_2) \le m^2 w_1$ under Assumption 1. -/
theorem w2_mul_sum_le_m_sq_w1 {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) :
    w2Val σ s * (w1Val σ s + w2Val σ s) ≤ m ^ 2 * w1Val σ s := by
  have hpoly := one_sub_mul_sq_le_one_add_mul_sq h
  rw [w1Val_def, w2Val_def]; have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ; nlinarith

/-- Discriminant $\beta (t - m)^2 + w_1 - 2 (t - m) w_2 / m$ appearing inside `innerPiece5`. -/
noncomputable def case5Disc (m σ s t : ℝ) : ℝ :=
  betaVal m σ s * (t - m) ^ 2 + w1Val σ s - 2 * (t - m) * w2Val σ s / m

/-- Definitional equation for `case5Disc`. -/
lemma case5Disc_def (m σ s t : ℝ) :
    case5Disc m σ s t = betaVal m σ s * (t - m) ^ 2 + w1Val σ s -
      2 * (t - m) * w2Val σ s / m := by
  unfold case5Disc; rfl

/-- Evaluation lemma for `case5Disc`. -/
@[simp, grind =] lemma case5Disc_apply (m σ s t : ℝ) :
    case5Disc m σ s t = betaVal m σ s * (t - m) ^ 2 + w1Val σ s -
      2 * (t - m) * w2Val σ s / m :=
  case5Disc_def m σ s t

/-- Sum-of-squares decomposition of `betaVal m σ s * case5Disc m σ s t`. -/
theorem beta_mul_case5Disc_eq {m σ s t : ℝ} (hm : m ≠ 0) :
    betaVal m σ s * case5Disc m σ s t =
      (betaVal m σ s * (t - m) - w2Val σ s / m) ^ 2 +
        (m ^ 2 * w1Val σ s - w2Val σ s * (w1Val σ s + w2Val σ s)) / m ^ 2 := by
  rw [case5Disc_def, betaVal_eq_one_sub_w2Val_div]; field_simp [hm]; ring

/-- Nonnegativity of `case5Disc m σ s t` under Assumption 1. -/
theorem case5Disc_nonneg {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) (t : ℝ) :
    0 ≤ case5Disc m σ s t := by
  have hβ := betaVal_pos h
  have hmom := w2_mul_sum_le_m_sq_w1 h
  have hprod : 0 ≤ betaVal m σ s * case5Disc m σ s t := by
    rw [beta_mul_case5Disc_eq h.1.ne']
    exact add_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr hmom) (sq_nonneg m))
  exact nonneg_of_mul_nonneg_right hprod hβ

/-- Characterization of the boundary singularity `case5Disc m σ s t = 0`. -/
theorem case5Disc_eq_zero_iff {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) (t : ℝ) :
    case5Disc m σ s t = 0 ↔
      s = (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) ∧ t = m + m * (1 + s) / (1 - s) := by
  have hβ := betaVal_pos h
  have hmom := w2_mul_sum_le_m_sq_w1 h
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  obtain ⟨hm, hσ, _, hs2⟩ := h
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  have hden : σ ^ 2 + m ^ 2 ≠ 0 := (add_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hm)).ne'
  rw [← mul_eq_zero_iff_left hβ.ne', beta_mul_case5Disc_eq hm.ne',
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr hmom) (sq_nonneg m)),
    sq_eq_zero_iff, div_eq_zero_iff]
  simp only [pow_eq_zero_iff two_ne_zero, hm.ne', or_false, sub_eq_zero]
  constructor
  · rintro ⟨hlin, hsq⟩
    have hs_eq : s = (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) := by
      rw [w1Val_def, w2Val_def] at hsq; rw [eq_div_iff hden]; nlinarith [sq_pos_of_pos hσ]
    have hsub : (1 - s) * σ ^ 2 = (1 + s) * m ^ 2 := by
      linarith [(div_eq_iff hden).mp hs_eq.symm]
    have ht_eq : t = m + m * (1 + s) / (1 - s) := by
      rw [betaVal_def, w2Val_def] at hlin
      have hlin2 : (2 * m ^ 2 - (1 - s) * σ ^ 2) * (t - m) - m * (1 - s) * σ ^ 2 = 0 := by
        calc (2 * m ^ 2 - (1 - s) * σ ^ 2) * (t - m) - m * (1 - s) * σ ^ 2
            = 2 * m ^ 2 * ((1 - (1 - s) * σ ^ 2 / (2 * m ^ 2)) * (t - m) -
                (1 - s) * σ ^ 2 / 2 / m) := by field_simp [hm.ne']
          _ = 0 := by rw [hlin, sub_self, mul_zero]
      rw [hsub] at hlin2
      have ht_sub : t - m = m * (1 + s) / (1 - s) := by
        rw [eq_div_iff h1m.ne']; nlinarith [sq_pos_of_pos hm]
      linarith
    exact ⟨hs_eq, ht_eq⟩
  · rintro ⟨hs_eq, ht_eq⟩
    have hsub : (1 - s) * σ ^ 2 = (1 + s) * m ^ 2 := by
      linarith [(div_eq_iff hden).mp hs_eq.symm]
    refine ⟨?_, ?_⟩
    · rw [betaVal_def, w2Val_def, ht_eq,
        show m + m * (1 + s) / (1 - s) - m = m * (1 + s) / (1 - s) by ring]
      field_simp [hm.ne', h1m.ne']; nlinarith [sq_pos_of_pos hm]
    · rw [w1Val_def, w2Val_def]; nlinarith [sq_pos_of_pos hσ]

end SemivarianceAndDiscriminant

/-! ### 4. Piece Derivatives -/

section PieceDerivatives

private lemma hasDerivAt_add' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t + g t) (f' + g') x := HasDerivAt.add hf hg

private lemma hasDerivAt_sub' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t - g t) (f' - g') x := HasDerivAt.sub hf hg

private lemma hasDerivAt_add_const' {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (c : ℝ) :
    HasDerivAt (fun t ↦ f t + c) f' x := hf.add_const c

private lemma hasDerivAt_sub_const' {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (c : ℝ) :
    HasDerivAt (fun t ↦ f t - c) f' x := hf.sub_const c

/-- Derivative of `innerPiece1` with respect to `t`. -/
noncomputable def innerPiece1Deriv (m σ s b q : ℝ) : ℝ :=
  (b + q) * (1 - s) * σ ^ 2 / (2 * m ^ 2) - q
/-- Definitional equation for `innerPiece1Deriv`. -/
lemma innerPiece1Deriv_def (m σ s b q : ℝ) :
    innerPiece1Deriv m σ s b q = (b + q) * (1 - s) * σ ^ 2 / (2 * m ^ 2) - q := by
  unfold innerPiece1Deriv; rfl
/-- Evaluation lemma for `innerPiece1Deriv`. -/
@[simp, grind =] lemma innerPiece1Deriv_apply (m σ s b q : ℝ) :
    innerPiece1Deriv m σ s b q = (b + q) * (1 - s) * σ ^ 2 / (2 * m ^ 2) - q :=
  innerPiece1Deriv_def m σ s b q

/-- Differentiability of `innerPiece1 m σ s b q` at every `t : ℝ`. -/
theorem hasDerivAt_innerPiece1 (m σ s b q t : ℝ) :
    HasDerivAt (innerPiece1 m σ s b q) (innerPiece1Deriv m σ s b q) t := by
  have h : HasDerivAt (fun x ↦ x * ((b + q) * (1 - s) * σ ^ 2 / (2 * m ^ 2) - q) + q * m)
      (1 * ((b + q) * (1 - s) * σ ^ 2 / (2 * m ^ 2) - q)) t :=
    hasDerivAt_add_const'
      ((hasDerivAt_id' t).mul_const ((b + q) * (1 - s) * σ ^ 2 / (2 * m ^ 2) - q)) (q * m)
  convert h using 1
  · ext x; rw [innerPiece1_def]; ring
  · rw [innerPiece1Deriv_def]; ring

/-- Derivative of `innerPiece2` with respect to `t` (for `t ≠ m`). -/
noncomputable def innerPiece2Deriv (m σ s b q t : ℝ) : ℝ :=
  (b + q) * (1 - s) * σ ^ 2 / (8 * (m - t) ^ 2) - q
/-- Definitional equation for `innerPiece2Deriv`. -/
lemma innerPiece2Deriv_def (m σ s b q t : ℝ) :
    innerPiece2Deriv m σ s b q t = (b + q) * (1 - s) * σ ^ 2 / (8 * (m - t) ^ 2) - q := by
  unfold innerPiece2Deriv; rfl
/-- Evaluation lemma for `innerPiece2Deriv`. -/
@[simp, grind =] lemma innerPiece2Deriv_apply (m σ s b q t : ℝ) :
    innerPiece2Deriv m σ s b q t = (b + q) * (1 - s) * σ ^ 2 / (8 * (m - t) ^ 2) - q :=
  innerPiece2Deriv_def m σ s b q t

/-- Differentiability of `innerPiece2 m σ s b q` for `t ≠ m`. -/
theorem hasDerivAt_innerPiece2 {m σ s b q t : ℝ} (ht : t ≠ m) :
    HasDerivAt (innerPiece2 m σ s b q) (innerPiece2Deriv m σ s b q t) t := by
  have hmt : m - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hmt' : t * (-1) + m ≠ 0 := by intro h0; apply ht; linarith
  have hsub : HasDerivAt (fun x ↦ x * (-1) + m) (1 * (-1)) t :=
    hasDerivAt_add_const' ((hasDerivAt_id' t).mul_const (-1 : ℝ)) m
  have h1 : HasDerivAt (fun x ↦ 8 * (x * (-1) + m)) (8 * (1 * (-1))) t :=
    HasDerivAt.const_mul (8 : ℝ) hsub
  have h2 : HasDerivAt (fun x ↦ (8 * (x * (-1) + m))⁻¹)
      (-(8 * (1 * (-1))) / (8 * (t * (-1) + m)) ^ 2) t :=
    h1.inv (mul_ne_zero (by norm_num) hmt')
  have h3 : HasDerivAt
      (fun x ↦ (b + q) * (1 - s) * σ ^ 2 * (8 * (x * (-1) + m))⁻¹ - x * q + q * m)
      (((b + q) * (1 - s) * σ ^ 2) * (-(8 * (1 * (-1))) / (8 * (t * (-1) + m)) ^ 2) - 1 * q) t :=
    hasDerivAt_add_const'
      (hasDerivAt_sub' (HasDerivAt.const_mul ((b + q) * (1 - s) * σ ^ 2) h2)
        ((hasDerivAt_id' t).mul_const q)) (q * m)
  convert h3 using 1
  · ext x; rw [innerPiece2_def, div_eq_mul_inv]; ring
  · rw [innerPiece2Deriv_def, show t * (-1) + m = m - t by ring]
    field_simp [hmt]

/-- Derivative of `innerPiece3` with respect to `t`. -/
noncomputable def innerPiece3Deriv (s b q : ℝ) : ℝ :=
  -(((q - b) - (q + b) * s) / 2)
/-- Definitional equation for `innerPiece3Deriv`. -/
lemma innerPiece3Deriv_def (s b q : ℝ) :
    innerPiece3Deriv s b q = -(((q - b) - (q + b) * s) / 2) := by
  unfold innerPiece3Deriv; rfl
/-- Evaluation lemma for `innerPiece3Deriv`. -/
@[simp, grind =] lemma innerPiece3Deriv_apply (s b q : ℝ) :
    innerPiece3Deriv s b q = -(((q - b) - (q + b) * s) / 2) :=
  innerPiece3Deriv_def s b q

/-- Differentiability of `innerPiece3 m σ s b q` at every `t : ℝ`. -/
theorem hasDerivAt_innerPiece3 (m σ s b q t : ℝ) :
    HasDerivAt (innerPiece3 m σ s b q) (innerPiece3Deriv s b q) t := by
  have hsub : HasDerivAt (fun x ↦ x * (-1) + m) (1 * (-1)) t :=
    hasDerivAt_add_const' ((hasDerivAt_id' t).mul_const (-1 : ℝ)) m
  have h1 : HasDerivAt (fun x ↦ (x * (-1) + m) * ((q - b) - (q + b) * s) / 2 +
      (b + q) * σ / 2 * Real.sqrt (1 - s ^ 2))
      ((1 * (-1)) * ((q - b) - (q + b) * s) / 2) t :=
    hasDerivAt_add_const' ((hsub.mul_const ((q - b) - (q + b) * s)).div_const (2 : ℝ))
      ((b + q) * σ / 2 * Real.sqrt (1 - s ^ 2))
  convert h1 using 1
  · ext x; rw [innerPiece3_def]; ring
  · rw [innerPiece3Deriv_def]; ring

/-- Derivative of `innerPiece4` with respect to `t` (for `t ≠ m`). -/
noncomputable def innerPiece4Deriv (m σ s b q t : ℝ) : ℝ :=
  b - (b + q) * (1 + s) * σ ^ 2 / (8 * (t - m) ^ 2)
/-- Definitional equation for `innerPiece4Deriv`. -/
lemma innerPiece4Deriv_def (m σ s b q t : ℝ) :
    innerPiece4Deriv m σ s b q t = b - (b + q) * (1 + s) * σ ^ 2 / (8 * (t - m) ^ 2) := by
  unfold innerPiece4Deriv; rfl
/-- Evaluation lemma for `innerPiece4Deriv`. -/
@[simp, grind =] lemma innerPiece4Deriv_apply (m σ s b q t : ℝ) :
    innerPiece4Deriv m σ s b q t = b - (b + q) * (1 + s) * σ ^ 2 / (8 * (t - m) ^ 2) :=
  innerPiece4Deriv_def m σ s b q t

/-- Differentiability of `innerPiece4 m σ s b q` for `t ≠ m`. -/
theorem hasDerivAt_innerPiece4 {m σ s b q t : ℝ} (ht : t ≠ m) :
    HasDerivAt (innerPiece4 m σ s b q) (innerPiece4Deriv m σ s b q t) t := by
  have htm : t - m ≠ 0 := sub_ne_zero.mpr ht
  have hsub : HasDerivAt (fun x ↦ x - m) 1 t := hasDerivAt_sub_const' (hasDerivAt_id' t) m
  have h1 : HasDerivAt (fun x ↦ 8 * (x - m)) (8 * 1) t :=
    HasDerivAt.const_mul (8 : ℝ) hsub
  have h2 : HasDerivAt (fun x ↦ (8 * (x - m))⁻¹) (-(8 * 1) / (8 * (t - m)) ^ 2) t :=
    h1.inv (mul_ne_zero (by norm_num) htm)
  have h3 : HasDerivAt (fun x ↦ (b + q) * (1 + s) * σ ^ 2 * (8 * (x - m))⁻¹ + x * b - b * m)
      (((b + q) * (1 + s) * σ ^ 2) * (-(8 * 1) / (8 * (t - m)) ^ 2) + 1 * b) t :=
    hasDerivAt_sub_const'
      (hasDerivAt_add' (HasDerivAt.const_mul ((b + q) * (1 + s) * σ ^ 2) h2)
        ((hasDerivAt_id' t).mul_const b)) (b * m)
  convert h3 using 1
  · ext x; rw [innerPiece4_def, div_eq_mul_inv]; ring
  · rw [innerPiece4Deriv_def]; field_simp [htm]; ring

/-- Derivative of `innerPiece5` with respect to `t` (for `t ≠ m` and positive radicand). -/
noncomputable def innerPiece5Deriv (m σ s b q t : ℝ) : ℝ :=
  b - (b + q) / 2 *
    (betaVal m σ s -
      betaVal m σ s * (betaVal m σ s * (t - m) - w2Val σ s / m) /
        ((t - m) * Real.sqrt (betaVal m σ s *
          (betaVal m σ s + (m * w1Val σ s - 2 * w2Val σ s * (t - m)) / (m * (t - m) ^ 2)))))

/-- Definitional equation for `innerPiece5Deriv`. -/
lemma innerPiece5Deriv_def (m σ s b q t : ℝ) :
    innerPiece5Deriv m σ s b q t =
      b - (b + q) / 2 *
        (betaVal m σ s -
          betaVal m σ s * (betaVal m σ s * (t - m) - w2Val σ s / m) /
            ((t - m) * Real.sqrt (betaVal m σ s *
              (betaVal m σ s + (m * w1Val σ s - 2 * w2Val σ s * (t - m)) /
                (m * (t - m) ^ 2))))) := by
  unfold innerPiece5Deriv; rfl

/-- Evaluation lemma for `innerPiece5Deriv`. -/
@[simp, grind =] lemma innerPiece5Deriv_apply (m σ s b q t : ℝ) :
    innerPiece5Deriv m σ s b q t =
      b - (b + q) / 2 *
        (betaVal m σ s -
          betaVal m σ s * (betaVal m σ s * (t - m) - w2Val σ s / m) /
            ((t - m) * Real.sqrt (betaVal m σ s *
              (betaVal m σ s + (m * w1Val σ s - 2 * w2Val σ s * (t - m)) /
                (m * (t - m) ^ 2))))) :=
  innerPiece5Deriv_def m σ s b q t

/-- Strict positivity of the radicand in `innerPiece5` whenever `t ≠ m` and `(s, t)` is not the
boundary singularity. -/
theorem innerPiece5_radicand_pos {m σ s t : ℝ} (h : IsAsymmetricMomentFeasible m σ s)
    (ht : t ≠ m)
    (hne : ¬(s = (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) ∧ t = m + m * (1 + s) / (1 - s))) :
    0 < betaVal m σ s *
      (betaVal m σ s + (m * w1Val σ s - 2 * w2Val σ s * (t - m)) / (m * (t - m) ^ 2)) := by
  have htm : t - m ≠ 0 := sub_ne_zero.mpr ht
  have hβ := betaVal_pos h
  have hdisc_pos : 0 < case5Disc m σ s t :=
    lt_of_le_of_ne (case5Disc_nonneg h t) fun h0 ↦
      hne ((case5Disc_eq_zero_iff h t).mp h0.symm)
  have hrew : betaVal m σ s *
      (betaVal m σ s + (m * w1Val σ s - 2 * w2Val σ s * (t - m)) / (m * (t - m) ^ 2)) =
      betaVal m σ s * case5Disc m σ s t / (t - m) ^ 2 := by
    rw [case5Disc_def]; field_simp [h.1.ne', htm]; ring
  rw [hrew]; exact div_pos (mul_pos hβ hdisc_pos) (sq_pos_of_ne_zero htm)

/-- Differentiability of `innerPiece5 m σ s b q` for `m ≠ 0`, `t ≠ m`, and strictly positive
radicand. -/
theorem hasDerivAt_innerPiece5 {m σ s b q t : ℝ} (hm : m ≠ 0) (ht : t ≠ m)
    (hrad : 0 < betaVal m σ s *
      (betaVal m σ s + (m * w1Val σ s - 2 * w2Val σ s * (t - m)) / (m * (t - m) ^ 2))) :
    HasDerivAt (innerPiece5 m σ s b q) (innerPiece5Deriv m σ s b q t) t := by
  have htm : t - m ≠ 0 := sub_ne_zero.mpr ht
  let β := betaVal m σ s; let w1 := w1Val σ s; let w2 := w2Val σ s
  let R : ℝ → ℝ := fun x ↦ β * (β + (m * w1 - 2 * w2 * (x - m)) / (m * (x - m) ^ 2))
  have hR_eq : ∀ x : ℝ, x ≠ m →
      R x = β * w1 * ((x - m) ^ 2)⁻¹ - (2 * β * w2 / m) * (x - m)⁻¹ + β ^ 2 := fun x hx ↦ by
    have hxm : x - m ≠ 0 := sub_ne_zero.mpr hx
    dsimp only [R]; field_simp [hm, hxm]; ring
  have h1 : HasDerivAt (fun x ↦ x - m) 1 t := hasDerivAt_sub_const' (hasDerivAt_id' t) m
  have h2 : HasDerivAt (fun x ↦ ((x - m) ^ 2)⁻¹)
      (-(2 * (t - m) ^ 1 * 1) / ((t - m) ^ 2) ^ 2) t :=
    (h1.pow 2).inv (pow_ne_zero 2 htm)
  have h3 : HasDerivAt (fun x ↦ (x - m)⁻¹) (-1 / (t - m) ^ 2) t := h1.inv htm
  let R' : ℝ := (β * w1) * (-(2 * (t - m) ^ 1 * 1) / ((t - m) ^ 2) ^ 2) -
    (2 * β * w2 / m) * (-1 / (t - m) ^ 2)
  have hR_deriv : HasDerivAt R R' t := by
    have haux : HasDerivAt
        (fun x ↦ β * w1 * ((x - m) ^ 2)⁻¹ - (2 * β * w2 / m) * (x - m)⁻¹ + β ^ 2) R' t :=
      hasDerivAt_add_const'
        (hasDerivAt_sub' (HasDerivAt.const_mul (β * w1) h2)
          (HasDerivAt.const_mul (2 * β * w2 / m) h3)) (β ^ 2)
    refine haux.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds ht] with x hx
    exact hR_eq x hx
  have hsqrt_deriv : HasDerivAt (fun x ↦ Real.sqrt (R x)) (R' / (2 * Real.sqrt (R t))) t :=
    hR_deriv.sqrt hrad.ne'
  have hprod_deriv : HasDerivAt (fun x ↦ (x - m) * Real.sqrt (R x))
      (1 * Real.sqrt (R t) + (t - m) * (R' / (2 * Real.sqrt (R t)))) t :=
    h1.mul hsqrt_deriv
  have hmid : HasDerivAt (fun x ↦ x * β + m) (1 * β) t :=
    hasDerivAt_add_const' ((hasDerivAt_id' t).mul_const β) m
  have hlin_deriv : HasDerivAt (fun x ↦ x * b + q * m - (b + q) / 2 *
      (x * β + m - (x - m) * Real.sqrt (R x)))
      (1 * b - ((b + q) / 2) *
        (1 * β - (1 * Real.sqrt (R t) + (t - m) * (R' / (2 * Real.sqrt (R t)))))) t :=
    hasDerivAt_sub' (hasDerivAt_add_const' ((hasDerivAt_id' t).mul_const b) (q * m))
      (HasDerivAt.const_mul ((b + q) / 2) (hasDerivAt_sub' hmid hprod_deriv))
  convert hlin_deriv using 1
  · ext x; rw [innerPiece5_def]; ring
  · rw [innerPiece5Deriv_def]
    change b - (b + q) / 2 *
        (β - β * (β * (t - m) - w2 / m) / ((t - m) * Real.sqrt (R t))) =
      1 * b - ((b + q) / 2) *
        (1 * β - (1 * Real.sqrt (R t) + (t - m) * (R' / (2 * Real.sqrt (R t)))))
    have hrt_pos : 0 < Real.sqrt (R t) := Real.sqrt_pos_of_pos hrad
    have hrt_sq : Real.sqrt (R t) ^ 2 = R t := Real.sq_sqrt hrad.le
    have hkey : β * (β * (t - m) - w2 / m) / ((t - m) * Real.sqrt (R t)) =
        1 * Real.sqrt (R t) + (t - m) * (R' / (2 * Real.sqrt (R t))) := by
      dsimp only [R']
      field_simp [hm, htm, hrt_pos.ne']
      rw [hrt_sq]; dsimp only [R]; field_simp [hm, htm]; ring
    rw [hkey]; ring

end PieceDerivatives

end Papers.arxiv_2510_10953
