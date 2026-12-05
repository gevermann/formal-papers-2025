module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqing Hou, Qihan Wang, Boyong Long,
   "Several generalized Bohr-type inequalities with two parameters", arXiv:2502.02828,
   https://arxiv.org/abs/2502.02828. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
public import Papers.arxiv_2502_02828.Lemmas

import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two-Parameter Power Bohr-Type Inequalities for Bounded Analytic Functions

This module formalizes under standard Lean axioms the two-parameter power Bohr-type
inequalities of Section 3 (first two main theorems) of Wanqing Hou, Qihan Wang, and Boyong Long,
*Several generalized Bohr-type inequalities with two parameters* (`arXiv:2502.02828`):

1. **Power Bohr inequality for Taylor coefficients**: for holomorphic maps $f : \mathbb{D} \to
   \mathbb{D}$ and $(p, \lambda)$ in Regime I ($0 < p \le 1$, $\lambda > 0$) or Regime II
   ($1 < p \le 3/2$, $0 < \lambda \le 9p/10$), the inequality
   $$|f(z)|^p + \lambda \sum_{k=1}^{\infty} |a_k| |z|^k \le 1$$
   holds for $|z| \le R_{\lambda, p} \in (0, 1)$, and $R_{\lambda, p}$ is sharp.
2. **Power Bohr inequality with higher-order derivatives**: for holomorphic maps $f : \mathbb{D}
   \to \mathbb{D}$, $\lambda > 0$, and $p \in (0, 1]$, the inequality
   $$|f(z)|^p + \lambda \sum_{k=1}^{\infty} \left|\frac{f^{(k)}(z)}{k!}\right| |z|^k \le 1$$
   holds for $|z| \le r_{\lambda, p} < 1/2$, and $r_{\lambda, p}$ is sharp across all three radius
   regimes $r < 1/2$, $r = 1/2$, and $1/2 < r < 1$.

## Main declarations

- `Papers.arxiv_2502_02828.IsPowerBohrRegimeI`,
  `Papers.arxiv_2502_02828.IsPowerBohrRegimeII`,
  `Papers.arxiv_2502_02828.powerBohrRadius`,
  `Papers.arxiv_2502_02828.powerBohrRadius_mem_Ioo`,
  `Papers.arxiv_2502_02828.powerBohrRadius_root`,
  `Papers.arxiv_2502_02828.powerBohrH_nonpos_iff`,
  `Papers.arxiv_2502_02828.one_fourth_le_powerBohrRadius`,
  `Papers.arxiv_2502_02828.summable_norm_taylorCoeffZero_succ_mul_pow`,
  `Papers.arxiv_2502_02828.powerBohr_le_one`,
  `Papers.arxiv_2502_02828.powerBohr_sharp`.
- `Papers.arxiv_2502_02828.derivPowerBohrRadius`,
  `Papers.arxiv_2502_02828.derivPowerBohrRadius_mem_Ioo`,
  `Papers.arxiv_2502_02828.derivPowerBohrRadius_root`,
  `Papers.arxiv_2502_02828.beta_nonpos_iff`,
  `Papers.arxiv_2502_02828.summable_norm_iteratedDeriv_div_factorial_mul_pow`,
  `Papers.arxiv_2502_02828.derivPowerBohr_le_one`,
  `Papers.arxiv_2502_02828.derivPowerBohr_sharp`,
  `Papers.arxiv_2502_02828.derivPowerBohr_sharp'`.

## Source correspondence

In `main.tex` (Section 3, lines 221--450):

- `\label{theorem3.1}` (lines 221--355) and Remark (lines 358--361): `IsPowerBohrRegimeI`,
  `IsPowerBohrRegimeII`, `powerBohrRadius`, `powerBohrRadius_pos`, `powerBohrRadius_lt_one`,
  `powerBohrRadius_mem_Ioo`, `powerBohrRadius_root`, `powerBohrH_nonpos_iff`,
  `one_fourth_le_powerBohrRadius`, `powerBohrRadius_one_one`,
  `summable_norm_taylorCoeffZero_succ_mul_pow`, `powerBohr_le_one`, `powerBohr_sharp`.
- `\label{theorem3.2}` (lines 375--446) and Remark (lines 447--449): `derivPowerBohrRadius`,
  `derivPowerBohrRadius_pos`, `derivPowerBohrRadius_lt_half`, `derivPowerBohrRadius_mem_Ioo`,
  `derivPowerBohrRadius_root`, `beta_nonpos_iff`, `derivPowerBohrRadius_one_one`,
  `summable_norm_iteratedDeriv_div_factorial_mul_pow`, `derivPowerBohr_le_one`,
  `derivPowerBohr_sharp`, `derivPowerBohr_sharp'`.

## Formalization Notes

None. (In the sharpness proof for the derivative power Bohr inequality, the source explicitly
evaluates the closed-form geometric sum for the test function $(a - z)/(1 - az)$ at $z = r$ as
though $2ar < 1$; when $r \ge 1/2$, one must restrict the parameter to $a < \min(1, 1/(2r))$ so
that the series converges, and `derivPowerBohr_sharp` establishes genuine summable witnesses across
all three subcases $r < 1/2$, $r = 1/2$, and $1/2 < r < 1$.)
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2502_02828

/-! ### Auxiliary mean-value upper bounds for real powers -/

section RealPowerMVTUpper

private lemma rpow_sub_rpow_le_left {x y α : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    x ^ α - y ^ α ≤ α * y ^ (α - 1) * (x - y) := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc y x) :=
      (Real.continuous_rpow_const hα0.le).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo y x, HasDerivAt (fun u : ℝ ↦ u ^ α) (α * t ^ (α - 1)) t := by
      intro t ht
      have ht_pos : 0 < t := hy.trans ht.1
      simpa [mul_one] using Real.hasDerivAt_rpow_const (p := α) (x := t) (Or.inl ht_pos.ne')
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α) (fun t : ℝ ↦ α * t ^ (α - 1)) hlt hcont hderiv
    have hpow : ξ ^ (α - 1) ≤ y ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hy hξ.1.le (by linarith)
    have hxy_pos : 0 < x - y := sub_pos.mpr hlt
    have heq : x ^ α - y ^ α = α * ξ ^ (α - 1) * (x - y) := by
      rw [hslope, div_mul_cancel₀ _ hxy_pos.ne']
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hpow hα0.le]

private lemma rpow_sub_rpow_le_right {x y α : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hα : 1 < α) :
    x ^ α - y ^ α ≤ α * x ^ (α - 1) * (x - y) := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  · have hα0 : 0 < α := by linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc y x) :=
      (Real.continuous_rpow_const hα0.le).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo y x, HasDerivAt (fun u : ℝ ↦ u ^ α) (α * t ^ (α - 1)) t := by
      intro t ht
      have ht_pos : 0 < t := hy.trans ht.1
      simpa [mul_one] using Real.hasDerivAt_rpow_const (p := α) (x := t) (Or.inl ht_pos.ne')
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α) (fun t : ℝ ↦ α * t ^ (α - 1)) hlt hcont hderiv
    have hξ_pos : 0 < ξ := hy.trans hξ.1
    have hpow : ξ ^ (α - 1) ≤ x ^ (α - 1) :=
      Real.rpow_le_rpow hξ_pos.le hξ.2.le (by linarith)
    have hxy_pos : 0 < x - y := sub_pos.mpr hlt
    have heq : x ^ α - y ^ α = α * ξ ^ (α - 1) * (x - y) := by
      rw [hslope, div_mul_cancel₀ _ hxy_pos.ne']
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hpow hα0.le]

end RealPowerMVTUpper

/-! ### Parameter regimes and power Bohr radius $R_{\lambda, p}$ -/

section PowerBohrRadius

/-- First admissible parameter regime $I = \{(p, \lambda) \mid 0 < p \le 1,\; 0 < \lambda\}$ for
the power Bohr-type inequality. -/
def IsPowerBohrRegimeI (p lam : ℝ) : Prop := 0 < p ∧ p ≤ 1 ∧ 0 < lam

/-- Explicit formula for `IsPowerBohrRegimeI`. -/
theorem isPowerBohrRegimeI_def (p lam : ℝ) :
    IsPowerBohrRegimeI p lam ↔ 0 < p ∧ p ≤ 1 ∧ 0 < lam := by rfl

/-- Definitional characterization of `IsPowerBohrRegimeI`. -/
@[simp, grind =] theorem isPowerBohrRegimeI_iff {p lam : ℝ} :
    IsPowerBohrRegimeI p lam ↔ 0 < p ∧ p ≤ 1 ∧ 0 < lam := by rfl

/-- Positivity of `p` in `IsPowerBohrRegimeI`. -/
theorem IsPowerBohrRegimeI.pos_left {p lam : ℝ} (h : IsPowerBohrRegimeI p lam) : 0 < p := h.1

/-- Positivity of `lam` in `IsPowerBohrRegimeI`. -/
theorem IsPowerBohrRegimeI.pos_right {p lam : ℝ} (h : IsPowerBohrRegimeI p lam) : 0 < lam := h.2.2

/-- Non-vacuity witness for `IsPowerBohrRegimeI`: `(1, 1) ∈ I`. -/
theorem isPowerBohrRegimeI_one_one : IsPowerBohrRegimeI 1 1 := by norm_num

/-- Non-tautology witness for `IsPowerBohrRegimeI`: `(2, 1) ∉ I`. -/
theorem not_isPowerBohrRegimeI_two_one : ¬ IsPowerBohrRegimeI 2 1 := by norm_num

/-- Second admissible parameter regime
$II = \{(p, \lambda) \mid 1 < p \le 3/2,\; 0 < \lambda \le 9p/10\}$ for the power Bohr-type
inequality. -/
def IsPowerBohrRegimeII (p lam : ℝ) : Prop :=
  1 < p ∧ p ≤ 3 / 2 ∧ 0 < lam ∧ lam ≤ 9 * p / 10

/-- Explicit formula for `IsPowerBohrRegimeII`. -/
theorem isPowerBohrRegimeII_def (p lam : ℝ) :
    IsPowerBohrRegimeII p lam ↔ 1 < p ∧ p ≤ 3 / 2 ∧ 0 < lam ∧ lam ≤ 9 * p / 10 := by rfl

/-- Definitional characterization of `IsPowerBohrRegimeII`. -/
@[simp, grind =] theorem isPowerBohrRegimeII_iff {p lam : ℝ} :
    IsPowerBohrRegimeII p lam ↔ 1 < p ∧ p ≤ 3 / 2 ∧ 0 < lam ∧ lam ≤ 9 * p / 10 := by rfl

/-- Positivity of `p` in `IsPowerBohrRegimeII`. -/
theorem IsPowerBohrRegimeII.pos_left {p lam : ℝ} (h : IsPowerBohrRegimeII p lam) : 0 < p :=
  by linarith [h.1]

/-- Positivity of `lam` in `IsPowerBohrRegimeII`. -/
theorem IsPowerBohrRegimeII.pos_right {p lam : ℝ} (h : IsPowerBohrRegimeII p lam) : 0 < lam :=
  h.2.2.1

/-- Non-vacuity witness for `IsPowerBohrRegimeII`: `(3 / 2, 1) ∈ II`. -/
theorem isPowerBohrRegimeII_three_halves_one : IsPowerBohrRegimeII (3 / 2) 1 := by norm_num

/-- Non-tautology witness for `IsPowerBohrRegimeII`: `(2, 1) ∉ II`. -/
theorem not_isPowerBohrRegimeII_two_one : ¬ IsPowerBohrRegimeII 2 1 := by norm_num

/-- The sharp radius $R_{\lambda, p}$ for the two-parameter power Bohr-type inequality, given by
`1 / 3` when `p = 2 * lam` and `(-p - lam + Real.sqrt (lam ^ 2 + 4 * p * lam)) / (2 * lam - p)`
otherwise. -/
noncomputable def powerBohrRadius (lam p : ℝ) : ℝ :=
  if p = 2 * lam then 1 / 3
  else (-p - lam + Real.sqrt (lam ^ 2 + 4 * p * lam)) / (2 * lam - p)

/-- Explicit function-level formula for `powerBohrRadius`. -/
theorem powerBohrRadius_def (lam p : ℝ) :
    powerBohrRadius lam p =
      if p = 2 * lam then 1 / 3
      else (-p - lam + Real.sqrt (lam ^ 2 + 4 * p * lam)) / (2 * lam - p) := by rfl

/-- Pointwise evaluation of `powerBohrRadius`. -/
@[simp, grind =] theorem powerBohrRadius_apply (lam p : ℝ) :
    powerBohrRadius lam p =
      if p = 2 * lam then 1 / 3
      else (-p - lam + Real.sqrt (lam ^ 2 + 4 * p * lam)) / (2 * lam - p) := by rfl

/-- When `p = 2 * lam`, `powerBohrRadius lam p = 1 / 3`. -/
theorem powerBohrRadius_eq_one_third {lam p : ℝ} (h : p = 2 * lam) :
    powerBohrRadius lam p = 1 / 3 := by
  simp [powerBohrRadius_apply, h]

/-- When `p ≠ 2 * lam`, `powerBohrRadius lam p` equals the quadratic root formula. -/
theorem powerBohrRadius_eq_of_ne {lam p : ℝ} (h : p ≠ 2 * lam) :
    powerBohrRadius lam p =
      (-p - lam + Real.sqrt (lam ^ 2 + 4 * p * lam)) / (2 * lam - p) := by
  simp [powerBohrRadius_apply, h]

/-- Classical specialization at `(lam, p) = (1, 1)`: `powerBohrRadius 1 1 = Real.sqrt 5 - 2`. -/
theorem powerBohrRadius_one_one : powerBohrRadius 1 1 = Real.sqrt 5 - 2 := by
  rw [powerBohrRadius_eq_of_ne (by norm_num)]
  norm_num
  ring

/-- For `0 < lam` and `0 < p`, the radius `powerBohrRadius lam p` is strictly positive. -/
theorem powerBohrRadius_pos {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    0 < powerBohrRadius lam p := by
  by_cases h : p = 2 * lam
  · rw [powerBohrRadius_eq_one_third h]; norm_num
  · rw [powerBohrRadius_eq_of_ne h]
    have hnn : 0 ≤ lam ^ 2 + 4 * p * lam := by positivity
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hden : 0 < 2 * lam - p := sub_pos.mpr hlt
      have hdisc : (p + lam) ^ 2 < lam ^ 2 + 4 * p * lam := by nlinarith
      have hsqrt : p + lam < Real.sqrt (lam ^ 2 + 4 * p * lam) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ p + lam)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
      exact div_pos (by linarith) hden
    · have hden : 2 * lam - p < 0 := sub_neg.mpr hgt
      have hdisc : lam ^ 2 + 4 * p * lam < (p + lam) ^ 2 := by nlinarith
      have hsqrt : Real.sqrt (lam ^ 2 + 4 * p * lam) < p + lam := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ p + lam)]
        exact Real.sqrt_lt_sqrt hnn hdisc
      exact div_pos_of_neg_of_neg (by linarith) hden

/-- For `0 < lam` and `0 < p`, `powerBohrRadius lam p < 1`. -/
theorem powerBohrRadius_lt_one {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    powerBohrRadius lam p < 1 := by
  by_cases h : p = 2 * lam
  · rw [powerBohrRadius_eq_one_third h]; norm_num
  · rw [powerBohrRadius_eq_of_ne h]
    have hnn : 0 ≤ lam ^ 2 + 4 * p * lam := by positivity
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hden : 0 < 2 * lam - p := sub_pos.mpr hlt
      have hdisc : lam ^ 2 + 4 * p * lam < (3 * lam) ^ 2 := by nlinarith
      have hsqrt : Real.sqrt (lam ^ 2 + 4 * p * lam) < 3 * lam := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 * lam)]
        exact Real.sqrt_lt_sqrt hnn hdisc
      exact (div_lt_one hden).mpr (by linarith)
    · have hden : 2 * lam - p < 0 := sub_neg.mpr hgt
      have hdisc : (3 * lam) ^ 2 < lam ^ 2 + 4 * p * lam := by nlinarith
      have hsqrt : 3 * lam < Real.sqrt (lam ^ 2 + 4 * p * lam) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 * lam)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
      rw [div_lt_one_iff]
      exact Or.inr (Or.inr ⟨hden, by linarith⟩)

/-- For `0 < lam` and `0 < p`, `powerBohrRadius lam p ∈ (0, 1)`. -/
theorem powerBohrRadius_mem_Ioo {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    powerBohrRadius lam p ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨powerBohrRadius_pos hlam hp, powerBohrRadius_lt_one hlam hp⟩

/-- Defining quadratic equation satisfied by `R = powerBohrRadius lam p`:
`2 * R * lam * (1 + R) - p * (1 - R) ^ 2 = 0`. -/
theorem powerBohrRadius_root {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    2 * powerBohrRadius lam p * lam * (1 + powerBohrRadius lam p) -
      p * (1 - powerBohrRadius lam p) ^ 2 = 0 := by
  by_cases h : p = 2 * lam
  · rw [powerBohrRadius_eq_one_third h, h]; ring
  · rw [powerBohrRadius_eq_of_ne h]
    have hnn : 0 ≤ lam ^ 2 + 4 * p * lam := by positivity
    set s : ℝ := Real.sqrt (lam ^ 2 + 4 * p * lam)
    have hsq : s ^ 2 = lam ^ 2 + 4 * p * lam := Real.sq_sqrt hnn
    have hne : 2 * lam - p ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    change 2 * ((-p - lam + s) / (2 * lam - p)) * lam *
        (1 + (-p - lam + s) / (2 * lam - p)) -
      p * (1 - (-p - lam + s) / (2 * lam - p)) ^ 2 = 0
    field_simp [hne]
    linear_combination (2 * lam - p) * hsq

private lemma powerBohrH_sub_at_root (lam p r R : ℝ) :
    (2 * r * lam * (1 + r) - p * (1 - r) ^ 2) -
      (2 * R * lam * (1 + R) - p * (1 - R) ^ 2) =
      (r - R) * (2 * lam * (1 + r + R) + p * (2 - r - R)) := by
  ring

/-- Sign equivalence on `[0, 1)` for `h(r) = 2 * r * lam * (1 + r) - p * (1 - r) ^ 2`:
`h(r) ≤ 0 ↔ r ≤ powerBohrRadius lam p`. -/
theorem powerBohrH_nonpos_iff {lam p r : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    2 * r * lam * (1 + r) - p * (1 - r) ^ 2 ≤ 0 ↔ r ≤ powerBohrRadius lam p := by
  set R : ℝ := powerBohrRadius lam p
  have hR : R ∈ Set.Ioo (0 : ℝ) 1 := powerBohrRadius_mem_Ioo hlam hp
  have hroot : 2 * R * lam * (1 + R) - p * (1 - R) ^ 2 = 0 := powerBohrRadius_root hlam hp
  have hfac_pos : 0 < 2 * lam * (1 + r + R) + p * (2 - r - R) := by
    nlinarith [hr.1, hr.2, hR.1, hR.2]
  have hid := powerBohrH_sub_at_root lam p r R
  rw [hroot, sub_zero] at hid
  rw [hid]
  constructor
  · intro hle
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hle hfac_pos)
  · intro hle
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hfac_pos.le

/-- Strict positivity equivalence on `[0, 1)` for `h(r) = 2 * r * lam * (1 + r) - p * (1 - r) ^ 2`:
`0 < h(r) ↔ powerBohrRadius lam p < r`. -/
theorem powerBohrH_pos_iff {lam p r : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 < 2 * r * lam * (1 + r) - p * (1 - r) ^ 2 ↔ powerBohrRadius lam p < r := by
  rw [← not_le, ← not_le, powerBohrH_nonpos_iff hlam hp hr]

/-- Lower bound `1 / 4 ≤ powerBohrRadius lam p` throughout Regime II
(`1 < p ≤ 3 / 2`, `0 < lam ≤ 9 * p / 10`). -/
theorem one_fourth_le_powerBohrRadius {p lam : ℝ} (hII : IsPowerBohrRegimeII p lam) :
    1 / 4 ≤ powerBohrRadius lam p := by
  rw [← powerBohrH_nonpos_iff hII.pos_right hII.pos_left (by norm_num)]
  have hlam : lam ≤ 9 * p / 10 := hII.2.2.2
  linarith

end PowerBohrRadius

/-! ### Power Bohr inequality for Taylor coefficients and sharpness -/

section PowerBohrInequality

/-- Convergence of `∑ ‖taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1)` on `‖z‖ < 1` for holomorphic
functions `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem summable_norm_taylorCoeffZero_succ_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ ‖Complex.taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1)) := by
  have h := Complex.summable_norm_taylorCoeffZero_mul_pow hf ⟨norm_nonneg z, hz⟩
  exact (summable_nat_add_iff 1).mpr h

private lemma powerBohr_phi_convexOn {p lam r : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 3 / 2)
    (hlam : 0 < lam) (hr0 : 0 < r) (hr1 : r < 1) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun x : ℝ ↦ lam * (1 + x) * r * (1 + x * r) ^ p - p * (x + r) ^ (p - 1) * (1 - r) ^ 2) := by
  let φ : ℝ → ℝ := fun x ↦
    lam * (1 + x) * r * (1 + x * r) ^ p - p * (x + r) ^ (p - 1) * (1 - r) ^ 2
  let φ' : ℝ → ℝ := fun x ↦
    lam * r * (1 + x * r) ^ p + lam * p * (1 + x) * r ^ 2 * (1 + x * r) ^ (p - 1) -
      p * (p - 1) * (1 - r) ^ 2 * (x + r) ^ (p - 2)
  let φ'' : ℝ → ℝ := fun x ↦
    2 * lam * p * r ^ 2 * (1 + x * r) ^ (p - 1) +
      lam * p * (p - 1) * (1 + x) * r ^ 3 * (1 + x * r) ^ (p - 2) +
      p * (p - 1) * (2 - p) * (1 - r) ^ 2 * (x + r) ^ (p - 3)
  have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
    have h1 : Continuous (fun x : ℝ ↦ lam * (1 + x) * r * (1 + x * r) ^ p) :=
      ((continuous_const.mul (continuous_const.add continuous_id)).mul continuous_const).mul
        ((continuous_const.add (continuous_id.mul continuous_const)).rpow_const fun _ ↦
          Or.inr (by linarith))
    have h2 : Continuous (fun x : ℝ ↦ p * (x + r) ^ (p - 1) * (1 - r) ^ 2) :=
      (continuous_const.mul ((continuous_id.add continuous_const).rpow_const fun _ ↦
        Or.inr (by linarith))).mul continuous_const
    exact (h1.sub h2).continuousOn
  change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ
  refine convexOn_of_hasDerivWithinAt2_nonneg (f := φ) (f' := φ') (f'' := φ'')
    (convex_Icc (0 : ℝ) 1) hcont ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    have h1xr : 0 < 1 + x * r := by nlinarith [hx.1, hr0]
    have hxr : 0 < x + r := by linarith [hx.1, hr0]
    have hd_lin : HasDerivAt (fun t : ℝ ↦ lam * r * (1 + t)) (lam * r) x := by
      simpa using ((hasDerivAt_id x).const_add 1).const_mul (lam * r)
    have hd_arg1 : HasDerivAt (fun t : ℝ ↦ 1 + t * r) r x := by
      simpa using ((hasDerivAt_id x).mul_const r).const_add 1
    have hd_pow1 : HasDerivAt (fun t : ℝ ↦ (1 + t * r) ^ p) (r * p * (1 + x * r) ^ (p - 1)) x :=
      hd_arg1.rpow_const (Or.inl h1xr.ne')
    have hd_term1 : HasDerivAt (fun t : ℝ ↦ lam * (1 + t) * r * (1 + t * r) ^ p)
        (lam * r * (1 + x * r) ^ p + lam * p * (1 + x) * r ^ 2 * (1 + x * r) ^ (p - 1)) x := by
      rw [show (fun t : ℝ ↦ lam * (1 + t) * r * (1 + t * r) ^ p) =
          (fun t : ℝ ↦ (lam * r * (1 + t)) * (1 + t * r) ^ p) by ext; ring]
      exact (hd_lin.mul hd_pow1).congr_deriv (by ring)
    have hd_arg2 : HasDerivAt (fun t : ℝ ↦ t + r) 1 x := by
      simpa using (hasDerivAt_id x).add_const r
    have hd_pow2 : HasDerivAt (fun t : ℝ ↦ (t + r) ^ (p - 1))
        (1 * (p - 1) * (x + r) ^ (p - 1 - 1)) x :=
      hd_arg2.rpow_const (Or.inl hxr.ne')
    have hd_term2 : HasDerivAt (fun t : ℝ ↦ p * (t + r) ^ (p - 1) * (1 - r) ^ 2)
        (p * (p - 1) * (1 - r) ^ 2 * (x + r) ^ (p - 2)) x := by
      rw [show (fun t : ℝ ↦ p * (t + r) ^ (p - 1) * (1 - r) ^ 2) =
          (fun t : ℝ ↦ p * (t + r) ^ (p - 1) * (1 - r) ^ 2) from rfl]
      refine ((hd_pow2.const_mul p).mul_const ((1 - r) ^ 2)).congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]
      ring
    exact (hd_term1.sub hd_term2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have h1xr : 0 < 1 + x * r := by nlinarith [hx.1, hr0]
    have hxr : 0 < x + r := by linarith [hx.1, hr0]
    have hd_arg1 : HasDerivAt (fun t : ℝ ↦ 1 + t * r) r x := by
      simpa using ((hasDerivAt_id x).mul_const r).const_add 1
    have hd_p1 : HasDerivAt (fun t : ℝ ↦ lam * r * (1 + t * r) ^ p)
        (lam * p * r ^ 2 * (1 + x * r) ^ (p - 1)) x := by
      refine ((hd_arg1.rpow_const (Or.inl h1xr.ne')).const_mul (lam * r)).congr_deriv ?_
      ring
    have hd_lin : HasDerivAt (fun t : ℝ ↦ lam * p * r ^ 2 * (1 + t)) (lam * p * r ^ 2) x := by
      simpa using ((hasDerivAt_id x).const_add 1).const_mul (lam * p * r ^ 2)
    have hd_pow1 : HasDerivAt (fun t : ℝ ↦ (1 + t * r) ^ (p - 1))
        (r * (p - 1) * (1 + x * r) ^ (p - 1 - 1)) x :=
      hd_arg1.rpow_const (Or.inl h1xr.ne')
    have hd_p2 : HasDerivAt (fun t : ℝ ↦ lam * p * (1 + t) * r ^ 2 * (1 + t * r) ^ (p - 1))
        (lam * p * r ^ 2 * (1 + x * r) ^ (p - 1) +
          lam * p * (p - 1) * (1 + x) * r ^ 3 * (1 + x * r) ^ (p - 2)) x := by
      rw [show (fun t : ℝ ↦ lam * p * (1 + t) * r ^ 2 * (1 + t * r) ^ (p - 1)) =
          (fun t : ℝ ↦ (lam * p * r ^ 2 * (1 + t)) * (1 + t * r) ^ (p - 1)) by ext; ring]
      refine (hd_lin.mul hd_pow1).congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]
      ring
    have hd_arg2 : HasDerivAt (fun t : ℝ ↦ t + r) 1 x := by
      simpa using (hasDerivAt_id x).add_const r
    have hd_pow2 : HasDerivAt (fun t : ℝ ↦ (t + r) ^ (p - 2))
        (1 * (p - 2) * (x + r) ^ (p - 2 - 1)) x :=
      hd_arg2.rpow_const (Or.inl hxr.ne')
    have hd_p3 : HasDerivAt (fun t : ℝ ↦ p * (p - 1) * (1 - r) ^ 2 * (t + r) ^ (p - 2))
        (-(p * (p - 1) * (2 - p) * (1 - r) ^ 2 * (x + r) ^ (p - 3))) x := by
      refine (hd_pow2.const_mul (p * (p - 1) * (1 - r) ^ 2)).congr_deriv ?_
      rw [show p - 2 - 1 = p - 3 by ring]
      ring
    have hsum := (hd_p1.add hd_p2).sub hd_p3
    refine hsum.hasDerivWithinAt.congr_deriv ?_
    ring
  · intro x hx
    rw [interior_Icc] at hx
    have h1xr : 0 < 1 + x * r := by nlinarith [hx.1, hr0]
    have hxr : 0 < x + r := by linarith [hx.1, hr0]
    have ht1 : 0 ≤ 2 * lam * p * r ^ 2 * (1 + x * r) ^ (p - 1) := by positivity
    have ht2 : 0 ≤ lam * p * (p - 1) * (1 + x) * r ^ 3 * (1 + x * r) ^ (p - 2) := by
      have h1 : 0 ≤ lam * p * (p - 1) * (1 + x) * r ^ 3 := by
        have hp1_nn : 0 ≤ p - 1 := by linarith
        have hx1_nn : 0 ≤ 1 + x := by linarith [hx.1]
        positivity
      exact mul_nonneg h1 (Real.rpow_nonneg h1xr.le _)
    have ht3 : 0 ≤ p * (p - 1) * (2 - p) * (1 - r) ^ 2 * (x + r) ^ (p - 3) := by
      have h1 : 0 ≤ p * (p - 1) * (2 - p) * (1 - r) ^ 2 := by
        have hp1_nn : 0 ≤ p - 1 := by linarith
        have h2p_nn : 0 ≤ 2 - p := by linarith
        positivity
      exact mul_nonneg h1 (Real.rpow_nonneg hxr.le _)
    dsimp [φ'']
    linarith

private lemma powerBohr_regimeI_B_nonpos {p lam a r : ℝ} (hI : IsPowerBohrRegimeI p lam)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hr0 : 0 < r) (hrR : r ≤ powerBohrRadius lam p) :
    (1 - r) * ((a + r) ^ p - (1 + a * r) ^ p) + lam * (1 - a ^ 2) * r * (1 + a * r) ^ p ≤ 0 := by
  have hR_lt : powerBohrRadius lam p < 1 := powerBohrRadius_lt_one hI.pos_right hI.pos_left
  have hr1 : r < 1 := hrR.trans_lt hR_lt
  have har_pos : 0 < a + r := by linarith
  have h1ar_pos : 0 < 1 + a * r := by positivity
  have hle : a + r ≤ 1 + a * r := by nlinarith
  have hmvt := rpow_sub_rpow_ge_right har_pos hle hI.1 hI.2.1
  have hdiff : (1 + a * r) - (a + r) = (1 - a) * (1 - r) := by ring
  rw [hdiff] at hmvt
  have hpow : (1 + a * r) ^ p = (1 + a * r) ^ (p - 1) * (1 + a * r) := by
    rw [← Real.rpow_add_one h1ar_pos.ne', show p - 1 + 1 = p by ring]
  have hB_le : (1 - r) * ((a + r) ^ p - (1 + a * r) ^ p) + lam * (1 - a ^ 2) * r * (1 + a * r) ^ p ≤
      (1 - a) * (1 + a * r) ^ (p - 1) * (lam * (1 + a) * r * (1 + a * r) - p * (1 - r) ^ 2) := by
    have h1 : (1 - r) * ((a + r) ^ p - (1 + a * r) ^ p) ≤
        -(1 - r) * (p * (1 + a * r) ^ (p - 1) * ((1 - a) * (1 - r))) := by
      have hr1_nn : 0 ≤ 1 - r := by linarith
      nlinarith
    have h2 : lam * (1 - a ^ 2) * r * (1 + a * r) ^ p =
        (1 - a) * (1 + a * r) ^ (p - 1) * (lam * (1 + a) * r * (1 + a * r)) := by
      rw [hpow]; ring
    linarith
  have hfac_nn : 0 ≤ (1 - a) * (1 + a * r) ^ (p - 1) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg h1ar_pos.le _)
  have hg_le : lam * (1 + a) * r * (1 + a * r) - p * (1 - r) ^ 2 ≤
      2 * r * lam * (1 + r) - p * (1 - r) ^ 2 := by
    have ha_le : 1 + a ≤ 2 := by linarith
    have har_le : 1 + a * r ≤ 1 + r := by nlinarith
    have hmul : (1 + a) * (1 + a * r) ≤ 2 * (1 + r) := by
      nlinarith [show 0 ≤ 1 + a by linarith]
    nlinarith [mul_le_mul_of_nonneg_left hmul (mul_nonneg hI.pos_right.le hr0.le)]
  have hh_nonpos : 2 * r * lam * (1 + r) - p * (1 - r) ^ 2 ≤ 0 :=
    (powerBohrH_nonpos_iff hI.pos_right hI.pos_left ⟨hr0.le, hr1⟩).mpr hrR
  exact hB_le.trans (mul_nonpos_of_nonneg_of_nonpos hfac_nn (hg_le.trans hh_nonpos))

private lemma powerBohr_regimeII_B_nonpos {p lam a r : ℝ} (hII : IsPowerBohrRegimeII p lam)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hr0 : 0 < r) (hrR : r ≤ powerBohrRadius lam p) :
    (1 - r) * ((a + r) ^ p - (1 + a * r) ^ p) + lam * (1 - a ^ 2) * r * (1 + a * r) ^ p ≤ 0 := by
  set R : ℝ := powerBohrRadius lam p
  have hR_mem : R ∈ Set.Ioo (0 : ℝ) 1 := powerBohrRadius_mem_Ioo hII.pos_right hII.pos_left
  have hr1 : r < 1 := hrR.trans_lt hR_mem.2
  have har_pos : 0 < a + r := by linarith
  have h1ar_pos : 0 < 1 + a * r := by positivity
  have hle : a + r ≤ 1 + a * r := by nlinarith
  have hmvt := rpow_sub_rpow_ge_left har_pos hle hII.1
  have hdiff : (1 + a * r) - (a + r) = (1 - a) * (1 - r) := by ring
  rw [hdiff] at hmvt
  let φ : ℝ → ℝ := fun x ↦
    lam * (1 + x) * r * (1 + x * r) ^ p - p * (x + r) ^ (p - 1) * (1 - r) ^ 2
  have hB_le : (1 - r) * ((a + r) ^ p - (1 + a * r) ^ p) + lam * (1 - a ^ 2) * r * (1 + a * r) ^ p ≤
      (1 - a) * φ a := by
    have h1 : (1 - r) * ((a + r) ^ p - (1 + a * r) ^ p) ≤
        -(1 - r) * (p * (a + r) ^ (p - 1) * ((1 - a) * (1 - r))) := by
      have hr1_nn : 0 ≤ 1 - r := by linarith
      nlinarith
    have h2 : lam * (1 - a ^ 2) * r * (1 + a * r) ^ p =
        (1 - a) * (lam * (1 + a) * r * (1 + a * r) ^ p) := by ring
    dsimp [φ]
    linarith
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ :=
    powerBohr_phi_convexOn hII.1 hII.2.1 hII.pos_right hr0 hr1
  have hmax : φ a ≤ max (φ 0) (φ 1) :=
    hconv.le_max_of_mem_Icc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ⟨ha0, ha1.le⟩
  have hφ1_nonpos : φ 1 ≤ 0 := by
    have h1r_pos : 0 < 1 + r := by linarith
    have hpow : (1 + r) ^ p = (1 + r) ^ (p - 1) * (1 + r) := by
      rw [← Real.rpow_add_one h1r_pos.ne', show p - 1 + 1 = p by ring]
    have hrew : φ 1 = (1 + r) ^ (p - 1) * (2 * r * lam * (1 + r) - p * (1 - r) ^ 2) := by
      dsimp [φ]
      rw [one_mul, hpow]
      ring
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg h1r_pos.le _)
      ((powerBohrH_nonpos_iff hII.pos_right hII.pos_left ⟨hr0.le, hr1⟩).mpr hrR)
  have hφ0_nonpos : φ 0 ≤ 0 := by
    have hpow_r : r ^ (p - 1) = r ^ (p - 2) * r := by
      rw [← Real.rpow_add_one hr0.ne', show p - 2 + 1 = p - 1 by ring]
    have hrew : φ 0 = r * (lam - p * r ^ (p - 2) * (1 - r) ^ 2) := by
      dsimp [φ]
      rw [zero_add, zero_mul, add_zero, Real.one_rpow, hpow_r]
      ring
    have hR_le_r : R ^ (p - 2) ≤ r ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos hr0 hrR (by linarith [hII.2.1])
    have h1R_le : (1 - R) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith [hR_mem.2]
    have hmul_le : R ^ (p - 2) * (1 - R) ^ 2 ≤ r ^ (p - 2) * (1 - r) ^ 2 :=
      mul_le_mul hR_le_r h1R_le (sq_nonneg _) (Real.rpow_nonneg hr0.le _)
    have hroot : p * (1 - R) ^ 2 = 2 * R * lam * (1 + R) := by
      have hr := powerBohrRadius_root hII.pos_right hII.pos_left
      linarith
    have hpow_R : R ^ (p - 2) * R = R ^ (p - 1) := by
      rw [← Real.rpow_add_one hR_mem.1.ne', show p - 2 + 1 = p - 1 by ring]
    have hpsi_R : lam - p * R ^ (p - 2) * (1 - R) ^ 2 =
        lam * (1 - 2 * R ^ (p - 1) * (1 + R)) := by
      calc lam - p * R ^ (p - 2) * (1 - R) ^ 2
          = lam - R ^ (p - 2) * (p * (1 - R) ^ 2) := by ring
        _ = lam - 2 * lam * (R ^ (p - 2) * R) * (1 + R) := by rw [hroot]; ring
        _ = lam * (1 - 2 * R ^ (p - 1) * (1 + R)) := by rw [hpow_R]; ring
    have h1R_amgm : 2 * R ^ (1 / 2 : ℝ) ≤ 1 + R := by
      have hsq : (R ^ (1 / 2 : ℝ)) ^ 2 = R := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR_mem.1.le]
        norm_num
      nlinarith [sq_nonneg (1 - R ^ (1 / 2 : ℝ))]
    have hR_pow_ge : R ≤ R ^ (p - 1 / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (x := R) (y := 1) (z := p - 1 / 2)
        hR_mem.1 hR_mem.2.le (by linarith [hII.2.1])
    have hR_add : R ^ (p - 1) * R ^ (1 / 2 : ℝ) = R ^ (p - 1 / 2) := by
      rw [← Real.rpow_add hR_mem.1]
      ring_nf
    have hR_quarter : 1 / 4 ≤ R := one_fourth_le_powerBohrRadius hII
    have hprod_ge : 1 ≤ 2 * R ^ (p - 1) * (1 + R) := by
      have h1 : 4 * R ^ (p - 1 / 2) ≤ 2 * R ^ (p - 1) * (1 + R) := by
        rw [← hR_add]
        nlinarith [Real.rpow_nonneg hR_mem.1.le (p - 1)]
      linarith
    have hpsi_R_nonpos : lam - p * R ^ (p - 2) * (1 - R) ^ 2 ≤ 0 := by
      rw [hpsi_R]
      exact mul_nonpos_of_nonneg_of_nonpos hII.pos_right.le (by linarith)
    have hpsi_nonpos : lam - p * r ^ (p - 2) * (1 - r) ^ 2 ≤ 0 := by
      nlinarith [hII.pos_left]
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos hr0.le hpsi_nonpos
  exact hB_le.trans
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hmax.trans (max_le hφ0_nonpos hφ1_nonpos)))

/-- **Two-parameter power Bohr-type inequality for Taylor coefficients**: for every holomorphic map
`f` on `Metric.ball (0 : ℂ) 1` with `‖f w‖ < 1` on `Metric.ball (0 : ℂ) 1`, every parameter pair
`(p, lam)` in Regime I (`0 < p ≤ 1, 0 < lam`) or Regime II (`1 < p ≤ 3 / 2, 0 < lam ≤ 9 * p / 10`),
and every `z : ℂ` with `‖z‖ ≤ powerBohrRadius lam p`,
`‖f z‖ ^ p + lam * ∑' k, ‖Complex.taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1) ≤ 1`. -/
theorem powerBohr_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) {p lam : ℝ}
    (hp : IsPowerBohrRegimeI p lam ∨ IsPowerBohrRegimeII p lam) {z : ℂ}
    (hz : ‖z‖ ≤ powerBohrRadius lam p) :
    ‖f z‖ ^ p + lam * ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1) ≤ 1 := by
  have hp_pos : 0 < p := hp.elim IsPowerBohrRegimeI.pos_left IsPowerBohrRegimeII.pos_left
  have hlam_pos : 0 < lam := hp.elim IsPowerBohrRegimeI.pos_right IsPowerBohrRegimeII.pos_right
  set r : ℝ := ‖z‖
  set a : ℝ := ‖f 0‖
  have hR_lt : powerBohrRadius lam p < 1 := powerBohrRadius_lt_one hlam_pos hp_pos
  have hr_lt : r < 1 := hz.trans_lt hR_lt
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr_lt
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := hlt 0 (mem_ball_self one_pos)
  rcases eq_or_lt_of_le (norm_nonneg z) with hr0 | hr_pos
  · have hr0' : r = 0 := hr0.symm
    have hsum0 : (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) = 0 := by
      simp [hr0']
    have hfz0 : f z = f 0 := by
      have hz0 : z = 0 := norm_eq_zero.mp hr0.symm
      rw [hz0]
    change ‖f z‖ ^ p + lam * ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1) ≤ 1
    rw [hsum0, mul_zero, add_zero, hfz0]
    exact Real.rpow_le_one ha0 ha1.le hp_pos.le
  · have hpick : ‖f z‖ ≤ (a + r) / (1 + a * r) := by
      simpa [add_comm, a, r] using schwarzPick_norm_le hf hlt hz_ball
    have hpow_le : ‖f z‖ ^ p ≤ ((a + r) / (1 + a * r)) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hpick hp_pos.le
    have hschur : Complex.IsDiskSchur f := isDiskSchur_of_forall_norm_lt_one hf hlt
    have hsum_f : Summable (fun k : ℕ ↦ ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) :=
      summable_norm_taylorCoeffZero_succ_mul_pow hf hr_lt
    have hgeom : Summable (fun k : ℕ ↦ ((1 - a ^ 2) * r) * r ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left ((1 - a ^ 2) * r)
    have htail_le :
        ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1) ≤
          (1 - a ^ 2) * (r / (1 - r)) := by
      refine (hsum_f.tsum_le_tsum (fun k ↦ ?_) hgeom).trans_eq ?_
      · have hw := wiener_taylorCoeffZero_le hschur (Nat.le_add_left 1 k)
        rw [Complex.taylorCoeffZero_zero] at hw
        exact (mul_le_mul_of_nonneg_right hw (pow_nonneg hr_pos.le (k + 1))).trans_eq
          (by rw [pow_succ']; ring)
      · rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt, ← div_eq_mul_inv]
        ring
    have hbound : ‖f z‖ ^ p + lam * ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1) ≤
        ((a + r) / (1 + a * r)) ^ p + lam * (1 - a ^ 2) * (r / (1 - r)) := by
      nlinarith [mul_le_mul_of_nonneg_left htail_le hlam_pos.le]
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    have h1ar_pos : 0 < 1 + a * r := by positivity
    have hden_pos : 0 < (1 - r) * (1 + a * r) ^ p :=
      mul_pos h1r_pos (Real.rpow_pos_of_pos h1ar_pos p)
    have hB_nonpos : (1 - r) * ((a + r) ^ p - (1 + a * r) ^ p) +
        lam * (1 - a ^ 2) * r * (1 + a * r) ^ p ≤ 0 :=
      hp.elim (fun hI ↦ powerBohr_regimeI_B_nonpos hI ha0 ha1 hr_pos hz)
        (fun hII ↦ powerBohr_regimeII_B_nonpos hII ha0 ha1 hr_pos hz)
    have hA_le : ((a + r) / (1 + a * r)) ^ p + lam * (1 - a ^ 2) * (r / (1 - r)) ≤ 1 := by
      rw [Real.div_rpow (by positivity) h1ar_pos.le, ← sub_nonpos]
      have hid : ((a + r) ^ p / (1 + a * r) ^ p + lam * (1 - a ^ 2) * (r / (1 - r)) - 1) *
          ((1 - r) * (1 + a * r) ^ p) =
          (1 - r) * ((a + r) ^ p - (1 + a * r) ^ p) + lam * (1 - a ^ 2) * r * (1 + a * r) ^ p := by
        field_simp [h1r_pos.ne', (Real.rpow_pos_of_pos h1ar_pos p).ne']
        ring
      exact nonpos_of_mul_nonpos_left (hid.symm ▸ hB_nonpos) hden_pos
    exact hbound.trans hA_le

/-- Sharpness of `powerBohrRadius lam p` in both Regime I and Regime II: for every
`r ∈ (powerBohrRadius lam p, 1)`, there exist a holomorphic strict self-map `f` of
`Metric.ball (0 : ℂ) 1` and a point `z` with `‖z‖ = r` violating the inequality. -/
theorem powerBohr_sharp {p lam r : ℝ}
    (hp : IsPowerBohrRegimeI p lam ∨ IsPowerBohrRegimeII p lam)
    (hr : r ∈ Set.Ioo (powerBohrRadius lam p) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧ ‖z‖ = r ∧
      1 < ‖f z‖ ^ p + lam * ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1) := by
  have hp_pos : 0 < p := hp.elim IsPowerBohrRegimeI.pos_left IsPowerBohrRegimeII.pos_left
  have hlam_pos : 0 < lam := hp.elim IsPowerBohrRegimeI.pos_right IsPowerBohrRegimeII.pos_right
  have hR_pos : 0 < powerBohrRadius lam p := powerBohrRadius_pos hlam_pos hp_pos
  have hr0 : 0 < r := hR_pos.trans hr.1
  have hr1 : r < 1 := hr.2
  have hh_pos : 0 < 2 * r * lam * (1 + r) - p * (1 - r) ^ 2 :=
    (powerBohrH_pos_iff hlam_pos hp_pos ⟨hr0.le, hr1⟩).mpr hr.1
  have hex_a : ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      0 < (1 - a * r) * ((a + r) ^ p - (1 + a * r) ^ p) +
        lam * (1 - a ^ 2) * r * (1 + a * r) ^ p := by
    rcases hp with hI | hII
    · let br : ℝ → ℝ := fun a ↦
        lam * (1 + a) * r * (1 + a * r) ^ p - p * (1 - a * r) * (1 - r) * (a + r) ^ (p - 1)
      have hcont : ContinuousAt br 1 := by
        have h1r_ne : (1 : ℝ) + 1 * r ≠ 0 := by linarith
        have har_ne : (1 : ℝ) + r ≠ 0 := by linarith
        have h1 : ContinuousAt (fun a : ℝ ↦ lam * (1 + a) * r * (1 + a * r) ^ p) 1 :=
          ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul
            continuousAt_const).mul
            ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const
              (Or.inl (by simpa using h1r_ne)))
        have h2 : ContinuousAt (fun a : ℝ ↦ p * (1 - a * r) * (1 - r) * (a + r) ^ (p - 1)) 1 :=
          ((continuousAt_const.mul (continuousAt_const.sub
            (continuousAt_id.mul continuousAt_const))).mul continuousAt_const).mul
            ((continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by simpa using har_ne)))
        exact h1.sub h2
      have hbr1 : 0 < br 1 := by
        have hpow : (1 + r) ^ p = (1 + r) ^ (p - 1) * (1 + r) := by
          rw [← Real.rpow_add_one (by linarith : (1 + r : ℝ) ≠ 0), show p - 1 + 1 = p by ring]
        have heq : br 1 = (1 + r) ^ (p - 1) * (2 * r * lam * (1 + r) - p * (1 - r) ^ 2) := by
          dsimp [br]
          rw [one_mul, hpow]
          ring
        rw [heq]
        exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) hh_pos
      have hmem : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
      have hev : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < br a :=
        hmem.and ((hcont.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hbr1))
      obtain ⟨a, ha, hbra⟩ := hev.exists
      have hmvt := rpow_sub_rpow_le_left (x := 1 + a * r) (y := a + r)
        (show 0 < a + r by linarith [ha.1]) (by nlinarith [ha.2, hr1]) hI.1 hI.2.1
      rw [show (1 + a * r) - (a + r) = (1 - a) * (1 - r) by ring] at hmvt
      have h1ar_pos : 0 < 1 - a * r := by nlinarith [ha.2, hr1]
      have hC_ge : (1 - a) * br a ≤
          (1 - a * r) * ((a + r) ^ p - (1 + a * r) ^ p) +
            lam * (1 - a ^ 2) * r * (1 + a * r) ^ p := by
        dsimp [br]
        nlinarith [mul_le_mul_of_nonneg_left hmvt h1ar_pos.le]
      exact ⟨a, ha, lt_of_lt_of_le (mul_pos (sub_pos.mpr ha.2) hbra) hC_ge⟩
    · let br : ℝ → ℝ := fun a ↦
        (1 + a * r) ^ (p - 1) * (lam * (1 + a) * r * (1 + a * r) - p * (1 - a * r) * (1 - r))
      have hcont : ContinuousAt br 1 := by
        have h1r_ne : (1 : ℝ) + 1 * r ≠ 0 := by linarith
        have h1 : ContinuousAt (fun a : ℝ ↦ (1 + a * r) ^ (p - 1)) 1 :=
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const
            (Or.inl (by simpa using h1r_ne))
        have h2 : ContinuousAt
            (fun a : ℝ ↦ lam * (1 + a) * r * (1 + a * r) - p * (1 - a * r) * (1 - r)) 1 := by
          fun_prop
        exact h1.mul h2
      have hbr1 : 0 < br 1 := by
        have heq : br 1 = (1 + r) ^ (p - 1) * (2 * r * lam * (1 + r) - p * (1 - r) ^ 2) := by
          dsimp [br]
          rw [one_mul]
          ring
        rw [heq]
        exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) hh_pos
      have hmem : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
      have hev : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < br a :=
        hmem.and ((hcont.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hbr1))
      obtain ⟨a, ha, hbra⟩ := hev.exists
      have hmvt := rpow_sub_rpow_le_right (x := 1 + a * r) (y := a + r)
        (show 0 < a + r by linarith [ha.1]) (by nlinarith [ha.2, hr1]) hII.1
      rw [show (1 + a * r) - (a + r) = (1 - a) * (1 - r) by ring] at hmvt
      have h1ar_pos : 0 < 1 - a * r := by nlinarith [ha.2, hr1]
      have h1ar_add_pos : 0 < 1 + a * r := by nlinarith [ha.1, hr0]
      have hpow : (1 + a * r) ^ p = (1 + a * r) ^ (p - 1) * (1 + a * r) := by
        rw [← Real.rpow_add_one h1ar_add_pos.ne', show p - 1 + 1 = p by ring]
      have hC_ge : (1 - a) * br a ≤
          (1 - a * r) * ((a + r) ^ p - (1 + a * r) ^ p) +
            lam * (1 - a ^ 2) * r * (1 + a * r) ^ p := by
        have hrew : (1 - a) * br a =
            -(1 - a * r) * (p * (1 + a * r) ^ (p - 1) * ((1 - a) * (1 - r))) +
              lam * (1 - a ^ 2) * r * (1 + a * r) ^ p := by
          dsimp [br]
          rw [hpow]
          ring
        nlinarith [mul_le_mul_of_nonneg_left hmvt h1ar_pos.le]
      exact ⟨a, ha, lt_of_lt_of_le (mul_pos (sub_pos.mpr ha.2) hbra) hC_ge⟩
  rcases hex_a with ⟨a, ha, hC_pos⟩
  have ha_oo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  refine ⟨Complex.diskMoebiusSub a, -(r : ℂ),
    (Complex.isDiskSchur_diskMoebiusSub ⟨ha_oo.1.le, ha_oo.2.le⟩).differentiableOn,
    fun w hw ↦ mem_ball_zero_iff.mp (Complex.mapsTo_ball_diskMoebiusSub ha_oo hw), ?_, ?_⟩
  · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  · have hz_norm : ‖-(r : ℂ)‖ = r := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have h1ar_pos : 0 < 1 + a * r := by nlinarith [ha.1, hr0]
    have h1ar_sub_pos : 0 < 1 - a * r := by nlinarith [ha.2, hr1]
    have har_pos : 0 < a + r := by linarith [ha.1]
    have hfz_norm : ‖Complex.diskMoebiusSub a (-(r : ℂ))‖ = (a + r) / (1 + a * r) := by
      rw [Complex.diskMoebiusSub_apply, sub_neg_eq_add, mul_neg, sub_neg_eq_add]
      have hcast : ((a : ℂ) + (r : ℂ)) / (1 + (a : ℂ) * (r : ℂ)) =
          (((a + r) / (1 + a * r) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (div_nonneg har_pos.le h1ar_pos.le)]
    have har_lt : a * r < 1 := by nlinarith [ha.2, hr1]
    have hterm :
        (fun k : ℕ ↦ ‖Complex.taylorCoeffZero (Complex.diskMoebiusSub a) (k + 1)‖ *
          ‖-(r : ℂ)‖ ^ (k + 1)) = fun k : ℕ ↦ ((1 - a ^ 2) * r) * (a * r) ^ k := by
      ext k
      rw [hz_norm, Complex.norm_taylorCoeffZero_diskMoebiusSub_succ ha_oo (Nat.le_add_left 1 k),
        Nat.add_sub_cancel, abs_of_nonneg ha.1.le, pow_succ', mul_pow]
      ring
    rw [hfz_norm, hterm, tsum_mul_left,
      tsum_geometric_of_lt_one (mul_nonneg ha.1.le hr0.le) har_lt, ← div_eq_mul_inv]
    have hden_pos : 0 < (1 - a * r) * (1 + a * r) ^ p :=
      mul_pos h1ar_sub_pos (Real.rpow_pos_of_pos h1ar_pos p)
    have hid : ((a + r) ^ p / (1 + a * r) ^ p +
          lam * (((1 - a ^ 2) * r) / (1 - a * r)) - 1) * ((1 - a * r) * (1 + a * r) ^ p) =
        (1 - a * r) * ((a + r) ^ p - (1 + a * r) ^ p) +
          lam * (1 - a ^ 2) * r * (1 + a * r) ^ p := by
      field_simp [h1ar_sub_pos.ne', (Real.rpow_pos_of_pos h1ar_pos p).ne']
      ring
    rw [Real.div_rpow har_pos.le h1ar_pos.le, ← sub_pos]
    exact pos_of_mul_pos_left (hid.symm ▸ hC_pos) hden_pos.le

end PowerBohrInequality

/-! ### Derivative power Bohr radius $r_{\lambda, p}$ -/

section DerivPowerBohrRadius

/-- The sharp radius $r_{\lambda, p} = (-2\lambda - p + \sqrt{9p^2 + 4\lambda p + 4\lambda^2}) /
(4p)$ for the derivative power Bohr-type inequality. -/
noncomputable def derivPowerBohrRadius (lam p : ℝ) : ℝ :=
  (-2 * lam - p + Real.sqrt (9 * p ^ 2 + 4 * lam * p + 4 * lam ^ 2)) / (4 * p)

/-- Explicit function-level formula for `derivPowerBohrRadius`. -/
theorem derivPowerBohrRadius_def (lam p : ℝ) :
    derivPowerBohrRadius lam p =
      (-2 * lam - p + Real.sqrt (9 * p ^ 2 + 4 * lam * p + 4 * lam ^ 2)) / (4 * p) := by rfl

/-- Pointwise evaluation of `derivPowerBohrRadius`. -/
@[simp, grind =] theorem derivPowerBohrRadius_apply (lam p : ℝ) :
    derivPowerBohrRadius lam p =
      (-2 * lam - p + Real.sqrt (9 * p ^ 2 + 4 * lam * p + 4 * lam ^ 2)) / (4 * p) := by rfl

/-- Specialization at `(lam, p) = (1, 1)`:
`derivPowerBohrRadius 1 1 = (-3 + Real.sqrt 17) / 4`. -/
theorem derivPowerBohrRadius_one_one :
    derivPowerBohrRadius 1 1 = (-3 + Real.sqrt 17) / 4 := by
  rw [derivPowerBohrRadius_apply]
  norm_num

/-- For `0 < lam` and `0 < p`, `0 < derivPowerBohrRadius lam p`. -/
theorem derivPowerBohrRadius_pos {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    0 < derivPowerBohrRadius lam p := by
  rw [derivPowerBohrRadius_apply]
  have hden : 0 < 4 * p := by linarith
  rw [div_pos_iff_of_pos_right hden]
  have hdisc : (2 * lam + p) ^ 2 < 9 * p ^ 2 + 4 * lam * p + 4 * lam ^ 2 := by nlinarith
  have hsqrt : 2 * lam + p < Real.sqrt (9 * p ^ 2 + 4 * lam * p + 4 * lam ^ 2) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * lam + p)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  linarith

/-- For `0 < lam` and `0 < p`, `derivPowerBohrRadius lam p < 1 / 2`. -/
theorem derivPowerBohrRadius_lt_half {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    derivPowerBohrRadius lam p < 1 / 2 := by
  rw [derivPowerBohrRadius_apply]
  have hden : 0 < 4 * p := by linarith
  rw [div_lt_iff₀ hden]
  have hnn : 0 ≤ 9 * p ^ 2 + 4 * lam * p + 4 * lam ^ 2 := by positivity
  have hdisc : 9 * p ^ 2 + 4 * lam * p + 4 * lam ^ 2 < (2 * lam + 3 * p) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (9 * p ^ 2 + 4 * lam * p + 4 * lam ^ 2) < 2 * lam + 3 * p := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * lam + 3 * p)]
    exact Real.sqrt_lt_sqrt hnn hdisc
  linarith

/-- For `0 < lam` and `0 < p`, `derivPowerBohrRadius lam p ∈ (0, 1 / 2)`. -/
theorem derivPowerBohrRadius_mem_Ioo {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    derivPowerBohrRadius lam p ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨derivPowerBohrRadius_pos hlam hp, derivPowerBohrRadius_lt_half hlam hp⟩

/-- Defining quadratic equation satisfied by `r = derivPowerBohrRadius lam p`:
`2 * p * r ^ 2 + (2 * lam + p) * r - p = 0`. -/
theorem derivPowerBohrRadius_root {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    2 * p * derivPowerBohrRadius lam p ^ 2 +
      (2 * lam + p) * derivPowerBohrRadius lam p - p = 0 := by
  have hnn : 0 ≤ 9 * p ^ 2 + 4 * lam * p + 4 * lam ^ 2 := by positivity
  set s : ℝ := Real.sqrt (9 * p ^ 2 + 4 * lam * p + 4 * lam ^ 2)
  have hsq : s ^ 2 = 9 * p ^ 2 + 4 * lam * p + 4 * lam ^ 2 := Real.sq_sqrt hnn
  have hden : (4 * p : ℝ) ≠ 0 := by positivity
  have h8p : (8 * p : ℝ) ≠ 0 := by positivity
  rw [derivPowerBohrRadius_apply]
  apply mul_right_cancel₀ h8p
  calc (2 * p * ((-2 * lam - p + s) / (4 * p)) ^ 2 +
      (2 * lam + p) * ((-2 * lam - p + s) / (4 * p)) - p) * (8 * p)
      = (-2 * lam - p + s) ^ 2 + 2 * (2 * lam + p) * (-2 * lam - p + s) - 8 * p ^ 2 := by
        field_simp [hden]; ring
    _ = s ^ 2 - (9 * p ^ 2 + 4 * lam * p + 4 * lam ^ 2) := by ring
    _ = 0 := sub_eq_zero.mpr hsq
    _ = 0 * (8 * p) := by ring

private lemma beta_nonpos_iff_of_nonneg {lam p r : ℝ} (hlam : 0 < lam) (hp : 0 < p) (hr : 0 ≤ r) :
    2 * p * r ^ 2 + (2 * lam + p) * r - p ≤ 0 ↔ r ≤ derivPowerBohrRadius lam p := by
  set R : ℝ := derivPowerBohrRadius lam p
  have hR_pos : 0 < R := derivPowerBohrRadius_pos hlam hp
  have hroot := derivPowerBohrRadius_root hlam hp
  have hdiff : (2 * p * r ^ 2 + (2 * lam + p) * r - p) -
      (2 * p * R ^ 2 + (2 * lam + p) * R - p) =
      (r - R) * (2 * p * (r + R) + 2 * lam + p) := by ring
  have hfac_pos : 0 < 2 * p * (r + R) + 2 * lam + p := by nlinarith
  rw [hroot, sub_zero] at hdiff
  rw [hdiff]
  constructor
  · intro hle
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hle hfac_pos)
  · intro hle
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hfac_pos.le

/-- Sign equivalence on `[0, 1 / 2)` for `beta(r) = 2 * p * r ^ 2 + (2 * lam + p) * r - p`:
`beta(r) ≤ 0 ↔ r ≤ derivPowerBohrRadius lam p`. -/
theorem beta_nonpos_iff {lam p r : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (hr : r ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    2 * p * r ^ 2 + (2 * lam + p) * r - p ≤ 0 ↔ r ≤ derivPowerBohrRadius lam p :=
  beta_nonpos_iff_of_nonneg hlam hp hr.1

/-- Strict positivity equivalence on `[0, 1 / 2)` for
`beta(r) = 2 * p * r ^ 2 + (2 * lam + p) * r - p`:
`0 < beta(r) ↔ derivPowerBohrRadius lam p < r`. -/
theorem beta_pos_iff {lam p r : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (hr : r ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    0 < 2 * p * r ^ 2 + (2 * lam + p) * r - p ↔ derivPowerBohrRadius lam p < r := by
  rw [← not_le, ← not_le, beta_nonpos_iff hlam hp hr]

end DerivPowerBohrRadius

/-! ### Derivative power Bohr-type inequality and sharpness across all three regimes -/

section DerivPowerBohrInequality

/-- Convergence of `∑ ‖iteratedDeriv (k + 1) f z / (k + 1)!‖ * ‖z‖ ^ (k + 1)` on `‖z‖ < 1 / 2`
for holomorphic maps `f` on `Metric.ball (0 : ℂ) 1` with `‖f w‖ < 1`. -/
theorem summable_norm_iteratedDeriv_div_factorial_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Summable
      (fun k : ℕ ↦ ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * ‖z‖ ^ (k + 1)) := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr_half : r < 1 / 2 := hz
  have hr1 : r < 1 := by linarith
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr1
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hq0 : 0 ≤ r / (1 - r) := div_nonneg hr0 h1r_pos.le
  have hq1 : r / (1 - r) < 1 := (div_lt_one h1r_pos).mpr (by linarith)
  set C : ℝ := (1 - ‖f z‖ ^ 2) / (1 + r) * (r / (1 - r))
  have hgeom : Summable (fun k : ℕ ↦ C * (r / (1 - r)) ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have hschur : Complex.IsDiskSchur f := isDiskSchur_of_forall_norm_lt_one hf hlt
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 (k + 1)))
    (fun k ↦ ?_) hgeom
  have hdp := daiPan_iteratedDeriv_div_factorial_le hschur (Nat.le_add_left 1 k) hz_ball
  rw [show ‖z‖ = r from rfl] at hdp
  have hmul := mul_le_mul_of_nonneg_right hdp (pow_nonneg hr0 (k + 1))
  refine hmul.trans_eq ?_
  dsimp [C]
  rw [pow_succ' r k, pow_succ' (1 - r) k, div_pow]
  field_simp [h1r_pos.ne', (show (0 : ℝ) < 1 + r by linarith).ne']

/-- **Two-parameter derivative power Bohr-type inequality**: for every holomorphic map `f` on
`Metric.ball (0 : ℂ) 1` with `‖f w‖ < 1` on `Metric.ball (0 : ℂ) 1`, every `lam > 0`, every
`p ∈ (0, 1]`, and every `z : ℂ` with `‖z‖ ≤ derivPowerBohrRadius lam p`,
`‖f z‖ ^ p + lam * ∑' k, ‖iteratedDeriv (k + 1) f z / (k + 1)!‖ * ‖z‖ ^ (k + 1) ≤ 1`. -/
theorem derivPowerBohr_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) {lam p : ℝ} (hlam : 0 < lam)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ derivPowerBohrRadius lam p) :
    ‖f z‖ ^ p +
      lam * ∑' k : ℕ,
        ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * ‖z‖ ^ (k + 1) ≤ 1 := by
  set r : ℝ := ‖z‖
  set a : ℝ := ‖f 0‖
  have hR_lt : derivPowerBohrRadius lam p < 1 / 2 := derivPowerBohrRadius_lt_half hlam hp.1
  have hr_half : r < 1 / 2 := hz.trans_lt hR_lt
  have hr1 : r < 1 := by linarith
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr1
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := hlt 0 (mem_ball_self one_pos)
  rcases eq_or_lt_of_le (norm_nonneg z) with hr0 | hr_pos
  · have hr0' : r = 0 := hr0.symm
    have hsum0 : (∑' k : ℕ,
        ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * r ^ (k + 1)) = 0 := by
      simp [hr0']
    have hfz0 : f z = f 0 := by
      have hz0 : z = 0 := norm_eq_zero.mp hr0.symm
      rw [hz0]
    change ‖f z‖ ^ p +
        lam * ∑' k : ℕ, ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * r ^ (k + 1) ≤ 1
    rw [hsum0, mul_zero, add_zero, hfz0]
    exact Real.rpow_le_one ha0 ha1.le hp.1.le
  · have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
    have h12r_pos : 0 < 1 - 2 * r := by linarith
    have h1pr_pos : 0 < 1 + r := by linarith
    have hq0 : 0 ≤ r / (1 - r) := div_nonneg hr_pos.le h1r_pos.le
    have hq1 : r / (1 - r) < 1 := (div_lt_one h1r_pos).mpr (by linarith)
    set C : ℝ := (1 - ‖f z‖ ^ 2) / (1 + r) * (r / (1 - r))
    have hsum_f := summable_norm_iteratedDeriv_div_factorial_mul_pow hf hlt hr_half
    have hgeom : Summable (fun k : ℕ ↦ C * (r / (1 - r)) ^ k) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left C
    have hschur : Complex.IsDiskSchur f := isDiskSchur_of_forall_norm_lt_one hf hlt
    have htail_le :
        ∑' k : ℕ, ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * r ^ (k + 1) ≤
          r / ((1 + r) * (1 - 2 * r)) * (1 - ‖f z‖ ^ 2) := by
      refine (hsum_f.tsum_le_tsum (fun k ↦ ?_) hgeom).trans_eq ?_
      · have hdp := daiPan_iteratedDeriv_div_factorial_le hschur (Nat.le_add_left 1 k) hz_ball
        rw [show ‖z‖ = r from rfl] at hdp
        have hmul := mul_le_mul_of_nonneg_right hdp (pow_nonneg hr_pos.le (k + 1))
        change ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * r ^ (k + 1) ≤
          C * (r / (1 - r)) ^ k
        refine hmul.trans_eq ?_
        dsimp [C]
        rw [pow_succ' r k, pow_succ' (1 - r) k, div_pow]
        field_simp [h1r_pos.ne', h1pr_pos.ne']
      · rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        dsimp [C]
        have hsub : 1 - r / (1 - r) = (1 - 2 * r) / (1 - r) := by
          field_simp [h1r_pos.ne']
          ring
        rw [hsub, inv_div]
        field_simp [h1r_pos.ne', h1pr_pos.ne', h12r_pos.ne']
    set A : ℝ := lam * r / ((1 + r) * (1 - 2 * r))
    have hA_nn : 0 ≤ A := by positivity
    have hbeta : 2 * p * r ^ 2 + (2 * lam + p) * r - p ≤ 0 :=
      (beta_nonpos_iff hlam hp.1 ⟨hr_pos.le, hr_half⟩).mpr hz
    have hA_le : A ≤ p / 2 := by
      dsimp [A]
      rw [div_le_div_iff₀ (mul_pos h1pr_pos h12r_pos) two_pos]
      nlinarith
    have hstep1 : ‖f z‖ ^ p +
        lam * ∑' k : ℕ, ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * r ^ (k + 1) ≤
          phiAux p A ‖f z‖ := by
      rw [phiAux_apply]
      have hmul : lam * (r / ((1 + r) * (1 - 2 * r)) * (1 - ‖f z‖ ^ 2)) =
          A * (1 - ‖f z‖ ^ 2) := by
        dsimp [A]
        ring
      nlinarith [mul_le_mul_of_nonneg_left htail_le hlam.le]
    have hpick : ‖f z‖ ≤ (a + r) / (1 + a * r) := by
      simpa [add_comm, a, r] using schwarzPick_norm_le hf hlt hz_ball
    have h1ar_pos : 0 < 1 + a * r := by positivity
    have har_pos : 0 < a + r := by linarith
    have har_le1 : (a + r) / (1 + a * r) ≤ 1 := (div_le_one h1ar_pos).mpr (by nlinarith)
    have hmono := monotoneOn_phiAux_of_nonneg ⟨hp.1, by linarith [hp.2]⟩ ⟨hA_nn, hA_le⟩
    have hphi_le : phiAux p A ‖f z‖ ≤ phiAux p A ((a + r) / (1 + a * r)) :=
      hmono ⟨norm_nonneg _, (hlt z hz_ball).le⟩ ⟨div_nonneg har_pos.le h1ar_pos.le, har_le1⟩
        hpick
    have hphi_eq : phiAux p A ((a + r) / (1 + a * r)) =
        ((a + r) / (1 + a * r)) ^ p +
          lam * (1 - a ^ 2) * r * (1 - r) / ((1 - 2 * r) * (1 + a * r) ^ 2) := by
      rw [phiAux_apply]
      dsimp [A]
      have hsq : 1 - ((a + r) / (1 + a * r)) ^ 2 =
          (1 - a ^ 2) * (1 - r ^ 2) / (1 + a * r) ^ 2 := by
        field_simp [h1ar_pos.ne']
        ring
      rw [hsq]
      field_simp [h1ar_pos.ne', h1pr_pos.ne', h12r_pos.ne']
      ring
    have hmvt_ge := rpow_sub_rpow_ge_right (x := 1 + a * r) (y := a + r) har_pos
      (by nlinarith) hp.1 hp.2
    rw [show (1 + a * r) - (a + r) = (1 - a) * (1 - r) by ring] at hmvt_ge
    let α : ℝ → ℝ := fun x ↦ lam * (1 + x) * r - p * (1 - 2 * r) * (1 + x * r)
    have hα_le : α a ≤ 0 := by
      rcases le_or_gt 0 (2 * p * r ^ 2 + r * (lam - p)) with hpos | hneg
      · have hid : α a = α 1 - (1 - a) * (2 * p * r ^ 2 + r * (lam - p)) := by
          dsimp [α]; ring
        have hα1 : α 1 = 2 * p * r ^ 2 + (2 * lam + p) * r - p := by dsimp [α]; ring
        rw [hid, hα1]
        nlinarith [mul_nonneg (show 0 ≤ 1 - a by linarith) hpos]
      · have hslope : 2 * p * r + lam - p < 0 := by
          have hfact : r * (2 * p * r + lam - p) = 2 * p * r ^ 2 + r * (lam - p) := by ring
          rw [← hfact] at hneg
          exact neg_of_mul_neg_right hneg hr_pos.le
        have hid : α a = α 0 + a * (2 * p * r ^ 2 + r * (lam - p)) := by
          dsimp [α]; ring
        have hα0 : α 0 = (lam + 2 * p) * r - p := by dsimp [α]; ring
        have h2p_α0 : 2 * p * ((lam + 2 * p) * r - p) =
            (lam + 2 * p) * (2 * p * r + lam - p) - (lam ^ 2 + p * lam) := by ring
        have hα0_neg : (lam + 2 * p) * r - p < 0 := by
          have hp0 : 0 < p := hp.1
          have h1 : (lam + 2 * p) * (2 * p * r + lam - p) < 0 :=
            mul_neg_of_pos_of_neg (by linarith) hslope
          have h2 : 0 < lam ^ 2 + p * lam := by positivity
          have h3 : 2 * p * ((lam + 2 * p) * r - p) < 0 := by linarith
          exact neg_of_mul_neg_right h3 (by linarith)
        rw [hid, hα0]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ha0 hneg.le]
    have hpow2 : (1 + a * r) ^ (p - 1) = (1 + a * r) ^ (p - 2) * (1 + a * r) := by
      rw [← Real.rpow_add_one h1ar_pos.ne', show p - 2 + 1 = p - 1 by ring]
    have hG_nonpos : (1 - 2 * r) * ((a + r) ^ p - (1 + a * r) ^ p) +
        lam * (1 - a ^ 2) * r * (1 - r) * (1 + a * r) ^ (p - 2) ≤ 0 := by
      have h1 : (1 - 2 * r) * ((a + r) ^ p - (1 + a * r) ^ p) ≤
          -(1 - 2 * r) * (p * (1 + a * r) ^ (p - 1) * ((1 - a) * (1 - r))) := by
        nlinarith [mul_le_mul_of_nonneg_left hmvt_ge h12r_pos.le]
      have h2 : -(1 - 2 * r) * (p * (1 + a * r) ^ (p - 1) * ((1 - a) * (1 - r))) +
          lam * (1 - a ^ 2) * r * (1 - r) * (1 + a * r) ^ (p - 2) =
          (1 - a) * (1 + a * r) ^ (p - 2) * (1 - r) * α a := by
        rw [hpow2]
        dsimp [α]
        ring
      have hfac_nn : 0 ≤ (1 - a) * (1 + a * r) ^ (p - 2) * (1 - r) :=
        mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg h1ar_pos.le _)) h1r_pos.le
      exact (by linarith : _ ≤ _).trans (mul_nonpos_of_nonneg_of_nonpos hfac_nn hα_le)
    have hden_pos : 0 < (1 - 2 * r) * (1 + a * r) ^ p :=
      mul_pos h12r_pos (Real.rpow_pos_of_pos h1ar_pos p)
    have hpow_div : (1 + a * r) ^ p / (1 + a * r) ^ 2 = (1 + a * r) ^ (p - 2) := by
      rw [← Real.rpow_natCast (1 + a * r) 2, ← Real.rpow_sub h1ar_pos]
      norm_num
    have hrhs_le : ((a + r) / (1 + a * r)) ^ p +
        lam * (1 - a ^ 2) * r * (1 - r) / ((1 - 2 * r) * (1 + a * r) ^ 2) ≤ 1 := by
      rw [Real.div_rpow har_pos.le h1ar_pos.le, ← sub_nonpos]
      have hpow_nz : (1 + a * r) ^ p ≠ 0 := (Real.rpow_pos_of_pos h1ar_pos p).ne'
      have h12_nz : 1 - 2 * r ≠ 0 := h12r_pos.ne'
      have hid : (((a + r) ^ p / (1 + a * r) ^ p +
            lam * (1 - a ^ 2) * r * (1 - r) / ((1 - 2 * r) * (1 + a * r) ^ 2)) - 1) *
          ((1 - 2 * r) * (1 + a * r) ^ p) =
          (1 - 2 * r) * ((a + r) ^ p - (1 + a * r) ^ p) +
            lam * (1 - a ^ 2) * r * (1 - r) * ((1 + a * r) ^ p / (1 + a * r) ^ 2) := by
        have h1 : ((a + r) ^ p / (1 + a * r) ^ p - 1) * ((1 - 2 * r) * (1 + a * r) ^ p) =
            (1 - 2 * r) * ((a + r) ^ p - (1 + a * r) ^ p) := by
          calc ((a + r) ^ p / (1 + a * r) ^ p - 1) * ((1 - 2 * r) * (1 + a * r) ^ p)
              = (1 - 2 * r) * ((a + r) ^ p / (1 + a * r) ^ p * (1 + a * r) ^ p -
                  (1 + a * r) ^ p) := by ring
            _ = (1 - 2 * r) * ((a + r) ^ p - (1 + a * r) ^ p) := by
                  rw [div_mul_cancel₀ _ hpow_nz]
        have h2 : (lam * (1 - a ^ 2) * r * (1 - r) / ((1 - 2 * r) * (1 + a * r) ^ 2)) *
            ((1 - 2 * r) * (1 + a * r) ^ p) =
            lam * (1 - a ^ 2) * r * (1 - r) * ((1 + a * r) ^ p / (1 + a * r) ^ 2) := by
          rw [div_mul_eq_div_div]
          calc ((lam * (1 - a ^ 2) * r * (1 - r) / (1 - 2 * r)) / (1 + a * r) ^ 2) *
                ((1 - 2 * r) * (1 + a * r) ^ p)
              = lam * (1 - a ^ 2) * r * (1 - r) * ((1 - 2 * r) / (1 - 2 * r)) *
                  ((1 + a * r) ^ p / (1 + a * r) ^ 2) := by ring
            _ = lam * (1 - a ^ 2) * r * (1 - r) * ((1 + a * r) ^ p / (1 + a * r) ^ 2) := by
                  rw [div_self h12_nz, mul_one]
        linarith
      rw [hpow_div] at hid
      exact nonpos_of_mul_nonpos_left (hid.symm ▸ hG_nonpos) hden_pos
    exact hstep1.trans (hphi_le.trans (hphi_eq ▸ hrhs_le))

private lemma diskMoebiusSub_iteratedDeriv_tsum {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (h2ar : 2 * a * r < 1) :
    Summable (fun k : ℕ ↦
      ‖iteratedDeriv (k + 1) (Complex.diskMoebiusSub a) (r : ℂ) /
        ((k + 1).factorial : ℂ)‖ * ‖(r : ℂ)‖ ^ (k + 1)) ∧
      (∑' k : ℕ,
        ‖iteratedDeriv (k + 1) (Complex.diskMoebiusSub a) (r : ℂ) /
          ((k + 1).factorial : ℂ)‖ * ‖(r : ℂ)‖ ^ (k + 1)) =
        (1 - a ^ 2) * r / ((1 - a * r) * (1 - 2 * a * r)) := by
  have har_pos : 0 < 1 - a * r := by nlinarith
  have h2ar_pos : 0 < 1 - 2 * a * r := sub_pos.mpr h2ar
  have hq0 : 0 ≤ a * r / (1 - a * r) := div_nonneg (mul_nonneg ha0 hr0) har_pos.le
  have hq1 : a * r / (1 - a * r) < 1 := (div_lt_one har_pos).mpr (by linarith)
  have hterm : (fun k : ℕ ↦
      ‖iteratedDeriv (k + 1) (Complex.diskMoebiusSub a) (r : ℂ) /
        ((k + 1).factorial : ℂ)‖ * ‖(r : ℂ)‖ ^ (k + 1)) =
      fun k : ℕ ↦ ((1 - a ^ 2) * r / (1 - a * r) ^ 2) * (a * r / (1 - a * r)) ^ k := by
    ext k
    rw [norm_div, Complex.norm_natCast,
      Complex.norm_iteratedDeriv_diskMoebiusSub_div_factorial ⟨ha0, ha1⟩ ⟨hr0, hr1⟩
        (Nat.le_add_left 1 k),
      Nat.add_sub_cancel, Complex.norm_real, Real.norm_of_nonneg hr0, pow_succ', div_pow, mul_pow]
    field_simp [har_pos.ne']
    ring
  rw [hterm]
  refine ⟨(summable_geometric_of_lt_one hq0 hq1).mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hsub : 1 - a * r / (1 - a * r) = (1 - 2 * a * r) / (1 - a * r) := by
    field_simp [har_pos.ne']
    ring
  rw [hsub, inv_div]
  field_simp [har_pos.ne', h2ar_pos.ne']

private lemma derivPowerBohr_sharp_lt_half {lam p r : ℝ} (hlam : 0 < lam)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hr_lo : derivPowerBohrRadius lam p < r) (hr_hi : r < 1 / 2) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, r < a ∧ 2 * a * r < 1 ∧
      1 < ((a - r) / (1 - a * r)) ^ p +
        lam * ((1 - a ^ 2) * r / ((1 - a * r) * (1 - 2 * a * r))) := by
  have hr0 : 0 < r := (derivPowerBohrRadius_pos hlam hp.1).trans hr_lo
  have hbeta_pos : 0 < 2 * p * r ^ 2 + (2 * lam + p) * r - p :=
    (beta_pos_iff hlam hp.1 ⟨hr0.le, hr_hi⟩).mpr hr_lo
  let br : ℝ → ℝ := fun a ↦
    lam * (1 + a) * r * (1 - a * r) ^ (p - 1) - p * (1 - 2 * a * r) * (1 + r) * (a - r) ^ (p - 1)
  have hcont : ContinuousAt br 1 := by
    have h1r_ne : (1 : ℝ) - 1 * r ≠ 0 := by linarith
    have har_ne : (1 : ℝ) - r ≠ 0 := by linarith
    have h1 : ContinuousAt (fun a : ℝ ↦ lam * (1 + a) * r * (1 - a * r) ^ (p - 1)) 1 :=
      ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul
        continuousAt_const).mul
        ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const
          (Or.inl (by simpa using h1r_ne)))
    have h2 : ContinuousAt
        (fun a : ℝ ↦ p * (1 - 2 * a * r) * (1 + r) * (a - r) ^ (p - 1)) 1 :=
      ((continuousAt_const.mul (continuousAt_const.sub
        ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))).mul
        continuousAt_const).mul
        ((continuousAt_id.sub continuousAt_const).rpow_const (Or.inl (by simpa using har_ne)))
    exact h1.sub h2
  have hbr1 : 0 < br 1 := by
    have heq : br 1 = (1 - r) ^ (p - 1) * (2 * p * r ^ 2 + (2 * lam + p) * r - p) := by
      dsimp [br]
      rw [one_mul]
      ring
    rw [heq]
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) hbeta_pos
  have hmem : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo r 1 := Ioo_mem_nhdsLT (show r < 1 by linarith)
  have hev : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo r 1 ∧ 0 < br a :=
    hmem.and ((hcont.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hbr1))
  obtain ⟨a, ha_oo, hbra⟩ := hev.exists
  have ha0 : 0 < a := hr0.trans ha_oo.1
  have h2ar : 2 * a * r < 1 := by nlinarith [ha_oo.2]
  have har_sub_pos : 0 < a - r := sub_pos.mpr ha_oo.1
  have h1ar_pos : 0 < 1 - a * r := by nlinarith [ha_oo.2]
  have h12ar_pos : 0 < 1 - 2 * a * r := sub_pos.mpr h2ar
  have hmvt := rpow_sub_rpow_le_left (x := 1 - a * r) (y := a - r) har_sub_pos
    (by nlinarith [ha_oo.2]) hp.1 hp.2
  rw [show (1 - a * r) - (a - r) = (1 - a) * (1 + r) by ring] at hmvt
  have hQ_ge : (1 - a) * br a ≤
      (1 - 2 * a * r) * ((a - r) ^ p - (1 - a * r) ^ p) +
        lam * (1 - a ^ 2) * r * (1 - a * r) ^ (p - 1) := by
    dsimp [br]
    nlinarith [mul_le_mul_of_nonneg_left hmvt h12ar_pos.le]
  have hQ_pos : 0 < (1 - 2 * a * r) * ((a - r) ^ p - (1 - a * r) ^ p) +
      lam * (1 - a ^ 2) * r * (1 - a * r) ^ (p - 1) :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr ha_oo.2) hbra) hQ_ge
  have hden_pos : 0 < (1 - 2 * a * r) * (1 - a * r) ^ p :=
    mul_pos h12ar_pos (Real.rpow_pos_of_pos h1ar_pos p)
  have hpow : (1 - a * r) ^ (p - 1) = (1 - a * r) ^ p / (1 - a * r) := by
    rw [Real.rpow_sub_one h1ar_pos.ne']
  have hpow_nz : (1 - a * r) ^ p ≠ 0 := (Real.rpow_pos_of_pos h1ar_pos p).ne'
  have h12_nz : 1 - 2 * a * r ≠ 0 := h12ar_pos.ne'
  have hid : (((a - r) / (1 - a * r)) ^ p +
        lam * ((1 - a ^ 2) * r / ((1 - a * r) * (1 - 2 * a * r))) - 1) *
      ((1 - 2 * a * r) * (1 - a * r) ^ p) =
      (1 - 2 * a * r) * ((a - r) ^ p - (1 - a * r) ^ p) +
        lam * (1 - a ^ 2) * r * ((1 - a * r) ^ p / (1 - a * r)) := by
    rw [Real.div_rpow har_sub_pos.le h1ar_pos.le]
    have h1 : ((a - r) ^ p / (1 - a * r) ^ p - 1) * ((1 - 2 * a * r) * (1 - a * r) ^ p) =
        (1 - 2 * a * r) * ((a - r) ^ p - (1 - a * r) ^ p) := by
      calc ((a - r) ^ p / (1 - a * r) ^ p - 1) * ((1 - 2 * a * r) * (1 - a * r) ^ p)
          = (1 - 2 * a * r) * ((a - r) ^ p / (1 - a * r) ^ p * (1 - a * r) ^ p -
              (1 - a * r) ^ p) := by ring
        _ = (1 - 2 * a * r) * ((a - r) ^ p - (1 - a * r) ^ p) := by
              rw [div_mul_cancel₀ _ hpow_nz]
    have h2 : lam * ((1 - a ^ 2) * r / ((1 - a * r) * (1 - 2 * a * r))) *
        ((1 - 2 * a * r) * (1 - a * r) ^ p) =
        lam * (1 - a ^ 2) * r * ((1 - a * r) ^ p / (1 - a * r)) := by
      rw [div_mul_eq_div_div]
      calc lam * (((1 - a ^ 2) * r / (1 - a * r)) / (1 - 2 * a * r)) *
            ((1 - 2 * a * r) * (1 - a * r) ^ p)
          = lam * (1 - a ^ 2) * r * ((1 - 2 * a * r) / (1 - 2 * a * r)) *
              ((1 - a * r) ^ p / (1 - a * r)) := by ring
        _ = lam * (1 - a ^ 2) * r * ((1 - a * r) ^ p / (1 - a * r)) := by
              rw [div_self h12_nz, mul_one]
    linarith
  rw [← hpow] at hid
  refine ⟨a, ⟨ha0, ha_oo.2⟩, ha_oo.1, h2ar, ?_⟩
  rw [← sub_pos]
  exact pos_of_mul_pos_left (hid.symm ▸ hQ_pos) hden_pos.le

private lemma derivPowerBohr_sharp_eq_half {lam p : ℝ} (hlam : 0 < lam)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, 1 / 2 < a ∧ 2 * a * (1 / 2 : ℝ) < 1 ∧
      1 < ((a - 1 / 2) / (1 - a * (1 / 2))) ^ p +
        lam * ((1 - a ^ 2) * (1 / 2) / ((1 - a * (1 / 2)) * (1 - 2 * a * (1 / 2)))) := by
  let b : ℝ := max (1 / 2) ((3 - lam) / (3 + lam))
  have hb_lt1 : b < 1 := max_lt (by norm_num) ((div_lt_one (by linarith)).mpr (by linarith))
  let a : ℝ := (1 + b) / 2
  have ha_half : 1 / 2 < a := by
    dsimp [a]
    linarith [le_max_left (1 / 2 : ℝ) ((3 - lam) / (3 + lam))]
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have ha_bound : (3 - lam) / (3 + lam) < a :=
    (le_max_right (1 / 2 : ℝ) ((3 - lam) / (3 + lam))).trans_lt (by dsimp [a]; linarith)
  have h3lam : 3 - lam < (3 + lam) * a := by
    linarith [(div_lt_iff₀ (show 0 < 3 + lam by linarith)).mp ha_bound]
  have h1a2_pos : 0 < 1 - a / 2 := by linarith
  have hx0 : 0 ≤ (a - 1 / 2) / (1 - a * (1 / 2)) :=
    div_nonneg (by linarith) (by linarith)
  have hx1 : (a - 1 / 2) / (1 - a * (1 / 2)) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  have hrpow_ge : (a - 1 / 2) / (1 - a * (1 / 2)) ≤ ((a - 1 / 2) / (1 - a * (1 / 2))) ^ p := by
    by_cases hx0_eq : (a - 1 / 2) / (1 - a * (1 / 2)) = 0
    · rw [hx0_eq, Real.zero_rpow hp.1.ne']
    · have hx_pos : 0 < (a - 1 / 2) / (1 - a * (1 / 2)) :=
        lt_of_le_of_ne hx0 (Ne.symm hx0_eq)
      simpa using Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hp.2
  have hsecond : lam * ((1 - a ^ 2) * (1 / 2) / ((1 - a * (1 / 2)) * (1 - 2 * a * (1 / 2)))) =
      lam * (1 + a) / (2 - a) := by
    have h1a_ne : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.ne'
    have h2a_ne : 2 - a ≠ 0 := by linarith
    field_simp [h1a_ne, h2a_ne]
    ring
  have hfirst : (a - 1 / 2) / (1 - a * (1 / 2)) = (2 * a - 1) / (2 - a) := by
    have h2a_ne : 2 - a ≠ 0 := by linarith
    field_simp [h2a_ne]
  have hsum_gt : 1 < (2 * a - 1) / (2 - a) + lam * (1 + a) / (2 - a) := by
    have h2a_pos : 0 < 2 - a := by linarith
    rw [← add_div, one_lt_div h2a_pos]
    linarith
  refine ⟨a, ⟨ha0, ha1⟩, ha_half, by linarith, ?_⟩
  linarith [hfirst, hsecond]

private lemma derivPowerBohr_sharp_gt_half {lam p r : ℝ} (hlam : 0 < lam)
    (_hp : p ∈ Set.Ioc (0 : ℝ) 1) (hr_half : 1 / 2 < r) (hr1 : r < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, 2 * a * r < 1 ∧
      1 < (|a - r| / (1 - a * r)) ^ p +
        lam * ((1 - a ^ 2) * r / ((1 - a * r) * (1 - 2 * a * r))) := by
  have hr0 : 0 < r := by linarith
  have h4r2_pos : 0 < 4 * r ^ 2 - 1 := by nlinarith
  let δ : ℝ := min (1 / 2) (lam * (4 * r ^ 2 - 1) / (16 * r))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_bd : δ ≤ lam * (4 * r ^ 2 - 1) / (16 * r) := min_le_right _ _
  let a : ℝ := (1 - δ) / (2 * r)
  have ha0 : 0 < a := div_pos (by linarith) (by positivity)
  have ha_lt_inv : a < 1 / (2 * r) := by
    dsimp [a]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hinv_lt1 : 1 / (2 * r) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ha1 : a < 1 := ha_lt_inv.trans hinv_lt1
  have h2ar : 2 * a * r = 1 - δ := by
    dsimp [a]
    field_simp [hr0.ne']
  have har_lt : a * r < 1 / 2 := by linarith
  have h1ar_pos : 0 < 1 - a * r := by linarith
  have h1ar_lt1 : 1 - a * r < 1 := by nlinarith [ha0, hr0]
  have ha2_lt : a ^ 2 < 1 / (4 * r ^ 2) := by
    have hsq : a ^ 2 < (1 / (2 * r)) ^ 2 := by nlinarith [ha0, ha_lt_inv]
    refine hsq.trans_eq ?_
    ring
  have h1a2_gt : (4 * r ^ 2 - 1) / (4 * r ^ 2) < 1 - a ^ 2 := by
    have hid : 1 - 1 / (4 * r ^ 2) = (4 * r ^ 2 - 1) / (4 * r ^ 2) := by
      field_simp [hr0.ne']
    linarith
  have hnum_gt : lam * (4 * r ^ 2 - 1) / (4 * r) < lam * (1 - a ^ 2) * r := by
    have hmul : lam * ((4 * r ^ 2 - 1) / (4 * r ^ 2)) * r < lam * (1 - a ^ 2) * r := by
      nlinarith [mul_pos hlam hr0]
    refine lt_of_eq_of_lt ?_ hmul
    field_simp [hr0.ne']
  have hden_lt : (1 - a * r) * (1 - 2 * a * r) < lam * (4 * r ^ 2 - 1) / (16 * r) := by
    rw [h2ar, sub_sub_cancel]
    calc (1 - a * r) * δ < 1 * δ := mul_lt_mul_of_pos_right h1ar_lt1 hδ_pos
      _ = δ := one_mul δ
      _ ≤ lam * (4 * r ^ 2 - 1) / (16 * r) := hδ_bd
  have hden_pos : 0 < (1 - a * r) * (1 - 2 * a * r) := by rw [h2ar, sub_sub_cancel]; positivity
  have hfrac_gt : 4 < lam * ((1 - a ^ 2) * r / ((1 - a * r) * (1 - 2 * a * r))) := by
    have h1 : 4 * ((1 - a * r) * (1 - 2 * a * r)) < lam * (1 - a ^ 2) * r := by
      have h4 : 4 * (lam * (4 * r ^ 2 - 1) / (16 * r)) = lam * (4 * r ^ 2 - 1) / (4 * r) := by
        ring
      linarith
    rw [show lam * ((1 - a ^ 2) * r / ((1 - a * r) * (1 - 2 * a * r))) =
        (lam * (1 - a ^ 2) * r) / ((1 - a * r) * (1 - 2 * a * r)) by ring, lt_div_iff₀ hden_pos]
    exact h1
  have hpow_nn : 0 ≤ (|a - r| / (1 - a * r)) ^ p :=
    Real.rpow_nonneg (div_nonneg (abs_nonneg _) h1ar_pos.le) p
  exact ⟨a, ⟨ha0, ha1⟩, by linarith, by linarith⟩

/-- **Sharpness of `derivPowerBohrRadius lam p` with explicit summability**: for every `lam > 0`,
`p ∈ (0, 1]`, and `r ∈ (derivPowerBohrRadius lam p, 1)`, there exist a holomorphic strict self-map
`f` of `Metric.ball (0 : ℂ) 1` and a point `z` with `‖z‖ = r` for which the derivative power Bohr
series is summable and strictly exceeds `1`. -/
theorem derivPowerBohr_sharp {lam p r : ℝ} (hlam : 0 < lam)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hr : r ∈ Set.Ioo (derivPowerBohrRadius lam p) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧ ‖z‖ = r ∧
      Summable (fun k : ℕ ↦
        ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * ‖z‖ ^ (k + 1)) ∧
      1 < ‖f z‖ ^ p +
        lam * ∑' k : ℕ,
          ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * ‖z‖ ^ (k + 1) := by
  have hr0 : 0 < r := (derivPowerBohrRadius_pos hlam hp.1).trans hr.1
  have hr1 : r < 1 := hr.2
  have hex : ∃ a ∈ Set.Ioo (0 : ℝ) 1, 2 * a * r < 1 ∧
      1 < (|a - r| / (1 - a * r)) ^ p +
        lam * ((1 - a ^ 2) * r / ((1 - a * r) * (1 - 2 * a * r))) := by
    rcases lt_trichotomy r (1 / 2) with hr_lt | rfl | hr_gt
    · obtain ⟨a, ha, har, h2ar, hgt⟩ := derivPowerBohr_sharp_lt_half hlam hp hr.1 hr_lt
      refine ⟨a, ha, h2ar, ?_⟩
      rwa [abs_of_pos (sub_pos.mpr har)]
    · obtain ⟨a, ha, har, h2ar, hgt⟩ := derivPowerBohr_sharp_eq_half hlam hp
      refine ⟨a, ha, h2ar, ?_⟩
      rwa [abs_of_pos (sub_pos.mpr har)]
    · exact derivPowerBohr_sharp_gt_half hlam hp hr_gt hr1
  rcases hex with ⟨a, ha, h2ar, hgt⟩
  have ha_oo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  obtain ⟨hsum, htsum⟩ := diskMoebiusSub_iteratedDeriv_tsum ha.1.le ha.2 hr0.le hr1 h2ar
  have h1ar_pos : 0 < 1 - a * r := by nlinarith [ha.2, hr1]
  have hfz_norm : ‖Complex.diskMoebiusSub a (r : ℂ)‖ = |a - r| / (1 - a * r) := by
    rw [Complex.diskMoebiusSub_apply]
    have hcast : ((a : ℂ) - (r : ℂ)) / (1 - (a : ℂ) * (r : ℂ)) =
        (((a - r) / (1 - a * r) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h1ar_pos]
  refine ⟨Complex.diskMoebiusSub a, (r : ℂ),
    (Complex.isDiskSchur_diskMoebiusSub ⟨ha_oo.1.le, ha_oo.2.le⟩).differentiableOn,
    fun w hw ↦ mem_ball_zero_iff.mp (Complex.mapsTo_ball_diskMoebiusSub ha_oo hw),
    by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le], hsum, ?_⟩
  rw [hfz_norm, htsum]
  exact hgt

/-- **Sharpness of `derivPowerBohrRadius lam p`**: existential witness without the summability
conjunct, obtained directly from `derivPowerBohr_sharp`. -/
theorem derivPowerBohr_sharp' {lam p r : ℝ} (hlam : 0 < lam)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hr : r ∈ Set.Ioo (derivPowerBohrRadius lam p) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧ ‖z‖ = r ∧
      1 < ‖f z‖ ^ p +
        lam * ∑' k : ℕ,
          ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * ‖z‖ ^ (k + 1) := by
  obtain ⟨f, z, hf, hlt, hz, _, hgt⟩ := derivPowerBohr_sharp hlam hp hr
  exact ⟨f, z, hf, hlt, hz, hgt⟩

end DerivPowerBohrInequality

end Papers.arxiv_2502_02828
