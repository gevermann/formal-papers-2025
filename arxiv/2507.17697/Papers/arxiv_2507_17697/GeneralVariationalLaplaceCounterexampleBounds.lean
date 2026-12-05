module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2507_17697.GeneralVariationalLaplaceCounterexampleDerivs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Score Bounds and `L¹`/`L²` Regularity for the Shrinking-Scale Counterexample

This module establishes the logarithmic marginal derivatives `ceG` and `ceDG`, their support,
symmetry, pointwise and envelope bounds, `L²(P₀)` integrability of `ceScore`, zero score mean,
unit Fisher information `I(0) = 1`, and expected score derivative `-1` at `θ = 0` for the
shrinking-scale counterexample model in Janis Keck, *Frequentist Asymptotics of Variational
Laplace* (`arXiv:2507.17697`).

## Main declarations

* `Papers.arxiv_2507_17697.ceG`, `Papers.arxiv_2507_17697.ceDG`: first and second logarithmic
  `θ`-derivatives of `qY`, with `hasDerivAt_ceG`, `hasDerivAt_ceScore`, `ceG_zero`, `ceDG_zero`,
  `ceG_neg`, `ceDG_neg`, support vanishing lemmas, measurability, and `differentiable_ceDG`.
* `Papers.arxiv_2507_17697.abs_ceDerivQ_le_inv_abs`,
  `Papers.arxiv_2507_17697.abs_ceG_le_inv_abs`,
  `Papers.arxiv_2507_17697.abs_ceG_le_four_ceEnvY`,
  `Papers.arxiv_2507_17697.abs_ceDG_le_inv_sq`: parameter-dependent and `ceEnvY`-dominated
  pointwise bounds.
* `Papers.arxiv_2507_17697.integrable_ceEnvY_gaussianReal`,
  `Papers.arxiv_2507_17697.memLp_two_ceG`, `Papers.arxiv_2507_17697.integrable_ceG`,
  `Papers.arxiv_2507_17697.integrable_ceDG`,
  `Papers.arxiv_2507_17697.memLp_two_ceScore_P0_single`,
  `Papers.arxiv_2507_17697.integral_ceScore_zero_eq_zero`,
  `Papers.arxiv_2507_17697.integral_sq_ceScore_zero_eq_one`,
  `Papers.arxiv_2507_17697.integral_deriv_ceScore_zero_eq_neg_one`: `L²`/`L¹` regularity, zero
  score mean, Fisher information `I(0) = 1`, and expected score slope `-1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_17697

/-! ### 1. Logarithmic Marginal Derivatives `ceG` and `ceDG` -/

/-- Logarithmic `θ`-derivative of the `y`-marginal density `qY`:
`ceG θ y = (∂_θ qY θ y) / qY θ y`. -/
noncomputable def ceG (θ y : ℝ) : ℝ := deriv (fun t ↦ qY t y) θ / qY θ y

/-- Unfolding lemma for `ceG`. -/
theorem ceG_def (θ y : ℝ) : ceG θ y = deriv (fun t ↦ qY t y) θ / qY θ y := by rfl

/-- Explicit expression `ceG θ y = ceDerivQ θ y / qY θ y`. -/
theorem ceG_eq (θ y : ℝ) : ceG θ y = ceDerivQ θ y / qY θ y := by
  rw [ceG_def, (hasDerivAt_qY θ y).deriv]

/-- Second logarithmic `θ`-derivative of `qY`: `ceDG θ y = ∂_θ ceG θ y`. -/
noncomputable def ceDG (θ y : ℝ) : ℝ := deriv (fun t ↦ ceG t y) θ

/-- Unfolding lemma for `ceDG`. -/
theorem ceDG_def (θ y : ℝ) : ceDG θ y = deriv (fun t ↦ ceG t y) θ := by rfl

private lemma hasDerivAt_ceG_explicit (θ y : ℝ) :
    HasDerivAt (fun t ↦ ceG t y)
      ((ceDeriv2Q θ y * qY θ y - ceDerivQ θ y ^ 2) / (qY θ y) ^ 2) θ := by
  rw [show (fun t ↦ ceG t y) = fun t ↦ ceDerivQ t y / qY t y from funext fun t ↦ ceG_eq t y]
  exact ((hasDerivAt_ceDerivQ θ y).div (hasDerivAt_qY θ y) (qY_pos θ y).ne').congr_deriv
    (by ring)

/-- Explicit quotient formula for `ceDG θ y`. -/
theorem ceDG_eq (θ y : ℝ) :
    ceDG θ y = (ceDeriv2Q θ y * qY θ y - ceDerivQ θ y ^ 2) / (qY θ y) ^ 2 :=
  (hasDerivAt_ceG_explicit θ y).deriv

/-- Derivative relation `HasDerivAt (fun t ↦ ceG t y) (ceDG θ y) θ`. -/
theorem hasDerivAt_ceG (θ y : ℝ) : HasDerivAt (fun t ↦ ceG t y) (ceDG θ y) θ :=
  (ceDG_eq θ y).symm ▸ hasDerivAt_ceG_explicit θ y

/-- Decomposition `ceScore θ (y, z) = (z - θ) + ceG θ y`. -/
theorem ceScore_eq_add_ceG (θ : ℝ) (yz : ℝ × ℝ) : ceScore θ yz = (yz.2 - θ) + ceG θ yz.1 := by
  rw [ceScore_def, ceG_def]

/-- Pointwise `θ`-derivative of `ceScore`: `∂_θ ceScore θ (y, z) = -1 + ceDG θ y`. -/
theorem hasDerivAt_ceScore (θ : ℝ) (yz : ℝ × ℝ) :
    HasDerivAt (fun t ↦ ceScore t yz) (-1 + ceDG θ yz.1) θ := by
  rw [show (fun t ↦ ceScore t yz) = fun t ↦ (yz.2 - t) + ceG t yz.1 from
    funext fun t ↦ ceScore_eq_add_ceG t yz]
  exact (((hasDerivAt_const θ yz.2).fun_sub (hasDerivAt_id' θ)).congr_deriv (by ring)).add
    (hasDerivAt_ceG θ yz.1)

/-- At `θ = 0`, `ceG 0 y = 0`. -/
@[simp] theorem ceG_zero (y : ℝ) : ceG 0 y = 0 := by simp [ceG_eq]

/-- At `θ = 0`, `ceDG 0 y = 0`. -/
@[simp] theorem ceDG_zero (y : ℝ) : ceDG 0 y = 0 := by simp [ceDG_eq]

/-- Antisymmetry of `ceG`: `ceG (-θ) y = -ceG θ y`. -/
theorem ceG_neg (θ y : ℝ) : ceG (-θ) y = -ceG θ y := by
  rw [ceG_eq, ceDerivQ_neg, qY_neg, ceG_eq, neg_div]

/-- Symmetry of `ceDG`: `ceDG (-θ) y = ceDG θ y`. -/
theorem ceDG_neg (θ y : ℝ) : ceDG (-θ) y = ceDG θ y := by
  rw [ceDG_eq, ceDeriv2Q_neg, ceDerivQ_neg, qY_neg, neg_sq, ceDG_eq]

/-- Outside `(-1/10000, 1/10000)`, `ceG θ y = 0`. -/
theorem ceG_eq_zero_of_le_abs {θ : ℝ} (hθ : 1 / 10000 ≤ |θ|) (y : ℝ) : ceG θ y = 0 := by
  rw [ceG_eq, ceDerivQ_eq_zero_of_le_abs hθ y, zero_div]

/-- Outside `(-1/10000, 1/10000)`, `ceDG θ y = 0`. -/
theorem ceDG_eq_zero_of_le_abs {θ : ℝ} (hθ : 1 / 10000 ≤ |θ|) (y : ℝ) : ceDG θ y = 0 := by
  rw [ceDG_eq, ceDeriv2Q_eq_zero_of_le_abs hθ y, ceDerivQ_eq_zero_of_le_abs hθ y]; ring

/-- Outside the bump support `y / ceScale θ ∈ (1, 3)`, `ceG θ y = 0`. -/
theorem ceG_eq_zero_of_notMem_Ioo {θ y : ℝ} (hu : y / ceScale θ ∉ Set.Ioo 1 3) : ceG θ y = 0 := by
  rw [ceG_eq, ceDerivQ_eq_zero_of_notMem_Ioo hu, zero_div]

/-- Outside the bump support `y / ceScale θ ∈ (1, 3)`, `ceDG θ y = 0`. -/
theorem ceDG_eq_zero_of_notMem_Ioo {θ y : ℝ} (hu : y / ceScale θ ∉ Set.Ioo 1 3) : ceDG θ y = 0 := by
  rw [ceDG_eq, ceDeriv2Q_eq_zero_of_notMem_Ioo hu, ceDerivQ_eq_zero_of_notMem_Ioo hu]; ring

private lemma div_ceScale_notMem_Ioo_of_notMem_Ioo_scale {θ r y : ℝ} (hr : 0 < r) (hθ : |θ| ≤ r)
    (hy : y ∉ Set.Ioo 0 (3 * r ^ (3 / 2 : ℝ))) : y / ceScale θ ∉ Set.Ioo 1 3 := by
  intro hu
  have hθ_ne : θ ≠ 0 := by rintro rfl; simp at hu; norm_num at hu
  have hcs_pos : 0 < ceScale θ := ceScale_pos hθ_ne
  have hr_pos : 0 < r ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr (3 / 2 : ℝ)
  have hcs_le : ceScale θ ≤ r ^ (3 / 2 : ℝ) := by
    rw [ceScale_eq_rpow_abs]
    exact Real.rpow_le_rpow (abs_nonneg θ) hθ (by norm_num)
  have hy1 : ceScale θ < y := by simpa using (lt_div_iff₀ hcs_pos).mp hu.1
  have hy_div : y / r ^ (3 / 2 : ℝ) < 3 :=
    (div_le_div_of_nonneg_left (hcs_pos.trans hy1).le hcs_pos hcs_le).trans_lt hu.2
  exact hy ⟨hcs_pos.trans hy1, (div_lt_iff₀ hr_pos).mp hy_div⟩

/-- Uniform spatial vanishing of `ceG θ` outside `(0, 3 * r ^ (3 / 2))` for `|θ| ≤ r`. -/
theorem ceG_eq_zero_of_notMem_Ioo_scale {θ r y : ℝ} (hr : 0 < r) (hθ : |θ| ≤ r)
    (hy : y ∉ Set.Ioo 0 (3 * r ^ (3 / 2 : ℝ))) : ceG θ y = 0 :=
  ceG_eq_zero_of_notMem_Ioo (div_ceScale_notMem_Ioo_of_notMem_Ioo_scale hr hθ hy)

/-- Uniform spatial vanishing of `ceDG θ` outside `(0, 3 * r ^ (3 / 2))` for `|θ| ≤ r`. -/
theorem ceDG_eq_zero_of_notMem_Ioo_scale {θ r y : ℝ} (hr : 0 < r) (hθ : |θ| ≤ r)
    (hy : y ∉ Set.Ioo 0 (3 * r ^ (3 / 2 : ℝ))) : ceDG θ y = 0 :=
  ceDG_eq_zero_of_notMem_Ioo (div_ceScale_notMem_Ioo_of_notMem_Ioo_scale hr hθ hy)

/-- `ceG θ` is Borel-measurable for every `θ ∈ ℝ`. -/
theorem measurable_ceG (θ : ℝ) : Measurable (ceG θ) := by
  rw [show ceG θ = fun y ↦ ceDerivQ θ y / qY θ y from funext (ceG_eq θ)]
  exact (measurable_ceDerivQ θ).div (measurable_qY θ)

/-- `ceDG θ` is Borel-measurable for every `θ ∈ ℝ`. -/
theorem measurable_ceDG (θ : ℝ) : Measurable (ceDG θ) := by
  rw [show ceDG θ = fun y ↦ (ceDeriv2Q θ y * qY θ y - ceDerivQ θ y ^ 2) / (qY θ y) ^ 2 from
    funext (ceDG_eq θ)]
  exact (((measurable_ceDeriv2Q θ).mul (measurable_qY θ)).sub
    ((measurable_ceDerivQ θ).pow_const 2)).div ((measurable_qY θ).pow_const 2)

/-- `θ ↦ ceDG θ y` is everywhere differentiable on `ℝ` for every `y ∈ ℝ`. -/
theorem differentiable_ceDG (y : ℝ) : Differentiable ℝ (fun θ ↦ ceDG θ y) := by
  have hd_q : Differentiable ℝ (fun θ ↦ qY θ y) := fun θ ↦ (hasDerivAt_qY θ y).differentiableAt
  have hd_dq : Differentiable ℝ (fun θ ↦ ceDerivQ θ y) :=
    fun θ ↦ (hasDerivAt_ceDerivQ θ y).differentiableAt
  rw [show (fun θ ↦ ceDG θ y) =
      fun θ ↦ (ceDeriv2Q θ y * qY θ y - ceDerivQ θ y ^ 2) / (qY θ y) ^ 2 from
    funext fun θ ↦ ceDG_eq θ y]
  exact (((differentiable_ceDeriv2Q y).mul hd_q).sub (hd_dq.pow 2)).div (hd_q.pow 2)
    fun θ ↦ pow_ne_zero 2 (qY_pos θ y).ne'

/-! ### 2. Pointwise and `ceEnvY`-Dominated Bounds on `ceDerivQ`, `ceG`, and `ceDG` -/

/-- Pointwise parameter-inverse bound `|ceDerivQ θ y| ≤ (1 / 5) * |θ|⁻¹` for `θ ≠ 0`. -/
theorem abs_ceDerivQ_le_inv_abs {θ : ℝ} (hθ : θ ≠ 0) (y : ℝ) :
    |ceDerivQ θ y| ≤ (1 / 5) * |θ|⁻¹ := by
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ
  by_cases hθ_abs : 1 / 10000 ≤ |θ|
  · rw [ceDerivQ_eq_zero_of_le_abs hθ_abs y, abs_zero]
    positivity
  · push Not at hθ_abs
    by_cases hu : y / ceScale θ ∈ Set.Ioo 1 3
    · set u := y / ceScale θ
      have h1_inv : 1 ≤ (1 / 10000 : ℝ) * |θ|⁻¹ := by
        calc (1 : ℝ) = |θ| * |θ|⁻¹ := (mul_inv_cancel₀ hθ_pos.ne').symm
          _ ≤ (1 / 10000 : ℝ) * |θ|⁻¹ := mul_le_mul_of_nonneg_right hθ_abs.le (by positivity)
      have htri : |ceDerivQ θ y| ≤ |ceEps * deriv cutoffChi θ * ceBump u| +
          |3 / 2 * ceEps * cutoffChi θ * θ⁻¹ * u * deriv ceBump u| := by
        rw [ceDerivQ_def]; exact abs_sub _ _
      have ht1 : |ceEps * deriv cutoffChi θ * ceBump u| ≤ (9 / 500 : ℝ) * |θ|⁻¹ := by
        rw [abs_mul, abs_mul, abs_of_nonneg ceEps_nonneg, ceEps_def]
        have hdchi := abs_deriv_cutoffChi_le θ
        have hb := abs_ceBump_le u
        have h180 : 1 / 1000 * |deriv cutoffChi θ| * |ceBump u| ≤ 180 := by
          calc 1 / 1000 * |deriv cutoffChi θ| * |ceBump u|
              ≤ 1 / 1000 * 60000 * 3 := by gcongr
            _ = 180 := by norm_num
        calc 1 / 1000 * |deriv cutoffChi θ| * |ceBump u|
            ≤ 180 * 1 := by linarith
          _ ≤ 180 * ((1 / 10000 : ℝ) * |θ|⁻¹) := by gcongr
          _ = (9 / 500 : ℝ) * |θ|⁻¹ := by ring
      have ht2 : |3 / 2 * ceEps * cutoffChi θ * θ⁻¹ * u * deriv ceBump u| ≤
          (90 / 500 : ℝ) * |θ|⁻¹ := by
        have hsplit : 3 / 2 * ceEps * cutoffChi θ * θ⁻¹ * u * deriv ceBump u =
            ((3 / 2 * ceEps * cutoffChi θ) * (u * deriv ceBump u)) * θ⁻¹ := by ring
        rw [hsplit, abs_mul, abs_inv]
        have hc : |3 / 2 * ceEps * cutoffChi θ| ≤ 3 / 2000 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
            abs_of_nonneg ceEps_nonneg, ceEps_def]
          have h1 := abs_cutoffChi_le_one θ
          linarith
        have hud : |u * deriv ceBump u| ≤ 120 := by
          rw [abs_mul, abs_of_pos (by linarith [hu.1] : 0 < u)]
          have hd := abs_deriv_ceBump_le u
          nlinarith [hu.1, hu.2]
        have hfac : |(3 / 2 * ceEps * cutoffChi θ) * (u * deriv ceBump u)| ≤ 90 / 500 := by
          rw [abs_mul]
          calc |3 / 2 * ceEps * cutoffChi θ| * |u * deriv ceBump u|
              ≤ (3 / 2000) * 120 := mul_le_mul hc hud (abs_nonneg _) (by positivity)
            _ = 90 / 500 := by norm_num
        exact mul_le_mul_of_nonneg_right hfac (by positivity)
      linarith [inv_nonneg.mpr hθ_pos.le]
    · rw [ceDerivQ_eq_zero_of_notMem_Ioo hu, abs_zero]
      positivity

/-- Pointwise parameter-inverse bound `|ceG θ y| ≤ |θ|⁻¹` for `θ ≠ 0`. -/
theorem abs_ceG_le_inv_abs {θ : ℝ} (hθ : θ ≠ 0) (y : ℝ) : |ceG θ y| ≤ |θ|⁻¹ := by
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ
  by_cases hθ_abs : 1 / 10000 ≤ |θ|
  · rw [ceG_eq_zero_of_le_abs hθ_abs y, abs_zero]; positivity
  · push Not at hθ_abs
    by_cases hu : y / ceScale θ ∈ Set.Ioo 1 3
    · have hq := quarter_le_qY_of_abs_lt hθ_abs hu
      have hdq := abs_ceDerivQ_le_inv_abs hθ y
      rw [ceG_eq, abs_div, abs_of_pos (qY_pos θ y)]
      calc |ceDerivQ θ y| / qY θ y
          ≤ ((1 / 5) * |θ|⁻¹) / (1 / 4) :=
            div_le_div₀ (by positivity) hdq (by norm_num) hq
        _ = (4 / 5) * |θ|⁻¹ := by ring
        _ ≤ |θ|⁻¹ := by linarith [inv_nonneg.mpr hθ_pos.le]
    · rw [ceG_eq_zero_of_notMem_Ioo hu, abs_zero]; positivity

/-- Uniform integrable domination `|ceG θ y| ≤ 4 * ceEnvY y` for all `θ, y ∈ ℝ`. -/
theorem abs_ceG_le_four_ceEnvY (θ y : ℝ) : |ceG θ y| ≤ 4 * ceEnvY y := by
  by_cases hθ_abs : 1 / 10000 ≤ |θ|
  · rw [ceG_eq_zero_of_le_abs hθ_abs y, abs_zero]
    exact mul_nonneg (by norm_num) (ceEnvY_nonneg y)
  · push Not at hθ_abs
    by_cases hu : y / ceScale θ ∈ Set.Ioo 1 3
    · have hq := quarter_le_qY_of_abs_lt hθ_abs hu
      have hdq := abs_ceDerivQ_le_ceEnvY θ y
      rw [ceG_eq, abs_div, abs_of_pos (qY_pos θ y)]
      calc |ceDerivQ θ y| / qY θ y
          ≤ ceEnvY y / (1 / 4) := div_le_div₀ (ceEnvY_nonneg y) hdq (by norm_num) hq
        _ = 4 * ceEnvY y := by ring
    · rw [ceG_eq_zero_of_notMem_Ioo hu, abs_zero]
      exact mul_nonneg (by norm_num) (ceEnvY_nonneg y)

private lemma abs_ceDeriv2Q_le_inv_sq {θ : ℝ} (hθ : θ ≠ 0) (y : ℝ)
    (hθ_abs : |θ| < 1 / 10000) (hu : y / ceScale θ ∈ Set.Ioo 1 3) :
    |ceDeriv2Q θ y| ≤ 28 * (θ ^ 2)⁻¹ := by
  set u := y / ceScale θ
  have hθ2_pos : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ
  have hθ2_lt : θ ^ 2 < 1 / 100000000 := by
    have hsq : |θ| ^ 2 < (1 / 10000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hθ_abs (abs_nonneg θ) (by norm_num)
    rw [sq_abs] at hsq
    linarith
  have h1_le : 1 ≤ (1 / 100000000 : ℝ) * (θ ^ 2)⁻¹ := by
    calc (1 : ℝ) = θ ^ 2 * (θ ^ 2)⁻¹ := (mul_inv_cancel₀ hθ2_pos.ne').symm
      _ ≤ (1 / 100000000 : ℝ) * (θ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hθ2_lt.le (by positivity)
  have hinv_le : |θ|⁻¹ ≤ (1 / 10000 : ℝ) * (θ ^ 2)⁻¹ := by
    have heq : |θ|⁻¹ = |θ| * (θ ^ 2)⁻¹ := by
      rw [← sq_abs θ, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (abs_pos.mpr hθ).ne', one_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hθ_abs.le (by positivity)
  have hc0 := cutoffChi_nonneg θ
  have hc1 := cutoffChi_le_one θ
  have hdchi := abs_deriv_cutoffChi_le θ
  have hd2chi := abs_deriv_deriv_cutoffChi_le θ
  have hb0 := abs_ceBump_le u
  have hb1 := abs_deriv_ceBump_le u
  have hb2 := abs_deriv_deriv_ceBump_le u
  have hu_pos : 0 < u := by linarith [hu.1]
  have hu_le : u ≤ 3 := hu.2.le
  have hu2_le : u ^ 2 ≤ 9 := by nlinarith
  have ht1 : |ceEps * deriv (deriv cutoffChi) θ * ceBump u| ≤ (1 / 2 : ℝ) * (θ ^ 2)⁻¹ := by
    rw [abs_mul, abs_mul, abs_of_nonneg ceEps_nonneg, ceEps_def]
    have h315 : 1 / 1000 * |deriv (deriv cutoffChi) θ| * |ceBump u| ≤ 31500000 := by
      calc 1 / 1000 * |deriv (deriv cutoffChi) θ| * |ceBump u|
          ≤ 1 / 1000 * 10500000000 * 3 := by gcongr
        _ = 31500000 := by norm_num
    calc 1 / 1000 * |deriv (deriv cutoffChi) θ| * |ceBump u|
        ≤ 31500000 * 1 := by linarith
      _ ≤ 31500000 * ((1 / 100000000 : ℝ) * (θ ^ 2)⁻¹) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (θ ^ 2)⁻¹ := by
          have : (31500000 : ℝ) * (1 / 100000000) ≤ 1 / 2 := by norm_num
          nlinarith [inv_nonneg.mpr hθ2_pos.le]
  have ht2a : |-3 * ceEps * θ⁻¹ * deriv cutoffChi θ * (u * deriv ceBump u)| ≤
      (5 / 2 : ℝ) * (θ ^ 2)⁻¹ := by
    have hsp : -3 * ceEps * θ⁻¹ * deriv cutoffChi θ * (u * deriv ceBump u) =
        ((-3 * ceEps * deriv cutoffChi θ) * (u * deriv ceBump u)) * θ⁻¹ := by ring
    rw [hsp, abs_mul, abs_inv]
    have hc : |-3 * ceEps * deriv cutoffChi θ| ≤ 180 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        abs_of_nonneg ceEps_nonneg, ceEps_def]
      calc 3 * (1 / 1000) * |deriv cutoffChi θ| ≤ 3 * (1 / 1000) * 60000 := by gcongr
        _ = 180 := by norm_num
    have hud : |u * deriv ceBump u| ≤ 120 := by
      rw [abs_mul, abs_of_pos hu_pos]
      calc u * |deriv ceBump u| ≤ 3 * 40 := by gcongr
        _ = 120 := by norm_num
    have hfac : |(-3 * ceEps * deriv cutoffChi θ) * (u * deriv ceBump u)| ≤ 21600 := by
      rw [abs_mul]
      calc |-3 * ceEps * deriv cutoffChi θ| * |u * deriv ceBump u|
          ≤ 180 * 120 := mul_le_mul hc hud (abs_nonneg _) (by positivity)
        _ = 21600 := by norm_num
    calc |(-3 * ceEps * deriv cutoffChi θ) * (u * deriv ceBump u)| * |θ|⁻¹
        ≤ 21600 * ((1 / 10000 : ℝ) * (θ ^ 2)⁻¹) :=
          mul_le_mul hfac hinv_le (by positivity) (by norm_num)
      _ ≤ (5 / 2 : ℝ) * (θ ^ 2)⁻¹ := by
          have : (21600 : ℝ) * (1 / 10000) ≤ 5 / 2 := by norm_num
          nlinarith [inv_nonneg.mpr hθ2_pos.le]
  have ht2b : |15 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ * (u * deriv ceBump u)| ≤
      (1 / 2 : ℝ) * (θ ^ 2)⁻¹ := by
    have hsp : 15 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ * (u * deriv ceBump u) =
        (15 / 4 * ceEps * cutoffChi θ * (u * deriv ceBump u)) * (θ ^ 2)⁻¹ := by ring
    rw [hsp, abs_mul, abs_of_nonneg (inv_nonneg.mpr hθ2_pos.le)]
    have hfac : |15 / 4 * ceEps * cutoffChi θ * (u * deriv ceBump u)| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 4),
        abs_of_nonneg ceEps_nonneg, abs_of_nonneg hc0, abs_mul, abs_of_pos hu_pos, ceEps_def]
      calc 15 / 4 * (1 / 1000) * cutoffChi θ * (u * |deriv ceBump u|)
          ≤ 15 / 4 * (1 / 1000) * 1 * (3 * 40) := by gcongr
        _ ≤ 1 / 2 := by norm_num
    exact mul_le_mul_of_nonneg_right hfac (inv_nonneg.mpr hθ2_pos.le)
  have ht3 : |9 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ * u ^ 2 * deriv (deriv ceBump) u| ≤
      (49 / 2 : ℝ) * (θ ^ 2)⁻¹ := by
    have hsp : 9 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ * u ^ 2 * deriv (deriv ceBump) u =
        (9 / 4 * ceEps * cutoffChi θ * u ^ 2 * deriv (deriv ceBump) u) * (θ ^ 2)⁻¹ := by ring
    rw [hsp, abs_mul, abs_of_nonneg (inv_nonneg.mpr hθ2_pos.le)]
    have hfac : |9 / 4 * ceEps * cutoffChi θ * u ^ 2 * deriv (deriv ceBump) u| ≤ 49 / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4), abs_of_nonneg ceEps_nonneg,
        abs_of_nonneg hc0, abs_of_nonneg (sq_nonneg u), ceEps_def]
      calc 9 / 4 * (1 / 1000) * cutoffChi θ * u ^ 2 * |deriv (deriv ceBump) u|
          ≤ 9 / 4 * (1 / 1000) * 1 * 9 * 1200 := by gcongr
        _ ≤ 49 / 2 := by norm_num
    exact mul_le_mul_of_nonneg_right hfac (inv_nonneg.mpr hθ2_pos.le)
  have hsplit : ceDeriv2Q θ y = ceEps * deriv (deriv cutoffChi) θ * ceBump u +
      (-3 * ceEps * θ⁻¹ * deriv cutoffChi θ * (u * deriv ceBump u) +
        15 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ * (u * deriv ceBump u)) +
      9 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ * u ^ 2 * deriv (deriv ceBump) u := by
    rw [ceDeriv2Q_def]; ring
  rw [hsplit]
  have htri : |ceEps * deriv (deriv cutoffChi) θ * ceBump u +
      (-3 * ceEps * θ⁻¹ * deriv cutoffChi θ * (u * deriv ceBump u) +
        15 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ * (u * deriv ceBump u)) +
      9 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ * u ^ 2 * deriv (deriv ceBump) u| ≤
      |ceEps * deriv (deriv cutoffChi) θ * ceBump u| +
      (|-3 * ceEps * θ⁻¹ * deriv cutoffChi θ * (u * deriv ceBump u)| +
        |15 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ * (u * deriv ceBump u)|) +
      |9 / 4 * ceEps * (θ ^ 2)⁻¹ * cutoffChi θ * u ^ 2 * deriv (deriv ceBump) u| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add le_rfl (abs_add_le _ _))) le_rfl)
  linarith

/-- Pointwise parameter-inverse-square bound `|ceDG θ y| ≤ 120 * (θ ^ 2)⁻¹` for `θ ≠ 0`. -/
theorem abs_ceDG_le_inv_sq {θ : ℝ} (hθ : θ ≠ 0) (y : ℝ) : |ceDG θ y| ≤ 120 * (θ ^ 2)⁻¹ := by
  have hθ2_pos : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ
  by_cases hθ_abs : 1 / 10000 ≤ |θ|
  · rw [ceDG_eq_zero_of_le_abs hθ_abs y, abs_zero]; positivity
  · push Not at hθ_abs
    by_cases hu : y / ceScale θ ∈ Set.Ioo 1 3
    · have hq := quarter_le_qY_of_abs_lt hθ_abs hu
      have hd2 := abs_ceDeriv2Q_le_inv_sq hθ y hθ_abs hu
      have hG := abs_ceG_le_inv_abs hθ y
      have hG_sq : (ceG θ y) ^ 2 ≤ (θ ^ 2)⁻¹ := by
        rw [← sq_abs (ceG θ y), ← sq_abs θ, ← inv_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hG 2
      have hsplit : ceDG θ y = ceDeriv2Q θ y / qY θ y - (ceG θ y) ^ 2 := by
        rw [ceDG_eq, ceG_eq]; field_simp [(qY_pos θ y).ne']
      have htri : |ceDG θ y| ≤ |ceDeriv2Q θ y| / qY θ y + (ceG θ y) ^ 2 := by
        rw [hsplit]
        have h := abs_sub (ceDeriv2Q θ y / qY θ y) ((ceG θ y) ^ 2)
        rwa [abs_div, abs_of_pos (qY_pos θ y), abs_of_nonneg (sq_nonneg (ceG θ y))] at h
      have hq_div : |ceDeriv2Q θ y| / qY θ y ≤ 4 * |ceDeriv2Q θ y| := by
        calc |ceDeriv2Q θ y| / qY θ y
            ≤ |ceDeriv2Q θ y| / (1 / 4) := div_le_div₀ (abs_nonneg _) le_rfl (by norm_num) hq
          _ = 4 * |ceDeriv2Q θ y| := by ring
      linarith [inv_nonneg.mpr hθ2_pos.le]
    · rw [ceDG_eq_zero_of_notMem_Ioo hu, abs_zero]; positivity

/-! ### 3. `L¹`/`L²` Integrability, Score Mean, Fisher Information, and Score Derivative -/

/-- `ceEnvY` is integrable under the standard normal distribution `gaussianReal 0 1`. -/
theorem integrable_ceEnvY_gaussianReal : Integrable ceEnvY (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [toReal_gaussianPDF]
  have hm_env : Measurable ceEnvY := by
    rw [show ceEnvY = fun y : ℝ ↦ gaussianPDFReal 0 1 y +
        Set.indicator (Set.Ioo (0 : ℝ) 1) (fun y : ℝ ↦ 200 * y ^ (-(2 / 3 : ℝ))) y from
      funext fun y ↦ by simp [ceEnvY_def, Set.indicator_apply, Set.mem_Ioo]]
    exact (measurable_gaussianPDFReal 0 1).add
      (((measurable_id.pow_const _).const_mul 200).indicator measurableSet_Ioo)
  refine integrable_ceEnvY.mono'
    (hm_env.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (ceEnvY_nonneg y) (gaussianPDFReal_nonneg 0 1 y))]
  exact mul_le_of_le_one_right (ceEnvY_nonneg y) (gaussianPDFReal_le_one_std 0 y)

/-- `ceG θ` is in `L²(N(0, 1))` for every `θ ∈ ℝ`. -/
theorem memLp_two_ceG (θ : ℝ) : MemLp (ceG θ) 2 (gaussianReal 0 1) := by
  refine MemLp.of_bound (measurable_ceG θ).aestronglyMeasurable
    (if θ = 0 then 0 else |θ|⁻¹) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  split_ifs with hθ
  · subst hθ; simp
  · exact abs_ceG_le_inv_abs hθ y

/-- `ceG θ` is `N(0, 1)`-integrable for every `θ ∈ ℝ`. -/
theorem integrable_ceG (θ : ℝ) : Integrable (ceG θ) (gaussianReal 0 1) :=
  (memLp_two_ceG θ).integrable one_le_two

/-- `ceDG θ` is `N(0, 1)`-integrable for every `θ ∈ ℝ`. -/
theorem integrable_ceDG (θ : ℝ) : Integrable (ceDG θ) (gaussianReal 0 1) := by
  refine Integrable.of_bound (measurable_ceDG θ).aestronglyMeasurable
    (if θ = 0 then 0 else 120 * (θ ^ 2)⁻¹) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  split_ifs with hθ
  · subst hθ; simp
  · exact abs_ceDG_le_inv_sq hθ y

/-- `ceScore θ` is in `L²(P0_single)` for every `θ ∈ ℝ`. -/
theorem memLp_two_ceScore_P0_single (θ : ℝ) : MemLp (ceScore θ) 2 P0_single := by
  rw [P0_single_def]
  have hz0 : MemLp (fun z : ℝ ↦ z - θ) (2 : ℝ≥0∞) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).sub (memLp_const θ)
  have hz : MemLp (fun yz : ℝ × ℝ ↦ yz.2 - θ) (2 : ℝ≥0∞)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa only [Function.comp_def] using hz0.comp_measurePreserving measurePreserving_snd
  have hg : MemLp (fun yz : ℝ × ℝ ↦ ceG θ yz.1) (2 : ℝ≥0∞)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa only [Function.comp_def] using
      (memLp_two_ceG θ).comp_measurePreserving measurePreserving_fst
  rw [show ceScore θ = fun yz : ℝ × ℝ ↦ (yz.2 - θ) + ceG θ yz.1 from
    funext (ceScore_eq_add_ceG θ)]
  exact hz.add hg

/-- Score mean at `θ = 0`: `∫ ceScore 0 ∂P0_single = 0`. -/
theorem integral_ceScore_zero_eq_zero : ∫ yz : ℝ × ℝ, ceScore 0 yz ∂P0_single = 0 := by
  simp_rw [ceScore_zero, P0_single_def]
  have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_prod_symm (fun yz : ℝ × ℝ ↦ yz.2) (by
    simpa only [Function.comp_def] using measurePreserving_snd.integrable_comp_of_integrable hid)]
  simp [integral_id_gaussianReal]

/-- Fisher information at `θ₀ = 0`: `I(0) = ∫ (ceScore 0)^2 ∂P0_single = 1`. -/
theorem integral_sq_ceScore_zero_eq_one :
    ∫ yz : ℝ × ℝ, (ceScore 0 yz) ^ 2 ∂P0_single = 1 := by
  simp_rw [ceScore_zero, P0_single_def]
  have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [integral_prod_symm (fun yz : ℝ × ℝ ↦ yz.2 ^ 2) (by
    simpa only [Function.comp_def] using measurePreserving_snd.integrable_comp_of_integrable hz2)]
  simp only [integral_const, probReal_univ, one_smul]
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at hv
  simpa only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hv

/-- Expected score derivative at `θ₀ = 0`: `∫ ∂_θ ceScore 0 ∂P0_single = -1`. -/
theorem integral_deriv_ceScore_zero_eq_neg_one :
    ∫ yz : ℝ × ℝ, deriv (fun t ↦ ceScore t yz) 0 ∂P0_single = -1 := by
  have heq : (fun yz : ℝ × ℝ ↦ deriv (fun t ↦ ceScore t yz) 0) = fun _ ↦ (-1 : ℝ) := by
    ext yz; rw [(hasDerivAt_ceScore 0 yz).deriv, ceDG_zero, add_zero]
  rw [heq, integral_const, probReal_univ, one_smul]

end Papers.arxiv_2507_17697
