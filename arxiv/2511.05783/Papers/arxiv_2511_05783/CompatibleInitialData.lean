module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyang Liu,
"Stability of parabolic equations in non-cylindrical domains", arXiv:2511.05783,
https://arxiv.org/abs/2511.05783.
Original paper copyright (c) 2025 Lingyang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2511_05783.Definitions
public import Papers.arxiv_2511_05783.RegularizedInitialData

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Compatible Regularized Initial Data and Eigenmode Domination

This module constructs the explicit cubic-flux family of compatible regularized initial profiles
`y₀^ε(ξ) = M₀ ∫₀^{ξ/L₀} F_ε(s) (s² + (ε / L₀)²)^{-α/2} ds` with `F_ε(s) = c_ε - s² + b_ε s³`,
establishes their `C³` regularity and second-order boundary compatibility under the cylindrical
gauge transformation, proves uniform-in-`ε` flux-derivative and right-endpoint linear bounds,
proves uniform convergence as `ε → 0⁺` to the limiting profile `limitInit`, and shows that a
suitable positive scaling of `limitInit` dominates every critical Sturm–Liouville eigenmode.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2511_05783

/-! ### Part 1: Cubic-Flux Regularized and Limiting Initial Profiles -/

/-- The `m`-th weighted moment `∫₀¹ s^m (s² + (ε / L₀)²)^{-α/2} ds` for `ε > 0`. -/
noncomputable def regMoment (α L₀ ε : ℝ) (m : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1, s ^ m / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)
theorem regMoment_def (α L₀ ε : ℝ) (m : ℕ) :
    regMoment α L₀ ε m = ∫ s in (0 : ℝ)..1, s ^ m / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) := by rfl

/-- Regularized boundary coupling parameter `κ_ε = k γ L₀^{2 - α} / (1 + (ε / L₀)²)^{α/2}`. -/
noncomputable def regKappa (α L₀ k γ ε : ℝ) : ℝ :=
  (k * γ * L₀ ^ (2 - α)) / (1 + (ε / L₀) ^ 2) ^ (α / 2)
theorem regKappa_def (α L₀ k γ ε : ℝ) :
    regKappa α L₀ k γ ε = (k * γ * L₀ ^ (2 - α)) / (1 + (ε / L₀) ^ 2) ^ (α / 2) := by rfl

/-- Denominator `D_ε = 3 + κ_ε (1 - m_3(ε) / m_0(ε))` determining the cubic flux coefficient. -/
noncomputable def regDenom (α L₀ k γ ε : ℝ) : ℝ :=
  3 + regKappa α L₀ k γ ε * (1 - regMoment α L₀ ε 3 / regMoment α L₀ ε 0)
theorem regDenom_def (α L₀ k γ ε : ℝ) :
    regDenom α L₀ k γ ε =
      3 + regKappa α L₀ k γ ε * (1 - regMoment α L₀ ε 3 / regMoment α L₀ ε 0) := by rfl

/-- Cubic coefficient `b_ε = (2 + κ_ε (1 - m_2(ε) / m_0(ε))) / D_ε`. -/
noncomputable def regCoeffB (α L₀ k γ ε : ℝ) : ℝ :=
  (2 + regKappa α L₀ k γ ε * (1 - regMoment α L₀ ε 2 / regMoment α L₀ ε 0)) /
    regDenom α L₀ k γ ε
theorem regCoeffB_def (α L₀ k γ ε : ℝ) :
    regCoeffB α L₀ k γ ε =
      (2 + regKappa α L₀ k γ ε * (1 - regMoment α L₀ ε 2 / regMoment α L₀ ε 0)) /
        regDenom α L₀ k γ ε := by rfl

/-- Constant term `c_ε = (m_2(ε) - b_ε m_3(ε)) / m_0(ε)` ensuring `regProfile ... 1 = 0`. -/
noncomputable def regCoeffC (α L₀ k γ ε : ℝ) : ℝ :=
  (regMoment α L₀ ε 2 - regCoeffB α L₀ k γ ε * regMoment α L₀ ε 3) / regMoment α L₀ ε 0
theorem regCoeffC_def (α L₀ k γ ε : ℝ) :
    regCoeffC α L₀ k γ ε =
      (regMoment α L₀ ε 2 - regCoeffB α L₀ k γ ε * regMoment α L₀ ε 3) /
        regMoment α L₀ ε 0 := by rfl

/-- The cubic regularized flux `F_ε(x) = c_ε - x² + b_ε x³`. -/
noncomputable def regFlux (α L₀ k γ ε x : ℝ) : ℝ :=
  regCoeffC α L₀ k γ ε - x ^ 2 + regCoeffB α L₀ k γ ε * x ^ 3
theorem regFlux_def (α L₀ k γ ε x : ℝ) :
    regFlux α L₀ k γ ε x = regCoeffC α L₀ k γ ε - x ^ 2 + regCoeffB α L₀ k γ ε * x ^ 3 := by rfl

/-- The normalized regularized initial profile `∫₀^x F_ε(s) (s² + (ε / L₀)²)^{-α/2} ds`. -/
noncomputable def regProfile (α L₀ k γ ε x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, regFlux α L₀ k γ ε s / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)
theorem regProfile_def (α L₀ k γ ε x : ℝ) :
    regProfile α L₀ k γ ε x =
      ∫ s in (0 : ℝ)..x, regFlux α L₀ k γ ε s / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) := by rfl

/-- The scaled physical regularized initial datum `y₀^ε(ξ) = M₀ regProfile(ξ / L₀)`. -/
noncomputable def regInit (α L₀ k γ ε M₀ ξ : ℝ) : ℝ :=
  M₀ * regProfile α L₀ k γ ε (ξ / L₀)
theorem regInit_def (α L₀ k γ ε M₀ ξ : ℝ) :
    regInit α L₀ k γ ε M₀ ξ = M₀ * regProfile α L₀ k γ ε (ξ / L₀) := by rfl

/-- The gauge-transformed regularized initial datum
`v₀^ε(x) = regInit(L₀ x) / gaugeFactor(x, 0)`. -/
noncomputable def regInitGauge (α L₀ k γ ε M₀ x : ℝ) : ℝ :=
  regInit α L₀ k γ ε M₀ (L₀ * x) / gaugeFactor α L₀ k γ ε x 0
theorem regInitGauge_def (α L₀ k γ ε M₀ x : ℝ) :
    regInitGauge α L₀ k γ ε M₀ x =
      regInit α L₀ k γ ε M₀ (L₀ * x) / gaugeFactor α L₀ k γ ε x 0 := by rfl

/-- The limiting `m`-th weighted moment `1 / (m + 1 - α)` as `ε → 0⁺`. -/
noncomputable def limitMoment (α : ℝ) (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1 - α)
theorem limitMoment_def (α : ℝ) (m : ℕ) : limitMoment α m = 1 / ((m : ℝ) + 1 - α) := by rfl

/-- The limiting boundary coupling parameter `κ₀ = k γ L₀^{2 - α}`. -/
noncomputable def limitKappa (α L₀ k γ : ℝ) : ℝ := k * γ * L₀ ^ (2 - α)
theorem limitKappa_def (α L₀ k γ : ℝ) : limitKappa α L₀ k γ = k * γ * L₀ ^ (2 - α) := by rfl

/-- The limiting denominator `D₀ = 3 + κ₀ (1 - m_3(0) / m_0(0))`. -/
noncomputable def limitDenom (α L₀ k γ : ℝ) : ℝ :=
  3 + limitKappa α L₀ k γ * (1 - limitMoment α 3 / limitMoment α 0)
theorem limitDenom_def (α L₀ k γ : ℝ) :
    limitDenom α L₀ k γ =
      3 + limitKappa α L₀ k γ * (1 - limitMoment α 3 / limitMoment α 0) := by rfl

/-- The limiting cubic flux coefficient `b₀`. -/
noncomputable def limitCoeffB (α L₀ k γ : ℝ) : ℝ :=
  (2 + limitKappa α L₀ k γ * (1 - limitMoment α 2 / limitMoment α 0)) / limitDenom α L₀ k γ
theorem limitCoeffB_def (α L₀ k γ : ℝ) :
    limitCoeffB α L₀ k γ =
      (2 + limitKappa α L₀ k γ * (1 - limitMoment α 2 / limitMoment α 0)) /
        limitDenom α L₀ k γ := by rfl

/-- The limiting constant flux coefficient `c₀`. -/
noncomputable def limitCoeffC (α L₀ k γ : ℝ) : ℝ :=
  (limitMoment α 2 - limitCoeffB α L₀ k γ * limitMoment α 3) / limitMoment α 0
theorem limitCoeffC_def (α L₀ k γ : ℝ) :
    limitCoeffC α L₀ k γ =
      (limitMoment α 2 - limitCoeffB α L₀ k γ * limitMoment α 3) / limitMoment α 0 := by rfl

/-- The limiting cubic flux `F₀(x) = c₀ - x² + b₀ x³`. -/
noncomputable def limitFlux (α L₀ k γ x : ℝ) : ℝ :=
  limitCoeffC α L₀ k γ - x ^ 2 + limitCoeffB α L₀ k γ * x ^ 3
theorem limitFlux_def (α L₀ k γ x : ℝ) :
    limitFlux α L₀ k γ x = limitCoeffC α L₀ k γ - x ^ 2 + limitCoeffB α L₀ k γ * x ^ 3 := by rfl

/-- The limiting normalized profile `∫₀^x F₀(s) s^{-α} ds` in explicit closed form. -/
noncomputable def limitProfile (α L₀ k γ x : ℝ) : ℝ :=
  limitCoeffC α L₀ k γ * x ^ (1 - α) / (1 - α) - x ^ (3 - α) / (3 - α) +
    limitCoeffB α L₀ k γ * x ^ (4 - α) / (4 - α)
theorem limitProfile_def (α L₀ k γ x : ℝ) :
    limitProfile α L₀ k γ x =
      limitCoeffC α L₀ k γ * x ^ (1 - α) / (1 - α) - x ^ (3 - α) / (3 - α) +
        limitCoeffB α L₀ k γ * x ^ (4 - α) / (4 - α) := by rfl

/-- The limiting physical initial profile `y₀(ξ) = M₀ limitProfile(ξ / L₀)`. -/
noncomputable def limitInit (α L₀ k γ M₀ ξ : ℝ) : ℝ := M₀ * limitProfile α L₀ k γ (ξ / L₀)
theorem limitInit_def (α L₀ k γ M₀ ξ : ℝ) :
    limitInit α L₀ k γ M₀ ξ = M₀ * limitProfile α L₀ k γ (ξ / L₀) := by rfl

/-! ### Part 2: Sign Structure and Positivity for `ε > 0` -/

private theorem beta_pos {α L₀ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) (s : ℝ) :
    0 < (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) :=
  rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos (div_pos hε hL₀))) _

private theorem contDiff_beta {α L₀ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) :=
  ((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne fun s ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos (div_pos hε hL₀))).ne'

private theorem continuous_beta {α L₀ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) :
    Continuous (fun s : ℝ ↦ (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) :=
  (contDiff_beta hL₀ hε).continuous

private theorem continuous_momentIntegrand {α L₀ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) (m : ℕ) :
    Continuous (fun s : ℝ ↦ s ^ m / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) :=
  (continuous_pow m).div (continuous_beta hL₀ hε) fun s ↦ (beta_pos hL₀ hε s).ne'

private theorem hasDerivAt_regFlux (α L₀ k γ ε x : ℝ) :
    HasDerivAt (regFlux α L₀ k γ ε) (-2 * x + 3 * regCoeffB α L₀ k γ ε * x ^ 2) x := by
  have h := ((hasDerivAt_const x (regCoeffC α L₀ k γ ε)).fun_sub (hasDerivAt_pow 2 x)).fun_add
    ((hasDerivAt_pow 3 x).const_mul (regCoeffB α L₀ k γ ε))
  convert h using 1
  · ext s; exact regFlux_def α L₀ k γ ε s
  · ring

theorem regMoment_pos {α L₀ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) (m : ℕ) :
    0 < regMoment α L₀ ε m := by
  rw [regMoment_def]
  exact intervalIntegral.integral_pos zero_lt_one
    (continuous_momentIntegrand hL₀ hε m).continuousOn
    (fun s hs ↦ div_nonneg (pow_nonneg hs.1.le m) (beta_pos hL₀ hε s).le)
    ⟨1, right_mem_Icc.2 zero_le_one, by simpa using inv_pos.2 (beta_pos hL₀ hε 1)⟩

private theorem regMoment_lt_of_lt {α L₀ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε)
    {m₁ m₂ : ℕ} (h : m₁ < m₂) : regMoment α L₀ ε m₂ < regMoment α L₀ ε m₁ := by
  have i1 := (continuous_momentIntegrand (α := α) hL₀ hε m₁).intervalIntegrable (μ := volume) 0 1
  have i2 := (continuous_momentIntegrand (α := α) hL₀ hε m₂).intervalIntegrable (μ := volume) 0 1
  rw [regMoment_def, regMoment_def, ← sub_pos, ← intervalIntegral.integral_sub i1 i2]
  refine intervalIntegral.integral_pos zero_lt_one
    ((continuous_momentIntegrand hL₀ hε m₁).sub (continuous_momentIntegrand hL₀ hε m₂)).continuousOn
    (fun s hs ↦ by
      rw [← sub_div]
      exact div_nonneg (sub_nonneg.2 (pow_le_pow_of_le_one hs.1.le hs.2 h.le))
        (beta_pos hL₀ hε s).le)
    ⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩, by
      rw [← sub_div]
      exact div_pos (sub_pos.2 (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h))
        (beta_pos hL₀ hε (1 / 2))⟩

theorem regMoment_three_lt_zero {α L₀ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) :
    regMoment α L₀ ε 3 < regMoment α L₀ ε 0 := regMoment_lt_of_lt hL₀ hε (by omega)

theorem regMoment_two_lt_zero {α L₀ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) :
    regMoment α L₀ ε 2 < regMoment α L₀ ε 0 := regMoment_lt_of_lt hL₀ hε (by omega)

private theorem regMoment_three_lt_two {α L₀ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) :
    regMoment α L₀ ε 3 < regMoment α L₀ ε 2 := regMoment_lt_of_lt hL₀ hε (by omega)

private theorem regKappa_pos {α L₀ k γ ε : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) :
    0 < regKappa α L₀ k γ ε := by
  rw [regKappa_def]
  exact div_pos (mul_pos (mul_pos hk hγ) (rpow_pos_of_pos hL₀ _))
    (rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)) _)

private theorem regKappa_le {α L₀ k γ ε : ℝ}
    (hα0 : 0 ≤ α) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) :
    regKappa α L₀ k γ ε ≤ k * γ * L₀ ^ (2 - α) := by
  rw [regKappa_def]
  exact div_le_self (mul_pos (mul_pos hk hγ) (rpow_pos_of_pos hL₀ _)).le
    (one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) (by linarith))

theorem regDenom_gt_three {α L₀ k γ ε : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) :
    3 < regDenom α L₀ k γ ε := by
  rw [regDenom_def]
  have h1 : 0 < 1 - regMoment α L₀ ε 3 / regMoment α L₀ ε 0 :=
    sub_pos.2 ((div_lt_one (regMoment_pos hL₀ hε 0)).2 (regMoment_three_lt_zero hL₀ hε))
  linarith [mul_pos (regKappa_pos (α := α) (ε := ε) hL₀ hk hγ) h1]

theorem regCoeffB_pos {α L₀ k γ ε : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) :
    0 < regCoeffB α L₀ k γ ε := by
  rw [regCoeffB_def]
  have h1 : 0 < 1 - regMoment α L₀ ε 2 / regMoment α L₀ ε 0 :=
    sub_pos.2 ((div_lt_one (regMoment_pos hL₀ hε 0)).2 (regMoment_two_lt_zero hL₀ hε))
  exact div_pos (by linarith [mul_pos (regKappa_pos (α := α) (ε := ε) hL₀ hk hγ) h1])
    (by linarith [regDenom_gt_three (α := α) hL₀ hk hγ hε])

theorem regCoeffB_le {α L₀ k γ ε : ℝ}
    (hα0 : 0 ≤ α) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) :
    regCoeffB α L₀ k γ ε ≤ (2 + k * γ * L₀ ^ (2 - α)) / 3 := by
  rw [regCoeffB_def]
  have hfac : 1 - regMoment α L₀ ε 2 / regMoment α L₀ ε 0 ≤ 1 := by
    linarith [div_pos (regMoment_pos (α := α) hL₀ hε 2) (regMoment_pos (α := α) hL₀ hε 0)]
  have hκ := regKappa_pos (α := α) (ε := ε) hL₀ hk hγ
  have hnum_le : 2 + regKappa α L₀ k γ ε * (1 - regMoment α L₀ ε 2 / regMoment α L₀ ε 0) ≤
      2 + k * γ * L₀ ^ (2 - α) := by
    nlinarith [regKappa_le hα0 hL₀ hk hγ (ε := ε)]
  have hD := regDenom_gt_three (α := α) hL₀ hk hγ hε
  have hpos : 0 < 2 + k * γ * L₀ ^ (2 - α) := by
    linarith [mul_pos (mul_pos hk hγ) (rpow_pos_of_pos hL₀ (2 - α))]
  exact (div_le_div_of_nonneg_right hnum_le (by linarith)).trans
    (div_le_div_of_nonneg_left hpos.le (by norm_num) hD.le)

private theorem regCoeff_identities {α L₀ k γ ε : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) :
    0 < regDenom α L₀ k γ ε ∧
    regDenom α L₀ k γ ε * regCoeffB α L₀ k γ ε =
      2 + regKappa α L₀ k γ ε * (1 - regMoment α L₀ ε 2 / regMoment α L₀ ε 0) ∧
    regMoment α L₀ ε 0 * regCoeffC α L₀ k γ ε =
      regMoment α L₀ ε 2 - regCoeffB α L₀ k γ ε * regMoment α L₀ ε 3 := by
  have hm0 := regMoment_pos (α := α) hL₀ hε 0
  have hD : 0 < regDenom α L₀ k γ ε := by linarith [regDenom_gt_three (α := α) hL₀ hk hγ hε]
  exact ⟨hD, by rw [regCoeffB_def, mul_div_cancel₀ _ hD.ne'],
    by rw [regCoeffC_def, mul_div_cancel₀ _ hm0.ne']⟩

theorem regFlux_one_neg {α L₀ k γ ε : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) :
    regFlux α L₀ k γ ε 1 < 0 := by
  have hm0 := regMoment_pos (α := α) hL₀ hε 0
  obtain ⟨hD, hDb, hm0c⟩ := regCoeff_identities (α := α) hL₀ hk hγ hε
  have hid : regDenom α L₀ k γ ε * regMoment α L₀ ε 0 * regFlux α L₀ k γ ε 1 =
      -(regMoment α L₀ ε 0 - 3 * regMoment α L₀ ε 2 + 2 * regMoment α L₀ ε 3) := by
    have hlin : regDenom α L₀ k γ ε * regMoment α L₀ ε 0 * regFlux α L₀ k γ ε 1 =
        regDenom α L₀ k γ ε * (regMoment α L₀ ε 2 - regMoment α L₀ ε 0) +
          (regDenom α L₀ k γ ε * regCoeffB α L₀ k γ ε) *
            (regMoment α L₀ ε 0 - regMoment α L₀ ε 3) := by
      rw [regFlux_def]; linear_combination regDenom α L₀ k γ ε * hm0c
    rw [hlin, hDb, regDenom_def]; field_simp [hm0.ne']; ring
  have hint_eq : regMoment α L₀ ε 0 - 3 * regMoment α L₀ ε 2 + 2 * regMoment α L₀ ε 3 =
      ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 * (1 + 2 * s) / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) := by
    have i0 := (continuous_momentIntegrand (α := α) hL₀ hε 0).intervalIntegrable (μ := volume) 0 1
    have i2 := (continuous_momentIntegrand (α := α) hL₀ hε 2).intervalIntegrable (μ := volume) 0 1
    have i3 := (continuous_momentIntegrand (α := α) hL₀ hε 3).intervalIntegrable (μ := volume) 0 1
    rw [regMoment_def, regMoment_def, regMoment_def,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub i0 (i2.const_mul 3),
      ← intervalIntegral.integral_add (i0.sub (i2.const_mul 3)) (i3.const_mul 2)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hint_pos : 0 < regMoment α L₀ ε 0 - 3 * regMoment α L₀ ε 2 + 2 * regMoment α L₀ ε 3 := by
    rw [hint_eq]
    have hcont : ContinuousOn
        (fun s : ℝ ↦ (1 - s) ^ 2 * (1 + 2 * s) / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) (Icc 0 1) :=
      ((((continuous_const.sub continuous_id).pow 2).mul
        (continuous_const.add (continuous_const.mul continuous_id))).div
        (continuous_beta hL₀ hε) fun s ↦ (beta_pos hL₀ hε s).ne').continuousOn
    exact intervalIntegral.integral_pos zero_lt_one hcont
      (fun s hs ↦ div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hs.1])) (beta_pos hL₀ hε s).le)
      ⟨0, left_mem_Icc.2 zero_le_one, by simpa using inv_pos.2 (beta_pos hL₀ hε 0)⟩
  nlinarith [mul_pos hD hm0]

theorem regFlux_zero_pos {α L₀ k γ ε : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) :
    0 < regFlux α L₀ k γ ε 0 := by
  have hm0 := regMoment_pos (α := α) hL₀ hε 0
  have hm2 := regMoment_pos (α := α) hL₀ hε 2
  have hm32 := regMoment_three_lt_two (α := α) hL₀ hε
  have hκ := regKappa_pos (α := α) (ε := ε) hL₀ hk hγ
  obtain ⟨hD, hDb, hm0c⟩ := regCoeff_identities (α := α) hL₀ hk hγ hε
  have hid : regDenom α L₀ k γ ε * regMoment α L₀ ε 0 * regFlux α L₀ k γ ε 0 =
      (3 * regMoment α L₀ ε 2 - 2 * regMoment α L₀ ε 3) +
        regKappa α L₀ k γ ε * (regMoment α L₀ ε 2 - regMoment α L₀ ε 3) := by
    have hlin : regDenom α L₀ k γ ε * regMoment α L₀ ε 0 * regFlux α L₀ k γ ε 0 =
        regDenom α L₀ k γ ε * regMoment α L₀ ε 2 -
          (regDenom α L₀ k γ ε * regCoeffB α L₀ k γ ε) * regMoment α L₀ ε 3 := by
      rw [regFlux_def]; linear_combination regDenom α L₀ k γ ε * hm0c
    rw [hlin, hDb, regDenom_def]; field_simp [hm0.ne']; ring
  nlinarith [mul_pos hD hm0, mul_pos hκ (sub_pos.2 hm32)]

/-- Sign table for a cubic flux `F(x) = c - x² + b x³` with `b > 0`, `c > 0`, and `F(1) < 0`. -/
private theorem cubic_flux_sign_structure {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h1 : c - 1 + b < 0) :
    ∃ x₀ ∈ Ioo (0 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) x₀, 0 ≤ c - x ^ 2 + b * x ^ 3) ∧
      (∀ x ∈ Ico (0 : ℝ) x₀, 0 < c - x ^ 2 + b * x ^ 3) ∧
      (∀ x ∈ Icc x₀ (1 : ℝ), c - x ^ 2 + b * x ^ 3 ≤ 0) ∧
      (∀ x ∈ Ioc x₀ (1 : ℝ), c - x ^ 2 + b * x ^ 3 < 0) := by
  let F : ℝ → ℝ := fun x ↦ c - x ^ 2 + b * x ^ 3
  let xc : ℝ := min 1 (2 / (3 * b))
  have hxc_pos : 0 < xc := lt_min zero_lt_one (div_pos two_pos (by positivity))
  have hxc_le1 : xc ≤ 1 := min_le_left _ _
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (x * (3 * b * x - 2)) x := fun x ↦ by
    have h := ((hasDerivAt_const x c).fun_sub (hasDerivAt_pow 2 x)).fun_add
      ((hasDerivAt_pow 3 x).const_mul b)
    convert h using 1; ring
  have hF_cont : Continuous F := by fun_prop
  have hanti : StrictAntiOn F (Icc 0 xc) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 xc) hF_cont.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hF_deriv x).deriv]
      have hneg : 3 * b * x - 2 < 0 := by
        linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * b)).1
          (hx.2.trans_le (min_le_right _ _))]
      exact mul_neg_of_pos_of_neg hx.1 hneg
  have hmono : MonotoneOn F (Icc xc 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc xc 1) hF_cont.continuousOn
      (fun x _ ↦ (hF_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hF_deriv x).deriv]
      have hxc_eq : xc = 2 / (3 * b) :=
        min_eq_right (le_of_not_ge fun hle ↦ (min_eq_left hle ▸ (hx.1.trans hx.2)).false)
      have hnn : 0 ≤ 3 * b * x - 2 := by
        linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 3 * b)).1 (hxc_eq ▸ hx.1.le)]
      exact mul_nonneg (hxc_pos.le.trans hx.1.le) hnn
  have hF_neg_right : ∀ x ∈ Icc xc 1, F x < 0 := fun x hx ↦
    (hmono hx (right_mem_Icc.2 hxc_le1) hx.2).trans_lt (by simpa [F] using h1)
  have hF0 : 0 < F 0 := by simpa [F] using hc
  have hFxc : F xc < 0 := hF_neg_right xc (left_mem_Icc.2 hxc_le1)
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
    intermediate_value_Icc' hxc_pos.le hF_cont.continuousOn ⟨hFxc.le, hF0.le⟩
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀_mem.1 fun heq ↦ by rw [← heq] at hx₀_eq; linarith
  have hx₀_lt_xc : x₀ < xc := lt_of_le_of_ne hx₀_mem.2 fun heq ↦ by rw [heq] at hx₀_eq; linarith
  have hpos : ∀ x ∈ Ico (0 : ℝ) x₀, 0 < F x := fun x hx ↦ by
    linarith [hanti ⟨hx.1, hx.2.le.trans hx₀_mem.2⟩ hx₀_mem hx.2]
  have hneg : ∀ x ∈ Ioc x₀ (1 : ℝ), F x < 0 := fun x hx ↦ by
    rcases le_total x xc with hle | hge
    · linarith [hanti hx₀_mem ⟨hx₀_pos.le.trans hx.1.le, hle⟩ hx.1]
    · exact hF_neg_right x ⟨hge, hx.2⟩
  refine ⟨x₀, ⟨hx₀_pos, hx₀_lt_xc.trans_le hxc_le1⟩, ?_, hpos, ?_, hneg⟩
  · intro x hx; rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact hx₀_eq.ge
    · exact (hpos x ⟨hx.1, hlt⟩).le
  · intro x hx; rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · exact hx₀_eq.le
    · exact (hneg x ⟨hgt, hx.2⟩).le

@[simp]
theorem regProfile_zero (α L₀ k γ ε : ℝ) : regProfile α L₀ k γ ε 0 = 0 := by
  simp [regProfile_def]

theorem regProfile_one {α L₀ k γ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) :
    regProfile α L₀ k γ ε 1 = 0 := by
  rw [regProfile_def]
  have i0 := (continuous_momentIntegrand (α := α) hL₀ hε 0).intervalIntegrable (μ := volume) 0 1
  have i2 := (continuous_momentIntegrand (α := α) hL₀ hε 2).intervalIntegrable (μ := volume) 0 1
  have i3 := (continuous_momentIntegrand (α := α) hL₀ hε 3).intervalIntegrable (μ := volume) 0 1
  have heq : ∫ s in (0 : ℝ)..1, regFlux α L₀ k γ ε s / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) =
      regCoeffC α L₀ k γ ε * regMoment α L₀ ε 0 - regMoment α L₀ ε 2 +
        regCoeffB α L₀ k γ ε * regMoment α L₀ ε 3 := by
    rw [regMoment_def, regMoment_def, regMoment_def,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (i0.const_mul _) i2,
      ← intervalIntegral.integral_add ((i0.const_mul _).sub i2) (i3.const_mul _)]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [regFlux_def]; ring
  rw [heq, regCoeffC_def, div_mul_cancel₀ _ (regMoment_pos hL₀ hε 0).ne']; ring

theorem regProfile_nonneg {α L₀ k γ ε x : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ regProfile α L₀ k γ ε x := by
  obtain ⟨x₀, _, hnn, _, hnp, _⟩ := cubic_flux_sign_structure
    (regCoeffB_pos (α := α) hL₀ hk hγ hε)
    (by simpa [regFlux_def] using regFlux_zero_pos (α := α) hL₀ hk hγ hε)
    (by simpa [regFlux_def] using regFlux_one_neg (α := α) hL₀ hk hγ hε)
  rcases le_total x x₀ with hle | hge
  · rw [regProfile_def]
    exact intervalIntegral.integral_nonneg hx.1 fun s hs ↦
      div_nonneg (hnn s ⟨hs.1, hs.2.trans hle⟩) (beta_pos hL₀ hε s).le
  · have hcont : Continuous (fun s ↦ regFlux α L₀ k γ ε s / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) :=
      (by unfold regFlux; fun_prop : Continuous (regFlux α L₀ k γ ε)).div
        (continuous_beta hL₀ hε) fun s ↦ (beta_pos hL₀ hε s).ne'
    have hsplit : regProfile α L₀ k γ ε x =
        ∫ s in x..1, -(regFlux α L₀ k γ ε s / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 x) (hcont.intervalIntegrable (μ := volume) x 1)
      have h1 := regProfile_one (α := α) (k := k) (γ := γ) hL₀ hε
      rw [regProfile_def] at h1 ⊢; rw [intervalIntegral.integral_neg]; linarith
    rw [hsplit]
    exact intervalIntegral.integral_nonneg hx.2 fun s hs ↦
      neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (hnp s ⟨hge.trans hs.1, hs.2⟩)
        (beta_pos hL₀ hε s).le)

/-! ### Part 3: Regularity and Second-Order Boundary Compatibility of `regInitGauge` -/

private theorem hasDerivAt_regProfile {α L₀ k γ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (regProfile α L₀ k γ ε)
      (regFlux α L₀ k γ ε x / (x ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) x := by
  have hcont : Continuous (fun s ↦ regFlux α L₀ k γ ε s / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) :=
    (by unfold regFlux; fun_prop : Continuous (regFlux α L₀ k γ ε)).div
      (continuous_beta hL₀ hε) fun s ↦ (beta_pos hL₀ hε s).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (μ := volume) 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt

private theorem contDiff_regProfile {α L₀ k γ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) :
    ContDiff ℝ 3 (regProfile α L₀ k γ ε) := by
  have hF_cd : ContDiff ℝ 2 (regFlux α L₀ k γ ε) := by
    unfold regFlux
    exact (contDiff_const.sub (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 3))
  have hb_cd : ContDiff ℝ 2 (fun s : ℝ ↦ (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) :=
    (contDiff_beta hL₀ hε).of_le (by simp)
  have hderiv_eq : deriv (regProfile α L₀ k γ ε) =
      fun x ↦ regFlux α L₀ k γ ε x / (x ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) :=
    funext fun x ↦ (hasDerivAt_regProfile hL₀ hε x).deriv
  rw [show (3 : WithTop ℕ∞) = (2 : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_regProfile hL₀ hε x).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [hderiv_eq]
  exact hF_cd.div hb_cd fun x ↦ (beta_pos hL₀ hε x).ne'

theorem contDiff_three_regInitGauge {α L₀ k γ ε M₀ : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε) :
    ContDiff ℝ 3 (regInitGauge α L₀ k γ ε M₀) := by
  have heq : regInitGauge α L₀ k γ ε M₀ =
      fun x ↦ (M₀ * regProfile α L₀ k γ ε x) / gaugeFactor α L₀ k γ ε x 0 := by
    ext x; rw [regInitGauge_def, regInit_def, mul_div_cancel_left₀ x hL₀.ne']
  rw [heq]
  exact (contDiff_const.mul (contDiff_regProfile hL₀ hε)).div
    (contDiff_three_gaugeFactor_space hL₀ hk hε le_rfl)
    fun x ↦ (gaugeFactor_pos hL₀ hk hε le_rfl x).ne'

theorem regInitGauge_zero {α L₀ k γ ε M₀ : ℝ} : regInitGauge α L₀ k γ ε M₀ 0 = 0 := by
  simp [regInitGauge_def, regInit_def]

theorem regInitGauge_one {α L₀ k γ ε M₀ : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) :
    regInitGauge α L₀ k γ ε M₀ 1 = 0 := by
  rw [regInitGauge_def, regInit_def, mul_one, div_self hL₀.ne', regProfile_one hL₀ hε,
    mul_zero, zero_div]

private theorem gauge_second_deriv_at_zero_val {α L₀ k γ ε M₀ x : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε)
    (hprof : regProfile α L₀ k γ ε x = 0) :
    cylRegDiff α L₀ k γ ε x 0 * gaugeFactor α L₀ k γ ε x 0 *
        deriv (deriv (regInitGauge α L₀ k γ ε M₀)) x =
      M₀ * ((-2 * x + 3 * regCoeffB α L₀ k γ ε * x ^ 2) +
        (k * γ * L₀ ^ (2 - α) * x / cylRegDiff α L₀ k γ ε x 0) * regFlux α L₀ k γ ε x) := by
  set ψ : ℝ → ℝ := fun s ↦ M₀ * regProfile α L₀ k γ ε s
  set g : ℝ → ℝ := fun s ↦ gaugeFactor α L₀ k γ ε s 0
  set v : ℝ → ℝ := regInitGauge α L₀ k γ ε M₀
  set b : ℝ → ℝ := fun s ↦ cylRegDiff α L₀ k γ ε s 0
  have hg_pos : ∀ s, 0 < g s := fun s ↦ gaugeFactor_pos hL₀ hk hε le_rfl s
  have hb_pos : ∀ s, 0 < b s := fun s ↦ cylRegDiff_pos hL₀ hk hε le_rfl s
  have hψ_eq : ψ = fun s ↦ g s * v s := by
    ext s
    simp only [ψ, g, v, regInitGauge_def, regInit_def, mul_div_cancel_left₀ s hL₀.ne']
    exact (mul_div_cancel₀ _ (hg_pos s).ne').symm
  have hψ_cd : ContDiff ℝ 3 ψ := contDiff_const.mul (contDiff_regProfile hL₀ hε)
  have hg_cd : ContDiff ℝ 3 g := contDiff_three_gaugeFactor_space hL₀ hk hε le_rfl
  have hv_cd : ContDiff ℝ 3 v := contDiff_three_regInitGauge hL₀ hk hε
  have hψ_d1 : deriv ψ = fun s ↦ deriv g s * v s + g s * deriv v s := by
    ext s
    rw [hψ_eq, deriv_fun_mul (hg_cd.differentiable (by norm_num) s)
      (hv_cd.differentiable (by norm_num) s)]
  have hψ_d2 : deriv (deriv ψ) x =
      deriv (deriv g) x * v x + 2 * deriv g x * deriv v x + g x * deriv (deriv v) x := by
    have hg1 := ((hg_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).deriv'.differentiable
      one_ne_zero) x
    have hv1 := ((hv_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).deriv'.differentiable
      one_ne_zero) x
    rw [hψ_d1, ((hg1.hasDerivAt.fun_mul (hv_cd.differentiable (by norm_num) x).hasDerivAt).fun_add
      ((hg_cd.differentiable (by norm_num) x).hasDerivAt.fun_mul hv1.hasDerivAt)).deriv]
    ring
  have hv_x : v x = 0 := by
    have : g x * v x = 0 := by
      have := congr_fun hψ_eq x; simp only [ψ, hprof, mul_zero] at this; exact this.symm
    exact (mul_eq_zero.1 this).resolve_left (hg_pos x).ne'
  have hψ'_x : deriv ψ x = g x * deriv v x := by
    have := congr_fun hψ_d1 x; rw [hv_x, mul_zero, zero_add] at this; exact this
  have hgv'' : g x * deriv (deriv v) x =
      deriv (deriv ψ) x - 2 * (deriv g x / g x) * deriv ψ x := by
    rw [hψ_d2, hv_x, hψ'_x]; field_simp [(hg_pos x).ne']; ring
  have hψ'_all : ∀ s, deriv ψ s = M₀ * regFlux α L₀ k γ ε s / b s := fun s ↦ by
    rw [((hasDerivAt_regProfile (α := α) (k := k) (γ := γ) hL₀ hε s).const_mul M₀).deriv]
    simp only [b, cylRegDiff_zero]; ring
  have hbψ'_eq : (fun s ↦ b s * deriv ψ s) = fun s ↦ M₀ * regFlux α L₀ k γ ε s := by
    ext s; rw [hψ'_all s, mul_div_cancel₀ _ (hb_pos s).ne']
  have hb_diff := (hasDerivAt_cylRegDiff_space (α := α) (L₀ := L₀) (k := k) (γ := γ) (ε := ε)
    hL₀ hk hε le_rfl x).differentiableAt
  have hψ'_diff := ((hψ_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).deriv'.differentiable
    one_ne_zero) x
  have hbψ'' : deriv b x * deriv ψ x + b x * deriv (deriv ψ) x =
      M₀ * (-2 * x + 3 * regCoeffB α L₀ k γ ε * x ^ 2) := by
    have h1 := (hb_diff.hasDerivAt.fun_mul hψ'_diff.hasDerivAt).deriv
    rw [hbψ'_eq, ((hasDerivAt_regFlux α L₀ k γ ε x).const_mul M₀).deriv] at h1
    exact h1.symm
  have hL0_pow : (L₀ ^ (α - 2))⁻¹ = L₀ ^ (2 - α) := by
    rw [← rpow_neg hL₀.le]; congr 1; ring
  have hbg_rel : deriv b x + 2 * b x * (deriv g x / g x) = -(k * γ * L₀ ^ (2 - α) * x) := by
    have hdiv' : deriv g x / g x =
        -deriv b x / (2 * b x) - (k * γ / (2 * L₀ ^ (α - 2))) * x / b x := by
      simpa [g, b, movingBoundary_zero] using
        deriv_gaugeFactor_div (α := α) (L₀ := L₀) (k := k) (γ := γ) (ε := ε) (x := x) (t := 0)
          hα1 hL₀ hk hε le_rfl
    rw [hdiv']
    have hbne : b x ≠ 0 := (hb_pos x).ne'
    have hLne : L₀ ^ (α - 2) ≠ 0 := (rpow_pos_of_pos hL₀ _).ne'
    calc
      deriv b x + 2 * b x * (-deriv b x / (2 * b x) - k * γ / (2 * L₀ ^ (α - 2)) * x / b x)
        = -(k * γ * (L₀ ^ (α - 2))⁻¹ * x) := by field_simp [hbne, hLne]; ring
      _ = -(k * γ * L₀ ^ (2 - α) * x) := by rw [hL0_pow]
  calc
    b x * g x * deriv (deriv v) x
      = b x * (deriv (deriv ψ) x - 2 * (deriv g x / g x) * deriv ψ x) := by rw [mul_assoc, hgv'']
    _ = (deriv b x * deriv ψ x + b x * deriv (deriv ψ) x) -
          (deriv b x + 2 * b x * (deriv g x / g x)) * deriv ψ x := by ring
    _ = M₀ * (-2 * x + 3 * regCoeffB α L₀ k γ ε * x ^ 2) -
          (-(k * γ * L₀ ^ (2 - α) * x)) * (M₀ * regFlux α L₀ k γ ε x / b x) := by
        rw [hbψ'', hbg_rel, hψ'_all x]
    _ = M₀ * ((-2 * x + 3 * regCoeffB α L₀ k γ ε * x ^ 2) +
          (k * γ * L₀ ^ (2 - α) * x / b x) * regFlux α L₀ k γ ε x) := by ring

theorem deriv_deriv_regInitGauge_zero {α L₀ k γ ε M₀ : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε) :
    deriv (deriv (regInitGauge α L₀ k γ ε M₀)) 0 = 0 := by
  have h := gauge_second_deriv_at_zero_val (α := α) (L₀ := L₀) (k := k) (γ := γ) (ε := ε)
    (M₀ := M₀) (x := 0) hα1 hL₀ hk hε (regProfile_zero α L₀ k γ ε)
  have hpos := mul_pos (cylRegDiff_pos (α := α) (γ := γ) hL₀ hk hε le_rfl 0)
    (gaugeFactor_pos (α := α) (γ := γ) hL₀ hk hε le_rfl 0)
  simp only [mul_zero, zero_pow two_ne_zero, zero_div, add_zero, zero_mul] at h
  exact (mul_eq_zero.1 h).resolve_left hpos.ne'

theorem deriv_deriv_regInitGauge_one {α L₀ k γ ε M₀ : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) :
    deriv (deriv (regInitGauge α L₀ k γ ε M₀)) 1 = 0 := by
  have h := gauge_second_deriv_at_zero_val (α := α) (L₀ := L₀) (k := k) (γ := γ) (ε := ε)
    (M₀ := M₀) (x := 1) hα1 hL₀ hk hε (regProfile_one hL₀ hε)
  have hpos := mul_pos (cylRegDiff_pos (α := α) (γ := γ) hL₀ hk hε le_rfl 1)
    (gaugeFactor_pos (α := α) (γ := γ) hL₀ hk hε le_rfl 1)
  have hκ_eq : k * γ * L₀ ^ (2 - α) * 1 / cylRegDiff α L₀ k γ ε 1 0 = regKappa α L₀ k γ ε := by
    simp [regKappa_def]
  have hzero : (-2 * 1 + 3 * regCoeffB α L₀ k γ ε * 1 ^ 2) +
      regKappa α L₀ k γ ε * regFlux α L₀ k γ ε 1 = 0 := by
    have hm0 := regMoment_pos (α := α) hL₀ hε 0
    obtain ⟨_, hDb, hm0c⟩ := regCoeff_identities (α := α) hL₀ hk hγ hε
    have hmul : regMoment α L₀ ε 0 *
        ((-2 * 1 + 3 * regCoeffB α L₀ k γ ε * 1 ^ 2) +
          regKappa α L₀ k γ ε * regFlux α L₀ k γ ε 1) = 0 := by
      have hlin : regMoment α L₀ ε 0 *
          ((-2 * 1 + 3 * regCoeffB α L₀ k γ ε * 1 ^ 2) +
            regKappa α L₀ k γ ε * regFlux α L₀ k γ ε 1) =
          regMoment α L₀ ε 0 * (regDenom α L₀ k γ ε * regCoeffB α L₀ k γ ε -
            (2 + regKappa α L₀ k γ ε * (1 - regMoment α L₀ ε 2 / regMoment α L₀ ε 0))) := by
        rw [regFlux_def, regDenom_def]
        have haux : regMoment α L₀ ε 0 *
            (regKappa α L₀ k γ ε * (1 - regMoment α L₀ ε 3 / regMoment α L₀ ε 0)) =
            regKappa α L₀ k γ ε * (regMoment α L₀ ε 0 - regMoment α L₀ ε 3) := by
          field_simp [hm0.ne']
        have haux2 : regMoment α L₀ ε 0 *
            (regKappa α L₀ k γ ε * (1 - regMoment α L₀ ε 2 / regMoment α L₀ ε 0)) =
            regKappa α L₀ k γ ε * (regMoment α L₀ ε 0 - regMoment α L₀ ε 2) := by
          field_simp [hm0.ne']
        linear_combination regKappa α L₀ k γ ε * hm0c - regCoeffB α L₀ k γ ε * haux + haux2
      rw [hlin, hDb, sub_self, mul_zero]
    exact (mul_eq_zero.1 hmul).resolve_left hm0.ne'
  rw [hκ_eq, hzero, mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_left hpos.ne'

/-! ### Part 4: Uniform-in-`ε` Bounds and Smoothness of `regInit` -/

theorem regInit_contDiff {α L₀ k γ ε M₀ : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) :
    ContDiff ℝ 2 (regInit α L₀ k γ ε M₀) := by
  have heq : regInit α L₀ k γ ε M₀ = fun ξ ↦ M₀ * regProfile α L₀ k γ ε (ξ / L₀) := rfl
  rw [heq]
  exact contDiff_const.mul
    (((contDiff_regProfile hL₀ hε).of_le (by norm_num)).comp (contDiff_id.div_const L₀))

theorem regInit_flux_deriv_uniform_bound {α L₀ k γ M₀ : ℝ}
    (hα0 : 0 ≤ α) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hM₀ : 0 < M₀) :
    ∃ K₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ ξ ∈ Icc (0 : ℝ) L₀,
      |deriv (fun ζ ↦ regDiff α ε ζ * deriv (regInit α L₀ k γ ε M₀) ζ) ξ| ≤ K₀ := by
  refine ⟨M₀ * L₀ ^ (α - 2) * (4 + k * γ * L₀ ^ (2 - α)), ?_, fun ε hε ξ hξ ↦ ?_⟩
  · exact mul_pos (mul_pos hM₀ (rpow_pos_of_pos hL₀ _))
      (by linarith [mul_pos (mul_pos hk hγ) (rpow_pos_of_pos hL₀ (2 - α))])
  · have hflux_eq : (fun ζ ↦ regDiff α ε ζ * deriv (regInit α L₀ k γ ε M₀) ζ) =
        fun ζ ↦ M₀ * L₀ ^ (α - 1) * regFlux α L₀ k γ ε (ζ / L₀) := by
      ext ζ
      have haff : HasDerivAt (fun s : ℝ ↦ s / L₀) L₀⁻¹ ζ := by
        simpa using (hasDerivAt_id ζ).div_const L₀
      have hd : HasDerivAt (regInit α L₀ k γ ε M₀)
          (M₀ * (regFlux α L₀ k γ ε (ζ / L₀) /
            ((ζ / L₀) ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) * L₀⁻¹)) ζ := by
        convert ((hasDerivAt_regProfile (α := α) (k := k) (γ := γ) hL₀ hε.1 (ζ / L₀)).comp
          ζ haff).const_mul M₀ using 1
        ext s; exact regInit_def α L₀ k γ ε M₀ s
      have ha : regDiff α ε ζ = L₀ ^ α * ((ζ / L₀) ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) := by
        have := regDiff_mul_movingBoundary (α := α) (γ := γ) (ε := ε) hL₀ hk le_rfl (ζ / L₀)
        simpa [movingBoundary_zero, mul_div_cancel₀ ζ hL₀.ne', cylRegDiff_zero] using this
      have hcancel : ((ζ / L₀) ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) *
          (regFlux α L₀ k γ ε (ζ / L₀) / ((ζ / L₀) ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) =
          regFlux α L₀ k γ ε (ζ / L₀) := mul_div_cancel₀ _ (beta_pos hL₀ hε.1 (ζ / L₀)).ne'
      have hpow : L₀ ^ α * L₀⁻¹ = L₀ ^ (α - 1) := by
        rw [rpow_sub hL₀, rpow_one, div_eq_mul_inv]
      rw [hd.deriv, ha]
      calc
        L₀ ^ α * ((ζ / L₀) ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) *
            (M₀ * (regFlux α L₀ k γ ε (ζ / L₀) / ((ζ / L₀) ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) * L₀⁻¹))
          = M₀ * (L₀ ^ α * L₀⁻¹) * (((ζ / L₀) ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) *
              (regFlux α L₀ k γ ε (ζ / L₀) / ((ζ / L₀) ^ 2 + (ε / L₀) ^ 2) ^ (α / 2))) := by ring
        _ = M₀ * L₀ ^ (α - 1) * regFlux α L₀ k γ ε (ζ / L₀) := by rw [hpow, hcancel]
    have hF_deriv : HasDerivAt (fun ζ ↦ M₀ * L₀ ^ (α - 1) * regFlux α L₀ k γ ε (ζ / L₀))
        (M₀ * L₀ ^ (α - 2) *
          (-2 * (ξ / L₀) + 3 * regCoeffB α L₀ k γ ε * (ξ / L₀) ^ 2)) ξ := by
      have haff : HasDerivAt (fun s : ℝ ↦ s / L₀) L₀⁻¹ ξ := by
        simpa using (hasDerivAt_id ξ).div_const L₀
      have hcomp := ((hasDerivAt_regFlux α L₀ k γ ε (ξ / L₀)).comp ξ haff).const_mul
        (M₀ * L₀ ^ (α - 1))
      have hpow : L₀ ^ (α - 1) * L₀⁻¹ = L₀ ^ (α - 2) := by
        rw [show α - 2 = (α - 1) - 1 by ring, rpow_sub hL₀ (α - 1) 1, rpow_one, div_eq_mul_inv]
      convert hcomp using 1
      · ext ζ; rfl
      · rw [← hpow]; ring
    rw [hflux_eq, hF_deriv.deriv, abs_mul,
      abs_of_pos (mul_pos hM₀ (rpow_pos_of_pos hL₀ (α - 2)))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hM₀ (rpow_pos_of_pos hL₀ _)).le
    have hx0 : 0 ≤ ξ / L₀ := div_nonneg hξ.1 hL₀.le
    have hx1 : ξ / L₀ ≤ 1 := (div_le_one hL₀).2 hξ.2
    have hb_pos := regCoeffB_pos (α := α) hL₀ hk hγ hε.1
    have hb_le := regCoeffB_le hα0 hL₀ hk hγ hε.1
    have hx2 : (ξ / L₀) ^ 2 ≤ 1 := by nlinarith
    rw [abs_le]; constructor <;> nlinarith

theorem regInit_linear_right_uniform_bound {α L₀ k γ M₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hM₀ : 0 < M₀) :
    ∃ B₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ ξ ∈ Icc (0 : ℝ) L₀,
      0 ≤ regInit α L₀ k γ ε M₀ ξ ∧ regInit α L₀ k γ ε M₀ ξ ≤ B₀ * (L₀ - ξ) := by
  let CF : ℝ := 2 + (2 + k * γ * L₀ ^ (2 - α)) / 3
  let Cp : ℝ := max (CF * 2 ^ α) (2 * CF / (1 - α))
  have hCF_pos : 0 < CF := by
    dsimp [CF]; linarith [mul_pos (mul_pos hk hγ) (rpow_pos_of_pos hL₀ (2 - α))]
  have hCp_pos : 0 < Cp :=
    lt_of_lt_of_le (mul_pos hCF_pos (rpow_pos_of_pos two_pos _)) (le_max_left _ _)
  refine ⟨M₀ * Cp / L₀, div_pos (mul_pos hM₀ hCp_pos) hL₀, fun ε hε ξ hξ ↦ ?_⟩
  set x := ξ / L₀
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hξ.1 hL₀.le, (div_le_one hL₀).2 hξ.2⟩
  refine ⟨mul_nonneg hM₀.le (regProfile_nonneg hL₀ hk hγ hε.1 hx), ?_⟩
  have hF_bd : ∀ s ∈ Icc (0 : ℝ) 1, |regFlux α L₀ k γ ε s| ≤ CF := fun s hs ↦ by
    have hb_pos := regCoeffB_pos (α := α) hL₀ hk hγ hε.1
    have hb_le := regCoeffB_le hα0 hL₀ hk hγ hε.1
    have hc_pos : 0 < regCoeffC α L₀ k γ ε := by
      simpa [regFlux_def] using regFlux_zero_pos (α := α) hL₀ hk hγ hε.1
    have hc_le : regCoeffC α L₀ k γ ε ≤ 1 := by
      rw [regCoeffC_def, div_le_one (regMoment_pos hL₀ hε.1 0)]
      nlinarith [regMoment_pos (α := α) hL₀ hε.1 3, regMoment_two_lt_zero (α := α) hL₀ hε.1]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hs3 : s ^ 3 ≤ 1 := by nlinarith [hs.1, hs.2]
    rw [regFlux_def, abs_le]; constructor <;> dsimp [CF] <;> nlinarith [hs.1, pow_nonneg hs.1 3]
  have hprof_le : regProfile α L₀ k γ ε x ≤ Cp * (1 - x) := by
    have hcont : Continuous (fun s ↦ regFlux α L₀ k γ ε s / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) :=
      (by unfold regFlux; fun_prop : Continuous (regFlux α L₀ k γ ε)).div
        (continuous_beta hL₀ hε.1) fun s ↦ (beta_pos hL₀ hε.1 s).ne'
    rcases le_total ((1 : ℝ) / 2) x with hge | hle
    · have hsplit : regProfile α L₀ k γ ε x =
          ∫ s in x..1, -(regFlux α L₀ k γ ε s / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := volume) 0 x) (hcont.intervalIntegrable (μ := volume) x 1)
        have h1 := regProfile_one (α := α) (k := k) (γ := γ) hL₀ hε.1
        rw [regProfile_def] at h1 ⊢; rw [intervalIntegral.integral_neg]; linarith
      rw [hsplit]
      have hbd : ∫ s in x..1, -(regFlux α L₀ k γ ε s / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) ≤
          ∫ _ in x..1, CF * 2 ^ α := by
        refine intervalIntegral.integral_mono_on hx.2 (hcont.neg.intervalIntegrable (μ :=
          volume) x 1)
          intervalIntegrable_const fun s hs ↦ ?_
        have hs_nn : 0 ≤ s := by linarith [hge, hs.1]
        have hbeta : (1 / 2 : ℝ) ^ α ≤ (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) :=
          (rpow_le_rpow (by norm_num) (hge.trans hs.1) hα0).trans
            (by simpa [regDiff_apply] using rpow_le_regDiff hα0 hs_nn (ε := ε / L₀))
        have hinv : ((s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2))⁻¹ ≤ 2 ^ α := by
          rw [show (2 : ℝ) ^ α = ((1 / 2 : ℝ) ^ α)⁻¹ by rw [one_div, inv_rpow zero_le_two, inv_inv]]
          exact inv_anti₀ (rpow_pos_of_pos (by norm_num) α) hbeta
        have hF : -regFlux α L₀ k γ ε s ≤ CF := (neg_le_abs _).trans (hF_bd s ⟨hs_nn, hs.2⟩)
        rw [← neg_div, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right hF (inv_nonneg.2 (beta_pos hL₀ hε.1 s).le)).trans
          (mul_le_mul_of_nonneg_left hinv hCF_pos.le)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
      exact hbd.trans (by nlinarith [le_max_left (CF * 2 ^ α) (2 * CF / (1 - α)), hx.2])
    · have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ CF * s ^ (-α)) volume 0 x :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul CF
      have hbd : regProfile α L₀ k γ ε x ≤ ∫ s in (0 : ℝ)..x, CF * s ^ (-α) := by
        rw [regProfile_def, intervalIntegral.integral_of_le hx.1,
          intervalIntegral.integral_of_le hx.1]
        refine MeasureTheory.integral_mono_ae
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).1
            (hcont.intervalIntegrable (μ := volume) 0 x))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).1 hint_rpow) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hF : regFlux α L₀ k γ ε s ≤ CF :=
          (le_abs_self _).trans (hF_bd s ⟨hs.1.le, hs.2.trans hx.2⟩)
        have hinv : ((s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2))⁻¹ ≤ s ^ (-α) := by
          rw [rpow_neg hs.1.le]
          exact inv_anti₀ (rpow_pos_of_pos hs.1 α)
            (by simpa [regDiff_apply] using rpow_le_regDiff hα0 hs.1.le (ε := ε / L₀))
        rw [div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right hF (inv_nonneg.2 (beta_pos hL₀ hε.1 s).le)).trans
          (mul_le_mul_of_nonneg_left hinv hCF_pos.le)
      have heval : ∫ s in (0 : ℝ)..x, CF * s ^ (-α) = CF * x ^ (1 - α) / (1 - α) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : -1 < -α)),
          show -α + 1 = 1 - α by ring, zero_rpow (by linarith : 1 - α ≠ 0), sub_zero]; ring
      have h1 : CF * x ^ (1 - α) / (1 - α) ≤ CF / (1 - α) :=
        div_le_div_of_nonneg_right (by nlinarith [rpow_le_one hx.1 hx.2 (by linarith : 0 ≤ 1 - α)])
          (by linarith)
      have h2 : CF / (1 - α) ≤ (2 * CF / (1 - α)) * (1 - x) := by
        have hpos : 0 < CF / (1 - α) := div_pos hCF_pos (by linarith)
        rw [show 2 * CF / (1 - α) * (1 - x) = (CF / (1 - α)) * (2 * (1 - x)) by ring]; nlinarith
      exact hbd.trans (heval.le.trans (h1.trans (h2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [hx.2])))))
  rw [regInit_def]
  have h1x : 1 - x = (L₀ - ξ) / L₀ := by simp only [x]; field_simp [hL₀.ne']
  calc
    M₀ * regProfile α L₀ k γ ε x ≤ M₀ * (Cp * (1 - x)) := mul_le_mul_of_nonneg_left hprof_le hM₀.le
    _ = M₀ * Cp / L₀ * (L₀ - ξ) := by rw [h1x]; ring

/-! ### Part 5: Limit Profile and Uniform Convergence as `ε → 0⁺` -/

private theorem limitDenom_gt_three {α L₀ k γ : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) :
    3 < limitDenom α L₀ k γ := by
  rw [limitDenom_def, limitKappa_def, limitMoment_def, limitMoment_def]
  have hκ : 0 < k * γ * L₀ ^ (2 - α) := mul_pos (mul_pos hk hγ) (rpow_pos_of_pos hL₀ _)
  have hrat : 0 < 1 - (1 / ((3 : ℕ) + 1 - α)) / (1 / ((0 : ℕ) + 1 - α)) := by
    have h4 : 0 < 4 - α := by linarith
    rw [show 1 - (1 / ((3 : ℕ) + 1 - α)) / (1 / ((0 : ℕ) + 1 - α)) = 3 / (4 - α) by
      norm_num; field_simp [show (1 : ℝ) - α ≠ 0 by linarith, h4.ne']; ring]
    exact div_pos (by norm_num) h4
  linarith [mul_pos hκ hrat]

private theorem limitCoeffB_pos {α L₀ k γ : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) :
    0 < limitCoeffB α L₀ k γ := by
  rw [limitCoeffB_def]
  have hκ : 0 < limitKappa α L₀ k γ := by
    rw [limitKappa_def]; exact mul_pos (mul_pos hk hγ) (rpow_pos_of_pos hL₀ _)
  have hrat : 0 < 1 - limitMoment α 2 / limitMoment α 0 := by
    rw [limitMoment_def, limitMoment_def]
    have h3 : 0 < 3 - α := by linarith
    rw [show 1 - (1 / ((2 : ℕ) + 1 - α)) / (1 / ((0 : ℕ) + 1 - α)) = 2 / (3 - α) by
      norm_num; field_simp [show (1 : ℝ) - α ≠ 0 by linarith, h3.ne']; ring]
    exact div_pos two_pos h3
  exact div_pos (by linarith [mul_pos hκ hrat]) (by linarith [limitDenom_gt_three hα1 hL₀ hk hγ])

private theorem limitFlux_one_neg {α L₀ k γ : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) :
    limitFlux α L₀ k γ 1 < 0 := by
  have hD : 0 < limitDenom α L₀ k γ := by linarith [limitDenom_gt_three hα1 hL₀ hk hγ]
  have h3 : 0 < 3 - α := by linarith
  have h4 : 0 < 4 - α := by linarith
  have hDb : limitDenom α L₀ k γ * limitCoeffB α L₀ k γ =
      2 + limitKappa α L₀ k γ * (1 - limitMoment α 2 / limitMoment α 0) := by
    rw [limitCoeffB_def, mul_div_cancel₀ _ hD.ne']
  have hid : limitDenom α L₀ k γ * limitFlux α L₀ k γ 1 = -6 / ((3 - α) * (4 - α)) := by
    have hlin : limitDenom α L₀ k γ * limitFlux α L₀ k γ 1 =
        limitDenom α L₀ k γ * (limitMoment α 2 / limitMoment α 0 - 1) +
          (limitDenom α L₀ k γ * limitCoeffB α L₀ k γ) *
            (1 - limitMoment α 3 / limitMoment α 0) := by
      rw [limitFlux_def, limitCoeffC_def]; ring
    rw [hlin, hDb, limitDenom_def, limitMoment_def, limitMoment_def, limitMoment_def]
    norm_num; field_simp [show (1 : ℝ) - α ≠ 0 by linarith, h3.ne', h4.ne']; ring
  have hneg : limitDenom α L₀ k γ * limitFlux α L₀ k γ 1 < 0 := by
    rw [hid]; exact div_neg_of_neg_of_pos (by norm_num) (mul_pos h3 h4)
  nlinarith

private theorem limitFlux_zero_pos {α L₀ k γ : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) :
    0 < limitFlux α L₀ k γ 0 := by
  have hD : 0 < limitDenom α L₀ k γ := by linarith [limitDenom_gt_three hα1 hL₀ hk hγ]
  have hκ : 0 < limitKappa α L₀ k γ := by
    rw [limitKappa_def]; exact mul_pos (mul_pos hk hγ) (rpow_pos_of_pos hL₀ _)
  have h1 : 0 < 1 - α := by linarith
  have h3 : 0 < 3 - α := by linarith
  have h4 : 0 < 4 - α := by linarith
  have hDb : limitDenom α L₀ k γ * limitCoeffB α L₀ k γ =
      2 + limitKappa α L₀ k γ * (1 - limitMoment α 2 / limitMoment α 0) := by
    rw [limitCoeffB_def, mul_div_cancel₀ _ hD.ne']
  have hid : limitDenom α L₀ k γ * limitFlux α L₀ k γ 0 =
      (1 - α) * (6 - α + limitKappa α L₀ k γ) / ((3 - α) * (4 - α)) := by
    have hlin : limitDenom α L₀ k γ * limitFlux α L₀ k γ 0 =
        (limitDenom α L₀ k γ * limitMoment α 2 -
          (limitDenom α L₀ k γ * limitCoeffB α L₀ k γ) * limitMoment α 3) / limitMoment α 0 := by
      rw [limitFlux_def, limitCoeffC_def]; ring
    rw [hlin, hDb, limitDenom_def, limitMoment_def, limitMoment_def, limitMoment_def]
    norm_num; field_simp [h1.ne', h3.ne', h4.ne']; ring
  have hpos : 0 < limitDenom α L₀ k γ * limitFlux α L₀ k γ 0 := by
    rw [hid]; exact div_pos (mul_pos h1 (by linarith)) (mul_pos h3 h4)
  nlinarith

theorem limitProfile_zero {α L₀ k γ : ℝ} (hα1 : α < 1) : limitProfile α L₀ k γ 0 = 0 := by
  rw [limitProfile_def, zero_rpow (by linarith), zero_rpow (by linarith), zero_rpow (by linarith)]
  ring

theorem limitProfile_one {α L₀ k γ : ℝ} (hα1 : α < 1) : limitProfile α L₀ k γ 1 = 0 := by
  rw [limitProfile_def, one_rpow, one_rpow, one_rpow, limitCoeffC_def,
    limitMoment_def, limitMoment_def, limitMoment_def]
  norm_num
  field_simp [show (1 : ℝ) - α ≠ 0 by linarith, show (3 : ℝ) - α ≠ 0 by linarith,
    show (4 : ℝ) - α ≠ 0 by linarith]
  ring

theorem limitProfile_continuousOn {α L₀ k γ : ℝ} (hα1 : α < 1) :
    ContinuousOn (limitProfile α L₀ k γ) (Icc 0 1) := by
  have hcont : Continuous (limitProfile α L₀ k γ) := by
    unfold limitProfile
    exact (((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).div_const
      (1 - α)).sub ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).div_const (3 - α))).add
      ((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).div_const
        (4 - α))
  exact hcont.continuousOn

theorem limitInit_zero {α L₀ k γ M₀ : ℝ} (hα1 : α < 1) : limitInit α L₀ k γ M₀ 0 = 0 := by
  rw [limitInit_def, zero_div, limitProfile_zero hα1, mul_zero]

theorem limitInit_L₀ {α L₀ k γ M₀ : ℝ} (hα1 : α < 1) (hL₀ : 0 < L₀) :
    limitInit α L₀ k γ M₀ L₀ = 0 := by
  rw [limitInit_def, div_self hL₀.ne', limitProfile_one hα1, mul_zero]

theorem limitInit_continuousOn {α L₀ k γ M₀ : ℝ} (hα1 : α < 1) (hL₀ : 0 < L₀) :
    ContinuousOn (limitInit α L₀ k γ M₀) (Icc 0 L₀) :=
  continuousOn_const.mul ((limitProfile_continuousOn hα1).comp
    (continuous_id.div_const L₀).continuousOn fun _ hξ ↦
      ⟨div_nonneg hξ.1 hL₀.le, (div_le_one hL₀).2 hξ.2⟩)

theorem limitMoment_eq_integral {α : ℝ} (hα1 : α < 1) (m : ℕ) :
    limitMoment α m = ∫ s in (0 : ℝ)..1, s ^ m * s ^ (-α) := by
  have hcongr : ∫ s in (0 : ℝ)..1, s ^ m * s ^ (-α) = ∫ s in (0 : ℝ)..1, s ^ ((m : ℝ) - α) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [← rpow_natCast s m, ← rpow_add hs.1, sub_eq_add_neg]
  rw [hcongr, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (m : ℝ) - α)),
    show (m : ℝ) - α + 1 = (m : ℝ) + 1 - α by ring,
    one_rpow, zero_rpow (by linarith : (m : ℝ) + 1 - α ≠ 0), sub_zero, limitMoment_def]

private theorem intervalIntegrable_limitFlux {α L₀ k γ a b : ℝ}
    (hα1 : α < 1) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun s ↦ limitFlux α L₀ k γ s * s ^ (-α)) volume a b := by
  have h01 : IntervalIntegrable (fun s ↦ limitFlux α L₀ k γ s * s ^ (-α)) volume 0 1 := by
    have hsub : (fun s : ℝ ↦ limitFlux α L₀ k γ s * s ^ (-α)) =ᵐ[volume.restrict (uIoc 0 1)]
        fun s ↦ limitCoeffC α L₀ k γ * s ^ (-α) - s ^ ((2 : ℝ) - α) +
          limitCoeffB α L₀ k γ * s ^ ((3 : ℝ) - α) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [uIoc_of_le zero_le_one] at hs
      have h2 : s ^ (2 : ℕ) * s ^ (-α) = s ^ ((2 : ℝ) - α) := by
        rw [← rpow_natCast s 2, ← rpow_add hs.1]; norm_num; ring_nf
      have h3 : s ^ (3 : ℕ) * s ^ (-α) = s ^ ((3 : ℝ) - α) := by
        rw [← rpow_natCast s 3, ← rpow_add hs.1]; norm_num; ring_nf
      rw [limitFlux_def]; linear_combination -h2 + limitCoeffB α L₀ k γ * h3
    have i0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < -α)).const_mul (limitCoeffC α L₀ k γ)
    have i2 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < (2 : ℝ) - α)
    have i3 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < (3 : ℝ) - α)).const_mul (limitCoeffB α L₀ k γ)
    exact ((i0.sub i2).add i3).congr_ae hsub.symm
  exact h01.mono_set (uIcc_subset_uIcc (by simp [ha, hab.trans hb]) (by simp [ha.trans hab, hb]))

theorem limitProfile_eq_integral {α L₀ k γ x : ℝ} (hα1 : α < 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    limitProfile α L₀ k γ x = ∫ s in (0 : ℝ)..x, limitFlux α L₀ k γ s * s ^ (-α) := by
  have hcongr : ∫ s in (0 : ℝ)..x, limitFlux α L₀ k γ s * s ^ (-α) =
      ∫ s in (0 : ℝ)..x, (limitCoeffC α L₀ k γ * s ^ (-α) - s ^ ((2 : ℝ) - α) +
        limitCoeffB α L₀ k γ * s ^ ((3 : ℝ) - α)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [uIoc_of_le hx.1] at hs
    have h2 : s ^ (2 : ℕ) * s ^ (-α) = s ^ ((2 : ℝ) - α) := by
      rw [← rpow_natCast s 2, ← rpow_add hs.1]; norm_num; ring_nf
    have h3 : s ^ (3 : ℕ) * s ^ (-α) = s ^ ((3 : ℝ) - α) := by
      rw [← rpow_natCast s 3, ← rpow_add hs.1]; norm_num; ring_nf
    rw [limitFlux_def]; linear_combination -h2 + limitCoeffB α L₀ k γ * h3
  have i0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x)
    (by linarith : -1 < -α)).const_mul (limitCoeffC α L₀ k γ)
  have i2 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x)
    (by linarith : -1 < (2 : ℝ) - α)
  have i3 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x)
    (by linarith : -1 < (3 : ℝ) - α)).const_mul (limitCoeffB α L₀ k γ)
  rw [hcongr, intervalIntegral.integral_add (i0.sub i2) i3, intervalIntegral.integral_sub i0 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < -α)),
    integral_rpow (Or.inl (by linarith : -1 < (2 : ℝ) - α)),
    integral_rpow (Or.inl (by linarith : -1 < (3 : ℝ) - α)),
    show -α + 1 = 1 - α by ring, show (2 : ℝ) - α + 1 = 3 - α by ring,
    show (3 : ℝ) - α + 1 = 4 - α by ring,
    zero_rpow (by linarith), zero_rpow (by linarith), zero_rpow (by linarith), limitProfile_def]
  ring

theorem limitProfile_pos {α L₀ k γ x : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < limitProfile α L₀ k γ x := by
  obtain ⟨x₀, hx₀, hnn, hpos, hnp, hneg⟩ := cubic_flux_sign_structure
    (limitCoeffB_pos hα1 hL₀ hk hγ)
    (by simpa [limitFlux_def] using limitFlux_zero_pos hα1 hL₀ hk hγ)
    (by simpa [limitFlux_def] using limitFlux_one_neg hα1 hL₀ hk hγ)
  rcases le_total x x₀ with hle | hge
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_limitFlux (L₀ := L₀) (k := k) (γ := γ) (a := 0) (b := x / 2) hα1
        le_rfl (by linarith [hx.1]) (by linarith [hx.2]))
      (intervalIntegrable_limitFlux (L₀ := L₀) (k := k) (γ := γ) (a := x / 2) (b := x) hα1
        (by linarith [hx.1]) (by linarith [hx.1]) hx.2.le)
    rw [limitProfile_eq_integral hα1 ⟨hx.1.le, hx.2.le⟩, ← hsplit]
    have hleft : 0 ≤ ∫ s in (0 : ℝ)..(x / 2), limitFlux α L₀ k γ s * s ^ (-α) :=
      intervalIntegral.integral_nonneg (by linarith [hx.1]) fun s hs ↦
        mul_nonneg (hnn s ⟨hs.1, by linarith [hs.2, hx.1]⟩) (rpow_nonneg hs.1 _)
    have hcont : ContinuousOn (fun s ↦ limitFlux α L₀ k γ s * s ^ (-α)) (Icc (x / 2) x) :=
      ((by unfold limitFlux; fun_prop : Continuous (limitFlux α L₀ k γ)).continuousOn).mul
        (continuousOn_id.rpow_const fun s hs ↦ Or.inl (show s ≠ 0 by linarith [hs.1, hx.1]))
    have hright : 0 < ∫ s in (x / 2)..x, limitFlux α L₀ k γ s * s ^ (-α) :=
      intervalIntegral.integral_pos (by linarith [hx.1]) hcont
        (fun s hs ↦ mul_nonneg (hnn s ⟨by linarith [hs.1, hx.1], hs.2.trans hle⟩)
          (rpow_nonneg (by linarith [hs.1, hx.1]) _))
        ⟨x / 2, left_mem_Icc.2 (by linarith [hx.1]),
          mul_pos (hpos (x / 2) ⟨by linarith [hx.1], by linarith [hx.1]⟩)
            (rpow_pos_of_pos (by linarith [hx.1]) _)⟩
    linarith
  · have hsplit : limitProfile α L₀ k γ x =
        ∫ s in x..1, -(limitFlux α L₀ k γ s * s ^ (-α)) := by
      have h1 := limitProfile_one (α := α) (L₀ := L₀) (k := k) (γ := γ) hα1
      rw [limitProfile_eq_integral hα1 (right_mem_Icc.2 zero_le_one)] at h1
      rw [limitProfile_eq_integral hα1 ⟨hx.1.le, hx.2.le⟩]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_limitFlux (L₀ := L₀) (k := k) (γ := γ) hα1 le_rfl hx.1.le hx.2.le)
        (intervalIntegrable_limitFlux (L₀ := L₀) (k := k) (γ := γ) hα1 hx.1.le hx.2.le le_rfl)
      rw [intervalIntegral.integral_neg]; linarith
    rw [hsplit]
    have hcont : ContinuousOn (fun s ↦ -(limitFlux α L₀ k γ s * s ^ (-α))) (Icc x 1) :=
      (((by unfold limitFlux; fun_prop : Continuous (limitFlux α L₀ k γ)).continuousOn).mul
        (continuousOn_id.rpow_const fun s hs ↦ Or.inl (show s ≠ 0 by linarith [hs.1, hx.1]))).neg
    refine intervalIntegral.integral_pos hx.2 hcont (fun s hs ↦ ?_)
      ⟨1, right_mem_Icc.2 hx.2.le, ?_⟩
    · exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg
        (hnp s ⟨hge.trans hs.1.le, hs.2⟩) (rpow_nonneg (by linarith [hs.1, hx.1]) _))
    · simp only [one_rpow, mul_one, neg_pos]
      exact limitFlux_one_neg hα1 hL₀ hk hγ

private theorem tendsto_regMoment {α L₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (m : ℕ) :
    Tendsto (fun ε ↦ regMoment α L₀ ε m) (𝓝[>] 0) (𝓝 (limitMoment α m)) := by
  have heq : (fun ε ↦ regMoment α L₀ ε m) =
      fun ε ↦ ∫ s in Ioc (0 : ℝ) 1, s ^ m / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) := by
    ext ε; rw [regMoment_def, intervalIntegral.integral_of_le zero_le_one]
  have hlim : limitMoment α m = ∫ s in Ioc (0 : ℝ) 1, s ^ m * s ^ (-α) := by
    rw [limitMoment_eq_integral hα1 m, intervalIntegral.integral_of_le zero_le_one]
  rw [heq, hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ s ^ (-α)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (continuous_momentIntegrand hL₀ hε m).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hs.1.le m) (beta_pos hL₀ hε s).le)]
    have hbeta : s ^ α ≤ (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) := by
      simpa [regDiff_apply] using rpow_le_regDiff hα0 hs.1.le (ε := ε / L₀)
    exact (div_le_div_of_nonneg_right (pow_le_one₀ hs.1.le hs.2) (beta_pos hL₀ hε s).le).trans
      ((one_div_le_one_div_of_le (rpow_pos_of_pos hs.1 α) hbeta).trans_eq
        (by rw [one_div, rpow_neg hs.1.le]))
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < -α))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hcont : Continuous (fun ε : ℝ ↦ s ^ 2 + (ε / L₀) ^ 2) := by fun_prop
    have hlim_base : Tendsto (fun ε : ℝ ↦ s ^ 2 + (ε / L₀) ^ 2) (𝓝[>] 0) (𝓝 (s ^ 2)) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim_pow : Tendsto (fun ε : ℝ ↦ (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) (𝓝[>] 0)
        (𝓝 (s ^ α)) := by
      have h := (continuousAt_rpow_const (s ^ 2) (α / 2)
        (Or.inl (sq_pos_of_pos hs.1).ne')).tendsto.comp hlim_base
      have hs2 : (s ^ 2) ^ (α / 2) = s ^ α := by
        rw [show s ^ (2 : ℕ) = s ^ (2 : ℝ) by norm_cast, ← rpow_mul hs.1.le]; ring_nf
      rw [hs2] at h; exact h
    have hdiv : Tendsto (fun ε : ℝ ↦ s ^ m / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2))
        (𝓝[>] 0) (𝓝 (s ^ m / s ^ α)) :=
      (tendsto_const_nhds (x := s ^ m)).div hlim_pow (rpow_pos_of_pos hs.1 α).ne'
    have hrhs : s ^ m / s ^ α = s ^ m * s ^ (-α) := by rw [div_eq_mul_inv, ← rpow_neg hs.1.le]
    rwa [hrhs] at hdiv

private theorem tendsto_regCoeffs {α L₀ k γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) :
    Tendsto (fun ε ↦ regCoeffB α L₀ k γ ε) (𝓝[>] 0) (𝓝 (limitCoeffB α L₀ k γ)) ∧
    Tendsto (fun ε ↦ regCoeffC α L₀ k γ ε) (𝓝[>] 0) (𝓝 (limitCoeffC α L₀ k γ)) := by
  have hm0 := tendsto_regMoment hα0 hα1 hL₀ 0
  have hm2 := tendsto_regMoment hα0 hα1 hL₀ 2
  have hm3 := tendsto_regMoment hα0 hα1 hL₀ 3
  have hm0_ne : limitMoment α 0 ≠ 0 := by
    rw [limitMoment_def]; exact one_div_ne_zero (by norm_num; linarith)
  have hκ : Tendsto (fun ε ↦ regKappa α L₀ k γ ε) (𝓝[>] 0) (𝓝 (limitKappa α L₀ k γ)) := by
    have hcont : Continuous (fun ε : ℝ ↦ 1 + (ε / L₀) ^ 2) := by fun_prop
    have h1 : Tendsto (fun ε : ℝ ↦ 1 + (ε / L₀) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hbase : Tendsto (fun ε : ℝ ↦ (1 + (ε / L₀) ^ 2) ^ (α / 2)) (𝓝[>] 0) (𝓝 1) := by
      have h : Tendsto (fun ε : ℝ ↦ (1 + (ε / L₀) ^ 2) ^ (α / 2)) (𝓝[>] 0)
          (𝓝 ((1 : ℝ) ^ (α / 2))) :=
        (continuousAt_rpow_const (1 : ℝ) (α / 2) (Or.inl one_ne_zero)).tendsto.comp h1
      rwa [one_rpow] at h
    have hdiv : Tendsto (fun ε : ℝ ↦ (k * γ * L₀ ^ (2 - α)) / (1 + (ε / L₀) ^ 2) ^ (α / 2))
        (𝓝[>] 0) (𝓝 ((k * γ * L₀ ^ (2 - α)) / 1)) :=
      (tendsto_const_nhds (x := k * γ * L₀ ^ (2 - α))).div hbase one_ne_zero
    rwa [div_one] at hdiv
  have hD : Tendsto (fun ε ↦ regDenom α L₀ k γ ε) (𝓝[>] 0) (𝓝 (limitDenom α L₀ k γ)) := by
    unfold regDenom limitDenom
    exact tendsto_const_nhds.add (hκ.mul (tendsto_const_nhds.sub (hm3.div hm0 hm0_ne)))
  have hD_ne : limitDenom α L₀ k γ ≠ 0 := by linarith [limitDenom_gt_three hα1 hL₀ hk hγ]
  have hB : Tendsto (fun ε ↦ regCoeffB α L₀ k γ ε) (𝓝[>] 0) (𝓝 (limitCoeffB α L₀ k γ)) := by
    unfold regCoeffB limitCoeffB
    exact (tendsto_const_nhds.add
      (hκ.mul (tendsto_const_nhds.sub (hm2.div hm0 hm0_ne)))).div hD hD_ne
  exact ⟨hB, by unfold regCoeffC limitCoeffC; exact (hm2.sub (hB.mul hm3)).div hm0 hm0_ne⟩

theorem regInit_tendsto_limitInit_uniform {α L₀ k γ M₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) :
    ∀ η > 0, ∃ δ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ ξ ∈ Icc (0 : ℝ) L₀,
      |regInit α L₀ k γ ε M₀ ξ - limitInit α L₀ k γ M₀ ξ| < η := by
  intro η hη
  let Clim : ℝ := |limitCoeffC α L₀ k γ| + 1 + |limitCoeffB α L₀ k γ|
  let err : ℝ → ℝ := fun ε ↦
    (|M₀| + 1) * ((|regCoeffC α L₀ k γ ε - limitCoeffC α L₀ k γ| +
      |regCoeffB α L₀ k γ ε - limitCoeffB α L₀ k γ|) * limitMoment α 0 +
      Clim * (limitMoment α 0 - regMoment α L₀ ε 0))
  have herr_tendsto : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨hB, hC⟩ := tendsto_regCoeffs hα0 hα1 hL₀ hk hγ
    have hm0 := tendsto_regMoment hα0 hα1 hL₀ 0
    have hB0 : Tendsto (fun ε ↦ |regCoeffB α L₀ k γ ε - limitCoeffB α L₀ k γ|) (𝓝[>] 0) (𝓝 0) := by
      simpa [sub_self] using (hB.sub (tendsto_const_nhds (x := limitCoeffB α L₀ k γ))).abs
    have hC0 : Tendsto (fun ε ↦ |regCoeffC α L₀ k γ ε - limitCoeffC α L₀ k γ|) (𝓝[>] 0) (𝓝 0) := by
      simpa [sub_self] using (hC.sub (tendsto_const_nhds (x := limitCoeffC α L₀ k γ))).abs
    have hm_sub : Tendsto (fun ε ↦ limitMoment α 0 - regMoment α L₀ ε 0) (𝓝[>] 0) (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := limitMoment α 0)).sub hm0
    have h0 := (tendsto_const_nhds (x := |M₀| + 1)).mul
      (((hC0.add hB0).mul (tendsto_const_nhds (x := limitMoment α 0))).add
        ((tendsto_const_nhds (x := Clim)).mul hm_sub))
    simpa [err] using h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (herr_tendsto.eventually (gt_mem_nhds hη))
  refine ⟨δ, hδ, fun ε hε ξ hξ ↦ ?_⟩
  set x := ξ / L₀
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hξ.1 hL₀.le, (div_le_one hL₀).2 hξ.2⟩
  have hε_ball : err ε < η := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2, hε.1⟩
  have hprof_diff : |regProfile α L₀ k γ ε x - limitProfile α L₀ k γ x| ≤
      (|regCoeffC α L₀ k γ ε - limitCoeffC α L₀ k γ| +
        |regCoeffB α L₀ k γ ε - limitCoeffB α L₀ k γ|) * limitMoment α 0 +
        Clim * (limitMoment α 0 - regMoment α L₀ ε 0) := by
    rw [regProfile_def, limitProfile_eq_integral hα1 hx]
    have i1 : IntervalIntegrable
        (fun s ↦ regFlux α L₀ k γ ε s / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) volume 0 x :=
      ((by unfold regFlux; fun_prop : Continuous (regFlux α L₀ k γ ε)).div
        (continuous_beta (α := α) hL₀ hε.1)
        fun s ↦ (beta_pos (α := α) hL₀ hε.1 s).ne').intervalIntegrable (μ := volume) 0 x
    have i2 := intervalIntegrable_limitFlux (L₀ := L₀) (k := k) (γ := γ) hα1 le_rfl hx.1 hx.2
    let G : ℝ → ℝ := fun s ↦
      (|regCoeffC α L₀ k γ ε - limitCoeffC α L₀ k γ| +
        |regCoeffB α L₀ k γ ε - limitCoeffB α L₀ k γ|) * s ^ (-α) +
      Clim * (s ^ (-α) - 1 / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2))
    have j0 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < -α)
    have j1 : IntervalIntegrable
        (fun s : ℝ ↦ 1 / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) volume 0 1 :=
      (continuous_const.div (continuous_beta (α := α) hL₀ hε.1)
        fun s ↦ (beta_pos (α := α) hL₀ hε.1 s).ne').intervalIntegrable (μ := volume) 0 1
    have hG_int : IntervalIntegrable G volume 0 1 :=
      (j0.const_mul _).add ((j0.sub j1).const_mul Clim)
    have hG0x : IntervalIntegrable G volume 0 x :=
      hG_int.mono_set (uIcc_subset_uIcc (by simp) (by simp [hx.1, hx.2]))
    have hGx1 : IntervalIntegrable G volume x 1 :=
      hG_int.mono_set (uIcc_subset_uIcc (by simp [hx.1, hx.2]) (by simp))
    have hstep1 : |(∫ s in (0 : ℝ)..x, regFlux α L₀ k γ ε s / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) -
        ∫ s in (0 : ℝ)..x, limitFlux α L₀ k γ s * s ^ (-α)| ≤ ∫ s in (0 : ℝ)..x, G s := by
      rw [← intervalIntegral.integral_sub i1 i2]
      refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
      refine MeasureTheory.integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).1 (i1.sub i2).abs)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).1 hG0x) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs1 : s ≤ 1 := hs.2.trans hx.2
      have hinv : 1 / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) ≤ s ^ (-α) := by
        rw [one_div, rpow_neg hs.1.le]
        exact inv_anti₀ (rpow_pos_of_pos hs.1 α)
          (by simpa [regDiff_apply] using rpow_le_regDiff hα0 hs.1.le (ε := ε / L₀))
      have hs3 : |s ^ 3| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hs.1.le 3)]; exact pow_le_one₀ hs.1.le hs1
      have hF_diff : |regFlux α L₀ k γ ε s - limitFlux α L₀ k γ s| ≤
          |regCoeffC α L₀ k γ ε - limitCoeffC α L₀ k γ| +
            |regCoeffB α L₀ k γ ε - limitCoeffB α L₀ k γ| := by
        rw [show regFlux α L₀ k γ ε s - limitFlux α L₀ k γ s =
            (regCoeffC α L₀ k γ ε - limitCoeffC α L₀ k γ) +
              (regCoeffB α L₀ k γ ε - limitCoeffB α L₀ k γ) * s ^ 3 by
            rw [regFlux_def, limitFlux_def]; ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]; nlinarith [abs_nonneg (regCoeffB α L₀ k γ ε - limitCoeffB α L₀ k γ)]
      have hF_lim : |limitFlux α L₀ k γ s| ≤ Clim := by
        rw [limitFlux_def]; dsimp [Clim]
        have hs2 : |s ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (sq_nonneg s)]; exact pow_le_one₀ hs.1.le hs1
        have h1 := abs_add_le (limitCoeffC α L₀ k γ - s ^ 2) (limitCoeffB α L₀ k γ * s ^ 3)
        have h2 := abs_sub (limitCoeffC α L₀ k γ) (s ^ 2)
        rw [abs_mul] at h1; nlinarith [abs_nonneg (limitCoeffB α L₀ k γ)]
      rw [show regFlux α L₀ k γ ε s / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) -
            limitFlux α L₀ k γ s * s ^ (-α) =
          (regFlux α L₀ k γ ε s - limitFlux α L₀ k γ s) *
            (1 / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2)) +
          limitFlux α L₀ k γ s * (1 / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) - s ^ (-α)) by ring]
      have h1_pos : 0 < 1 / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) :=
        div_pos one_pos (beta_pos hL₀ hε.1 s)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos h1_pos, abs_of_nonpos (sub_nonpos.2 hinv), neg_sub]
      dsimp [G]; gcongr
    have hstep2 : ∫ s in (0 : ℝ)..x, G s ≤ ∫ s in (0 : ℝ)..1, G s := by
      have htail : 0 ≤ ∫ s in x..1, G s := by
        rw [intervalIntegral.integral_of_le hx.2]
        refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
        have hs0 : 0 < s := hx.1.trans_lt hs.1
        have hinv : 1 / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) ≤ s ^ (-α) := by
          rw [one_div, rpow_neg hs0.le]
          exact inv_anti₀ (rpow_pos_of_pos hs0 α)
            (by simpa [regDiff_apply] using rpow_le_regDiff hα0 hs0.le (ε := ε / L₀))
        have hClim_nn : 0 ≤ Clim := by dsimp [Clim]; positivity
        exact add_nonneg (mul_nonneg (by positivity) (rpow_nonneg hs0.le _))
          (mul_nonneg hClim_nn (sub_nonneg.2 hinv))
      have hadd := intervalIntegral.integral_add_adjacent_intervals hG0x hGx1
      linarith
    have hstep3 : ∫ s in (0 : ℝ)..1, G s =
        (|regCoeffC α L₀ k γ ε - limitCoeffC α L₀ k γ| +
          |regCoeffB α L₀ k γ ε - limitCoeffB α L₀ k γ|) * limitMoment α 0 +
          Clim * (limitMoment α 0 - regMoment α L₀ ε 0) := by
      dsimp [G]
      rw [intervalIntegral.integral_add (j0.const_mul _) ((j0.sub j1).const_mul Clim),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub j0 j1,
        show ∫ s in (0 : ℝ)..1, s ^ (-α) = limitMoment α 0 by
          simpa using (limitMoment_eq_integral hα1 0).symm,
        show ∫ s in (0 : ℝ)..1, 1 / (s ^ 2 + (ε / L₀) ^ 2) ^ (α / 2) = regMoment α L₀ ε 0 by
          simp [regMoment_def]]
    exact hstep1.trans (hstep2.trans_eq hstep3)
  rw [regInit_def, limitInit_def, ← mul_sub, abs_mul]
  exact ((mul_le_mul_of_nonneg_right (by linarith : |M₀| ≤ |M₀| + 1) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hprof_diff (by positivity))).trans_lt hε_ball

/-! ### Part 6: Eigenfunction Domination by `limitInit` -/

private theorem hasDerivAt_limitProfile {α L₀ k γ t : ℝ} (hα1 : α < 1) (ht : 0 < t) :
    HasDerivAt (limitProfile α L₀ k γ) (limitFlux α L₀ k γ t * t ^ (-α)) t := by
  have d1 := ((hasDerivAt_id t).rpow_const (p := 1 - α) (Or.inl ht.ne')).const_mul
    (limitCoeffC α L₀ k γ) |>.div_const (1 - α)
  have d2 := ((hasDerivAt_id t).rpow_const (p := 3 - α) (Or.inl ht.ne')).div_const (3 - α)
  have d3 := ((hasDerivAt_id t).rpow_const (p := 4 - α) (Or.inl ht.ne')).const_mul
    (limitCoeffB α L₀ k γ) |>.div_const (4 - α)
  have h := (d1.fun_sub d2).fun_add d3
  convert h using 1
  · ext s; exact limitProfile_def α L₀ k γ s
  · rw [limitFlux_def]
    have e2 : t ^ ((3 : ℝ) - α - 1) = t ^ 2 * t ^ (-α) := by
      rw [show (3 : ℝ) - α - 1 = (2 : ℕ) + (-α) by norm_num; ring, rpow_add ht, rpow_natCast]
    have e3 : t ^ ((4 : ℝ) - α - 1) = t ^ 3 * t ^ (-α) := by
      rw [show (4 : ℝ) - α - 1 = (3 : ℕ) + (-α) by norm_num; ring, rpow_add ht, rpow_natCast]
    simp only [id_eq]
    rw [show (1 : ℝ) - α - 1 = -α by ring, e2, e3]
    field_simp [show (1 : ℝ) - α ≠ 0 by linarith, show (3 : ℝ) - α ≠ 0 by linarith,
      show (4 : ℝ) - α ≠ 0 by linarith]

private theorem eigenmode_deriv_rpow_bound {α L₀ k lam Mφ : ℝ} {φ : ℝ → ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hlam : 0 < lam)
    (hMφ_nn : 0 ≤ Mφ) (hφ_bd : ∀ x ∈ Icc (0 : ℝ) 1, |φ x| ≤ Mφ)
    (hφ_ode : ∀ x ∈ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 2 φ x ∧
      DifferentiableAt ℝ (fun t ↦ t ^ α * deriv φ t) x ∧
      L₀ ^ (α - 2) * deriv (fun t ↦ t ^ α * deriv φ t) x +
        (k / (2 - α)) * x * deriv φ x + lam * φ x = 0) :
    ∃ C₃ ≥ 0, ∀ x ∈ Ioo (0 : ℝ) 1, |deriv φ x| ≤ C₃ * x ^ (-α) := by
  let a : ℝ := L₀ ^ (2 - α) * (k / (2 - α) ^ 2)
  let K : ℝ → ℝ := fun t ↦ Real.exp (a * t ^ (2 - α))
  let P : ℝ → ℝ := fun t ↦ L₀ ^ (α - 2) * K t * t ^ α
  have ha_pos : 0 < a := mul_pos (rpow_pos_of_pos hL₀ _) (div_pos hk (sq_pos_of_pos (by linarith)))
  have hP_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ P t * deriv φ t) (-lam * K x * φ x) x := fun x hx ↦ by
    have hK : HasDerivAt K (K x * (L₀ ^ (2 - α) * (k / (2 - α)) * x ^ (1 - α))) x := by
      have h2 := (((hasDerivAt_id x).rpow_const (p := 2 - α) (Or.inl hx.1.ne')).const_mul a).exp
      convert h2 using 1
      · ext t; rfl
      · simp only [id_eq]
        rw [show (2 : ℝ) - α - 1 = 1 - α by ring]
        dsimp only [K, a]; field_simp [show (2 : ℝ) - α ≠ 0 by linarith]
    have hprod := (hK.const_mul (L₀ ^ (α - 2))).fun_mul (hφ_ode x hx).2.1.hasDerivAt
    have heq : (fun t ↦ L₀ ^ (α - 2) * K t * (t ^ α * deriv φ t)) = fun t ↦ P t * deriv φ t := by
      ext t; dsimp [P]; ring
    rw [heq] at hprod
    convert hprod using 1
    have hL : L₀ ^ (α - 2) * L₀ ^ (2 - α) = 1 := by
      rw [← rpow_add hL₀, show (α - 2) + (2 - α) = 0 by ring, rpow_zero]
    have hxpow : x ^ (1 - α) * x ^ α = x := by
      rw [← rpow_add hx.1, show (1 - α) + α = 1 by ring, rpow_one]
    have hterm : L₀ ^ (α - 2) * (K x * (L₀ ^ (2 - α) * (k / (2 - α)) * x ^ (1 - α))) *
        (x ^ α * deriv φ x) = K x * ((k / (2 - α)) * x * deriv φ x) := by
      calc
        L₀ ^ (α - 2) * (K x * (L₀ ^ (2 - α) * (k / (2 - α)) * x ^ (1 - α))) *
            (x ^ α * deriv φ x)
          = (L₀ ^ (α - 2) * L₀ ^ (2 - α)) * K x * (k / (2 - α)) *
              (x ^ (1 - α) * x ^ α) * deriv φ x := by ring
        _ = K x * ((k / (2 - α)) * x * deriv φ x) := by rw [hL, hxpow]; ring
    rw [hterm]; linear_combination -K x * (hφ_ode x hx).2.2
  let C₁ : ℝ := lam * Real.exp a * Mφ
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le) hMφ_nn
  let C₂ : ℝ := |P (1 / 2) * deriv φ (1 / 2)| + C₁
  refine ⟨C₂ * L₀ ^ (2 - α),
    mul_nonneg (add_nonneg (abs_nonneg _) hC₁_nn) (rpow_pos_of_pos hL₀ _).le, fun x hx ↦ ?_⟩
  have hbd_all : ∀ t ∈ Ioo (0 : ℝ) 1, ‖deriv (fun s ↦ P s * deriv φ s) t‖ ≤ C₁ := fun t ht ↦ by
    rw [(hP_deriv t ht).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hlam,
      abs_of_pos (Real.exp_pos _)]
    have hK_le : K t ≤ Real.exp a := Real.exp_le_exp.2
      (by nlinarith [rpow_le_one ht.1.le ht.2.le (by linarith : 0 ≤ 2 - α)])
    exact mul_le_mul (mul_le_mul_of_nonneg_left hK_le hlam.le) (hφ_bd t ⟨ht.1.le, ht.2.le⟩)
      (abs_nonneg _) (mul_nonneg hlam.le (Real.exp_pos _).le)
  have hmvt := (convex_Ioo (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hP_deriv t ht).differentiableAt) hbd_all
    (show (1 : ℝ) / 2 ∈ Ioo 0 1 by norm_num) hx
  have hdist : ‖x - (1 : ℝ) / 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hPφ_le : |P x * deriv φ x| ≤ C₂ := by
    have hsub : |P x * deriv φ x - P (1 / 2) * deriv φ (1 / 2)| ≤ C₁ :=
      hmvt.trans (by simpa using mul_le_mul_of_nonneg_left hdist hC₁_nn)
    have := abs_sub_abs_le_abs_sub (P x * deriv φ x) (P (1 / 2) * deriv φ (1 / 2))
    dsimp [C₂]; linarith
  have hK_ge : 1 ≤ K x := Real.one_le_exp (mul_nonneg ha_pos.le (rpow_nonneg hx.1.le _))
  have hbase_pos : 0 < L₀ ^ (α - 2) * x ^ α :=
    mul_pos (rpow_pos_of_pos hL₀ _) (rpow_pos_of_pos hx.1 _)
  have hP_ge : L₀ ^ (α - 2) * x ^ α ≤ P x := by dsimp [P]; nlinarith
  have hP_pos : 0 < P x := hbase_pos.trans_le hP_ge
  rw [abs_mul, abs_of_pos hP_pos] at hPφ_le
  exact (((le_div_iff₀' hP_pos).2 hPφ_le).trans
    (div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) hC₁_nn) hbase_pos hP_ge)).trans_eq (by
      rw [div_eq_mul_inv, mul_inv, ← rpow_neg hL₀.le, ← rpow_neg hx.1.le,
        show -(α - 2) = 2 - α by ring]; ring)

theorem exists_scale_limitInit_ge_abs_eigenmode
    {α L₀ k γ lam : ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hlam : 0 < lam)
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0)
    (hφ_ode : ∀ x ∈ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 2 φ x ∧
      DifferentiableAt ℝ (fun t ↦ t ^ α * deriv φ t) x ∧
      L₀ ^ (α - 2) * deriv (fun t ↦ t ^ α * deriv φ t) x +
        (k / (2 - α)) * x * deriv φ x + lam * φ x = 0) :
    ∃ M₀ > 0, ∀ ξ ∈ Icc (0 : ℝ) L₀, |φ (ξ / L₀)| ≤ limitInit α L₀ k γ M₀ ξ := by
  obtain ⟨Mφ₀, hMφ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  let Mφ : ℝ := max Mφ₀ 0
  have hφ_bd : ∀ x ∈ Icc (0 : ℝ) 1, |φ x| ≤ Mφ := fun x hx ↦
    (hMφ₀ x hx).trans (le_max_left _ _)
  obtain ⟨C₃, hC₃_nn, hderiv_bd⟩ :=
    eigenmode_deriv_rpow_bound hα1 hL₀ hk hlam (le_max_right _ _) hφ_bd hφ_ode
  have hφ_left : ∀ x ∈ Icc (0 : ℝ) 1, |φ x| ≤ (C₃ / (1 - α)) * x ^ (1 - α) := by
    have hcont_pow : ContinuousOn (fun t : ℝ ↦ (C₃ / (1 - α)) * t ^ (1 - α)) (Icc 0 1) :=
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).continuousOn
    have hpow_d : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (C₃ / (1 - α)) * s ^ (1 - α)) (C₃ * t ^ (-α)) t := fun t ht ↦ by
      have h := ((hasDerivAt_id t).rpow_const (p := 1 - α) (Or.inl ht.1.ne')).const_mul
        (C₃ / (1 - α))
      convert h using 1
      · ext s; rfl
      · simp only [id_eq]
        rw [show (1 : ℝ) - α - 1 = -α by ring]; field_simp [show (1 : ℝ) - α ≠ 0 by linarith]
    have hanti_pos : AntitoneOn (fun t ↦ φ t - (C₃ / (1 - α)) * t ^ (1 - α)) (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (hφ_cont.sub hcont_pow)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (((hφ_ode t ht).1.differentiableAt (by norm_num)).sub
            (hpow_d t ht).differentiableAt).differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          rw [(((hφ_ode t ht).1.differentiableAt (by norm_num)).hasDerivAt.fun_sub
            (hpow_d t ht)).deriv]
          linarith [(le_abs_self _).trans (hderiv_bd t ht)]
    have hanti_neg : AntitoneOn (fun t ↦ -φ t - (C₃ / (1 - α)) * t ^ (1 - α)) (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (hφ_cont.neg.sub hcont_pow)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (((hφ_ode t ht).1.differentiableAt (by norm_num)).neg.sub
            (hpow_d t ht).differentiableAt).differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          rw [(((hφ_ode t ht).1.differentiableAt (by norm_num)).hasDerivAt.fun_neg.fun_sub
            (hpow_d t ht)).deriv]
          linarith [(neg_le_abs _).trans (hderiv_bd t ht)]
    intro x hx
    have h1 := hanti_pos (left_mem_Icc.2 zero_le_one) hx hx.1
    have h2 := hanti_neg (left_mem_Icc.2 zero_le_one) hx hx.1
    simp only [hφ0, neg_zero, zero_rpow (by linarith : 1 - α ≠ 0), mul_zero, sub_zero] at h1 h2
    rw [abs_le]; constructor <;> linarith
  let C₅ : ℝ := C₃ * 2 ^ α
  have hφ_right : ∀ x ∈ Icc ((1 : ℝ) / 2) 1, |φ x| ≤ C₅ * (1 - x) := by
    have hsub : Icc ((1 : ℝ) / 2) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
    have hbd_r : ∀ t ∈ Ioo ((1 : ℝ) / 2) 1, |deriv φ t| ≤ C₅ := fun t ht ↦ by
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      have hpow : t ^ (-α) ≤ 2 ^ α := by
        rw [rpow_neg ht'.1.le,
          show (2 : ℝ) ^ α = ((1 / 2 : ℝ) ^ α)⁻¹ by rw [one_div, inv_rpow zero_le_two, inv_inv]]
        exact inv_anti₀ (rpow_pos_of_pos (by norm_num) α) (rpow_le_rpow (by norm_num) ht.1.le hα0)
      exact (hderiv_bd t ht').trans (mul_le_mul_of_nonneg_left hpow hC₃_nn)
    have hmono_pos : MonotoneOn (fun t ↦ φ t + C₅ * t) (Icc (1 / 2) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) 1)
        ((hφ_cont.mono hsub).add (continuous_const.mul continuous_id).continuousOn)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
          exact (((hφ_ode t ht').1.differentiableAt (by norm_num)).add
            ((hasDerivAt_id t).const_mul C₅).differentiableAt).differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
          have hd := ((hφ_ode t ht').1.differentiableAt (by norm_num)).hasDerivAt.fun_add
            (show HasDerivAt (fun s ↦ C₅ * s) C₅ t by simpa using (hasDerivAt_id t).const_mul C₅)
          rw [hd.deriv]; linarith [(neg_le_abs _).trans (hbd_r t ht)]
    have hmono_neg : MonotoneOn (fun t ↦ -φ t + C₅ * t) (Icc (1 / 2) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) 1)
        ((hφ_cont.mono hsub).neg.add (continuous_const.mul continuous_id).continuousOn)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
          exact (((hφ_ode t ht').1.differentiableAt (by norm_num)).neg.add
            ((hasDerivAt_id t).const_mul C₅).differentiableAt).differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
          have hd := ((hφ_ode t ht').1.differentiableAt (by norm_num)).hasDerivAt.fun_neg.fun_add
            (show HasDerivAt (fun s ↦ C₅ * s) C₅ t by simpa using (hasDerivAt_id t).const_mul C₅)
          rw [hd.deriv]; linarith [(le_abs_self _).trans (hbd_r t ht)]
    intro x hx
    have h1 := hmono_pos hx (right_mem_Icc.2 (by norm_num)) hx.2
    have h2 := hmono_neg hx (right_mem_Icc.2 (by norm_num)) hx.2
    simp only [hφ1, neg_zero, mul_one, zero_add] at h1 h2
    rw [abs_le]; constructor <;> linarith
  have hc0 : 0 < limitCoeffC α L₀ k γ := by
    simpa [limitFlux_def] using limitFlux_zero_pos hα1 hL₀ hk hγ
  have hb0 := limitCoeffB_pos hα1 hL₀ hk hγ
  let c₁ : ℝ := limitCoeffC α L₀ k γ / (2 * (1 - α))
  let δ₀ : ℝ := min (1 / 4) c₁
  have hc₁_pos : 0 < c₁ := div_pos hc0 (by linarith)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) hc₁_pos
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_left _ _
  have hlim_left : ∀ x ∈ Icc (0 : ℝ) δ₀, c₁ * x ^ (1 - α) ≤ limitProfile α L₀ k γ x := fun x hx ↦ by
    rw [limitProfile_def]
    have h3 : x ^ (3 - α) = x ^ 2 * x ^ (1 - α) := by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · rw [zero_rpow (by linarith), zero_rpow (by linarith), mul_zero]
      · rw [show (3 : ℝ) - α = (2 : ℕ) + (1 - α) by norm_num; ring, rpow_add hx_pos, rpow_natCast]
    have hdiv3 : x ^ 2 / (3 - α) ≤ c₁ :=
      (div_le_self (sq_nonneg x) (by linarith : (1 : ℝ) ≤ 3 - α)).trans
        ((by nlinarith [hx.1, hx.2.trans (hδ₀_le.trans (by norm_num : (1 : ℝ) / 4 ≤ 1))] :
          x ^ 2 ≤ x).trans (hx.2.trans (min_le_right _ _)))
    have hlast : 0 ≤ limitCoeffB α L₀ k γ * x ^ (4 - α) / (4 - α) :=
      div_nonneg (mul_nonneg hb0.le (rpow_nonneg hx.1 _)) (by linarith)
    have hfactor : limitCoeffC α L₀ k γ * x ^ (1 - α) / (1 - α) -
          x ^ 2 * x ^ (1 - α) / (3 - α) = (2 * c₁ - x ^ 2 / (3 - α)) * x ^ (1 - α) := by
      dsimp [c₁]
      field_simp [show (1 : ℝ) - α ≠ 0 by linarith, show (3 : ℝ) - α ≠ 0 by linarith]
    rw [h3]
    linarith [mul_le_mul_of_nonneg_right (show c₁ ≤ 2 * c₁ - x ^ 2 / (3 - α) by linarith)
      (rpow_nonneg hx.1 (1 - α))]
  let c₂ : ℝ := (-limitFlux α L₀ k γ 1) / 2
  have hc₂_pos : 0 < c₂ := div_pos (neg_pos.2 (limitFlux_one_neg hα1 hL₀ hk hγ)) two_pos
  have hF_ev := ((isOpen_gt' (-c₂)).preimage
    (by unfold limitFlux; fun_prop : Continuous (limitFlux α L₀ k γ))).mem_nhds
    (show limitFlux α L₀ k γ 1 < -c₂ by dsimp [c₂]; linarith [limitFlux_one_neg hα1 hL₀ hk hγ])
  obtain ⟨δ₁', hδ₁', hball₁⟩ := Metric.mem_nhds_iff.1 hF_ev
  let δ₁ : ℝ := min (1 / 4) (δ₁' / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (half_pos hδ₁')
  have hδ₁_le : δ₁ ≤ 1 / 4 := min_le_left _ _
  have hlim_right : ∀ x ∈ Icc (1 - δ₁) 1, c₂ * (1 - x) ≤ limitProfile α L₀ k γ x := by
    have hanti : AntitoneOn (fun t ↦ limitProfile α L₀ k γ t + c₂ * t) (Icc (1 - δ₁) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (1 - δ₁) 1)
        (((limitProfile_continuousOn hα1).mono (Icc_subset_Icc (by linarith) le_rfl)).add
          (continuous_const.mul continuous_id).continuousOn)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact ((hasDerivAt_limitProfile hα1 (by linarith [ht.1])).fun_add
            (show HasDerivAt (fun s ↦ c₂ * s) c₂ t by
              simpa using (hasDerivAt_id t).const_mul c₂)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht0 : 0 < t := by linarith [ht.1]
          have hd := (hasDerivAt_limitProfile (L₀ := L₀) (k := k) (γ := γ) hα1 ht0).fun_add
            (show HasDerivAt (fun s ↦ c₂ * s) c₂ t by simpa using (hasDerivAt_id t).const_mul c₂)
          rw [hd.deriv]
          have hFt : limitFlux α L₀ k γ t < -c₂ := hball₁ (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [ht.1, ht.2, min_le_right (1 / 4 : ℝ) (δ₁' / 2)])
          have hpow : 1 ≤ t ^ (-α) :=
            one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht.2.le (by linarith)
          nlinarith
    intro x hx
    have h := hanti hx (right_mem_Icc.2 (by linarith)) hx.2
    dsimp only at h; rw [limitProfile_one hα1, zero_add, mul_one] at h; linarith
  obtain ⟨xm, hxm_mem, hxm_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨1 / 2, by linarith, by linarith⟩ : (Icc δ₀ (1 - δ₁)).Nonempty)
    ((limitProfile_continuousOn hα1).mono (Icc_subset_Icc hδ₀_pos.le (by linarith)))
  let c₃ : ℝ := limitProfile α L₀ k γ xm
  have hc₃_pos : 0 < c₃ :=
    limitProfile_pos hα1 hL₀ hk hγ ⟨lt_of_lt_of_le hδ₀_pos hxm_mem.1, by linarith [hxm_mem.2]⟩
  let M₀ : ℝ := max 1 (max ((C₃ / (1 - α)) / c₁) (max (C₅ / c₂) (Mφ / c₃)))
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M₀, hM₀_pos, fun ξ hξ ↦ ?_⟩
  rw [limitInit_def]
  set x := ξ / L₀
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hξ.1 hL₀.le, (div_le_one hL₀).2 hξ.2⟩
  by_cases h1 : x ≤ δ₀
  · have hM1' : C₃ / (1 - α) ≤ M₀ * c₁ :=
      (div_le_iff₀ hc₁_pos).1 ((le_max_left _ _).trans (le_max_right _ _))
    exact (hφ_left x hx).trans ((mul_le_mul_of_nonneg_right hM1' (rpow_nonneg hx.1 _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlim_left x ⟨hx.1, h1⟩) hM₀_pos.le))
  · by_cases h2 : 1 - δ₁ ≤ x
    · have hM2' : C₅ ≤ M₀ * c₂ :=
        (div_le_iff₀ hc₂_pos).1 (((le_max_left _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _))
      exact (hφ_right x ⟨by linarith, hx.2⟩).trans
        ((mul_le_mul_of_nonneg_right hM2' (sub_nonneg.2 hx.2)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlim_right x ⟨h2, hx.2⟩) hM₀_pos.le))
    · have hM3' : Mφ ≤ M₀ * c₃ :=
        (div_le_iff₀ hc₃_pos).1 (((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _))
      exact (hφ_bd x hx).trans (hM3'.trans
        (mul_le_mul_of_nonneg_left (hxm_min ⟨le_of_not_ge h1, le_of_not_ge h2⟩) hM₀_pos.le))

end Papers.arxiv_2511_05783
