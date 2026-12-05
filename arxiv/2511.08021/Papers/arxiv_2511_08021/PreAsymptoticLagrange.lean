module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laurent Mertz, "A control
   variate method based on polynomial approximation of Brownian path", arXiv:2511.08021,
   https://arxiv.org/abs/2511.08021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08021.ControlVariateOptimization
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Pre-Asymptotic Control Variate Optimization and Log-Log Lagrange Analysis

Formalization of Section 4.3 Remark `rem:6` (`epsE`, lines 1401--1439) and Appendix B.2
(`app:lag2`, `eq:theo_error`, lines 1920--1992) of Garnier and Mertz (`arXiv:2511.08021v1`).

## Main declarations

- `preAsympErrorBound`, `preAsympReducedObjective`, `preAsympLeadObjective`, `preAsympCritX`,
  `preAsympCritY`, `preAsympLinearSystem_iff`, `preAsympLeadObjective_critical_iff`
- `preAsympAsympH`, `preAsympAsympHp`, `preAsympAsympM`, `preAsympAsympMp`, `preAsympAsympMNat`,
  `preAsympAsympMpNat`, `preAsympPreH`, `preAsympPreHp`, `preAsympPreM`, `preAsympPreMp`,
  `preAsympPreMNat`, `preAsympPreMpNat`
- `preAsympErrorBound_preAsympAsymp_le`, `preAsympErrorBound_preAsympAsympNat_le`,
  `preAsympErrorBound_ge`, `preAsympErrorBound_preAsympPre_le`,
  `preAsympErrorBound_preAsympPreNat_le`, `inv_alpha_rpow_le_four_alpha_rpow`,
  `preAsympErrorBound_ge_inv_of_h_le_one`
- `meanSquaredError_cvEstimator_preAsympAsympNat_le`,
  `meanSquaredError_cvEstimator_preAsympPreNat_le`, `concrete_gaussian_preAsympAsymp_witness`,
  `concrete_gaussian_preAsympPre_witness`, `concrete_igbm_preAsymp_regimes_nonempty`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2511_08021

section AppendixLag2

/-- Pre-asymptotic quadratic error bound (`epsE`):
$(h')^{2\alpha} + M^{-1} + (\varepsilon^2 h^{2\gamma} + (h')^{2\beta}) / M'$. -/
noncomputable def preAsympErrorBound (α β γ ε h h' M M' : ℝ) : ℝ :=
  h' ^ (2 * α) + 1 / M + (ε ^ 2 * h ^ (2 * γ) + h' ^ (2 * β)) / M'
/-- Evaluation formula for `preAsympErrorBound`. -/
@[simp, grind =] lemma preAsympErrorBound_apply (α β γ ε h h' M M' : ℝ) :
    preAsympErrorBound α β γ ε h h' M M' =
      h' ^ (2 * α) + 1 / M + (ε ^ 2 * h ^ (2 * γ) + h' ^ (2 * β)) / M' := rfl
/-- Setting $\varepsilon = 1$ in `preAsympErrorBound` recovers `cvErrorBound`. -/
theorem preAsympErrorBound_one_eps (α β γ h h' M M' : ℝ) :
    preAsympErrorBound α β γ 1 h h' M M' = cvErrorBound α β γ h h' M M' := by
  simp only [preAsympErrorBound_apply, cvErrorBound_apply, one_pow, one_mul]
/-- Log-log objective (`eq:theo_error`) from Appendix `app:lag2`. -/
noncomputable def preAsympReducedObjective (α β γ ε C x y : ℝ) : ℝ :=
  C ^ (-2 * α * y) + C ^ (x - 1) + C ^ (y - 1) * (ε ^ 2 * C ^ (-2 * γ * x) + C ^ (-2 * β * y))
/-- Exact $\beta = 1/2$ specialization $e_\varepsilon(x, y)$ of `preAsympReducedObjective`. -/
noncomputable def preAsympLeadObjective (α γ ε C x y : ℝ) : ℝ :=
  C ^ (-2 * α * y) + C ^ (x - 1) + C ^ (y - 1) * (ε ^ 2 * C ^ (-2 * γ * x) + C ^ (-y))
/-- `preAsympLeadObjective` equals `preAsympReducedObjective` at $\beta = 1/2$. -/
theorem preAsympReducedObjective_half_beta (α γ ε C x y : ℝ) :
    preAsympReducedObjective α (1 / 2) γ ε C x y = preAsympLeadObjective α γ ε C x y := by
  simp only [preAsympReducedObjective, preAsympLeadObjective,
    show (-2 * (1 / 2 : ℝ) * y) = -y by ring]
/-- At $\beta = 1/2$, $\mathcal{C}^{y - 1}\mathcal{C}^{-y} = \mathcal{C}^{-1}$ is constant in $y$.
-/
theorem preAsympLeadObjective_eq_add_inv {α γ ε C x y : ℝ} (hC : 0 < C) :
    preAsympLeadObjective α γ ε C x y =
      C ^ (-2 * α * y) + C ^ (x - 1) + ε ^ 2 * C ^ (y - 1 - 2 * γ * x) + C⁻¹ := by
  rw [preAsympLeadObjective, mul_add, mul_left_comm, ← Real.rpow_add hC, ← Real.rpow_add hC,
    show y - 1 + -2 * γ * x = y - 1 - 2 * γ * x by ring, show y - 1 + -y = -1 by ring,
    Real.rpow_neg_one]; ring
/-- Log-log equivalence (`app:lag2`): $h = \mathcal{C}^{-x}, h' = \mathcal{C}^{-y},
M = \mathcal{C}^{1 - x}, M' = \mathcal{C}^{1 - y}$ recovers `preAsympReducedObjective`. -/
theorem preAsympReducedObjective_eq_errorBound {α β γ ε C x y : ℝ} (hC : 0 < C) :
    preAsympReducedObjective α β γ ε C x y =
      preAsympErrorBound α β γ ε (C ^ (-x)) (C ^ (-y)) (C ^ (1 - x)) (C ^ (1 - y)) := by
  rw [preAsympReducedObjective, preAsympErrorBound_apply, ← Real.rpow_mul hC.le,
    ← Real.rpow_mul hC.le, ← Real.rpow_mul hC.le, one_div, ← Real.rpow_neg hC.le, div_eq_inv_mul,
    ← Real.rpow_neg hC.le, mul_add, show -(1 - x) = x - 1 by ring, show -(1 - y) = y - 1 by ring,
    show -y * (2 * α) = -2 * α * y by ring, show -x * (2 * γ) = -2 * γ * x by ring,
    show -y * (2 * β) = -2 * β * y by ring]; ring
/-- Total cost under $h = \mathcal{C}^{-x}, h' = \mathcal{C}^{-y}, M = \mathcal{C}^{1 - x},
M' = \mathcal{C}^{1 - y}$ equals $2\mathcal{C}$. -/
theorem cvCost_loglog_eq {C x y : ℝ} (hC : 0 < C) :
    cvCost (C ^ (-x)) (C ^ (-y)) (C ^ (1 - x)) (C ^ (1 - y)) = 2 * C := by
  rw [cvCost_apply, ← Real.rpow_sub hC, ← Real.rpow_sub hC,
    show (1 - x) - (-x) = 1 by ring, show (1 - y) - (-y) = 1 by ring, Real.rpow_one]; ring

private lemma hasDerivAt_rpow_linear {C a b t : ℝ} (hC : 0 < C) :
    HasDerivAt (fun s : ℝ ↦ C ^ (a * s + b)) (a * Real.log C * C ^ (a * t + b)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.log C * (a * s + b)) (Real.log C * a) t := by
    simpa using (((hasDerivAt_id t).const_mul a).add_const b).const_mul (Real.log C)
  simp_rw [Real.rpow_def_of_pos hC]; convert hlin.exp using 1; ring

/-- Exact $x$-partial derivative of `preAsympLeadObjective` for $\mathcal{C} > 0$. -/
theorem hasDerivAt_preAsympLeadObjective_x {α γ ε C x y : ℝ} (hC : 0 < C) :
    HasDerivAt (fun t ↦ preAsympLeadObjective α γ ε C t y)
      (Real.log C * (C ^ (x - 1) - 2 * γ * ε ^ 2 * C ^ (y - 1 - 2 * γ * x))) x := by
  have hd := (((hasDerivAt_rpow_linear (C := C) (a := 1) (b := -1) (t := x) hC).const_add
      (C ^ (-2 * α * y))).add ((hasDerivAt_rpow_linear (C := C) (a := -2 * γ) (b := y - 1)
      (t := x) hC).const_mul (ε ^ 2))).add_const C⁻¹
  convert hd using 1
  · ext t; simp only [Pi.add_apply]; rw [preAsympLeadObjective_eq_add_inv hC]
    rw [show (1 : ℝ) * t + -1 = t - 1 by ring,
      show -2 * γ * t + (y - 1) = y - 1 - 2 * γ * t by ring]
  · rw [show (1 : ℝ) * x + -1 = x - 1 by ring,
      show -2 * γ * x + (y - 1) = y - 1 - 2 * γ * x by ring]; ring

/-- Exact $y$-partial derivative of `preAsympLeadObjective` for $\mathcal{C} > 0$. -/
theorem hasDerivAt_preAsympLeadObjective_y {α γ ε C x y : ℝ} (hC : 0 < C) :
    HasDerivAt (fun t ↦ preAsympLeadObjective α γ ε C x t)
      (Real.log C * (-2 * α * C ^ (-2 * α * y) + ε ^ 2 * C ^ (y - 1 - 2 * γ * x))) y := by
  have hd := (((hasDerivAt_rpow_linear (C := C) (a := -2 * α) (b := 0) (t := y) hC).add_const
      (C ^ (x - 1))).add ((hasDerivAt_rpow_linear (C := C) (a := 1) (b := -1 - 2 * γ * x)
      (t := y) hC).const_mul (ε ^ 2))).add_const C⁻¹
  convert hd using 1
  · ext t; simp only [Pi.add_apply]; rw [preAsympLeadObjective_eq_add_inv hC]
    rw [add_zero, show (1 : ℝ) * t + (-1 - 2 * γ * x) = t - 1 - 2 * γ * x by ring]
  · rw [add_zero, show (1 : ℝ) * y + (-1 - 2 * γ * x) = y - 1 - 2 * γ * x by ring]; ring

/-- Unique critical log-exponent $x^\star$ from Appendix `app:lag2`. -/
noncomputable def preAsympCritX (α γ ε C : ℝ) : ℝ :=
  (1 + Real.log ((2 * γ) ^ (2 * α + 1) * (2 * α)) / Real.log C +
    Real.log (ε ^ (4 * α)) / Real.log C) / (1 + 2 * α + 4 * α * γ)
/-- Unique critical log-exponent $y^\star$ from Appendix `app:lag2`. -/
noncomputable def preAsympCritY (α γ ε C : ℝ) : ℝ :=
  (1 + 2 * γ + Real.log ((4 * γ * α) ^ (2 * γ) * (2 * α)) / Real.log C -
    Real.log (ε ^ 2) / Real.log C) / (1 + 2 * α + 4 * α * γ)

private lemma rpow_eq_mul_rpow_iff {C k a b : ℝ} (hC : 1 < C) (hk : 0 < k) :
    C ^ a = k * C ^ b ↔ a - b = Real.log k / Real.log C := by
  have hC0 := zero_lt_one.trans hC
  rw [← Real.log_injOn_pos.eq_iff (Real.rpow_pos_of_pos hC0 _)
      (mul_pos hk (Real.rpow_pos_of_pos hC0 _)), Real.log_mul hk.ne'
      (Real.rpow_pos_of_pos hC0 _).ne', Real.log_rpow hC0, Real.log_rpow hC0,
    eq_div_iff (Real.log_pos hC).ne', sub_mul]; exact ⟨by intro; linarith, by intro; linarith⟩

/-- Equivalence between $\partial_x e_\varepsilon = 0$ and the first equation of `app:lag2`. -/
theorem preAsympLeadObjective_deriv_x_eq_zero_iff {α γ ε C x y : ℝ}
    (hC : 1 < C) (hγ : 0 < γ) (hε : 0 < ε) :
    deriv (fun t ↦ preAsympLeadObjective α γ ε C t y) x = 0 ↔
      (1 + 2 * γ) * x - y = Real.log (2 * γ * ε ^ 2) / Real.log C := by
  rw [(hasDerivAt_preAsympLeadObjective_x (zero_lt_one.trans hC)).deriv, mul_eq_zero,
    or_iff_right (Real.log_pos hC).ne', sub_eq_zero,
    rpow_eq_mul_rpow_iff hC (by positivity : 0 < 2 * γ * ε ^ 2),
    show x - 1 - (y - 1 - 2 * γ * x) = (1 + 2 * γ) * x - y by ring]

/-- Equivalence between $\partial_y e_\varepsilon = 0$ and the second equation of `app:lag2`. -/
theorem preAsympLeadObjective_deriv_y_eq_zero_iff {α γ ε C x y : ℝ}
    (hC : 1 < C) (hα : 0 < α) (hε : 0 < ε) :
    deriv (fun t ↦ preAsympLeadObjective α γ ε C x t) y = 0 ↔
      -2 * γ * x + (1 + 2 * α) * y = 1 + Real.log (2 * α / ε ^ 2) / Real.log C := by
  have h0 : -2 * α * C ^ (-2 * α * y) + ε ^ 2 * C ^ (y - 1 - 2 * γ * x) = 0 ↔
      C ^ (y - 1 - 2 * γ * x) = (2 * α / ε ^ 2) * C ^ (-2 * α * y) := by
    rw [div_mul_eq_mul_div, eq_div_iff (sq_pos_of_pos hε).ne']
    exact ⟨by intro; linarith, by intro; linarith⟩
  rw [(hasDerivAt_preAsympLeadObjective_y (zero_lt_one.trans hC)).deriv, mul_eq_zero,
    or_iff_right (Real.log_pos hC).ne', h0,
    rpow_eq_mul_rpow_iff hC (by positivity : 0 < 2 * α / ε ^ 2),
    show y - 1 - 2 * γ * x - -2 * α * y = -2 * γ * x + (1 + 2 * α) * y - 1 by ring,
    sub_eq_iff_eq_add', add_comm (1 : ℝ)]

/-- Equivalence between the $2 \times 2$ system of `app:lag2` and
`(preAsympCritX, preAsympCritY)`. -/
theorem preAsympLinearSystem_iff {α γ ε C x y : ℝ} (hC : 1 < C) (hα : 0 < α) (hγ : 0 < γ)
    (hε : 0 < ε) : ((1 + 2 * γ) * x - y = Real.log (2 * γ * ε ^ 2) / Real.log C ∧
      -2 * γ * x + (1 + 2 * α) * y = 1 + Real.log (2 * α / ε ^ 2) / Real.log C) ↔
      x = preAsympCritX α γ ε C ∧ y = preAsympCritY α γ ε C := by
  have hlogC := (Real.log_pos hC).ne'; have hD : (1 + 2 * α + 4 * α * γ : ℝ) ≠ 0 := by positivity
  have hsq : Real.log (ε ^ 2) = 2 * Real.log ε := by rw [sq, Real.log_mul hε.ne' hε.ne']; ring
  have h1 : Real.log (2 * γ * ε ^ 2) = Real.log (2 * γ) + 2 * Real.log ε := by
    rw [Real.log_mul (by positivity) (by positivity), hsq]
  have h2 : Real.log (2 * α / ε ^ 2) = Real.log (2 * α) - 2 * Real.log ε := by
    rw [Real.log_div (by positivity) (by positivity), hsq]
  have h3 : Real.log ((2 * γ) ^ (2 * α + 1) * (2 * α)) =
      (2 * α + 1) * Real.log (2 * γ) + Real.log (2 * α) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
  have h4 : Real.log ((4 * γ * α) ^ (2 * γ) * (2 * α)) =
      2 * γ * (Real.log (2 * γ) + Real.log (2 * α)) + Real.log (2 * α) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      show (4 * γ * α : ℝ) = 2 * γ * (2 * α) by ring,
      Real.log_mul (by positivity) (by positivity)]
  dsimp [preAsympCritX, preAsympCritY]; rw [h1, h2, h3, h4, Real.log_rpow hε, hsq]
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨(eq_div_iff hD).mpr ?_, (eq_div_iff hD).mpr ?_⟩,
    fun ⟨hx, hy⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [show x * (1 + 2 * α + 4 * α * γ) = (1 + 2 * α) * ((1 + 2 * γ) * x - y) +
      (-2 * γ * x + (1 + 2 * α) * y) by ring, ha, hb]; field_simp [hlogC]; ring
  · rw [show y * (1 + 2 * α + 4 * α * γ) = 2 * γ * ((1 + 2 * γ) * x - y) +
      (1 + 2 * γ) * (-2 * γ * x + (1 + 2 * α) * y) by ring, ha, hb]; field_simp [hlogC]; ring
  · rw [hx, hy]; field_simp [hD, hlogC]; ring
  · rw [hx, hy]; field_simp [hD, hlogC]; ring

/-- Appendix `app:lag2` critical-point uniqueness: $\partial_x e_\varepsilon =
\partial_y e_\varepsilon = 0$ iff $(x, y) = (\mathrm{preAsympCritX}, \mathrm{preAsympCritY})$. -/
theorem preAsympLeadObjective_critical_iff {α γ ε C x y : ℝ}
    (hC : 1 < C) (hα : 0 < α) (hγ : 0 < γ) (hε : 0 < ε) :
    deriv (fun t ↦ preAsympLeadObjective α γ ε C t y) x = 0 ∧
      deriv (fun t ↦ preAsympLeadObjective α γ ε C x t) y = 0 ↔
      x = preAsympCritX α γ ε C ∧ y = preAsympCritY α γ ε C := by
  rw [preAsympLeadObjective_deriv_x_eq_zero_iff hC hγ hε,
    preAsympLeadObjective_deriv_y_eq_zero_iff hC hα hε, preAsympLinearSystem_iff hC hα hγ hε]

end AppendixLag2

section Remark6

/-- Asymptotic-regime coarse step size ($\mathcal{C} \gg \varepsilon^{-4\alpha}$, `rem:6`). -/
noncomputable def preAsympAsympH (α γ ε C : ℝ) : ℝ :=
  C ^ (-1 / (4 * α * γ + 2 * α + 1)) * ε ^ (-4 * α / (4 * α * γ + 2 * α + 1))
/-- Asymptotic-regime fine step size ($\mathcal{C} \gg \varepsilon^{-4\alpha}$, `rem:6`). -/
noncomputable def preAsympAsympHp (α γ ε C : ℝ) : ℝ :=
  C ^ (-(2 * γ + 1) / (4 * α * γ + 2 * α + 1)) * ε ^ (2 / (4 * α * γ + 2 * α + 1))
/-- Asymptotic-regime coarse sample count ($\mathcal{C} \gg \varepsilon^{-4\alpha}$, `rem:6`). -/
noncomputable def preAsympAsympM (α γ ε C : ℝ) : ℝ :=
  C ^ ((4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) * ε ^ (-4 * α / (4 * α * γ + 2 * α + 1))
/-- Asymptotic-regime coupled sample count ($\mathcal{C} \gg \varepsilon^{-4\alpha}$, `rem:6`). -/
noncomputable def preAsympAsympMp (α γ ε C : ℝ) : ℝ :=
  C ^ ((4 * α * γ + 2 * α - 2 * γ) / (4 * α * γ + 2 * α + 1)) * ε ^ (2 / (4 * α * γ + 2 * α + 1))
/-- Discrete ceiling asymptotic-regime coarse sample count `⌈preAsympAsympM α γ ε C⌉₊`. -/
noncomputable def preAsympAsympMNat (α γ ε C : ℝ) : ℕ := ⌈preAsympAsympM α γ ε C⌉₊
/-- Discrete ceiling asymptotic-regime coupled sample count `⌈preAsympAsympMp α γ ε C⌉₊`. -/
noncomputable def preAsympAsympMpNat (α γ ε C : ℝ) : ℕ := ⌈preAsympAsympMp α γ ε C⌉₊
/-- Pre-asymptotic coarse step size $h = 1$ ($\mathcal{C} \ll \varepsilon^{-4\alpha}$, `rem:6`).
-/
def preAsympPreH : ℝ := 1
/-- Pre-asymptotic fine step size ($\mathcal{C} \ll \varepsilon^{-4\alpha}$, `rem:6`). -/
noncomputable def preAsympPreHp (α ε C : ℝ) : ℝ := C ^ (-1 / (2 * α + 1)) * ε ^ (2 / (2 * α + 1))
/-- Pre-asymptotic coarse sample count $M = \mathcal{C}$ (`rem:6`). -/
def preAsympPreM (C : ℝ) : ℝ := C
/-- Pre-asymptotic coupled sample count ($\mathcal{C} \ll \varepsilon^{-4\alpha}$, `rem:6`). -/
noncomputable def preAsympPreMp (α ε C : ℝ) : ℝ :=
  C ^ (2 * α / (2 * α + 1)) * ε ^ (2 / (2 * α + 1))
/-- Discrete ceiling pre-asymptotic coarse sample count `⌈preAsympPreM C⌉₊`. -/
noncomputable def preAsympPreMNat (C : ℝ) : ℕ := ⌈preAsympPreM C⌉₊
/-- Discrete ceiling pre-asymptotic coupled sample count `⌈preAsympPreMp α ε C⌉₊`. -/
noncomputable def preAsympPreMpNat (α ε C : ℝ) : ℕ := ⌈preAsympPreMp α ε C⌉₊

private lemma rpow_prod_exp {C ε a b : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    C ^ a * ε ^ b = Real.exp (Real.log C * a + Real.log ε * b) := by
  rw [Real.rpow_def_of_pos hC, Real.rpow_def_of_pos hε, ← Real.exp_add]
private lemma rpow_prod_rpow {C ε a b p : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    (C ^ a * ε ^ b) ^ p = C ^ (a * p) * ε ^ (b * p) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hC _) (Real.rpow_nonneg hε _), ← Real.rpow_mul hC,
    ← Real.rpow_mul hε]
private lemma rpow_prod_div {C ε a₁ b₁ a₂ b₂ : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    (C ^ a₁ * ε ^ b₁) / (C ^ a₂ * ε ^ b₂) = C ^ (a₁ - a₂) * ε ^ (b₁ - b₂) := by
  rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hC.le, ← Real.rpow_neg hε.le, mul_mul_mul_comm,
    ← Real.rpow_add hC, ← Real.rpow_add hε]; rfl
private lemma rpow_prod_eq {C ε a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    C ^ a₁ * ε ^ b₁ = C ^ a₂ * ε ^ b₂ := by rw [ha, hb]
private lemma one_le_rpow_neg {ε p : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp : 0 ≤ p) :
    1 ≤ ε ^ (-p) := by simpa using Real.rpow_le_rpow_of_nonpos hε0 hε1 (neg_nonpos.mpr hp)
private lemma rpow_prod_le_one {C ε a b : ℝ} (hC : 1 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ha : a ≤ 0) (hb : 0 ≤ b) : C ^ a * ε ^ b ≤ 1 := by
  simpa using mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos hC ha)
    (Real.rpow_le_rpow hε0.le hε1 hb) (Real.rpow_nonneg hε0.le _) zero_le_one
private lemma one_le_of_rpow_neg_four_mul_le {α ε C : ℝ}
    (hα : 0 ≤ α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC : ε ^ (-4 * α) ≤ C) : 1 ≤ C :=
  (one_le_rpow_neg hε0 hε1 (by linarith : 0 ≤ 4 * α)).trans (by rwa [← neg_mul])
private lemma preAsympAsymp_div_eq {C ε a b c : ℝ} (hC : 0 < C) (hε : 0 < ε) (h : a - b = 1) :
    (C ^ a * ε ^ c) / (C ^ b * ε ^ c) = C := by
  rw [mul_div_mul_right _ _ (Real.rpow_pos_of_pos hε _).ne', ← Real.rpow_sub hC, h, Real.rpow_one]

/-- Link between `app:lag2` critical points and `rem:6`: $\mathcal{C}^{-x^\star}$ equals a
constant multiple of `preAsympAsympH`. -/
theorem preAsympCrit_rpow_neg_x_eq {α γ ε C : ℝ} (hC : 1 < C) (hα : 0 < α) (hγ : 0 < γ)
    (hε : 0 < ε) : C ^ (-preAsympCritX α γ ε C) =
      ((2 * γ) ^ (2 * α + 1) * (2 * α)) ^ (-1 / (1 + 2 * α + 4 * α * γ)) *
        preAsympAsympH α γ ε C := by
  have hC0 := zero_lt_one.trans hC; have hD : (1 + 2 * α + 4 * α * γ : ℝ) ≠ 0 := by positivity
  dsimp [preAsympCritX, preAsympAsympH]
  rw [Real.rpow_def_of_pos hC0, Real.rpow_def_of_pos (by positivity : 0 < (2 * γ) ^ (2 * α + 1) *
    (2 * α)), rpow_prod_exp hC0 hε, ← Real.exp_add, Real.log_rpow hε]
  congr 1; field_simp [(Real.log_pos hC).ne', hD]; ring

/-- Link between `app:lag2` critical points and `rem:6`: $\mathcal{C}^{-y^\star}$ equals a
constant multiple of `preAsympAsympHp`. -/
theorem preAsympCrit_rpow_neg_y_eq {α γ ε C : ℝ} (hC : 1 < C) (hα : 0 < α) (hγ : 0 < γ)
    (hε : 0 < ε) : C ^ (-preAsympCritY α γ ε C) =
      ((4 * γ * α) ^ (2 * γ) * (2 * α)) ^ (-1 / (1 + 2 * α + 4 * α * γ)) *
        preAsympAsympHp α γ ε C := by
  have hC0 := zero_lt_one.trans hC; have hD : (1 + 2 * α + 4 * α * γ : ℝ) ≠ 0 := by positivity
  dsimp [preAsympCritY, preAsympAsympHp]
  rw [Real.rpow_def_of_pos hC0, Real.rpow_def_of_pos (by positivity : 0 < (4 * γ * α) ^ (2 * γ) *
    (2 * α)), rpow_prod_exp hC0 hε, ← Real.exp_add, show ε ^ 2 = ε ^ (2 : ℝ) by norm_num,
    Real.log_rpow hε]
  congr 1; field_simp [(Real.log_pos hC).ne', hD]; ring

/-- At $\varepsilon = 1$, the asymptotic parameters coincide with `(cvOptH, ..., cvOptMp)`. -/
theorem preAsympAsymp_one_eps (α γ C : ℝ) :
    preAsympAsympH α γ 1 C = cvOptH α γ C ∧ preAsympAsympHp α γ 1 C = cvOptHp α γ C ∧
      preAsympAsympM α γ 1 C = cvOptM α γ C ∧ preAsympAsympMp α γ 1 C = cvOptMp α γ C := by
  simp only [preAsympAsympH, preAsympAsympHp, preAsympAsympM, preAsympAsympMp, cvOptH_apply,
    cvOptHp_apply, cvOptM_apply, cvOptMp_apply, Real.one_rpow, mul_one, and_self]

/-- Threshold continuity at $\mathcal{C} = \varepsilon^{-4\alpha}$ across regimes (`rem:6`). -/
theorem preAsympAsymp_eq_preAsympPre_at_threshold {α γ ε C : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hε : 0 < ε) (hC : C = ε ^ (-4 * α)) :
    preAsympAsympH α γ ε C = preAsympPreH ∧ preAsympAsympHp α γ ε C = preAsympPreHp α ε C ∧
      preAsympAsympM α γ ε C = preAsympPreM C ∧ preAsympAsympMp α γ ε C = preAsympPreMp α ε C ∧
      C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) *
        ε ^ (4 * α / (4 * α * γ + 2 * α + 1)) = C⁻¹ := by
  subst hC; have hD : 4 * α * γ + 2 * α + 1 ≠ 0 := by positivity
  have h2α : 2 * α + 1 ≠ 0 := by positivity
  simp only [preAsympAsympH, preAsympPreH, preAsympAsympHp, preAsympPreHp, preAsympAsympM,
    preAsympPreM, preAsympAsympMp, preAsympPreMp, ← Real.rpow_mul hε.le, ← Real.rpow_add hε,
    ← Real.rpow_neg_one (ε ^ (-4 * α))]
  refine ⟨?_, congrArg _ (by field_simp [hD, h2α]; ring), congrArg _ (by field_simp [hD]; ring),
    congrArg _ (by field_simp [hD, h2α]; ring), congrArg _ (by field_simp [hD])⟩
  rw [show -4 * α * (-1 / (4 * α * γ + 2 * α + 1)) + -4 * α / (4 * α * γ + 2 * α + 1) = 0 by
    field_simp [hD]; ring, Real.rpow_zero]

/-- Total computational cost of the asymptotic-regime parameters equals $2\mathcal{C}$. -/
theorem cvCost_preAsympAsymp_eq {α γ ε C : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hε : 0 < ε)
    (hC : 0 < C) : cvCost (preAsympAsympH α γ ε C) (preAsympAsympHp α γ ε C)
      (preAsympAsympM α γ ε C) (preAsympAsympMp α γ ε C) = 2 * C := by
  have hD : 4 * α * γ + 2 * α + 1 ≠ 0 := by positivity
  rw [cvCost_apply]; dsimp [preAsympAsympM, preAsympAsympH, preAsympAsympMp, preAsympAsympHp]
  rw [preAsympAsymp_div_eq hC hε (by field_simp [hD]; ring),
    preAsympAsymp_div_eq hC hε (by field_simp [hD]; ring)]; ring

/-- In the asymptotic regime $\mathcal{C} \ge \varepsilon^{-4\alpha}$, $h' \le 1$. -/
theorem preAsympAsympHp_le_one {α γ ε C : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hC : ε ^ (-4 * α) ≤ C) : preAsympAsympHp α γ ε C ≤ 1 :=
  rpow_prod_le_one (one_le_of_rpow_neg_four_mul_le hα.le hε0 hε1 hC) hε0 hε1
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity)

/-- Remainder domination in the asymptotic regime (`rem:6`):
$(h')^{2\beta} \le \varepsilon^2 h^{2\gamma}$. -/
theorem preAsympAsympHp_rpow_le {α β γ ε C : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hβ : 1 / 2 ≤ β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC : ε ^ (-4 * α) ≤ C) :
    (preAsympAsympHp α γ ε C) ^ (2 * β) ≤ ε ^ 2 * (preAsympAsympH α γ ε C) ^ (2 * γ) := by
  have hC0 := zero_lt_one.trans_le (one_le_of_rpow_neg_four_mul_le hα.le hε0 hε1 hC)
  have hD : 0 < 4 * α * γ + 2 * α + 1 := by positivity
  have hHp : 0 < preAsympAsympHp α γ ε C := by dsimp [preAsympAsympHp]; positivity
  have h1 := (Real.rpow_le_rpow_of_exponent_ge hHp (preAsympAsympHp_le_one hα hγ hε0 hε1 hC)
    (by linarith : 1 ≤ 2 * β)).trans_eq (Real.rpow_one _)
  have hratio : ε ^ 2 * (preAsympAsympH α γ ε C) ^ (2 * γ) =
      (C * ε ^ (4 * α)) ^ (1 / (4 * α * γ + 2 * α + 1)) * preAsympAsympHp α γ ε C := by
    dsimp [preAsympAsympH, preAsympAsympHp]
    rw [rpow_prod_rpow hC0.le hε0.le, ← Real.rpow_natCast ε 2, mul_left_comm, ← Real.rpow_add hε0,
      Real.mul_rpow hC0.le (Real.rpow_nonneg hε0.le _), ← Real.rpow_mul hε0.le, mul_mul_mul_comm,
      ← Real.rpow_add hC0, ← Real.rpow_add hε0, Nat.cast_ofNat]
    exact rpow_prod_eq (by field_simp [hD.ne']; ring) (by field_simp [hD.ne']; ring)
  have hCε : 1 ≤ C * ε ^ (4 * α) := (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hε0 _)).mp
    (by rwa [← Real.rpow_neg hε0.le, ← neg_mul])
  refine h1.trans ?_; rw [hratio]; simpa [one_mul] using mul_le_mul_of_nonneg_right
    (Real.one_le_rpow hCε (div_nonneg zero_le_one hD.le)) hHp.le

/-- Asymptotic-regime error bound attainment (`rem:6`). -/
theorem preAsympErrorBound_preAsympAsymp_le {α β γ ε C : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hβ : 1 / 2 ≤ β) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC : ε ^ (-4 * α) ≤ C) :
    preAsympErrorBound α β γ ε (preAsympAsympH α γ ε C) (preAsympAsympHp α γ ε C)
        (preAsympAsympM α γ ε C) (preAsympAsympMp α γ ε C) ≤
      4 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) *
        ε ^ (4 * α / (4 * α * γ + 2 * α + 1)) := by
  have hC0 := zero_lt_one.trans_le (one_le_of_rpow_neg_four_mul_le hα.le hε0 hε1 hC)
  have hD : 4 * α * γ + 2 * α + 1 ≠ 0 := by positivity
  have hMp : 0 < preAsympAsympMp α γ ε C := by dsimp [preAsympAsympMp]; positivity
  have ht12 : (preAsympAsympHp α γ ε C) ^ (2 * α) = C ^ (-(4 * α * γ + 2 * α) /
      (4 * α * γ + 2 * α + 1)) * ε ^ (4 * α / (4 * α * γ + 2 * α + 1)) ∧
      1 / preAsympAsympM α γ ε C = C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) *
        ε ^ (4 * α / (4 * α * γ + 2 * α + 1)) := by
    dsimp [preAsympAsympHp, preAsympAsympM]
    rw [rpow_prod_rpow hC0.le hε0.le, one_div, mul_inv, ← Real.rpow_neg hC0.le,
      ← Real.rpow_neg hε0.le]
    exact ⟨rpow_prod_eq (by ring) (by ring), rpow_prod_eq (by ring) (by ring)⟩
  have ht3 : ε ^ 2 * (preAsympAsympH α γ ε C) ^ (2 * γ) / preAsympAsympMp α γ ε C =
      C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) *
        ε ^ (4 * α / (4 * α * γ + 2 * α + 1)) := by
    dsimp [preAsympAsympH, preAsympAsympMp]
    rw [rpow_prod_rpow hC0.le hε0.le, ← Real.rpow_natCast ε 2, mul_left_comm, ← Real.rpow_add hε0,
      Nat.cast_ofNat, rpow_prod_div hC0 hε0]
    exact rpow_prod_eq (by field_simp [hD]; ring) (by field_simp [hD]; ring)
  have ht4 := div_le_div_of_nonneg_right (preAsympAsympHp_rpow_le hα hγ hβ hε0 hε1 hC) hMp.le
  rw [preAsympErrorBound_apply, add_div, ht12.1, ht12.2]; linarith [ht3, ht4]

/-- Lower bound `1 ≤ preAsympAsympM α γ ε C` when $\mathcal{C} \ge \varepsilon^{-4\alpha}$. -/
theorem preAsympAsympM_ge_one {α γ ε C : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hC : ε ^ (-4 * α) ≤ C) : 1 ≤ preAsympAsympM α γ ε C := by
  have h1C := one_le_of_rpow_neg_four_mul_le hα.le hε0 hε1 hC
  have hD : 0 < 4 * α * γ + 2 * α + 1 := by positivity
  dsimp [preAsympAsympM]
  rw [show -4 * α / (4 * α * γ + 2 * α + 1) = -(4 * α / (4 * α * γ + 2 * α + 1)) by ring]
  simpa using mul_le_mul (Real.one_le_rpow h1C (by positivity)) (one_le_rpow_neg hε0 hε1
    (by positivity)) zero_le_one (Real.rpow_nonneg (zero_le_one.trans h1C) _)

/-- Lower bound `1 ≤ preAsympAsympMp α γ ε C` when $\alpha \ge 1/2$ and
$\mathcal{C} \ge \varepsilon^{-4\alpha}$. -/
theorem preAsympAsympMp_ge_one {α γ ε C : ℝ} (hα : 1 / 2 ≤ α) (hγ : 0 < γ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hC : ε ^ (-4 * α) ≤ C) : 1 ≤ preAsympAsympMp α γ ε C := by
  have hD : 0 < 4 * α * γ + 2 * α + 1 := by positivity
  have hnum : 1 ≤ 4 * α * γ + 2 * α - 2 * γ := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4 * α - 2) hγ.le]
  have hpowC := Real.rpow_le_rpow (Real.rpow_nonneg hε0.le _) hC
    (show 0 ≤ (4 * α * γ + 2 * α - 2 * γ) / (4 * α * γ + 2 * α + 1) by positivity)
  have hprod : 1 ≤ (ε ^ (-4 * α)) ^ ((4 * α * γ + 2 * α - 2 * γ) / (4 * α * γ + 2 * α + 1)) *
      ε ^ (2 / (4 * α * γ + 2 * α + 1)) := by
    rw [← Real.rpow_mul hε0.le, ← Real.rpow_add hε0, show -4 * α * ((4 * α * γ + 2 * α - 2 * γ) /
      (4 * α * γ + 2 * α + 1)) + 2 / (4 * α * γ + 2 * α + 1) =
      (2 - 4 * α * (4 * α * γ + 2 * α - 2 * γ)) / (4 * α * γ + 2 * α + 1) by ring]
    simpa using Real.rpow_le_rpow_of_nonpos hε0 hε1
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hD.le)
  exact hprod.trans (mul_le_mul_of_nonneg_right hpowC (Real.rpow_nonneg hε0.le _))

private lemma cvCost_ceil_le_four_mul {h h' M M' C : ℝ} (hh : 0 < h) (hh' : 0 < h')
    (hM1 : 1 ≤ M) (hMp1 : 1 ≤ M') (h1 : M / h = C) (h2 : M' / h' = C) :
    cvCost h h' (⌈M⌉₊ : ℝ) (⌈M'⌉₊ : ℝ) ≤ 4 * C := by
  have hM0 := zero_lt_one.trans_le hM1; have hMp0 := zero_lt_one.trans_le hMp1
  have hC0 : 0 ≤ C := by rw [← h1]; exact div_nonneg hM0.le hh.le
  have hinv1 : h⁻¹ ≤ C := by
    rw [show h⁻¹ = C / M by rw [← h1, div_div_cancel_left₀ hM0.ne']]; exact div_le_self hC0 hM1
  have hinv2 : h'⁻¹ ≤ C := by
    rw [show h'⁻¹ = C / M' by rw [← h2, div_div_cancel_left₀ hMp0.ne']]
    exact div_le_self hC0 hMp1
  have hceil := add_le_add (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hM0.le).le hh.le)
    (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hMp0.le).le hh'.le)
  rw [cvCost_apply]; linarith [show (M + 1) / h + (M' + 1) / h' = (C + h⁻¹) + (C + h'⁻¹) by
    rw [add_div, add_div, one_div, one_div, h1, h2]]

private lemma preAsympErrorBound_ceil_le (α β γ ε h h' M M' : ℝ) (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hM : 0 < M) (hM' : 0 < M') :
    preAsympErrorBound α β γ ε h h' (⌈M⌉₊ : ℝ) (⌈M'⌉₊ : ℝ) ≤
      preAsympErrorBound α β γ ε h h' M M' := by
  rw [preAsympErrorBound_apply, preAsympErrorBound_apply]
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_left zero_le_one hM (Nat.le_ceil _)))
    (div_le_div_of_nonneg_left (by positivity) hM' (Nat.le_ceil _))

/-- Discrete ceiling cost bound in the asymptotic regime: `cvCost ≤ 4 * C`. -/
theorem cvCost_preAsympAsympNat_le {α γ ε C : ℝ} (hα : 1 / 2 ≤ α) (hγ : 0 < γ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hC : ε ^ (-4 * α) ≤ C) :
    cvCost (preAsympAsympH α γ ε C) (preAsympAsympHp α γ ε C)
      (preAsympAsympMNat α γ ε C : ℝ) (preAsympAsympMpNat α γ ε C : ℝ) ≤ 4 * C := by
  have hα0 : 0 < α := by linarith
  have hC0 := zero_lt_one.trans_le (one_le_of_rpow_neg_four_mul_le hα0.le hε0 hε1 hC)
  have hD : 4 * α * γ + 2 * α + 1 ≠ 0 := by positivity
  exact cvCost_ceil_le_four_mul (by dsimp [preAsympAsympH]; positivity)
    (by dsimp [preAsympAsympHp]; positivity) (preAsympAsympM_ge_one hα0 hγ hε0 hε1 hC)
    (preAsympAsympMp_ge_one hα hγ hε0 hε1 hC)
    (preAsympAsymp_div_eq hC0 hε0 (by field_simp [hD]; ring))
    (preAsympAsymp_div_eq hC0 hε0 (by field_simp [hD]; ring))

/-- Discrete ceiling error attainment in the asymptotic regime (Remark `rem:6`). -/
theorem preAsympErrorBound_preAsympAsympNat_le {α β γ ε C : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hβ : 1 / 2 ≤ β) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC : ε ^ (-4 * α) ≤ C) :
    1 ≤ preAsympAsympMNat α γ ε C ∧ 1 ≤ preAsympAsympMpNat α γ ε C ∧
      preAsympErrorBound α β γ ε (preAsympAsympH α γ ε C) (preAsympAsympHp α γ ε C)
          (preAsympAsympMNat α γ ε C : ℝ) (preAsympAsympMpNat α γ ε C : ℝ) ≤
        4 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) *
          ε ^ (4 * α / (4 * α * γ + 2 * α + 1)) := by
  have hC0 := zero_lt_one.trans_le (one_le_of_rpow_neg_four_mul_le hα.le hε0 hε1 hC)
  have hM : 0 < preAsympAsympM α γ ε C := by dsimp [preAsympAsympM]; positivity
  have hMp : 0 < preAsympAsympMp α γ ε C := by dsimp [preAsympAsympMp]; positivity
  exact ⟨Nat.ceil_pos.mpr hM, Nat.ceil_pos.mpr hMp,
    (preAsympErrorBound_ceil_le α β γ ε _ _ _ _ (by dsimp [preAsympAsympH]; positivity)
      (by dsimp [preAsympAsympHp]; positivity) hM hMp).trans
      (preAsympErrorBound_preAsympAsymp_le hα hγ hβ hε0 hε1 hC)⟩

/-- Global weighted AM--GM optimality lower bound for `preAsympErrorBound`. -/
theorem preAsympErrorBound_ge {α β γ ε C h h' M M' : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hε : 0 < ε)
    (hh : 0 < h) (hh' : 0 < h') (hM : 0 < M) (hM' : 0 < M') (hcost : cvCost h h' M M' ≤ C) :
    C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) *
        ε ^ (4 * α / (4 * α * γ + 2 * α + 1)) ≤ preAsympErrorBound α β γ ε h h' M M' := by
  rw [cvCost_apply] at hcost
  let D := 4 * α * γ + 2 * α + 1; have hD : 0 < D := by dsimp [D]; positivity
  let w₁ := 1 / D; let w₂ := 4 * α * γ / D; let w₃ := 2 * α / D
  let p₁ := h' ^ (2 * α); let p₂ := 1 / M; let p₃ := ε ^ 2 * h ^ (2 * γ) / M'
  have hp1 : 0 < p₁ := Real.rpow_pos_of_pos hh' _; have hp2 : 0 < p₂ := one_div_pos.mpr hM
  have hp3 : 0 < p₃ := div_pos (mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos hh _)) hM'
  have ham := Real.geom_mean_le_arith_mean3_weighted (by positivity : 0 ≤ w₁)
    (by positivity : 0 ≤ w₂) (by positivity : 0 ≤ w₃) hp1.le hp2.le hp3.le
    (by dsimp [w₁, w₂, w₃, D]; field_simp [hD.ne']; ring)
  have hle_sum : w₁ * p₁ + w₂ * p₂ + w₃ * p₃ ≤ p₁ + p₂ + p₃ := by
    have hw₁ : w₁ ≤ 1 := (div_le_one hD).mpr (by dsimp [D]; linarith [mul_pos hα hγ])
    have hw₂ : w₂ ≤ 1 := (div_le_one hD).mpr (by dsimp [D]; linarith)
    have hw₃ : w₃ ≤ 1 := (div_le_one hD).mpr (by dsimp [D]; linarith [mul_pos hα hγ])
    linarith [mul_le_of_le_one_left hp1.le hw₁, mul_le_of_le_one_left hp2.le hw₂,
      mul_le_of_le_one_left hp3.le hw₃]
  have hA := Real.rpow_le_rpow_of_nonpos (div_pos hM hh)
    (le_trans (le_add_of_nonneg_right (div_nonneg hM'.le hh'.le)) hcost)
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hD.le : -4 * α * γ / D ≤ 0)
  have hB := Real.rpow_le_rpow_of_nonpos (div_pos hM' hh')
    (le_trans (le_add_of_nonneg_left (div_nonneg hM.le hh.le)) hcost)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le : -2 * α / D ≤ 0)
  have hprod : ε ^ (4 * α / D) * (M / h) ^ (-4 * α * γ / D) * (M' / h') ^ (-2 * α / D) =
      p₁ ^ w₁ * p₂ ^ w₂ * p₃ ^ w₃ := by
    rw [Real.rpow_def_of_pos hε, Real.rpow_def_of_pos (div_pos hM hh),
      Real.rpow_def_of_pos (div_pos hM' hh'), Real.rpow_def_of_pos hp1, Real.rpow_def_of_pos hp2,
      Real.rpow_def_of_pos hp3, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    dsimp [p₁, p₂, p₃, w₁, w₂, w₃]
    rw [Real.log_div hM.ne' hh.ne', Real.log_div hM'.ne' hh'.ne', Real.log_rpow hh',
      Real.log_div one_ne_zero hM.ne', Real.log_one, Real.log_div (by positivity) hM'.ne',
      Real.log_mul (sq_pos_of_pos hε).ne' (Real.rpow_pos_of_pos hh _).ne',
      show ε ^ 2 = ε ^ (2 : ℝ) by norm_num, Real.log_rpow hε, Real.log_rpow hh]; congr 1; ring
  have hC0 : 0 < C := lt_of_lt_of_le (add_pos (div_pos hM hh) (div_pos hM' hh')) hcost
  calc C ^ (-(4 * α * γ + 2 * α) / D) * ε ^ (4 * α / D)
      = ε ^ (4 * α / D) * (C ^ (-4 * α * γ / D) * C ^ (-2 * α / D)) := by
        rw [← Real.rpow_add hC0, show -4 * α * γ / D + -2 * α / D = -(4 * α * γ + 2 * α) / D by
          ring]; ring
    _ ≤ ε ^ (4 * α / D) * ((M / h) ^ (-4 * α * γ / D) * (M' / h') ^ (-2 * α / D)) := by gcongr
    _ = p₁ ^ w₁ * p₂ ^ w₂ * p₃ ^ w₃ := by rw [← hprod]; ring
    _ ≤ w₁ * p₁ + w₂ * p₂ + w₃ * p₃ := ham
    _ ≤ p₁ + p₂ + p₃ := hle_sum
    _ ≤ preAsympErrorBound α β γ ε h h' M M' := by
        rw [preAsympErrorBound_apply, add_div]
        linarith [div_nonneg (Real.rpow_nonneg hh'.le (2 * β)) hM'.le]

/-- Total computational cost of the pre-asymptotic parameters equals $2\mathcal{C}$. -/
theorem cvCost_preAsympPre_eq {α ε C : ℝ} (hα : 0 < α) (hε : 0 < ε) (hC : 0 < C) :
    cvCost preAsympPreH (preAsympPreHp α ε C) (preAsympPreM C) (preAsympPreMp α ε C) = 2 * C := by
  have h2α : 2 * α + 1 ≠ 0 := by positivity
  rw [cvCost_apply]; dsimp [preAsympPreH, preAsympPreHp, preAsympPreM, preAsympPreMp]
  rw [div_one, preAsympAsymp_div_eq hC hε (by field_simp [h2α]; ring)]; ring

/-- In the pre-asymptotic regime ($\mathcal{C} \ge 1$, $\varepsilon \in (0, 1]$, $\alpha > 0$),
$h' \le 1$. -/
theorem preAsympPreHp_le_one {α ε C : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC : 1 ≤ C) :
    preAsympPreHp α ε C ≤ 1 :=
  rpow_prod_le_one hC hε0 hε1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    (by positivity)

/-- Pre-asymptotic remainder bound: $(h')^{2\beta} / M' \le \mathcal{C}^{-1}$. -/
theorem preAsympPreHp_rpow_div_preAsympPreMp_le {α β ε C : ℝ} (hα : 0 < α) (hβ : 1 / 2 ≤ β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC : 1 ≤ C) :
    (preAsympPreHp α ε C) ^ (2 * β) / preAsympPreMp α ε C ≤ C⁻¹ := by
  have hC0 := zero_lt_one.trans_le hC; have h2α : 2 * α + 1 ≠ 0 := by positivity
  have hHp : 0 < preAsympPreHp α ε C := by dsimp [preAsympPreHp]; positivity
  have hMp : 0 < preAsympPreMp α ε C := by dsimp [preAsympPreMp]; positivity
  have h1 := (Real.rpow_le_rpow_of_exponent_ge hHp (preAsympPreHp_le_one hα hε0 hε1 hC)
    (by linarith : 1 ≤ 2 * β)).trans_eq (Real.rpow_one _)
  refine (div_le_div_of_nonneg_right h1 hMp.le).trans_eq ?_; dsimp [preAsympPreHp, preAsympPreMp]
  rw [mul_div_mul_right _ _ (Real.rpow_pos_of_pos hε0 _).ne', ← Real.rpow_sub hC0,
    show -1 / (2 * α + 1) - 2 * α / (2 * α + 1) = -1 by field_simp [h2α]; ring, Real.rpow_neg_one]

/-- Pre-asymptotic error bound attainment (`rem:6`). -/
theorem preAsympErrorBound_preAsympPre_le {α β γ ε C : ℝ} (hα : 0 < α) (hβ : 1 / 2 ≤ β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC1 : 1 ≤ C) (hC_hi : C ≤ ε ^ (-4 * α)) :
    preAsympErrorBound α β γ ε preAsympPreH (preAsympPreHp α ε C)
      (preAsympPreM C) (preAsympPreMp α ε C) ≤ 4 * C⁻¹ := by
  have hC0 := zero_lt_one.trans_le hC1; have h2α : 0 < 2 * α + 1 := by positivity
  have hCε : C * ε ^ (4 * α) ≤ 1 := by
    have hinv : ε ^ (-4 * α) * ε ^ (4 * α) = 1 := by
      rw [← Real.rpow_add hε0, show -4 * α + 4 * α = 0 by ring, Real.rpow_zero]
    nlinarith [mul_le_mul_of_nonneg_right hC_hi (Real.rpow_nonneg hε0.le (4 * α))]
  have ht1 : (preAsympPreHp α ε C) ^ (2 * α) ≤ C⁻¹ := by
    have heq : (preAsympPreHp α ε C) ^ (2 * α) = (C * ε ^ (4 * α)) ^ (1 / (2 * α + 1)) * C⁻¹ := by
      dsimp [preAsympPreHp]
      rw [rpow_prod_rpow hC0.le hε0.le, Real.mul_rpow hC0.le (Real.rpow_nonneg hε0.le _),
        ← Real.rpow_mul hε0.le, ← Real.rpow_neg_one C, mul_right_comm, ← mul_assoc,
        ← Real.rpow_add hC0]
      exact rpow_prod_eq (by field_simp [h2α.ne']; ring) (by ring)
    rw [heq]; simpa [one_mul] using mul_le_mul_of_nonneg_right
      (Real.rpow_le_one (by positivity) hCε (by positivity)) (inv_nonneg.mpr hC0.le)
  have ht3 : ε ^ 2 * preAsympPreH ^ (2 * γ) / preAsympPreMp α ε C =
      (preAsympPreHp α ε C) ^ (2 * α) := by
    dsimp [preAsympPreH, preAsympPreMp, preAsympPreHp]
    rw [Real.one_rpow, mul_one, rpow_prod_rpow hC0.le hε0.le, ← Real.rpow_natCast ε 2,
      Nat.cast_ofNat, show ε ^ (2 : ℝ) = C ^ (0 : ℝ) * ε ^ (2 : ℝ) by simp, rpow_prod_div hC0 hε0]
    exact rpow_prod_eq (by field_simp [h2α.ne']; ring) (by field_simp [h2α.ne']; ring)
  have ht4 := preAsympPreHp_rpow_div_preAsympPreMp_le hα hβ hε0 hε1 hC1
  rw [preAsympErrorBound_apply, add_div, show (1 : ℝ) / preAsympPreM C = C⁻¹ by
    dsimp [preAsympPreM]; rw [one_div], ht3]; linarith

/-- Exact threshold for `1 ≤ preAsympPreMp α ε C`:
`1 ≤ preAsympPreMp α ε C ↔ ε ^ (-1 / α) ≤ C`. -/
theorem preAsympPreMp_ge_one_iff {α ε C : ℝ} (hα : 0 < α) (hε : 0 < ε) (hC : 0 < C) :
    1 ≤ preAsympPreMp α ε C ↔ ε ^ (-1 / α) ≤ C := by
  have h2α : 0 < 2 * α + 1 := by positivity
  have hL : (1 : ℝ) ≤ preAsympPreMp α ε C ↔
      0 ≤ Real.log C * (2 * α / (2 * α + 1)) + Real.log ε * (2 / (2 * α + 1)) := by
    dsimp [preAsympPreMp]; rw [rpow_prod_exp hC hε, ← Real.exp_zero, Real.exp_le_exp]
  have hR : ε ^ (-1 / α) ≤ C ↔ Real.log ε * (-1 / α) ≤ Real.log C := by
    rw [Real.rpow_def_of_pos hε, ← Real.exp_log hC, Real.exp_le_exp, Real.exp_log hC]
  rw [hL, hR, show Real.log C * (2 * α / (2 * α + 1)) + Real.log ε * (2 / (2 * α + 1)) =
      (2 / (2 * α + 1)) * (α * Real.log C + Real.log ε) by ring, mul_nonneg_iff_of_pos_left
      (by positivity), show Real.log ε * (-1 / α) = -Real.log ε / α by ring, div_le_iff₀ hα]
  exact ⟨by intro; linarith, by intro; linarith⟩

/-- Nonemptiness of the pre-asymptotic discrete-cost window $[\varepsilon^{-1/\alpha},
\varepsilon^{-4\alpha}]$ for $\alpha \ge 1/2$ and $\varepsilon \in (0, 1]$. -/
theorem inv_alpha_rpow_le_four_alpha_rpow {α ε : ℝ} (hα : 1 / 2 ≤ α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε ^ (-1 / α) ≤ ε ^ (-4 * α) :=
  Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by rw [le_div_iff₀ (by linarith : 0 < α)]; nlinarith)

/-- Discrete ceiling cost bound in the pre-asymptotic regime: `cvCost ≤ 4 * C`. -/
theorem cvCost_preAsympPreNat_le {α ε C : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hC_lo : ε ^ (-1 / α) ≤ C) : cvCost preAsympPreH (preAsympPreHp α ε C)
      (preAsympPreMNat C : ℝ) (preAsympPreMpNat α ε C : ℝ) ≤ 4 * C := by
  have h1C := (one_le_rpow_neg hε0 hε1 (by positivity : 0 ≤ 1 / α)).trans
    (by simpa [neg_div] using hC_lo)
  have hC0 := zero_lt_one.trans_le h1C; have h2α : 2 * α + 1 ≠ 0 := by positivity
  exact cvCost_ceil_le_four_mul zero_lt_one (by dsimp [preAsympPreHp]; positivity) h1C
    ((preAsympPreMp_ge_one_iff hα hε0 hC0).mpr hC_lo)
    (by dsimp [preAsympPreM, preAsympPreH]; rw [div_one])
    (preAsympAsymp_div_eq hC0 hε0 (by field_simp [h2α]; ring))

/-- Discrete ceiling error attainment in the pre-asymptotic regime (Remark `rem:6`). -/
theorem preAsympErrorBound_preAsympPreNat_le {α β γ ε C : ℝ} (hα : 0 < α) (hβ : 1 / 2 ≤ β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC1 : 1 ≤ C) (hC_hi : C ≤ ε ^ (-4 * α)) :
    1 ≤ preAsympPreMNat C ∧ 1 ≤ preAsympPreMpNat α ε C ∧
      preAsympErrorBound α β γ ε preAsympPreH (preAsympPreHp α ε C)
        (preAsympPreMNat C : ℝ) (preAsympPreMpNat α ε C : ℝ) ≤ 4 * C⁻¹ := by
  have hC0 := zero_lt_one.trans_le hC1
  have hMp : 0 < preAsympPreMp α ε C := by dsimp [preAsympPreMp]; positivity
  exact ⟨Nat.ceil_pos.mpr hC0, Nat.ceil_pos.mpr hMp,
    (preAsympErrorBound_ceil_le α β γ ε _ _ _ _ (by dsimp [preAsympPreH]; exact zero_le_one)
      (by dsimp [preAsympPreHp]; positivity) hC0 hMp).trans
      (preAsympErrorBound_preAsympPre_le hα hβ hε0 hε1 hC1 hC_hi)⟩

/-- Pre-asymptotic lower bound when $0 < h \le 1$: `cvCost h h' M M' ≤ C` implies
$\mathcal{C}^{-1} \le$ `preAsympErrorBound α β γ ε h h' M M'`. -/
theorem preAsympErrorBound_ge_inv_of_h_le_one {α β γ ε C h h' M M' : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hh' : 0 < h') (hM : 0 < M) (hM' : 0 < M')
    (hcost : cvCost h h' M M' ≤ C) : C⁻¹ ≤ preAsympErrorBound α β γ ε h h' M M' := by
  rw [cvCost_apply] at hcost
  have hinv : C⁻¹ ≤ 1 / M := by
    rw [one_div]
    exact inv_anti₀ hM (by linarith [le_div_self hM.le hh0 hh1, div_nonneg hM'.le hh'.le])
  rw [preAsympErrorBound_apply]; linarith [Real.rpow_nonneg hh'.le (2 * α),
    div_nonneg (by positivity : 0 ≤ ε ^ 2 * h ^ (2 * γ) + h' ^ (2 * β)) hM'.le]

end Remark6

section ProbabilityMSEAndWitness

private lemma cv_mse_le_max_mul_preAsympErrorBound {C_α C_β C₀ V₀ L_F α β γ ε h h' M M' : ℝ}
    (hh : 0 ≤ h) (hh' : 0 ≤ h') (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    C_α ^ 2 * h' ^ (2 * α) + V₀ / M +
        2 * L_F ^ 2 * (C_β ^ 2 * h' ^ (2 * β) + (C₀ * ε) ^ 2 * h ^ (2 * γ)) / M' ≤
      max (C_α ^ 2) (max V₀ (2 * L_F ^ 2 * max (C_β ^ 2) (C₀ ^ 2))) *
        preAsympErrorBound α β γ ε h h' M M' := by
  let B := max (C_β ^ 2) (C₀ ^ 2); let K := max (C_α ^ 2) (max V₀ (2 * L_F ^ 2 * B))
  have h0 : C_β ^ 2 * h' ^ (2 * β) + (C₀ * ε) ^ 2 * h ^ (2 * γ) ≤
      B * (ε ^ 2 * h ^ (2 * γ) + h' ^ (2 * β)) := by
    rw [mul_pow]; nlinarith [le_max_left (C_β ^ 2) (C₀ ^ 2), le_max_right (C_β ^ 2) (C₀ ^ 2),
      Real.rpow_nonneg hh' (2 * β), mul_nonneg (sq_nonneg ε) (Real.rpow_nonneg hh (2 * γ))]
  have ht1 := mul_le_mul_of_nonneg_right (le_max_left (C_α ^ 2) (max V₀ (2 * L_F ^ 2 * B)))
    (Real.rpow_nonneg hh' (2 * α))
  have ht2 : V₀ / M ≤ K * (1 / M) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right
      ((le_max_left V₀ (2 * L_F ^ 2 * B)).trans (le_max_right (C_α ^ 2) _)) hM
  have h1 : 2 * L_F ^ 2 * (C_β ^ 2 * h' ^ (2 * β) + (C₀ * ε) ^ 2 * h ^ (2 * γ)) ≤
      K * (ε ^ 2 * h ^ (2 * γ) + h' ^ (2 * β)) :=
    (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2 * L_F ^ 2)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
        ((le_max_right V₀ _).trans (le_max_right (C_α ^ 2) _))
        (add_nonneg (mul_nonneg (sq_nonneg ε) (Real.rpow_nonneg hh _)) (Real.rpow_nonneg hh' _)))
  have ht3 : 2 * L_F ^ 2 * (C_β ^ 2 * h' ^ (2 * β) + (C₀ * ε) ^ 2 * h ^ (2 * γ)) / M' ≤
      K * ((ε ^ 2 * h ^ (2 * γ) + h' ^ (2 * β)) / M') := by
    simpa [mul_div_assoc] using div_le_div_of_nonneg_right h1 hM'
  rw [preAsympErrorBound_apply]; exact (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring)

/-- Probability-space Remark `rem:6` attainment in the asymptotic regime
$\mathcal{C} \ge \varepsilon^{-4\alpha}$. -/
theorem meanSquaredError_cvEstimator_preAsympAsympNat_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xcheck Xp Xhat : ℕ → Ω → E} {X : Ω → E} {F : E → ℝ} {L_F C_α C_β C₀ V₀ α β γ ε C : ℝ}
    (hL_F : 0 ≤ L_F) (hα : 1 / 2 ≤ α) (hγ : 0 < γ) (hβ : 1 / 2 ≤ β) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hC : ε ^ (-4 * α) ≤ C) (hLip : ∀ x y, |F x - F y| ≤ L_F * ‖x - y‖)
    (hFcheck : ∀ k < preAsympAsympMNat α γ ε C, MemLp (fun ω ↦ F (Xcheck k ω)) 2 P)
    (hFp : ∀ k' < preAsympAsympMpNat α γ ε C, MemLp (fun ω ↦ F (Xp k' ω)) 2 P)
    (hFhat : ∀ k' < preAsympAsympMpNat α γ ε C, MemLp (fun ω ↦ F (Xhat k' ω)) 2 P)
    (hFX : Integrable (fun ω ↦ F (X ω)) P) (hint_p : Integrable (fun ω ↦ ‖Xp 0 ω - X ω‖ ^ 2) P)
    (hint_hat : Integrable (fun ω ↦ ‖Xhat 0 ω - X ω‖ ^ 2) P)
    (hIdent_c : ∀ k < preAsympAsympMNat α γ ε C,
      IdentDistrib (fun ω ↦ F (Xcheck k ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hIdent_p : ∀ k' < preAsympAsympMpNat α γ ε C,
      IdentDistrib (fun ω ↦ F (Xp k' ω)) (fun ω ↦ F (Xp 0 ω)) P P)
    (hIdent_h : ∀ k' < preAsympAsympMpNat α γ ε C,
      IdentDistrib (fun ω ↦ F (Xhat k' ω)) (fun ω ↦ F (Xhat 0 ω)) P P)
    (hIdent_hc : IdentDistrib (fun ω ↦ F (Xhat 0 ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hvar_d : ∀ k' < preAsympAsympMpNat α γ ε C, variance (fun ω ↦ F (Xp k' ω) - F (Xhat k' ω)) P
      = variance (fun ω ↦ F (Xp 0 ω) - F (Xhat 0 ω)) P)
    (hcov_c : ∀ i < preAsympAsympMNat α γ ε C, ∀ j < preAsympAsympMNat α γ ε C, i ≠ j →
      cov[fun ω ↦ F (Xcheck i ω), fun ω ↦ F (Xcheck j ω); P] = 0)
    (hcov_d : ∀ i < preAsympAsympMpNat α γ ε C, ∀ j < preAsympAsympMpNat α γ ε C, i ≠ j →
      cov[fun ω ↦ F (Xp i ω) - F (Xhat i ω), fun ω ↦ F (Xp j ω) - F (Xhat j ω); P] = 0)
    (hcov_x : ∀ k < preAsympAsympMNat α γ ε C, ∀ k' < preAsympAsympMpNat α γ ε C,
      cov[fun ω ↦ F (Xcheck k ω), fun ω ↦ F (Xp k' ω) - F (Xhat k' ω); P] = 0)
    (hweak : |∫ ω, F (Xp 0 ω) ∂P - ∫ ω, F (X ω) ∂P| ≤ C_α * (preAsympAsympHp α γ ε C) ^ α)
    (hstrong_p : (∫ ω, ‖Xp 0 ω - X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      C_β * (preAsympAsympHp α γ ε C) ^ β)
    (hstrong_h : (∫ ω, ‖Xhat 0 ω - X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      C₀ * ε * (preAsympAsympH α γ ε C) ^ γ)
    (hV₀ : variance (fun ω ↦ F (Xcheck 0 ω)) P ≤ V₀) :
    meanSquaredError (fun ω ↦ cvEstimator (preAsympAsympMNat α γ ε C)
        (preAsympAsympMpNat α γ ε C) (fun k ↦ F (Xcheck k ω)) (fun k' ↦ F (Xp k' ω))
        (fun k' ↦ F (Xhat k' ω))) (∫ ω, F (X ω) ∂P) P ≤
      max (C_α ^ 2) (max V₀ (2 * L_F ^ 2 * max (C_β ^ 2) (C₀ ^ 2))) *
        (4 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) *
          ε ^ (4 * α / (4 * α * γ + 2 * α + 1))) ∧
      cvCost (preAsympAsympH α γ ε C) (preAsympAsympHp α γ ε C)
        (preAsympAsympMNat α γ ε C : ℝ) (preAsympAsympMpNat α γ ε C : ℝ) ≤ 4 * C := by
  have hα0 : 0 < α := by linarith
  have hC0 := zero_lt_one.trans_le (one_le_of_rpow_neg_four_mul_le hα0.le hε0 hε1 hC)
  obtain ⟨hM, hMp, hbound⟩ := preAsympErrorBound_preAsympAsympNat_le hα0 hγ hβ hε0 hε1 hC
  have hH : 0 ≤ preAsympAsympH α γ ε C := by dsimp [preAsympAsympH]; positivity
  have hHp : 0 ≤ preAsympAsympHp α γ ε C := by dsimp [preAsympAsympHp]; positivity
  have hmse := (meanSquaredError_cvEstimator_le hM hMp hL_F hH hHp hLip hFcheck hFp hFhat hFX
    hint_p hint_hat hIdent_c hIdent_p hIdent_h hIdent_hc hvar_d hcov_c hcov_d hcov_x hweak
    hstrong_p hstrong_h hV₀).trans
    (cv_mse_le_max_mul_preAsympErrorBound hH hHp (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact ⟨hmse.trans (mul_le_mul_of_nonneg_left hbound ((sq_nonneg C_α).trans (le_max_left _ _))),
    cvCost_preAsympAsympNat_le hα hγ hε0 hε1 hC⟩

/-- Probability-space Remark `rem:6` attainment in the pre-asymptotic regime
$\varepsilon^{-1/\alpha} \le \mathcal{C} \le \varepsilon^{-4\alpha}$. -/
theorem meanSquaredError_cvEstimator_preAsympPreNat_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xcheck Xp Xhat : ℕ → Ω → E} {X : Ω → E} {F : E → ℝ} {L_F C_α C_β C₀ V₀ α β γ ε C : ℝ}
    (hL_F : 0 ≤ L_F) (hα : 0 < α) (hβ : 1 / 2 ≤ β) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hC_lo : ε ^ (-1 / α) ≤ C) (hC_hi : C ≤ ε ^ (-4 * α))
    (hLip : ∀ x y, |F x - F y| ≤ L_F * ‖x - y‖)
    (hFcheck : ∀ k < preAsympPreMNat C, MemLp (fun ω ↦ F (Xcheck k ω)) 2 P)
    (hFp : ∀ k' < preAsympPreMpNat α ε C, MemLp (fun ω ↦ F (Xp k' ω)) 2 P)
    (hFhat : ∀ k' < preAsympPreMpNat α ε C, MemLp (fun ω ↦ F (Xhat k' ω)) 2 P)
    (hFX : Integrable (fun ω ↦ F (X ω)) P) (hint_p : Integrable (fun ω ↦ ‖Xp 0 ω - X ω‖ ^ 2) P)
    (hint_hat : Integrable (fun ω ↦ ‖Xhat 0 ω - X ω‖ ^ 2) P)
    (hIdent_c : ∀ k < preAsympPreMNat C,
      IdentDistrib (fun ω ↦ F (Xcheck k ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hIdent_p : ∀ k' < preAsympPreMpNat α ε C,
      IdentDistrib (fun ω ↦ F (Xp k' ω)) (fun ω ↦ F (Xp 0 ω)) P P)
    (hIdent_h : ∀ k' < preAsympPreMpNat α ε C,
      IdentDistrib (fun ω ↦ F (Xhat k' ω)) (fun ω ↦ F (Xhat 0 ω)) P P)
    (hIdent_hc : IdentDistrib (fun ω ↦ F (Xhat 0 ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hvar_d : ∀ k' < preAsympPreMpNat α ε C, variance (fun ω ↦ F (Xp k' ω) - F (Xhat k' ω)) P =
      variance (fun ω ↦ F (Xp 0 ω) - F (Xhat 0 ω)) P)
    (hcov_c : ∀ i < preAsympPreMNat C, ∀ j < preAsympPreMNat C, i ≠ j →
      cov[fun ω ↦ F (Xcheck i ω), fun ω ↦ F (Xcheck j ω); P] = 0)
    (hcov_d : ∀ i < preAsympPreMpNat α ε C, ∀ j < preAsympPreMpNat α ε C, i ≠ j →
      cov[fun ω ↦ F (Xp i ω) - F (Xhat i ω), fun ω ↦ F (Xp j ω) - F (Xhat j ω); P] = 0)
    (hcov_x : ∀ k < preAsympPreMNat C, ∀ k' < preAsympPreMpNat α ε C,
      cov[fun ω ↦ F (Xcheck k ω), fun ω ↦ F (Xp k' ω) - F (Xhat k' ω); P] = 0)
    (hweak : |∫ ω, F (Xp 0 ω) ∂P - ∫ ω, F (X ω) ∂P| ≤ C_α * (preAsympPreHp α ε C) ^ α)
    (hstrong_p : (∫ ω, ‖Xp 0 ω - X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C_β * (preAsympPreHp α ε C) ^ β)
    (hstrong_h : (∫ ω, ‖Xhat 0 ω - X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C₀ * ε * preAsympPreH ^ γ)
    (hV₀ : variance (fun ω ↦ F (Xcheck 0 ω)) P ≤ V₀) :
    meanSquaredError (fun ω ↦ cvEstimator (preAsympPreMNat C) (preAsympPreMpNat α ε C)
        (fun k ↦ F (Xcheck k ω)) (fun k' ↦ F (Xp k' ω)) (fun k' ↦ F (Xhat k' ω)))
      (∫ ω, F (X ω) ∂P) P ≤
      max (C_α ^ 2) (max V₀ (2 * L_F ^ 2 * max (C_β ^ 2) (C₀ ^ 2))) * (4 * C⁻¹) ∧
      cvCost preAsympPreH (preAsympPreHp α ε C)
        (preAsympPreMNat C : ℝ) (preAsympPreMpNat α ε C : ℝ) ≤ 4 * C := by
  have h1C := (one_le_rpow_neg hε0 hε1 (by positivity : 0 ≤ 1 / α)).trans
    (by simpa [neg_div] using hC_lo)
  have hC0 := zero_lt_one.trans_le h1C
  obtain ⟨hM, hMp, hbound⟩ :=
    preAsympErrorBound_preAsympPreNat_le (γ := γ) hα hβ hε0 hε1 h1C hC_hi
  have hH : 0 ≤ preAsympPreH := by dsimp [preAsympPreH]; exact zero_le_one
  have hHp : 0 ≤ preAsympPreHp α ε C := by dsimp [preAsympPreHp]; positivity
  have hmse := (meanSquaredError_cvEstimator_le hM hMp hL_F hH hHp hLip hFcheck hFp hFhat hFX
    hint_p hint_hat hIdent_c hIdent_p hIdent_h hIdent_hc hvar_d hcov_c hcov_d hcov_x hweak
    hstrong_p hstrong_h hV₀).trans
    (cv_mse_le_max_mul_preAsympErrorBound hH hHp (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact ⟨hmse.trans (mul_le_mul_of_nonneg_left hbound ((sq_nonneg C_α).trans (le_max_left _ _))),
    cvCost_preAsympPreNat_le hα hε0 hε1 hC_lo⟩

private noncomputable abbrev gaussPi : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
private lemma hasLaw_eval_gaussPi (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω n) (gaussianReal 0 1) gaussPi :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) n).hasLaw
private lemma memLp_eval_gaussPi (n : ℕ) : MemLp (fun ω : ℕ → ℝ ↦ ω n) 2 gaussPi :=
  (memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) n)
private lemma identDistrib_pair_gaussPi {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    IdentDistrib (fun ω : ℕ → ℝ ↦ (ω i₁, ω i₂)) (fun ω : ℕ → ℝ ↦ (ω j₁, ω j₂)) gaussPi gaussPi :=
  ⟨((measurable_pi_apply i₁).prodMk (measurable_pi_apply i₂)).aemeasurable,
   ((measurable_pi_apply j₁).prodMk (measurable_pi_apply j₂)).aemeasurable,
   by rw [Measure.infinitePi_map_eval_prod hi, Measure.infinitePi_map_eval_prod hj]⟩
private lemma cov_gaussPi_eq_zero {f g : ℝ → ℝ} {i j : ℕ} (hij : i ≠ j)
    (hf : Measurable f) (hg : Measurable g) (hfi : MemLp (fun ω : ℕ → ℝ ↦ f (ω i)) 2 gaussPi)
    (hgj : MemLp (fun ω : ℕ → ℝ ↦ g (ω j)) 2 gaussPi) :
    cov[fun ω : ℕ → ℝ ↦ f (ω i), fun ω : ℕ → ℝ ↦ g (ω j); gaussPi] = 0 :=
  (((iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x)
    (fun _ ↦ measurable_id)).indepFun hij).comp hf hg).covariance_eq_zero hfi hgj
private lemma integral_const_add_mul_gaussPi (c s : ℝ) (n : ℕ) :
    ∫ ω : ℕ → ℝ, c + s * ω n ∂gaussPi = c := by
  have hev : ∫ ω : ℕ → ℝ, ω n ∂gaussPi = 0 := by
    change ∫ ω : ℕ → ℝ, id (ω n) ∂gaussPi = 0
    rw [← integral_map (hasLaw_eval_gaussPi n).aemeasurable aestronglyMeasurable_id,
      (hasLaw_eval_gaussPi n).map_eq]; simp
  rw [integral_add (integrable_const _)
    (((memLp_eval_gaussPi n).integrable one_le_two).const_mul s),
    integral_const, probReal_univ, one_smul, integral_const_mul, hev, mul_zero, add_zero]
private lemma variance_const_add_mul_gaussPi (c s : ℝ) (n : ℕ) :
    variance (fun ω : ℕ → ℝ ↦ c + s * ω n) gaussPi = s ^ 2 := by
  have hv : variance (fun ω : ℕ → ℝ ↦ ω n) gaussPi = 1 := by
    simpa [variance_id_gaussianReal] using ((hasLaw_eval_gaussPi n).identDistrib
      (MeasurePreserving.id (gaussianReal 0 1)).hasLaw).variance_eq
  rw [variance_const_add (by fun_prop : Measurable fun ω : ℕ → ℝ ↦ s * ω n).aestronglyMeasurable,
    variance_const_mul, hv, mul_one]

private lemma gaussian_preAsymp_realization {α β γ ε : ℝ} (h h' : ℝ) {M M' : ℕ}
    (hε : 0 ≤ ε) (hh : 0 ≤ h) (hh' : 0 < h') (hh'1 : h' ≤ 1) (hβα : β ≤ α)
    (hM : 1 ≤ M) (hM' : 1 ≤ M') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (Xcheck Xp Xhat : ℕ → Ω → ℝ),
      0 < variance (Xcheck 0) P ∧ 0 < variance (fun ω ↦ Xp 0 ω - Xhat 0 ω) P ∧
      estimatorBias (fun ω ↦ cvEstimator M M' (fun k ↦ Xcheck k ω)
        (fun k' ↦ Xp k' ω) (fun k' ↦ Xhat k' ω)) (∫ ω, X ω ∂P) P = h' ^ α ∧
      meanSquaredError (fun ω ↦ cvEstimator M M' (fun k ↦ Xcheck k ω)
        (fun k' ↦ Xp k' ω) (fun k' ↦ Xhat k' ω)) (∫ ω, X ω ∂P) P ≤
        4 * preAsympErrorBound α β γ ε h h' (M : ℝ) (M' : ℝ) := by
  let X : (ℕ → ℝ) → ℝ := fun ω ↦ ω 1
  let Xcheck : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω (3 * k) + ε * h ^ γ
  let Xhat : ℕ → (ℕ → ℝ) → ℝ := fun k' ω ↦ ω (3 * k' + 1) + ε * h ^ γ
  let Xp : ℕ → (ℕ → ℝ) → ℝ := fun k' ω ↦ ω (3 * k' + 1) + h' ^ α + h' ^ β * ω (3 * k' + 2)
  have hpow2 : ∀ x : ℝ, (h' ^ x) ^ 2 = h' ^ (2 * x) := fun x ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh'.le, Nat.cast_ofNat, mul_comm]
  have hL2 : ∀ c n, MemLp (fun ω : ℕ → ℝ ↦ ω n + c) 2 gaussPi := fun c n ↦
    (memLp_eval_gaussPi n).add (memLp_const c)
  have hFp : ∀ k', MemLp (Xp k') 2 gaussPi := fun k' ↦
    (hL2 _ _).add ((memLp_eval_gaussPi _).const_mul _)
  have hFX : Integrable X gaussPi := (memLp_eval_gaussPi 1).integrable one_le_two
  have hId : ∀ c i j, IdentDistrib (fun ω : ℕ → ℝ ↦ ω i + c) (fun ω : ℕ → ℝ ↦ ω j + c)
      gaussPi gaussPi := fun c i j ↦
    ((hasLaw_eval_gaussPi i).identDistrib (hasLaw_eval_gaussPi j)).comp (measurable_add_const c)
  have hId_p : ∀ k', IdentDistrib (Xp k') (Xp 0) gaussPi gaussPi := fun k' ↦
    (identDistrib_pair_gaussPi (by omega : 3 * k' + 1 ≠ 3 * k' + 2) (by omega : (1 : ℕ) ≠ 2)).comp
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + h' ^ α + h' ^ β * p.2)
  let diff_fn : ℝ → ℝ := fun t ↦ h' ^ α - ε * h ^ γ + h' ^ β * t
  have hm_diff : Measurable diff_fn := by fun_prop
  have hdiff_eq : ∀ k', (fun ω ↦ Xp k' ω - Xhat k' ω) = fun ω ↦ diff_fn (ω (3 * k' + 2)) :=
    fun k' ↦ by ext ω; dsimp [Xp, Xhat, diff_fn]; ring
  have hd_L2 : ∀ k', MemLp (fun ω ↦ diff_fn (ω (3 * k' + 2))) 2 gaussPi := fun k' ↦
    (memLp_const _).add ((memLp_eval_gaussPi (3 * k' + 2)).const_mul _)
  have hvar_c0 : variance (Xcheck 0) gaussPi = 1 := by
    simpa [Xcheck, add_comm] using variance_const_add_mul_gaussPi (ε * h ^ γ) 1 0
  have hvar_diff : ∀ k', variance (fun ω ↦ Xp k' ω - Xhat k' ω) gaussPi = h' ^ (2 * β) :=
    fun k' ↦ by rw [hdiff_eq k']; dsimp [diff_fn]; rw [variance_const_add_mul_gaussPi, hpow2]
  have h_sub : (fun ω ↦ Xp 0 ω - X ω) = fun ω ↦ h' ^ α + h' ^ β * ω 2 := by
    ext ω; change (ω 1 + h' ^ α + h' ^ β * ω 2) - ω 1 = _; ring
  have hweak : ∫ ω, (Xp 0 ω - X ω) ∂gaussPi = h' ^ α := by
    rw [h_sub, integral_const_add_mul_gaussPi]
  have hY_mem : MemLp (fun ω ↦ h' ^ α + h' ^ β * ω 2) 2 gaussPi :=
    (memLp_const _).add ((memLp_eval_gaussPi 2).const_mul _)
  have hnorm2 : (fun ω ↦ ‖Xp 0 ω - X ω‖ ^ 2) = fun ω ↦ (h' ^ α + h' ^ β * ω 2) ^ 2 := by
    ext ω; rw [congrFun h_sub ω, Real.norm_eq_abs, sq_abs]
  have hstrong_p : (∫ ω, ‖Xp 0 ω - X ω‖ ^ 2 ∂gaussPi) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * h' ^ β := by
    have hv := variance_eq_sub hY_mem; dsimp only [Pi.pow_apply] at hv
    rw [variance_const_add_mul_gaussPi, integral_const_add_mul_gaussPi, hpow2, hpow2] at hv
    have hsum : ∫ ω, ‖Xp 0 ω - X ω‖ ^ 2 ∂gaussPi ≤ 2 * h' ^ (2 * β) := by
      rw [hnorm2]
      linarith [hv, Real.rpow_le_rpow_of_exponent_ge hh' hh'1 (by linarith : 2 * β ≤ 2 * α)]
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hsum (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hh'.le _), ← Real.sqrt_eq_rpow,
      ← Real.rpow_mul hh'.le, show 2 * β * (1 / 2 : ℝ) = β by ring]
  have hstrong_h : (∫ ω, ‖Xhat 0 ω - X ω‖ ^ 2 ∂gaussPi) ^ (1 / 2 : ℝ) ≤ 1 * ε * h ^ γ := by
    rw [show (fun ω ↦ ‖Xhat 0 ω - X ω‖ ^ 2) = fun _ ↦ (ε * h ^ γ) ^ 2 by
        ext ω; simp only [Xhat, X, add_sub_cancel_left, Real.norm_eq_abs, sq_abs],
      integral_const, probReal_univ, one_smul, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (mul_nonneg hε (Real.rpow_nonneg hh _)), one_mul]
  have hbias := (estimatorBias_cvEstimator_eq hM hM' (Xcheck := Xcheck) (Xp := Xp) (Xhat := Xhat)
    (F := id) ((hL2 _ _).integrable one_le_two) ((hFp 0).integrable one_le_two)
    ((hL2 _ _).integrable one_le_two) hFX (fun k _ ↦ hId _ (3 * k) 0) (fun k' _ ↦ hId_p k')
    (fun k' _ ↦ hId _ (3 * k' + 1) 1) (hId _ 1 0)).trans hweak
  have hmse := (meanSquaredError_cvEstimator_le hM hM' (Xcheck := Xcheck) (Xp := Xp) (Xhat := Xhat)
    (X := X) (F := id) (L_F := 1) (C_α := 1) (C_β := Real.sqrt 2) (C_γ := 1 * ε) (V₀ := 1)
    (α := α) (β := β) (γ := γ) zero_le_one hh hh'.le (fun x y ↦ by simp [Real.norm_eq_abs])
    (fun k _ ↦ hL2 _ _) (fun k' _ ↦ hFp k') (fun k' _ ↦ hL2 _ _) hFX (hnorm2 ▸ hY_mem.integrable_sq)
    (by simp only [Xhat, X, add_sub_cancel_left]; exact integrable_const _)
    (fun k _ ↦ hId _ (3 * k) 0) (fun k' _ ↦ hId_p k') (fun k' _ ↦ hId _ (3 * k' + 1) 1)
    (hId _ 1 0) (fun k' _ ↦ (hvar_diff k').trans (hvar_diff 0).symm)
    (fun i _ j _ hij ↦ cov_gaussPi_eq_zero (by omega) (measurable_add_const _)
      (measurable_add_const _) (hL2 _ _) (hL2 _ _))
    (fun i _ j _ hij ↦ by
      change cov[fun ω ↦ Xp i ω - Xhat i ω, fun ω ↦ Xp j ω - Xhat j ω; gaussPi] = 0
      rw [hdiff_eq i, hdiff_eq j]; exact cov_gaussPi_eq_zero (by omega) hm_diff hm_diff
        (hd_L2 i) (hd_L2 j))
    (fun k _ k' _ ↦ by
      change cov[Xcheck k, fun ω ↦ Xp k' ω - Xhat k' ω; gaussPi] = 0; rw [hdiff_eq k']
      exact cov_gaussPi_eq_zero (by omega) (measurable_add_const _) hm_diff (hL2 _ _) (hd_L2 k'))
    (by change |∫ ω, Xp 0 ω ∂gaussPi - ∫ ω, X ω ∂gaussPi| ≤ 1 * h' ^ α
        rw [← integral_sub ((hFp 0).integrable one_le_two) hFX, hweak,
          abs_of_pos (Real.rpow_pos_of_pos hh' _), one_mul])
    hstrong_p hstrong_h hvar_c0.le).trans
    (cv_mse_le_max_mul_preAsympErrorBound hh hh'.le (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [show max ((1 : ℝ) ^ 2) (max 1 (2 * (1 : ℝ) ^ 2 * max ((Real.sqrt 2) ^ 2) ((1 : ℝ) ^ 2))) = 4
    by rw [Real.sq_sqrt zero_le_two]; norm_num] at hmse
  exact ⟨ℕ → ℝ, inferInstance, gaussPi, inferInstance, X, Xcheck, Xp, Xhat,
    by rw [hvar_c0]; exact zero_lt_one, by rw [hvar_diff 0]; exact Real.rpow_pos_of_pos hh' _,
    hbias, hmse⟩

/-- Concrete non-vacuity witness for Remark `rem:6` in the asymptotic regime
$\mathcal{C} \ge \varepsilon^{-4\alpha}$ at the IGBM scale $\varepsilon = \exp(-4)$. -/
theorem concrete_gaussian_preAsympAsymp_witness {α β γ C : ℝ} (hα : 1 / 2 ≤ α) (hβ : 1 / 2 ≤ β)
    (hβα : β ≤ α) (hγ : 0 < γ) (hC : (Real.exp (-4)) ^ (-4 * α) ≤ C) :
    let ε := Real.exp (-4)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (Xcheck Xp Xhat : ℕ → Ω → ℝ), 0 < variance (Xcheck 0) P ∧
      0 < variance (fun ω ↦ Xp 0 ω - Xhat 0 ω) P ∧
      estimatorBias (fun ω ↦ cvEstimator (preAsympAsympMNat α γ ε C) (preAsympAsympMpNat α γ ε C)
          (fun k ↦ Xcheck k ω) (fun k' ↦ Xp k' ω) (fun k' ↦ Xhat k' ω))
        (∫ ω, X ω ∂P) P = (preAsympAsympHp α γ ε C) ^ α ∧
      meanSquaredError (fun ω ↦ cvEstimator (preAsympAsympMNat α γ ε C)
          (preAsympAsympMpNat α γ ε C) (fun k ↦ Xcheck k ω) (fun k' ↦ Xp k' ω)
          (fun k' ↦ Xhat k' ω)) (∫ ω, X ω ∂P) P ≤ 16 * C ^ (-(4 * α * γ + 2 * α) /
          (4 * α * γ + 2 * α + 1)) * ε ^ (4 * α / (4 * α * γ + 2 * α + 1)) ∧
      cvCost (preAsympAsympH α γ ε C) (preAsympAsympHp α γ ε C)
        (preAsympAsympMNat α γ ε C : ℝ) (preAsympAsympMpNat α γ ε C : ℝ) ≤ 4 * C := by
  intro ε; have hα0 : 0 < α := by linarith
  have hε0 := Real.exp_pos (-4); have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hC0 := zero_lt_one.trans_le (one_le_of_rpow_neg_four_mul_le hα0.le hε0 hε1 hC)
  obtain ⟨hM, hMp, hbound⟩ := preAsympErrorBound_preAsympAsympNat_le hα0 hγ hβ hε0 hε1 hC
  obtain ⟨Ω, _, P, _, X, Xcheck, Xp, Xhat, hv1, hv2, hbias, hmse⟩ :=
    gaussian_preAsymp_realization (γ := γ) (preAsympAsympH α γ ε C) (preAsympAsympHp α γ ε C)
      hε0.le (by dsimp [preAsympAsympH]; positivity) (by dsimp [preAsympAsympHp]; positivity)
      (preAsympAsympHp_le_one hα0 hγ hε0 hε1 hC) hβα hM hMp
  exact ⟨Ω, inferInstance, P, inferInstance, X, Xcheck, Xp, Xhat, hv1, hv2, hbias,
    hmse.trans ((mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_eq (by ring)),
    cvCost_preAsympAsympNat_le hα hγ hε0 hε1 hC⟩

/-- Concrete non-vacuity witness for Remark `rem:6` in the pre-asymptotic regime
$\varepsilon^{-1/\alpha} \le \mathcal{C} \le \varepsilon^{-4\alpha}$ at $\varepsilon = \exp(-4)$.
-/
theorem concrete_gaussian_preAsympPre_witness {α β C : ℝ} (hα : 1 / 2 ≤ α) (hβ : 1 / 2 ≤ β)
    (hβα : β ≤ α) (hC_lo : (Real.exp (-4)) ^ (-1 / α) ≤ C)
    (hC_hi : C ≤ (Real.exp (-4)) ^ (-4 * α)) :
    let ε := Real.exp (-4)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (Xcheck Xp Xhat : ℕ → Ω → ℝ), 0 < variance (Xcheck 0) P ∧
      0 < variance (fun ω ↦ Xp 0 ω - Xhat 0 ω) P ∧
      estimatorBias (fun ω ↦ cvEstimator (preAsympPreMNat C) (preAsympPreMpNat α ε C)
          (fun k ↦ Xcheck k ω) (fun k' ↦ Xp k' ω) (fun k' ↦ Xhat k' ω))
        (∫ ω, X ω ∂P) P = (preAsympPreHp α ε C) ^ α ∧
      meanSquaredError (fun ω ↦ cvEstimator (preAsympPreMNat C) (preAsympPreMpNat α ε C)
          (fun k ↦ Xcheck k ω) (fun k' ↦ Xp k' ω) (fun k' ↦ Xhat k' ω))
        (∫ ω, X ω ∂P) P ≤ 16 * C⁻¹ ∧ cvCost preAsympPreH (preAsympPreHp α ε C)
        (preAsympPreMNat C : ℝ) (preAsympPreMpNat α ε C : ℝ) ≤ 4 * C := by
  intro ε; have hα0 : 0 < α := by linarith
  have hε0 := Real.exp_pos (-4); have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h1C := (one_le_rpow_neg hε0 hε1 (by positivity : 0 ≤ 1 / α)).trans
    (by simpa [neg_div] using hC_lo)
  have hC0 := zero_lt_one.trans_le h1C
  obtain ⟨hM, hMp, hbound⟩ :=
    preAsympErrorBound_preAsympPreNat_le (γ := 1) hα0 hβ hε0 hε1 h1C hC_hi
  obtain ⟨Ω, _, P, _, X, Xcheck, Xp, Xhat, hv1, hv2, hbias, hmse⟩ :=
    gaussian_preAsymp_realization (γ := 1) preAsympPreH (preAsympPreHp α ε C) hε0.le
      (by dsimp [preAsympPreH]; exact zero_le_one) (by dsimp [preAsympPreHp]; positivity)
      (preAsympPreHp_le_one hα0 hε0 hε1 h1C) hβα hM hMp
  exact ⟨Ω, inferInstance, P, inferInstance, X, Xcheck, Xp, Xhat, hv1, hv2, hbias,
    hmse.trans ((mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_eq (by ring)),
    cvCost_preAsympPreNat_le hα0 hε0 hε1 hC_lo⟩

/-- Concrete IGBM regime checks at $\alpha = 1, \beta = 1/2, \gamma = 1, \varepsilon = \exp(-4)$.
-/
theorem concrete_igbm_preAsymp_regimes_nonempty :
    ((Real.exp (-4)) ^ (-1 / (1 : ℝ)) ≤ Real.exp 8 ∧
      Real.exp 8 ≤ (Real.exp (-4)) ^ (-4 * (1 : ℝ))) ∧
    (Real.exp (-4)) ^ (-4 * (1 : ℝ)) ≤ Real.exp 20 := by
  rw [← Real.exp_mul, show (-4 : ℝ) * (-1 / 1) = 4 by norm_num,
    ← Real.exp_mul, show (-4 : ℝ) * (-4 * 1) = 16 by norm_num]
  exact ⟨⟨Real.exp_le_exp.mpr (by norm_num), Real.exp_le_exp.mpr (by norm_num)⟩,
    Real.exp_le_exp.mpr (by norm_num)⟩

end ProbabilityMSEAndWitness

end Papers.arxiv_2511_08021
