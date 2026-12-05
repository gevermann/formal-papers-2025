module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2512_10919.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases

/-!
# Lyapunov Function and Auxiliary Global-Stability Bounds for the Controlled Planar Ricker System

Formalizes the quadratic Lyapunov function $V$, its one-step difference $\Delta V_{\alpha,\beta}$
along the prediction-based controlled planar Ricker map $T_{\alpha,\beta}$, the auxiliary
exponential-polynomial functions $\Phi$ and $\Psi$, the control thresholds $\rho_1, \rho_2$, and
the norm comparison and uniform positivity bounds away from the coexistence equilibrium
$K = (p, q)$ for Braverman and Rodkina's study *Global stabilization of the planar Ricker system
with noisy PBC* (`arXiv:2512.10919v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_10919.kappa`, `Papers.arxiv_2512_10919.nu`: per-step growth multipliers
  $\kappa_\alpha(u) = (1 - \alpha) e^u + \alpha$ and $\nu_\beta(u) = (1 - \beta) e^u + \beta$.
* `Papers.arxiv_2512_10919.phiFunc`, `Papers.arxiv_2512_10919.psiFunc`: auxiliary functions
  $\Phi(\varsigma, u, t) = (1 - \varsigma)(1 - e^u)(t - u) + 2u$ and
  $\Psi(\varsigma, u, t) = (1 - \varsigma)(e^u - 1)\Phi(\varsigma, u, t)$ together with first and
  second derivative formulas, strict monotonicity of $\Phi$, and strict radial monotonicity of
  $\Psi$ away from $0$.
* `RickerParams.X`, `RickerParams.Y`, `RickerParams.lyapV`, `RickerParams.deltaLyapV`,
  `RickerParams.rho1`, `RickerParams.rho2`: linear exponents $X, Y$, quadratic Lyapunov function
  $V$, one-step Lyapunov difference $\Delta V_{\alpha,\beta}$, and lower control thresholds
  $\rho_1, \rho_2$.
* `RickerParams.lem_alphaLyap`: Lyapunov decrease inequality and strict decrease on positive
  states distinct from $K$.
* `RickerParams.rho0`, `RickerParams.boundH1`, `RickerParams.underlinePsi`,
  `RickerParams.lem_XYxy_a`, `RickerParams.lem_XYxy_b`, `RickerParams.lem_XYxy_c`: Euclidean lower
  bound on $(X, Y)$ away from $K$, uniform box bound $H_1$, and uniform positive lower bound
  $\underline{\psi}(\rho)$ on $\Psi$.
* `RickerParams.rem_anynorm_linfty`, `RickerParams.rem_anynorm_l1`,
  `RickerParams.rem_anynorm_general`: sharpened maximum-norm bound $\max\{|X|, |Y|\} \ge \rho_0$,
  $\ell^1$-norm bound, and equivalence for arbitrary norms on $\mathbb{R}^2$.

## Source correspondence

Corresponds to Section 4.1, Section 4.2.1, and Appendix 8.7 of
`Pl_Rick_Dec_9_2025_0213_R1_clean.tex`:
* `\label{def:XYTknal}`: `kappa`, `nu`, `RickerParams.X`, `RickerParams.Y`,
  `RickerParams.f_eq_mul_kappa`, `RickerParams.g_eq_mul_nu`, `RickerParams.pbcMap_eq_kappa_nu`.
* `\label{def:LyapV}`, `\label{calc:1}`: `RickerParams.lyapV`,
  `RickerParams.deltaLyapV`, `RickerParams.deltaLyapV_add_sq_eq`,
  `RickerParams.deltaLyapV_le_neg_psiFunc`.
* `\label{def:PhiPsi}`, `\label{def:underalpha}`: `phiFunc`, `psiFunc`, `RickerParams.rho1`,
  `RickerParams.rho2`.
* `\label{lem:alphaLyap}`, `\label{ineq:DeltaV}`: `RickerParams.lem_alphaLyap_le`,
  `RickerParams.lem_alphaLyap_neg`, `RickerParams.lem_alphaLyap`.
* `\label{lem:XYxy}`, `\label{def:psi}` (and Appendix `\label{subsec:XYxy}`):
  `RickerParams.rho0`, `RickerParams.boundH1`, `RickerParams.underlinePsi1`,
  `RickerParams.underlinePsi2`, `RickerParams.underlinePsi`, `RickerParams.lem_XYxy_a`,
  `RickerParams.lem_XYxy_b`, `RickerParams.lem_XYxy_c`.
* `\label{rem:anynorm}`: `RickerParams.rem_anynorm_linfty`, `RickerParams.rem_anynorm_l1`,
  `RickerParams.rem_anynorm_general`.
-/

public section

namespace Papers.arxiv_2512_10919

section AuxiliaryFunctions

/-- Per-step growth multiplier $\kappa_\alpha(u) = (1 - \alpha) e^u + \alpha$ for the first
coordinate of the controlled planar Ricker map. -/
noncomputable def kappa (α u : ℝ) : ℝ :=
  (1 - α) * Real.exp u + α

/-- Definitional equation for `kappa`. -/
theorem kappa_def (α u : ℝ) : kappa α u = (1 - α) * Real.exp u + α := by rfl

@[simp]
theorem kappa_zero (α : ℝ) : kappa α 0 = 1 := by
  rw [kappa_def, Real.exp_zero]; ring

/-- Factored increment $\kappa_\alpha(u) - 1 = (1 - \alpha)(e^u - 1)$. -/
theorem kappa_sub_one (α u : ℝ) : kappa α u - 1 = (1 - α) * (Real.exp u - 1) := by
  rw [kappa_def]; ring

/-- Strict positivity of $\kappa_\alpha(u)$ when $\alpha \in [0, 1)$. -/
theorem kappa_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (u : ℝ) : 0 < kappa α u := by
  rw [kappa_def]
  linarith [mul_pos (sub_pos.mpr hα1) (Real.exp_pos u)]

/-- Per-step growth multiplier $\nu_\beta(u) = (1 - \beta) e^u + \beta$ for the second coordinate
of the controlled planar Ricker map. -/
noncomputable def nu (β u : ℝ) : ℝ :=
  (1 - β) * Real.exp u + β

/-- Definitional equation for `nu`. -/
theorem nu_def (β u : ℝ) : nu β u = (1 - β) * Real.exp u + β := by rfl

/-- Equality of functional form $\nu_\beta(u) = \kappa_\beta(u)$. -/
theorem nu_eq_kappa (β u : ℝ) : nu β u = kappa β u := by rfl

@[simp]
theorem nu_zero (β : ℝ) : nu β 0 = 1 := kappa_zero β

/-- Factored increment $\nu_\beta(u) - 1 = (1 - \beta)(e^u - 1)$. -/
theorem nu_sub_one (β u : ℝ) : nu β u - 1 = (1 - β) * (Real.exp u - 1) := kappa_sub_one β u

/-- Strict positivity of $\nu_\beta(u)$ when $\beta \in [0, 1)$. -/
theorem nu_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : ℝ) : 0 < nu β u := kappa_pos hβ0 hβ1 u

/-- Auxiliary function $\Phi(\varsigma, u, t) = (1 - \varsigma)(1 - e^u)(t - u) + 2u$ governing
the sign of the one-step Lyapunov difference. -/
noncomputable def phiFunc (ς u t : ℝ) : ℝ :=
  (1 - ς) * (1 - Real.exp u) * (t - u) + 2 * u

/-- Definitional equation for `phiFunc`. -/
theorem phiFunc_def (ς u t : ℝ) :
    phiFunc ς u t = (1 - ς) * (1 - Real.exp u) * (t - u) + 2 * u := by rfl

@[simp]
theorem phiFunc_zero (ς t : ℝ) : phiFunc ς 0 t = 0 := by
  rw [phiFunc_def, Real.exp_zero]; ring

/-- Joint continuity of $\Phi(\varsigma, u, t)$. -/
theorem continuous_phiFunc : Continuous fun p : ℝ × ℝ × ℝ ↦ phiFunc p.1 p.2.1 p.2.2 := by
  simp only [phiFunc_def]; fun_prop

/-- Continuity of $u \mapsto \Phi(\varsigma, u, t)$. -/
theorem continuous_phiFunc_u (ς t : ℝ) : Continuous fun u ↦ phiFunc ς u t := by
  simp only [phiFunc_def]; fun_prop

/-- First partial derivative $\Phi'_u(\varsigma, u, t) = (1 - \varsigma) e^u (u - t + 1) + 1 +
\varsigma$. -/
theorem hasDerivAt_phiFunc (ς u t : ℝ) :
    HasDerivAt (fun z ↦ phiFunc ς z t)
      ((1 - ς) * Real.exp u * (u - t + 1) + 1 + ς) u := by
  have h1 : HasDerivAt (fun z ↦ 1 - Real.exp z) (-Real.exp u) u := by
    simpa using (Real.hasDerivAt_exp u).const_sub 1
  have h2 : HasDerivAt (fun z ↦ t - z) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub t
  have hlin : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 u := by
    simpa using (hasDerivAt_id u).const_mul 2
  have hsum := ((h1.const_mul (1 - ς)).mul h2).add hlin
  convert hsum using 1
  · ext z
    exact phiFunc_def ς z t
  · ring

/-- Formula for `deriv (fun z ↦ phiFunc ς z t) u`. -/
theorem deriv_phiFunc (ς u t : ℝ) :
    deriv (fun z ↦ phiFunc ς z t) u = (1 - ς) * Real.exp u * (u - t + 1) + 1 + ς :=
  (hasDerivAt_phiFunc ς u t).deriv

/-- Second partial derivative
$\Phi''_{u^2}(\varsigma, u, t) = (1 - \varsigma) e^u (u - t + 2)$. -/
theorem hasDerivAt_deriv_phiFunc (ς u t : ℝ) :
    HasDerivAt (deriv (fun z ↦ phiFunc ς z t))
      ((1 - ς) * Real.exp u * (u - t + 2)) u := by
  have hfun : deriv (fun z ↦ phiFunc ς z t) =
      fun z ↦ (1 - ς) * Real.exp z * (z - t + 1) + (1 + ς) := by
    ext z; rw [deriv_phiFunc]; ring
  rw [hfun]
  have h1 : HasDerivAt (fun z ↦ (1 - ς) * Real.exp z) ((1 - ς) * Real.exp u) u :=
    (Real.hasDerivAt_exp u).const_mul (1 - ς)
  have h2 : HasDerivAt (fun z ↦ z - t + 1) 1 u := by
    simpa using ((hasDerivAt_id u).sub_const t).add_const 1
  convert (h1.mul h2).add_const (1 + ς) using 1
  ring

/-- Formula for the iterated second derivative of $u \mapsto \Phi(\varsigma, u, t)$. -/
theorem deriv2_phiFunc (ς u t : ℝ) :
    deriv^[2] (fun z ↦ phiFunc ς z t) u = (1 - ς) * Real.exp u * (u - t + 2) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  exact (hasDerivAt_deriv_phiFunc ς u t).deriv

/-- Strict negativity of $\Phi''_{u^2}(\varsigma, u, t)$ for $u < t - 2$ and $\varsigma < 1$. -/
theorem deriv2_phiFunc_neg_of_lt {ς u t : ℝ} (hς : ς < 1) (hu : u < t - 2) :
    deriv^[2] (fun z ↦ phiFunc ς z t) u < 0 := by
  rw [deriv2_phiFunc]
  exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hς) (Real.exp_pos u)) (by linarith)

/-- Vanishing of $\Phi''_{u^2}(\varsigma, u, t)$ at the critical point $u = t - 2$. -/
@[simp]
theorem deriv2_phiFunc_sub_two (ς t : ℝ) :
    deriv^[2] (fun z ↦ phiFunc ς z t) (t - 2) = 0 := by
  rw [deriv2_phiFunc]; ring

/-- Strict positivity of $\Phi''_{u^2}(\varsigma, u, t)$ for $u > t - 2$ and $\varsigma < 1$. -/
theorem deriv2_phiFunc_pos_of_gt {ς u t : ℝ} (hς : ς < 1) (hu : t - 2 < u) :
    0 < deriv^[2] (fun z ↦ phiFunc ς z t) u := by
  rw [deriv2_phiFunc]
  exact mul_pos (mul_pos (sub_pos.mpr hς) (Real.exp_pos u)) (by linarith)

/-- Value of $\Phi'_u(\varsigma, u, t)$ at its global minimizer $u_{\min} = t - 2$. -/
theorem deriv_phiFunc_at_sub_two (ς t : ℝ) :
    deriv (fun z ↦ phiFunc ς z t) (t - 2) = -(1 - ς) * Real.exp (t - 2) + 1 + ς := by
  rw [deriv_phiFunc]; ring

/-- Exact increment of $\Phi'_u(\varsigma, u, t)$ above its minimum at $u = t - 2$. -/
theorem deriv_phiFunc_sub_min (ς u t : ℝ) :
    deriv (fun z ↦ phiFunc ς z t) u - deriv (fun z ↦ phiFunc ς z t) (t - 2) =
      (1 - ς) * Real.exp (t - 2) * (Real.exp (u - (t - 2)) * (u - t + 1) + 1) := by
  rw [deriv_phiFunc, deriv_phiFunc_at_sub_two]
  have hexp : Real.exp u = Real.exp (t - 2) * Real.exp (u - (t - 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]; ring

/-- Strict global minimum property $\Phi'_u(\varsigma, t - 2, t) < \Phi'_u(\varsigma, u, t)$ for
all $u \neq t - 2$ when $\varsigma < 1$. -/
theorem deriv_phiFunc_gt_at_sub_two {ς u t : ℝ} (hς : ς < 1) (hu : u ≠ t - 2) :
    deriv (fun z ↦ phiFunc ς z t) (t - 2) < deriv (fun z ↦ phiFunc ς z t) u := by
  suffices h : 0 < deriv (fun z ↦ phiFunc ς z t) u - deriv (fun z ↦ phiFunc ς z t) (t - 2) by
    linarith
  rw [deriv_phiFunc_sub_min]
  set v := u - (t - 2)
  have hv : -v ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hu)
  have hpos1 : 0 < Real.exp (-v) + v - 1 := by linarith [Real.add_one_lt_exp hv]
  have hpos2 : 0 < Real.exp v * (Real.exp (-v) + v - 1) := mul_pos (Real.exp_pos v) hpos1
  have hid : Real.exp v * (Real.exp (-v) + v - 1) = Real.exp v * (u - t + 1) + 1 := by
    have hmul : Real.exp v * Real.exp (-v) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hv' : u - t + 1 = v - 1 := by simp [v]; ring
    rw [hv']
    linear_combination hmul
  rw [← hid]
  exact mul_pos (mul_pos (sub_pos.mpr hς) (Real.exp_pos (t - 2))) hpos2

/-- Global minimum bound $\Phi'_u(\varsigma, t - 2, t) \le \Phi'_u(\varsigma, u, t)$ for
$\varsigma < 1$. -/
theorem deriv_phiFunc_ge_at_sub_two {ς u t : ℝ} (hς : ς < 1) :
    deriv (fun z ↦ phiFunc ς z t) (t - 2) ≤ deriv (fun z ↦ phiFunc ς z t) u := by
  rcases eq_or_ne u (t - 2) with rfl | hu
  · exact le_rfl
  · exact (deriv_phiFunc_gt_at_sub_two hς hu).le

/-- Equivalence $\Phi'_u(\varsigma, t - 2, t) > 0 \iff
\varsigma > (e^{t-2} - 1)/(1 + e^{t-2})$. -/
theorem deriv_phiFunc_at_sub_two_pos_iff (ς t : ℝ) :
    0 < deriv (fun z ↦ phiFunc ς z t) (t - 2) ↔
      (Real.exp (t - 2) - 1) / (1 + Real.exp (t - 2)) < ς := by
  rw [deriv_phiFunc_at_sub_two, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Equivalence $\Phi'_u(\varsigma, t - 2, t) \ge 0 \iff
\varsigma \ge (e^{t-2} - 1)/(1 + e^{t-2})$. -/
theorem deriv_phiFunc_at_sub_two_nonneg_iff (ς t : ℝ) :
    0 ≤ deriv (fun z ↦ phiFunc ς z t) (t - 2) ↔
      (Real.exp (t - 2) - 1) / (1 + Real.exp (t - 2)) ≤ ς := by
  rw [deriv_phiFunc_at_sub_two, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Strict positivity of $\Phi'_u(\varsigma, u, t)$ everywhere on $\mathbb{R}$ when
$(e^{t-2} - 1)/(1 + e^{t-2}) < \varsigma < 1$. -/
theorem deriv_phiFunc_pos {ς t : ℝ}
    (hς_lo : (Real.exp (t - 2) - 1) / (1 + Real.exp (t - 2)) < ς) (hς_hi : ς < 1) (u : ℝ) :
    0 < deriv (fun z ↦ phiFunc ς z t) u :=
  lt_of_lt_of_le ((deriv_phiFunc_at_sub_two_pos_iff ς t).mpr hς_lo)
    (deriv_phiFunc_ge_at_sub_two hς_hi)

/-- Strict monotonicity of $u \mapsto \Phi(\varsigma, u, t)$ on $\mathbb{R}$ for all
$\varsigma \in [(e^{t-2} - 1)/(1 + e^{t-2}), 1)$, including the left endpoint where $\Phi'_u$
vanishes at the single point $u = t - 2$. -/
theorem strictMono_phiFunc {ς t : ℝ}
    (hς_lo : (Real.exp (t - 2) - 1) / (1 + Real.exp (t - 2)) ≤ ς) (hς_hi : ς < 1) :
    StrictMono fun u ↦ phiFunc ς u t := by
  have hmin : 0 ≤ deriv (fun z ↦ phiFunc ς z t) (t - 2) :=
    (deriv_phiFunc_at_sub_two_nonneg_iff ς t).mpr hς_lo
  have hcont : Continuous fun z ↦ phiFunc ς z t := continuous_phiFunc_u ς t
  have hleft : StrictMonoOn (fun z ↦ phiFunc ς z t) (Set.Iic (t - 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic (t - 2)) hcont.continuousOn
    intro u hu; rw [interior_Iic] at hu
    exact lt_of_le_of_lt hmin (deriv_phiFunc_gt_at_sub_two hς_hi (ne_of_lt hu))
  have hright : StrictMonoOn (fun z ↦ phiFunc ς z t) (Set.Ici (t - 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (t - 2)) hcont.continuousOn
    intro u hu; rw [interior_Ici] at hu
    exact lt_of_le_of_lt hmin (deriv_phiFunc_gt_at_sub_two hς_hi (ne_of_gt hu))
  intro x y hxy
  rcases le_total y (t - 2) with hy | hy
  · exact hleft (le_trans hxy.le hy) hy hxy
  · rcases le_total (t - 2) x with hx | hx
    · exact hright hx (le_trans hx hxy.le) hxy
    · rcases eq_or_lt_of_le hx with rfl | hx'
      · exact hright le_rfl hy hxy
      · rcases eq_or_lt_of_le hy with rfl | hy'
        · exact hleft hx'.le le_rfl hxy
        · exact lt_trans (hleft hx'.le le_rfl hx') (hright le_rfl hy'.le hy')

/-- Strict positivity $\Phi(\varsigma, u, t) > 0$ for $u > 0$ and
$\varsigma \in [(e^{t-2} - 1)/(1 + e^{t-2}), 1)$. -/
theorem phiFunc_pos_of_pos {ς u t : ℝ}
    (hς_lo : (Real.exp (t - 2) - 1) / (1 + Real.exp (t - 2)) ≤ ς) (hς_hi : ς < 1) (hu : 0 < u) :
    0 < phiFunc ς u t := by
  simpa [phiFunc_zero] using strictMono_phiFunc hς_lo hς_hi hu

/-- Strict negativity $\Phi(\varsigma, u, t) < 0$ for $u < 0$ and
$\varsigma \in [(e^{t-2} - 1)/(1 + e^{t-2}), 1)$. -/
theorem phiFunc_neg_of_neg {ς u t : ℝ}
    (hς_lo : (Real.exp (t - 2) - 1) / (1 + Real.exp (t - 2)) ≤ ς) (hς_hi : ς < 1) (hu : u < 0) :
    phiFunc ς u t < 0 := by
  simpa [phiFunc_zero] using strictMono_phiFunc hς_lo hς_hi hu

/-- Auxiliary non-negative function $\Psi(\varsigma, u, t) = (1 - \varsigma)(e^u - 1)
\Phi(\varsigma, u, t)$ bounding one-step Lyapunov dissipation. -/
noncomputable def psiFunc (ς u t : ℝ) : ℝ :=
  (1 - ς) * (Real.exp u - 1) * phiFunc ς u t

/-- Definitional equation for `psiFunc`. -/
theorem psiFunc_def (ς u t : ℝ) :
    psiFunc ς u t = (1 - ς) * (Real.exp u - 1) * phiFunc ς u t := by rfl

@[simp]
theorem psiFunc_zero (ς t : ℝ) : psiFunc ς 0 t = 0 := by
  rw [psiFunc_def, Real.exp_zero]; ring

/-- Joint continuity of $\Psi(\varsigma, u, t)$. -/
theorem continuous_psiFunc : Continuous fun p : ℝ × ℝ × ℝ ↦ psiFunc p.1 p.2.1 p.2.2 := by
  simp only [psiFunc_def, phiFunc_def]; fun_prop

/-- Strict positivity $\Psi(\varsigma, u, t) > 0$ for all $u \neq 0$ when
$\varsigma \in [(e^{t-2} - 1)/(1 + e^{t-2}), 1)$. -/
theorem psiFunc_pos_of_ne_zero {ς u t : ℝ}
    (hς_lo : (Real.exp (t - 2) - 1) / (1 + Real.exp (t - 2)) ≤ ς) (hς_hi : ς < 1) (hu : u ≠ 0) :
    0 < psiFunc ς u t := by
  rw [psiFunc_def]
  rcases lt_or_gt_of_ne hu with huneg | hupos
  · have hexp : Real.exp u - 1 < 0 := by linarith [Real.exp_lt_one_iff.mpr huneg]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hς_hi) hexp)
      (phiFunc_neg_of_neg hς_lo hς_hi huneg)
  · have hexp : 0 < Real.exp u - 1 := by linarith [Real.one_lt_exp_iff.mpr hupos]
    exact mul_pos (mul_pos (sub_pos.mpr hς_hi) hexp) (phiFunc_pos_of_pos hς_lo hς_hi hupos)

/-- Non-negativity $\Psi(\varsigma, u, t) \ge 0$ for all $u \in \mathbb{R}$ when
$\varsigma \in [(e^{t-2} - 1)/(1 + e^{t-2}), 1)$. -/
theorem psiFunc_nonneg {ς t : ℝ}
    (hς_lo : (Real.exp (t - 2) - 1) / (1 + Real.exp (t - 2)) ≤ ς) (hς_hi : ς < 1) (u : ℝ) :
    0 ≤ psiFunc ς u t := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · exact (psiFunc_pos_of_ne_zero hς_lo hς_hi hu).le

/-- Characterization $\Psi(\varsigma, u, t) = 0 \iff u = 0$ for
$\varsigma \in [(e^{t-2} - 1)/(1 + e^{t-2}), 1)$. -/
theorem psiFunc_eq_zero_iff {ς u t : ℝ}
    (hς_lo : (Real.exp (t - 2) - 1) / (1 + Real.exp (t - 2)) ≤ ς) (hς_hi : ς < 1) :
    psiFunc ς u t = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ by_contra fun hu ↦ (psiFunc_pos_of_ne_zero hς_lo hς_hi hu).ne' h, ?_⟩
  rintro rfl; exact psiFunc_zero ς t

/-- Strict monotonicity of $u \mapsto \Psi(\varsigma, u, t)$ on $[0, \infty)$. -/
theorem strictMonoOn_psiFunc_Ici {ς t : ℝ}
    (hς_lo : (Real.exp (t - 2) - 1) / (1 + Real.exp (t - 2)) ≤ ς) (hς_hi : ς < 1) :
    StrictMonoOn (fun u ↦ psiFunc ς u t) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [Set.mem_Ici] at hu₁ hu₂
  simp only [psiFunc_def]
  have h1s : 0 < 1 - ς := sub_pos.mpr hς_hi
  have ha₁ : 0 ≤ (1 - ς) * (Real.exp u₁ - 1) :=
    mul_nonneg h1s.le (by linarith [Real.one_le_exp hu₁])
  have ha_lt : (1 - ς) * (Real.exp u₁ - 1) < (1 - ς) * (Real.exp u₂ - 1) :=
    mul_lt_mul_of_pos_left (by linarith [Real.exp_lt_exp.mpr hlt]) h1s
  have hb₁ : 0 ≤ phiFunc ς u₁ t := by
    simpa [phiFunc_zero] using (strictMono_phiFunc hς_lo hς_hi).monotone hu₁
  have hb_lt : phiFunc ς u₁ t < phiFunc ς u₂ t := strictMono_phiFunc hς_lo hς_hi hlt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb_lt.le ha₁)
    (mul_lt_mul_of_pos_right ha_lt (lt_of_le_of_lt hb₁ hb_lt))

/-- Strict antitonicity of $u \mapsto \Psi(\varsigma, u, t)$ on $(-\infty, 0]$. -/
theorem strictAntiOn_psiFunc_Iic {ς t : ℝ}
    (hς_lo : (Real.exp (t - 2) - 1) / (1 + Real.exp (t - 2)) ≤ ς) (hς_hi : ς < 1) :
    StrictAntiOn (fun u ↦ psiFunc ς u t) (Set.Iic 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [Set.mem_Iic] at hu₁ hu₂
  dsimp only
  have hrew : ∀ z, psiFunc ς z t = ((1 - ς) * (1 - Real.exp z)) * (-phiFunc ς z t) := fun z ↦ by
    rw [psiFunc_def]; ring
  rw [hrew u₁, hrew u₂]
  have h1s : 0 < 1 - ς := sub_pos.mpr hς_hi
  have ha₂ : 0 ≤ (1 - ς) * (1 - Real.exp u₂) :=
    mul_nonneg h1s.le (by linarith [Real.exp_le_one_iff.mpr hu₂])
  have ha_lt : (1 - ς) * (1 - Real.exp u₂) < (1 - ς) * (1 - Real.exp u₁) :=
    mul_lt_mul_of_pos_left (by linarith [Real.exp_lt_exp.mpr hlt]) h1s
  have hb₂ : 0 ≤ -phiFunc ς u₂ t := by
    have : phiFunc ς u₂ t ≤ 0 := by
      simpa [phiFunc_zero] using (strictMono_phiFunc hς_lo hς_hi).monotone hu₂
    linarith
  have hb_lt : -phiFunc ς u₂ t < -phiFunc ς u₁ t :=
    neg_lt_neg (strictMono_phiFunc hς_lo hς_hi hlt)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb_lt.le ha₂)
    (mul_lt_mul_of_pos_right ha_lt (lt_of_le_of_lt hb₂ hb_lt))

/-- Radial lower bound $\Psi(\varsigma, u, t) \ge \min\{\Psi(\varsigma, \rho, t),
\Psi(\varsigma, -\rho, t)\}$ for all $|u| \ge \rho \ge 0$. -/
theorem min_psiFunc_le_of_abs_ge {ς u t ρ : ℝ}
    (hς_lo : (Real.exp (t - 2) - 1) / (1 + Real.exp (t - 2)) ≤ ς) (hς_hi : ς < 1)
    (hρ : 0 ≤ ρ) (hu : ρ ≤ |u|) :
    min (psiFunc ς ρ t) (psiFunc ς (-ρ) t) ≤ psiFunc ς u t := by
  rcases le_abs.mp hu with hu_pos | hu_neg
  · exact le_trans (min_le_left _ _)
      ((strictMonoOn_psiFunc_Ici hς_lo hς_hi).monotoneOn hρ (le_trans hρ hu_pos) hu_pos)
  · have hu_le : u ≤ -ρ := by linarith
    have hneg_ρ : -ρ ≤ 0 := by linarith
    exact le_trans (min_le_right _ _)
      ((strictAntiOn_psiFunc_Iic hς_lo hς_hi).antitoneOn (le_trans hu_le hneg_ρ) hneg_ρ hu_le)

end AuxiliaryFunctions

namespace RickerParams

section LyapunovFunction

variable (P : RickerParams)

/-- Linear exponent $X = r - x - a y$ of the first species. -/
noncomputable def X (x y : ℝ) : ℝ :=
  P.r - x - P.a * y

/-- Definitional equation for `RickerParams.X`. -/
theorem X_def (x y : ℝ) : P.X x y = P.r - x - P.a * y := by rfl

/-- Linear exponent $Y = s - b x - y$ of the second species. -/
noncomputable def Y (x y : ℝ) : ℝ :=
  P.s - P.b * x - y

/-- Definitional equation for `RickerParams.Y`. -/
theorem Y_def (x y : ℝ) : P.Y x y = P.s - P.b * x - y := by rfl

@[simp]
theorem X_equilibrium : P.X P.p P.q = 0 := P.r_sub_p_sub_aq

@[simp]
theorem Y_equilibrium : P.Y P.p P.q = 0 := P.s_sub_bp_sub_q

/-- Representation $f(\alpha, x, y) = x \kappa_\alpha(X)$ in terms of `kappa` and `X`. -/
theorem f_eq_mul_kappa (α x y : ℝ) : P.f α x y = x * kappa α (P.X x y) := by
  rw [P.f_def, kappa_def, X_def]

/-- Representation $g(\beta, x, y) = y \nu_\beta(Y)$ in terms of `nu` and `Y`. -/
theorem g_eq_mul_nu (β x y : ℝ) : P.g β x y = y * nu β (P.Y x y) := by
  rw [P.g_def, nu_def, Y_def]

/-- Coordinate representation $T_{\alpha,\beta}(u) = (u_0 \kappa_\alpha(X), u_1 \nu_\beta(Y))$. -/
theorem pbcMap_eq_kappa_nu (α β : ℝ) (u : Fin 2 → ℝ) :
    P.pbcMap α β u =
      ![u 0 * kappa α (P.X (u 0) (u 1)), u 1 * nu β (P.Y (u 0) (u 1))] := by
  rw [P.pbcMap_def, P.f_eq_mul_kappa, P.g_eq_mul_nu]

/-- Equilibrium-centered representation $X = (p - x) + a(q - y)$. -/
theorem X_eq_sub_equilibrium (x y : ℝ) :
    P.X x y = (P.p - x) + P.a * (P.q - y) := by
  rw [X_def]; linarith [P.r_sub_p_sub_aq]

/-- Equilibrium-centered representation $Y = (q - y) + b(p - x)$. -/
theorem Y_eq_sub_equilibrium (x y : ℝ) :
    P.Y x y = (P.q - y) + P.b * (P.p - x) := by
  rw [Y_def]; linarith [P.s_sub_bp_sub_q]

/-- Elimination identity $X - a Y = (1 - a b)(p - x)$. -/
theorem X_sub_a_mul_Y (x y : ℝ) :
    P.X x y - P.a * P.Y x y = (1 - P.a * P.b) * (P.p - x) := by
  rw [P.X_eq_sub_equilibrium, P.Y_eq_sub_equilibrium]; ring

/-- Elimination identity $Y - b X = (1 - a b)(q - y)$. -/
theorem Y_sub_b_mul_X (x y : ℝ) :
    P.Y x y - P.b * P.X x y = (1 - P.a * P.b) * (P.q - y) := by
  rw [P.X_eq_sub_equilibrium, P.Y_eq_sub_equilibrium]; ring

/-- Simultaneous vanishing $X = 0 \land Y = 0$ characterizes the equilibrium $(p, q)$. -/
theorem X_eq_zero_and_Y_eq_zero_iff (x y : ℝ) :
    P.X x y = 0 ∧ P.Y x y = 0 ↔ x = P.p ∧ y = P.q := by
  constructor
  · rintro ⟨hX, hY⟩
    have h1 : (1 - P.a * P.b) * (P.p - x) = 0 := by rw [← P.X_sub_a_mul_Y, hX, hY]; ring
    have h2 : (1 - P.a * P.b) * (P.q - y) = 0 := by rw [← P.Y_sub_b_mul_X, hX, hY]; ring
    have hp : P.p - x = 0 := (mul_eq_zero.mp h1).resolve_left P.one_sub_ab_ne_zero
    have hq : P.q - y = 0 := (mul_eq_zero.mp h2).resolve_left P.one_sub_ab_ne_zero
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨P.X_equilibrium, P.Y_equilibrium⟩

/-- Vector form of `X_eq_zero_and_Y_eq_zero_iff`. -/
theorem X_eq_zero_and_Y_eq_zero_iff_equilibrium (u : Fin 2 → ℝ) :
    P.X (u 0) (u 1) = 0 ∧ P.Y (u 0) (u 1) = 0 ↔ u = P.equilibrium := by
  rw [P.X_eq_zero_and_Y_eq_zero_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, ?_⟩
  · ext i; fin_cases i <;> simp [h0, h1]
  · rintro rfl; simp

/-- Quadratic Lyapunov function
$V(x, y) = b x^2 + a y^2 + 2 a b x y - 2 r b x - 2 s a y$ on `Fin 2 → ℝ`. -/
noncomputable def lyapV (u : Fin 2 → ℝ) : ℝ :=
  P.b * (u 0) ^ 2 + P.a * (u 1) ^ 2 + 2 * P.a * P.b * u 0 * u 1 -
    2 * P.r * P.b * u 0 - 2 * P.s * P.a * u 1

/-- Definitional equation for `RickerParams.lyapV`. -/
theorem lyapV_def (u : Fin 2 → ℝ) :
    P.lyapV u =
      P.b * (u 0) ^ 2 + P.a * (u 1) ^ 2 + 2 * P.a * P.b * u 0 * u 1 -
        2 * P.r * P.b * u 0 - 2 * P.s * P.a * u 1 := by rfl

/-- Continuity of `RickerParams.lyapV`. -/
@[fun_prop]
theorem lyapV_continuous : Continuous P.lyapV := by
  have hfun : P.lyapV = fun u : Fin 2 → ℝ ↦
      P.b * (u 0) ^ 2 + P.a * (u 1) ^ 2 + 2 * P.a * P.b * u 0 * u 1 -
        2 * P.r * P.b * u 0 - 2 * P.s * P.a * u 1 := rfl
  rw [hfun]; fun_prop

/-- Positive-definite quadratic-form decomposition of $V(u) - V(K)$ around the equilibrium
$K = (p, q)$. -/
theorem lyapV_sub_equilibrium (u : Fin 2 → ℝ) :
    P.lyapV u - P.lyapV P.equilibrium =
      P.b * ((u 0 - P.p) + P.a * (u 1 - P.q)) ^ 2 +
        P.a * (1 - P.a * P.b) * (u 1 - P.q) ^ 2 := by
  rw [lyapV_def, lyapV_def, P.equilibrium_zero, P.equilibrium_one]
  have hr : P.r = P.p + P.a * P.q := by linarith [P.r_sub_p_sub_aq]
  have hs : P.s = P.b * P.p + P.q := by linarith [P.s_sub_bp_sub_q]
  rw [hr, hs]; ring

/-- The coexistence equilibrium $K$ is a global minimizer of $V$ on $\mathbb{R}^2$. -/
theorem lyapV_equilibrium_le (u : Fin 2 → ℝ) : P.lyapV P.equilibrium ≤ P.lyapV u := by
  suffices h : 0 ≤ P.lyapV u - P.lyapV P.equilibrium by linarith
  rw [P.lyapV_sub_equilibrium]
  linarith [mul_nonneg P.b_pos.le (sq_nonneg ((u 0 - P.p) + P.a * (u 1 - P.q))),
    mul_nonneg (mul_nonneg P.a_pos.le P.one_sub_ab_pos.le) (sq_nonneg (u 1 - P.q))]

/-- Uniqueness of the global minimizer: $V(u) = V(K) \iff u = K$. -/
theorem lyapV_eq_equilibrium_iff (u : Fin 2 → ℝ) :
    P.lyapV u = P.lyapV P.equilibrium ↔ u = P.equilibrium := by
  constructor
  · intro h
    have hsub : P.lyapV u - P.lyapV P.equilibrium = 0 := sub_eq_zero.mpr h
    rw [P.lyapV_sub_equilibrium] at hsub
    have h1_nonneg : 0 ≤ P.b * ((u 0 - P.p) + P.a * (u 1 - P.q)) ^ 2 :=
      mul_nonneg P.b_pos.le (sq_nonneg _)
    have h2_nonneg : 0 ≤ P.a * (1 - P.a * P.b) * (u 1 - P.q) ^ 2 :=
      mul_nonneg (mul_nonneg P.a_pos.le P.one_sub_ab_pos.le) (sq_nonneg _)
    have h2_zero : P.a * (1 - P.a * P.b) * (u 1 - P.q) ^ 2 = 0 := by linarith
    have h1_zero : P.b * ((u 0 - P.p) + P.a * (u 1 - P.q)) ^ 2 = 0 := by linarith
    have hab_pos : 0 < P.a * (1 - P.a * P.b) := mul_pos P.a_pos P.one_sub_ab_pos
    have hu1 : u 1 - P.q = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h2_zero).resolve_left hab_pos.ne')
    have hu0 : (u 0 - P.p) + P.a * (u 1 - P.q) = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h1_zero).resolve_left P.b_pos.ne')
    rw [hu1, mul_zero, add_zero] at hu0
    ext i; fin_cases i <;> simp <;> linarith
  · rintro rfl; rfl

/-- One-step Lyapunov difference $\Delta V_{\alpha,\beta}(u) = V(T_{\alpha,\beta}(u)) - V(u)$. -/
noncomputable def deltaLyapV (α β : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  P.lyapV (P.pbcMap α β u) - P.lyapV u

/-- Definitional equation for `RickerParams.deltaLyapV`. -/
theorem deltaLyapV_def (α β : ℝ) (u : Fin 2 → ℝ) :
    P.deltaLyapV α β u = P.lyapV (P.pbcMap α β u) - P.lyapV u := by rfl

@[simp]
theorem deltaLyapV_equilibrium (α β : ℝ) : P.deltaLyapV α β P.equilibrium = 0 := by
  rw [deltaLyapV_def, P.pbcMap_equilibrium, sub_self]

/-- Telescoping step identity for `lyapV` along a variable-control trajectory. -/
theorem lyapV_varTrajectory_succ_sub (α β : ℕ → ℝ) (u₀ : Fin 2 → ℝ) (n : ℕ) :
    P.lyapV (P.varTrajectory α β u₀ (n + 1)) - P.lyapV (P.varTrajectory α β u₀ n) =
      P.deltaLyapV (α (n + 1)) (β (n + 1)) (P.varTrajectory α β u₀ n) := by
  rw [P.varTrajectory_succ, deltaLyapV_def]

/-- Exact algebraic completion-of-squares identity underlying the Lyapunov dissipation bound:
$\Delta V_{\alpha,\beta}(x, y) + a b x y (\kappa_\alpha(X) - \nu_\beta(Y))^2 =
-b x \Psi(\alpha, X, r) - a y \Psi(\beta, Y, s)$. -/
theorem deltaLyapV_add_sq_eq (α β : ℝ) (u : Fin 2 → ℝ) :
    P.deltaLyapV α β u +
        P.a * P.b * u 0 * u 1 *
          (kappa α (P.X (u 0) (u 1)) - nu β (P.Y (u 0) (u 1))) ^ 2 =
      -P.b * u 0 * psiFunc α (P.X (u 0) (u 1)) P.r -
        P.a * u 1 * psiFunc β (P.Y (u 0) (u 1)) P.s := by
  rw [deltaLyapV_def, lyapV_def, lyapV_def, P.pbcMap_zero, P.pbcMap_one,
    P.f_eq_mul_kappa, P.g_eq_mul_nu, psiFunc_def, psiFunc_def, phiFunc_def, phiFunc_def,
    kappa_def, nu_def]
  simp only [X_def, Y_def]; ring

/-- Upper bound $\Delta V_{\alpha,\beta}(u) \le -b u_0 \Psi(\alpha, X, r) - a u_1
\Psi(\beta, Y, s)$ for all non-negative states $u_0, u_1 \ge 0$. -/
theorem deltaLyapV_le_neg_psiFunc (α β : ℝ) {u : Fin 2 → ℝ}
    (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) :
    P.deltaLyapV α β u ≤
      -P.b * u 0 * psiFunc α (P.X (u 0) (u 1)) P.r -
        P.a * u 1 * psiFunc β (P.Y (u 0) (u 1)) P.s := by
  have hab : 0 ≤ P.a * P.b * u 0 * u 1 :=
    mul_nonneg (mul_nonneg (mul_nonneg P.a_pos.le P.b_pos.le) hu0) hu1
  have hsq := mul_nonneg hab (sq_nonneg (kappa α (P.X (u 0) (u 1)) - nu β (P.Y (u 0) (u 1))))
  linarith [P.deltaLyapV_add_sq_eq α β u]

/-- Lower control threshold $\rho_1 = (e^{r-2} - 1)/(1 + e^{r-2})$ for the first control
intensity $\alpha$. -/
noncomputable def rho1 : ℝ :=
  (Real.exp (P.r - 2) - 1) / (1 + Real.exp (P.r - 2))

/-- Definitional equation for `RickerParams.rho1`. -/
theorem rho1_def : P.rho1 = (Real.exp (P.r - 2) - 1) / (1 + Real.exp (P.r - 2)) := by rfl

/-- Lower control threshold $\rho_2 = (e^{s-2} - 1)/(1 + e^{s-2})$ for the second control
intensity $\beta$. -/
noncomputable def rho2 : ℝ :=
  (Real.exp (P.s - 2) - 1) / (1 + Real.exp (P.s - 2))

/-- Definitional equation for `RickerParams.rho2`. -/
theorem rho2_def : P.rho2 = (Real.exp (P.s - 2) - 1) / (1 + Real.exp (P.s - 2)) := by rfl

/-- Sub-unit bound $\rho_1 < 1$. -/
theorem rho1_lt_one : P.rho1 < 1 := by
  rw [rho1_def, div_lt_one (by positivity)]; linarith

/-- Lower bound $-1 < \rho_1$. -/
theorem neg_one_lt_rho1 : -1 < P.rho1 := by
  rw [rho1_def, lt_div_iff₀ (by positivity)]; linarith [Real.exp_pos (P.r - 2)]

/-- Positivity criterion $0 < \rho_1 \iff 2 < r$. -/
theorem rho1_pos_iff : 0 < P.rho1 ↔ 2 < P.r := by
  rw [rho1_def, div_pos_iff_of_pos_right (by positivity)]
  constructor <;> intro h
  · linarith [Real.one_lt_exp_iff.mp (by linarith : 1 < Real.exp (P.r - 2))]
  · linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < P.r - 2)]

/-- Non-positivity criterion $\rho_1 \le 0 \iff r \le 2$. -/
theorem rho1_nonpos_iff : P.rho1 ≤ 0 ↔ P.r ≤ 2 := by
  rw [← not_lt, P.rho1_pos_iff, not_lt]

/-- Sub-unit bound $\rho_2 < 1$. -/
theorem rho2_lt_one : P.rho2 < 1 := by
  rw [rho2_def, div_lt_one (by positivity)]; linarith

/-- Lower bound $-1 < \rho_2$. -/
theorem neg_one_lt_rho2 : -1 < P.rho2 := by
  rw [rho2_def, lt_div_iff₀ (by positivity)]; linarith [Real.exp_pos (P.s - 2)]

/-- Positivity criterion $0 < \rho_2 \iff 2 < s$. -/
theorem rho2_pos_iff : 0 < P.rho2 ↔ 2 < P.s := by
  rw [rho2_def, div_pos_iff_of_pos_right (by positivity)]
  constructor <;> intro h
  · linarith [Real.one_lt_exp_iff.mp (by linarith : 1 < Real.exp (P.s - 2))]
  · linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < P.s - 2)]

/-- Non-positivity criterion $\rho_2 \le 0 \iff s \le 2$. -/
theorem rho2_nonpos_iff : P.rho2 ≤ 0 ↔ P.s ≤ 2 := by
  rw [← not_lt, P.rho2_pos_iff, not_lt]

/-- Non-increasing Lyapunov bound on $[\rho_1, 1) \times [\rho_2, 1)$ for all non-negative
states $u_0, u_1 \ge 0$. -/
theorem deltaLyapV_le_of_mem_Ico {α β : ℝ} (hα : α ∈ Set.Ico P.rho1 1)
    (hβ : β ∈ Set.Ico P.rho2 1) {u : Fin 2 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) :
    P.deltaLyapV α β u ≤
        -P.b * u 0 * psiFunc α (P.X (u 0) (u 1)) P.r -
          P.a * u 1 * psiFunc β (P.Y (u 0) (u 1)) P.s ∧
      -P.b * u 0 * psiFunc α (P.X (u 0) (u 1)) P.r -
          P.a * u 1 * psiFunc β (P.Y (u 0) (u 1)) P.s ≤ 0 := by
  refine ⟨P.deltaLyapV_le_neg_psiFunc α β hu0 hu1, ?_⟩
  have hpsi1 := psiFunc_nonneg (by simpa [rho1_def] using hα.1) hα.2 (P.X (u 0) (u 1))
  have hpsi2 := psiFunc_nonneg (by simpa [rho2_def] using hβ.1) hβ.2 (P.Y (u 0) (u 1))
  linarith [mul_nonneg (mul_nonneg P.b_pos.le hu0) hpsi1,
    mul_nonneg (mul_nonneg P.a_pos.le hu1) hpsi2]

/-- Strict Lyapunov decrease $\Delta V_{\alpha,\beta}(u) < 0$ for controls in
$[\rho_1, 1) \times [\rho_2, 1)$ and strictly positive states $u \neq K$. -/
theorem deltaLyapV_neg_of_mem_Ico {α β : ℝ} (hα : α ∈ Set.Ico P.rho1 1)
    (hβ : β ∈ Set.Ico P.rho2 1) {u : Fin 2 → ℝ} (hu0 : 0 < u 0) (hu1 : 0 < u 1)
    (hu : u ≠ P.equilibrium) :
    P.deltaLyapV α β u < 0 := by
  have hle := (P.deltaLyapV_le_of_mem_Ico hα hβ hu0.le hu1.le).1
  have hnot : ¬ (P.X (u 0) (u 1) = 0 ∧ P.Y (u 0) (u 1) = 0) :=
    mt (P.X_eq_zero_and_Y_eq_zero_iff_equilibrium u).mp hu
  have ht1 := mul_nonneg (mul_nonneg P.b_pos.le hu0.le)
    (psiFunc_nonneg (by simpa [rho1_def] using hα.1) hα.2 (P.X (u 0) (u 1)))
  have ht2 := mul_nonneg (mul_nonneg P.a_pos.le hu1.le)
    (psiFunc_nonneg (by simpa [rho2_def] using hβ.1) hβ.2 (P.Y (u 0) (u 1)))
  by_cases hX : P.X (u 0) (u 1) = 0
  · have hY : P.Y (u 0) (u 1) ≠ 0 := fun hY ↦ hnot ⟨hX, hY⟩
    have hpos := mul_pos (mul_pos P.a_pos hu1)
      (psiFunc_pos_of_ne_zero (by simpa [rho2_def] using hβ.1) hβ.2 hY)
    linarith
  · have hpos := mul_pos (mul_pos P.b_pos hu0)
      (psiFunc_pos_of_ne_zero (by simpa [rho1_def] using hα.1) hα.2 hX)
    linarith

/-- Non-positive Lyapunov difference inequality
$\Delta V_{\alpha,\beta}(x, y) \le -b x \Psi(\alpha, X, r) - a y \Psi(\beta, Y, s) \le 0$ for
$\alpha \in (\rho_1, 1)$, $\beta \in (\rho_2, 1)$, and non-negative states. -/
theorem lem_alphaLyap_le {α β : ℝ} (hα : α ∈ Set.Ioo P.rho1 1) (hβ : β ∈ Set.Ioo P.rho2 1)
    {u : Fin 2 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) :
    P.deltaLyapV α β u ≤
        -P.b * u 0 * psiFunc α (P.X (u 0) (u 1)) P.r -
          P.a * u 1 * psiFunc β (P.Y (u 0) (u 1)) P.s ∧
      -P.b * u 0 * psiFunc α (P.X (u 0) (u 1)) P.r -
          P.a * u 1 * psiFunc β (P.Y (u 0) (u 1)) P.s ≤ 0 :=
  P.deltaLyapV_le_of_mem_Ico ⟨hα.1.le, hα.2⟩ ⟨hβ.1.le, hβ.2⟩ hu0 hu1

/-- Strict negativity $\Delta V_{\alpha,\beta}(x, y) < 0$ for $\alpha \in (\rho_1, 1)$,
$\beta \in (\rho_2, 1)$, and strictly positive states $(x, y) \neq (p, q)$. -/
theorem lem_alphaLyap_neg {α β : ℝ} (hα : α ∈ Set.Ioo P.rho1 1) (hβ : β ∈ Set.Ioo P.rho2 1)
    {u : Fin 2 → ℝ} (hu0 : 0 < u 0) (hu1 : 0 < u 1) (hu : u ≠ P.equilibrium) :
    P.deltaLyapV α β u < 0 :=
  P.deltaLyapV_neg_of_mem_Ico ⟨hα.1.le, hα.2⟩ ⟨hβ.1.le, hβ.2⟩ hu0 hu1 hu

/-- Combined Lyapunov dissipation theorem for $\alpha \in (\rho_1, 1)$ and
$\beta \in (\rho_2, 1)$: non-positivity on $\mathbb{R}_+^2$ via $-\Psi$ and strict decrease on
$(0, \infty)^2 \setminus \{K\}$. -/
theorem lem_alphaLyap {α β : ℝ} (hα : α ∈ Set.Ioo P.rho1 1) (hβ : β ∈ Set.Ioo P.rho2 1) :
    (∀ u : Fin 2 → ℝ, 0 ≤ u 0 → 0 ≤ u 1 →
      P.deltaLyapV α β u ≤
          -P.b * u 0 * psiFunc α (P.X (u 0) (u 1)) P.r -
            P.a * u 1 * psiFunc β (P.Y (u 0) (u 1)) P.s ∧
        -P.b * u 0 * psiFunc α (P.X (u 0) (u 1)) P.r -
            P.a * u 1 * psiFunc β (P.Y (u 0) (u 1)) P.s ≤ 0) ∧
    (∀ u : Fin 2 → ℝ, 0 < u 0 → 0 < u 1 → u ≠ P.equilibrium → P.deltaLyapV α β u < 0) :=
  ⟨fun _ hu0 hu1 ↦ P.lem_alphaLyap_le hα hβ hu0 hu1,
    fun _ hu0 hu1 hu ↦ P.lem_alphaLyap_neg hα hβ hu0 hu1 hu⟩

end LyapunovFunction

section AuxiliaryBounds

variable (P : RickerParams)

/-- Scaled distance radius $\rho_0(\delta_0) = \delta_0 (1 - a b) / 2$. -/
noncomputable def rho0 (δ₀ : ℝ) : ℝ :=
  δ₀ * (1 - P.a * P.b) / 2

/-- Definitional equation for `RickerParams.rho0`. -/
theorem rho0_def (δ₀ : ℝ) : P.rho0 δ₀ = δ₀ * (1 - P.a * P.b) / 2 := by rfl

@[simp]
theorem rho0_zero : P.rho0 0 = 0 := by simp [rho0_def]

/-- Strict positivity $\rho_0(\delta_0) > 0$ for $\delta_0 > 0$. -/
theorem rho0_pos {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : 0 < P.rho0 δ₀ := by
  rw [rho0_def]; exact half_pos (mul_pos hδ₀ P.one_sub_ab_pos)

/-- Non-negativity $\rho_0(\delta_0) \ge 0$ for $\delta_0 \ge 0$. -/
theorem rho0_nonneg {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) : 0 ≤ P.rho0 δ₀ := by
  rw [rho0_def]; exact div_nonneg (mul_nonneg hδ₀ P.one_sub_ab_pos.le) (by norm_num)

/-- Coordinate bound $|x - p| \le (|X| + a |Y|)/(1 - a b)$. -/
theorem abs_sub_p_le_weighted (x y : ℝ) :
    |x - P.p| ≤ (|P.X x y| + P.a * |P.Y x y|) / (1 - P.a * P.b) := by
  rw [le_div_iff₀ P.one_sub_ab_pos, mul_comm]
  calc
    (1 - P.a * P.b) * |x - P.p| = |(1 - P.a * P.b) * (P.p - x)| := by
      rw [abs_mul, abs_of_pos P.one_sub_ab_pos, abs_sub_comm]
    _ = |P.X x y - P.a * P.Y x y| := by rw [P.X_sub_a_mul_Y]
    _ ≤ |P.X x y| + |P.a * P.Y x y| := abs_sub _ _
    _ = |P.X x y| + P.a * |P.Y x y| := by rw [abs_mul, abs_of_pos P.a_pos]

/-- Coordinate bound $|x - p| \le (|X| + |Y|)/(1 - a b)$. -/
theorem abs_sub_p_le (x y : ℝ) :
    |x - P.p| ≤ (|P.X x y| + |P.Y x y|) / (1 - P.a * P.b) := by
  refine le_trans (P.abs_sub_p_le_weighted x y) ?_
  rw [div_le_div_iff_of_pos_right P.one_sub_ab_pos]
  nlinarith [P.a_lt_one, abs_nonneg (P.Y x y)]

/-- Coordinate bound $|y - q| \le (|Y| + b |X|)/(1 - a b)$. -/
theorem abs_sub_q_le_weighted (x y : ℝ) :
    |y - P.q| ≤ (|P.Y x y| + P.b * |P.X x y|) / (1 - P.a * P.b) := by
  rw [le_div_iff₀ P.one_sub_ab_pos, mul_comm]
  calc
    (1 - P.a * P.b) * |y - P.q| = |(1 - P.a * P.b) * (P.q - y)| := by
      rw [abs_mul, abs_of_pos P.one_sub_ab_pos, abs_sub_comm]
    _ = |P.Y x y - P.b * P.X x y| := by rw [P.Y_sub_b_mul_X]
    _ ≤ |P.Y x y| + |P.b * P.X x y| := abs_sub _ _
    _ = |P.Y x y| + P.b * |P.X x y| := by rw [abs_mul, abs_of_pos P.b_pos]

/-- Coordinate bound $|y - q| \le (|X| + |Y|)/(1 - a b)$. -/
theorem abs_sub_q_le (x y : ℝ) :
    |y - P.q| ≤ (|P.X x y| + |P.Y x y|) / (1 - P.a * P.b) := by
  refine le_trans (P.abs_sub_q_le_weighted x y) ?_
  rw [div_le_div_iff_of_pos_right P.one_sub_ab_pos]
  nlinarith [P.b_lt_one, abs_nonneg (P.X x y)]

/-- Squared Euclidean bound $(1 - a b)^2 ((x - p)^2 + (y - q)^2) \le 4 (X^2 + Y^2)$. -/
theorem sq_sub_equilibrium_le_sq_XY (x y : ℝ) :
    (1 - P.a * P.b) ^ 2 * ((x - P.p) ^ 2 + (y - P.q) ^ 2) ≤
      4 * (P.X x y ^ 2 + P.Y x y ^ 2) := by
  have hx : (1 - P.a * P.b) * |x - P.p| ≤ |P.X x y| + |P.Y x y| := by
    have := P.abs_sub_p_le x y; rwa [le_div_iff₀ P.one_sub_ab_pos, mul_comm] at this
  have hy : (1 - P.a * P.b) * |y - P.q| ≤ |P.X x y| + |P.Y x y| := by
    have := P.abs_sub_q_le x y; rwa [le_div_iff₀ P.one_sub_ab_pos, mul_comm] at this
  have hx2 : ((1 - P.a * P.b) * |x - P.p|) ^ 2 ≤ (|P.X x y| + |P.Y x y|) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg P.one_sub_ab_pos.le (abs_nonneg _)) hx 2
  have hy2 : ((1 - P.a * P.b) * |y - P.q|) ^ 2 ≤ (|P.X x y| + |P.Y x y|) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg P.one_sub_ab_pos.le (abs_nonneg _)) hy 2
  rw [mul_pow, sq_abs] at hx2 hy2
  have hcs : (|P.X x y| + |P.Y x y|) ^ 2 ≤ 2 * (P.X x y ^ 2 + P.Y x y ^ 2) := by
    nlinarith [sq_nonneg (|P.X x y| - |P.Y x y|), sq_abs (P.X x y), sq_abs (P.Y x y)]
  linarith

private theorem norm_toLp_two_fin_two (v : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean lower bound on $(X, Y)$ when $|x - p|^2 + |y - q|^2 \ge \delta_0^2$ with
$\delta_0 > 0$: both $\|(X, Y)\|_2 \ge \rho_0$ and $\max\{|X|, |Y|\} \ge \rho_0 / 2$ hold. -/
theorem lem_XYxy_a {u : Fin 2 → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hu : δ₀ ^ 2 ≤ (u 0 - P.p) ^ 2 + (u 1 - P.q) ^ 2) :
    P.rho0 δ₀ ≤ ‖WithLp.toLp 2 ![P.X (u 0) (u 1), P.Y (u 0) (u 1)]‖ ∧
      P.rho0 δ₀ / 2 ≤ max |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)| := by
  have hsq : P.rho0 δ₀ ^ 2 ≤ P.X (u 0) (u 1) ^ 2 + P.Y (u 0) (u 1) ^ 2 := by
    have h1 := P.sq_sub_equilibrium_le_sq_XY (u 0) (u 1)
    have h2 := mul_le_mul_of_nonneg_left hu (sq_nonneg (1 - P.a * P.b))
    rw [rho0_def]; linarith
  have hnorm : P.rho0 δ₀ ≤ ‖WithLp.toLp 2 ![P.X (u 0) (u 1), P.Y (u 0) (u 1)]‖ := by
    rw [norm_toLp_two_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      P.rho0 δ₀ = Real.sqrt (P.rho0 δ₀ ^ 2) := (Real.sqrt_sq (P.rho0_pos hδ₀).le).symm
      _ ≤ Real.sqrt (P.X (u 0) (u 1) ^ 2 + P.Y (u 0) (u 1) ^ 2) := Real.sqrt_le_sqrt hsq
  refine ⟨hnorm, ?_⟩
  have hsum_sq : P.X (u 0) (u 1) ^ 2 + P.Y (u 0) (u 1) ^ 2 ≤
      (|P.X (u 0) (u 1)| + |P.Y (u 0) (u 1)|) ^ 2 := by
    nlinarith [sq_abs (P.X (u 0) (u 1)), sq_abs (P.Y (u 0) (u 1)),
      abs_nonneg (P.X (u 0) (u 1)), abs_nonneg (P.Y (u 0) (u 1))]
  have hsum_ge : P.rho0 δ₀ ≤ |P.X (u 0) (u 1)| + |P.Y (u 0) (u 1)| :=
    le_of_sq_le_sq (le_trans hsq hsum_sq) (by positivity)
  linarith [le_max_left |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)|,
    le_max_right |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)|]

/-- Euclidean-norm formulation of `lem_XYxy_a` using
`‖WithLp.toLp 2 (u - P.equilibrium)‖ ≥ δ₀`. -/
theorem lem_XYxy_a_euclidean {u : Fin 2 → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hu : δ₀ ≤ ‖WithLp.toLp 2 (u - P.equilibrium)‖) :
    P.rho0 δ₀ ≤ ‖WithLp.toLp 2 ![P.X (u 0) (u 1), P.Y (u 0) (u 1)]‖ ∧
      P.rho0 δ₀ / 2 ≤ max |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)| := by
  apply P.lem_XYxy_a hδ₀
  rw [norm_toLp_two_fin_two] at hu
  simpa using (Real.le_sqrt hδ₀.le (by positivity)).mp hu

/-- Uniform box bound $H_1 = \max\{r + e^{r-1} + a e^{s-1}, s + b e^{r-1} + e^{s-1}\}$ on
$|X|$ and $|Y|$ over $[0, e^{r-1}] \times [0, e^{s-1}]$. -/
noncomputable def boundH1 : ℝ :=
  max (P.r + Real.exp (P.r - 1) + P.a * Real.exp (P.s - 1))
    (P.s + P.b * Real.exp (P.r - 1) + Real.exp (P.s - 1))

/-- Definitional equation for `RickerParams.boundH1`. -/
theorem boundH1_def :
    P.boundH1 =
      max (P.r + Real.exp (P.r - 1) + P.a * Real.exp (P.s - 1))
        (P.s + P.b * Real.exp (P.r - 1) + Real.exp (P.s - 1)) := by rfl

/-- Strict positivity $H_1 > 0$. -/
theorem boundH1_pos : 0 < P.boundH1 := by
  rw [boundH1_def]
  have hr := P.r_pos; have ha := P.a_pos
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Explicit uniform bound $|X| \le H_1$ and $|Y| \le H_1$ on
$[0, e^{r-1}] \times [0, e^{s-1}]$. -/
theorem abs_XY_le_boundH1 {u : Fin 2 → ℝ}
    (hu0 : u 0 ∈ Set.Icc 0 (Real.exp (P.r - 1)))
    (hu1 : u 1 ∈ Set.Icc 0 (Real.exp (P.s - 1))) :
    |P.X (u 0) (u 1)| ≤ P.boundH1 ∧ |P.Y (u 0) (u 1)| ≤ P.boundH1 := by
  rcases hu0 with ⟨hu0_lo, hu0_hi⟩; rcases hu1 with ⟨hu1_lo, hu1_hi⟩
  have hX : |P.X (u 0) (u 1)| ≤ P.r + Real.exp (P.r - 1) + P.a * Real.exp (P.s - 1) := by
    rw [X_def, abs_le]
    exact ⟨by linarith [P.r_pos, mul_le_mul_of_nonneg_left hu1_hi P.a_pos.le],
      by linarith [mul_nonneg P.a_pos.le hu1_lo, Real.exp_pos (P.r - 1),
        mul_nonneg P.a_pos.le (Real.exp_pos (P.s - 1)).le]⟩
  have hY : |P.Y (u 0) (u 1)| ≤ P.s + P.b * Real.exp (P.r - 1) + Real.exp (P.s - 1) := by
    rw [Y_def, abs_le]
    exact ⟨by linarith [P.s_pos, mul_le_mul_of_nonneg_left hu0_hi P.b_pos.le],
      by linarith [mul_nonneg P.b_pos.le hu0_lo, Real.exp_pos (P.s - 1),
        mul_nonneg P.b_pos.le (Real.exp_pos (P.r - 1)).le]⟩
  rw [boundH1_def]
  exact ⟨le_trans hX (le_max_left _ _), le_trans hY (le_max_right _ _)⟩

/-- Existence of a uniform bound $H_1 > 0$ on $|X|$ and $|Y|$ over
$[0, e^{r-1}] \times [0, e^{s-1}]$. -/
theorem lem_XYxy_b :
    ∃ H₁ > 0, ∀ u : Fin 2 → ℝ,
      u 0 ∈ Set.Icc 0 (Real.exp (P.r - 1)) →
      u 1 ∈ Set.Icc 0 (Real.exp (P.s - 1)) →
      |P.X (u 0) (u 1)| ≤ H₁ ∧ |P.Y (u 0) (u 1)| ≤ H₁ :=
  ⟨P.boundH1, P.boundH1_pos, fun _ hu0 hu1 ↦ P.abs_XY_le_boundH1 hu0 hu1⟩

/-- Symmetric compact two-interval domain
$[-\max(H_1, \rho), -\rho] \cup [\rho, \max(H_1, \rho)]$ away from $0$. -/
def psiCompactSet (H₁ ρ : ℝ) : Set ℝ :=
  Set.Icc (-max H₁ ρ) (-ρ) ∪ Set.Icc ρ (max H₁ ρ)

/-- Definitional equation for `psiCompactSet`. -/
theorem psiCompactSet_def (H₁ ρ : ℝ) :
    psiCompactSet H₁ ρ = Set.Icc (-max H₁ ρ) (-ρ) ∪ Set.Icc ρ (max H₁ ρ) := by rfl

/-- Agreement with $[-H_1, -\rho] \cup [\rho, H_1]$ whenever $\rho \le H_1$. -/
theorem psiCompactSet_eq_of_le {H₁ ρ : ℝ} (h : ρ ≤ H₁) :
    psiCompactSet H₁ ρ = Set.Icc (-H₁) (-ρ) ∪ Set.Icc ρ H₁ := by
  rw [psiCompactSet_def, max_eq_left h]

/-- Compactness of `psiCompactSet H₁ ρ`. -/
theorem isCompact_psiCompactSet (H₁ ρ : ℝ) : IsCompact (psiCompactSet H₁ ρ) := by
  rw [psiCompactSet_def]; exact isCompact_Icc.union isCompact_Icc

/-- Membership of $\rho$ in `psiCompactSet H₁ ρ`. -/
theorem mem_psiCompactSet_right (H₁ ρ : ℝ) : ρ ∈ psiCompactSet H₁ ρ := by
  rw [psiCompactSet_def]; exact Or.inr ⟨le_rfl, le_max_right H₁ ρ⟩

/-- Membership of $-\rho$ in `psiCompactSet H₁ ρ`. -/
theorem mem_psiCompactSet_left (H₁ ρ : ℝ) : -ρ ∈ psiCompactSet H₁ ρ := by
  rw [psiCompactSet_def]; exact Or.inl ⟨neg_le_neg (le_max_right H₁ ρ), le_rfl⟩

/-- Non-vanishing of elements of `psiCompactSet H₁ ρ` for $\rho > 0$. -/
theorem ne_zero_of_mem_psiCompactSet {H₁ ρ u : ℝ} (hρ : 0 < ρ)
    (hu : u ∈ psiCompactSet H₁ ρ) : u ≠ 0 := by
  rw [psiCompactSet_def] at hu
  rcases hu with ⟨_, hu_hi⟩ | ⟨hu_lo, _⟩ <;> linarith

/-- First compact-set minimum
$\underline{\psi}_1(\rho) = \min\{\Psi(\alpha, u, r) : (\alpha, u) \in [\rho_1, \bar{\rho}_1]
\times ([-\max(H_1,\rho), -\rho] \cup [\rho, \max(H_1,\rho)])\}$. -/
noncomputable def underlinePsi1 (ρ_bar1 ρ : ℝ) : ℝ :=
  sInf ((fun q : ℝ × ℝ ↦ psiFunc q.1 q.2 P.r) ''
    (Set.Icc P.rho1 ρ_bar1 ×ˢ psiCompactSet P.boundH1 ρ))

/-- Definitional equation for `RickerParams.underlinePsi1`. -/
theorem underlinePsi1_def (ρ_bar1 ρ : ℝ) :
    P.underlinePsi1 ρ_bar1 ρ =
      sInf ((fun q : ℝ × ℝ ↦ psiFunc q.1 q.2 P.r) ''
        (Set.Icc P.rho1 ρ_bar1 ×ˢ psiCompactSet P.boundH1 ρ)) := by rfl

/-- Second compact-set minimum
$\underline{\psi}_2(\rho) = \min\{\Psi(\beta, u, s) : (\beta, u) \in [\rho_2, \bar{\rho}_2]
\times ([-\max(H_1,\rho), -\rho] \cup [\rho, \max(H_1,\rho)])\}$. -/
noncomputable def underlinePsi2 (ρ_bar2 ρ : ℝ) : ℝ :=
  sInf ((fun q : ℝ × ℝ ↦ psiFunc q.1 q.2 P.s) ''
    (Set.Icc P.rho2 ρ_bar2 ×ˢ psiCompactSet P.boundH1 ρ))

/-- Definitional equation for `RickerParams.underlinePsi2`. -/
theorem underlinePsi2_def (ρ_bar2 ρ : ℝ) :
    P.underlinePsi2 ρ_bar2 ρ =
      sInf ((fun q : ℝ × ℝ ↦ psiFunc q.1 q.2 P.s) ''
        (Set.Icc P.rho2 ρ_bar2 ×ˢ psiCompactSet P.boundH1 ρ)) := by rfl

/-- Combined uniform positive lower bound
$\underline{\psi}(\rho) = \min\{\underline{\psi}_1(\rho), \underline{\psi}_2(\rho)\}$. -/
noncomputable def underlinePsi (ρ_bar1 ρ_bar2 ρ : ℝ) : ℝ :=
  min (P.underlinePsi1 ρ_bar1 ρ) (P.underlinePsi2 ρ_bar2 ρ)

/-- Definitional equation for `RickerParams.underlinePsi`. -/
theorem underlinePsi_def (ρ_bar1 ρ_bar2 ρ : ℝ) :
    P.underlinePsi ρ_bar1 ρ_bar2 ρ =
      min (P.underlinePsi1 ρ_bar1 ρ) (P.underlinePsi2 ρ_bar2 ρ) := by rfl

private theorem sInf_psiFunc_pos_and_le {t ρ_lo ρ_bar H₁ ρ : ℝ}
    (hlo : (Real.exp (t - 2) - 1) / (1 + Real.exp (t - 2)) = ρ_lo)
    (hbar : ρ_bar ∈ Set.Ioo ρ_lo 1) (hρ : 0 < ρ) :
    0 < sInf ((fun q : ℝ × ℝ ↦ psiFunc q.1 q.2 t) ''
        (Set.Icc ρ_lo ρ_bar ×ˢ psiCompactSet H₁ ρ)) ∧
      ∀ ς ∈ Set.Icc ρ_lo ρ_bar, ∀ u : ℝ, ρ ≤ |u| →
        sInf ((fun q : ℝ × ℝ ↦ psiFunc q.1 q.2 t) ''
          (Set.Icc ρ_lo ρ_bar ×ˢ psiCompactSet H₁ ρ)) ≤ psiFunc ς u t := by
  set K := Set.Icc ρ_lo ρ_bar ×ˢ psiCompactSet H₁ ρ
  set S := (fun q : ℝ × ℝ ↦ psiFunc q.1 q.2 t) '' K
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_psiCompactSet H₁ ρ)
  have hK_ne : K.Nonempty := ⟨(ρ_lo, ρ), ⟨le_rfl, hbar.1.le⟩, mem_psiCompactSet_right H₁ ρ⟩
  have hcont : Continuous fun q : ℝ × ℝ ↦ psiFunc q.1 q.2 t :=
    continuous_psiFunc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hS_comp : IsCompact S := hK_comp.image hcont
  rcases hS_comp.sInf_mem (hK_ne.image _) with ⟨⟨ς₀, u₀⟩, ⟨hς₀, hu₀⟩, hval⟩
  have hpos : 0 < sInf S := by
    rw [← hval]
    exact psiFunc_pos_of_ne_zero (by simpa [hlo] using hς₀.1) (lt_of_le_of_lt hς₀.2 hbar.2)
      (ne_zero_of_mem_psiCompactSet hρ hu₀)
  refine ⟨hpos, fun ς hς u hu ↦ ?_⟩
  have hbdd : BddBelow S := hS_comp.bddBelow
  have hle_pos : sInf S ≤ psiFunc ς ρ t :=
    csInf_le hbdd ⟨(ς, ρ), ⟨hς, mem_psiCompactSet_right H₁ ρ⟩, rfl⟩
  have hle_neg : sInf S ≤ psiFunc ς (-ρ) t :=
    csInf_le hbdd ⟨(ς, -ρ), ⟨hς, mem_psiCompactSet_left H₁ ρ⟩, rfl⟩
  exact le_trans (le_min hle_pos hle_neg)
    (min_psiFunc_le_of_abs_ge (by simpa [hlo] using hς.1) (lt_of_le_of_lt hς.2 hbar.2) hρ.le hu)

/-- Strict positivity $\underline{\psi}_1(\rho) > 0$ for $\bar{\rho}_1 \in (\rho_1, 1)$ and
$\rho > 0$. -/
theorem underlinePsi1_pos {ρ_bar1 ρ : ℝ} (hρ1 : ρ_bar1 ∈ Set.Ioo P.rho1 1) (hρ : 0 < ρ) :
    0 < P.underlinePsi1 ρ_bar1 ρ := by
  rw [underlinePsi1_def]; exact (sInf_psiFunc_pos_and_le P.rho1_def.symm hρ1 hρ).1

/-- Strict positivity $\underline{\psi}_2(\rho) > 0$ for $\bar{\rho}_2 \in (\rho_2, 1)$ and
$\rho > 0$. -/
theorem underlinePsi2_pos {ρ_bar2 ρ : ℝ} (hρ2 : ρ_bar2 ∈ Set.Ioo P.rho2 1) (hρ : 0 < ρ) :
    0 < P.underlinePsi2 ρ_bar2 ρ := by
  rw [underlinePsi2_def]; exact (sInf_psiFunc_pos_and_le P.rho2_def.symm hρ2 hρ).1

/-- Strict positivity $\underline{\psi}(\rho) > 0$ for $\bar{\rho}_1 \in (\rho_1, 1)$,
$\bar{\rho}_2 \in (\rho_2, 1)$, and $\rho > 0$. -/
theorem underlinePsi_pos {ρ_bar1 ρ_bar2 ρ : ℝ}
    (hρ1 : ρ_bar1 ∈ Set.Ioo P.rho1 1) (hρ2 : ρ_bar2 ∈ Set.Ioo P.rho2 1) (hρ : 0 < ρ) :
    0 < P.underlinePsi ρ_bar1 ρ_bar2 ρ :=
  lt_min (P.underlinePsi1_pos hρ1 hρ) (P.underlinePsi2_pos hρ2 hρ)

/-- Uniform lower bound $\Psi(\alpha, u, r) \ge \underline{\psi}(\rho)$ for
$\alpha \in [\rho_1, \bar{\rho}_1]$ and $|u| \ge \rho > 0$. -/
theorem underlinePsi_le_psiFunc_r {ρ_bar1 ρ_bar2 α ρ u : ℝ}
    (hρ1 : ρ_bar1 ∈ Set.Ioo P.rho1 1) (hα : α ∈ Set.Icc P.rho1 ρ_bar1)
    (hρ : 0 < ρ) (hu : ρ ≤ |u|) :
    P.underlinePsi ρ_bar1 ρ_bar2 ρ ≤ psiFunc α u P.r := by
  rw [underlinePsi_def, underlinePsi1_def]
  exact le_trans (min_le_left _ _) ((sInf_psiFunc_pos_and_le P.rho1_def.symm hρ1 hρ).2 α hα u hu)

/-- Uniform lower bound $\Psi(\beta, u, s) \ge \underline{\psi}(\rho)$ for
$\beta \in [\rho_2, \bar{\rho}_2]$ and $|u| \ge \rho > 0$. -/
theorem underlinePsi_le_psiFunc_s {ρ_bar1 ρ_bar2 β ρ u : ℝ}
    (hρ2 : ρ_bar2 ∈ Set.Ioo P.rho2 1) (hβ : β ∈ Set.Icc P.rho2 ρ_bar2)
    (hρ : 0 < ρ) (hu : ρ ≤ |u|) :
    P.underlinePsi ρ_bar1 ρ_bar2 ρ ≤ psiFunc β u P.s := by
  rw [underlinePsi_def, underlinePsi2_def]
  exact le_trans (min_le_right _ _) ((sInf_psiFunc_pos_and_le P.rho2_def.symm hρ2 hρ).2 β hβ u hu)

/-- Existence of a positive lower-bounding function $\underline{\psi} : (0, \infty) \to
(0, \infty)$ such that $\Psi(\alpha, u, r) \ge \underline{\psi}(\rho)$ and
$\Psi(\beta, u, s) \ge \underline{\psi}(\rho)$ whenever $\alpha \in [\rho_1, \bar{\rho}_1]$,
$\beta \in [\rho_2, \bar{\rho}_2]$, $\rho > 0$, and $|u| \ge \rho$. -/
theorem lem_XYxy_c {ρ_bar1 ρ_bar2 : ℝ}
    (hρ1 : ρ_bar1 ∈ Set.Ioo P.rho1 1) (hρ2 : ρ_bar2 ∈ Set.Ioo P.rho2 1) :
    ∃ ψ : ℝ → ℝ, (∀ ρ > 0, 0 < ψ ρ) ∧
      ∀ α ∈ Set.Icc P.rho1 ρ_bar1, ∀ β ∈ Set.Icc P.rho2 ρ_bar2,
        ∀ ρ > 0, ∀ u : ℝ, ρ ≤ |u| →
          ψ ρ ≤ psiFunc α u P.r ∧ ψ ρ ≤ psiFunc β u P.s :=
  ⟨P.underlinePsi ρ_bar1 ρ_bar2,
    fun _ hρ ↦ P.underlinePsi_pos hρ1 hρ2 hρ,
    fun _ hα _ hβ _ hρ _ hu ↦
      ⟨P.underlinePsi_le_psiFunc_r hρ1 hα hρ hu,
        P.underlinePsi_le_psiFunc_s hρ2 hβ hρ hu⟩⟩

private theorem norm_fin_two_eq_max (v : Fin 2 → ℝ) : ‖v‖ = max |v 0| |v 1| := by
  rw [Pi.norm_def]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sup_insert, Finset.sup_singleton]; rfl

/-- Sharpened maximum-norm ($\ell^\infty$) version of `lem_XYxy_a`: if
$\max\{|x - p|, |y - q|\} \ge \delta_0$, then $\max\{|X|, |Y|\} \ge \rho_0(\delta_0)$ without
the factor of $1/2$. -/
theorem rem_anynorm_linfty {u : Fin 2 → ℝ} {δ₀ : ℝ}
    (hu : δ₀ ≤ ‖u - P.equilibrium‖) :
    P.rho0 δ₀ ≤ ‖(![P.X (u 0) (u 1), P.Y (u 0) (u 1)] : Fin 2 → ℝ)‖ ∧
      P.rho0 δ₀ ≤ max |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)| := by
  have hsum_le : |P.X (u 0) (u 1)| + |P.Y (u 0) (u 1)| ≤
      2 * max |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)| := by
    linarith [le_max_left |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)|,
      le_max_right |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)|]
  have hx := le_trans (P.abs_sub_p_le (u 0) (u 1))
    ((div_le_div_iff_of_pos_right P.one_sub_ab_pos).mpr hsum_le)
  have hy := le_trans (P.abs_sub_q_le (u 0) (u 1))
    ((div_le_div_iff_of_pos_right P.one_sub_ab_pos).mpr hsum_le)
  rw [norm_fin_two_eq_max] at hu
  simp only [Pi.sub_apply, P.equilibrium_zero, P.equilibrium_one] at hu
  have hmax_u := le_trans hu (max_le hx hy)
  rw [le_div_iff₀ P.one_sub_ab_pos] at hmax_u
  have hres : P.rho0 δ₀ ≤ max |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)| := by
    rw [rho0_def]; linarith
  exact ⟨by simpa [norm_fin_two_eq_max] using hres, hres⟩

/-- $\ell^1$-norm version of `lem_XYxy_a`: if $|x - p| + |y - q| \ge \delta_0$, then
$|X| + |Y| \ge \rho_0(\delta_0)$ and $\max\{|X|, |Y|\} \ge \rho_0(\delta_0) / 2$. -/
theorem rem_anynorm_l1 {u : Fin 2 → ℝ} {δ₀ : ℝ}
    (hu : δ₀ ≤ ‖WithLp.toLp 1 (u - P.equilibrium)‖) :
    P.rho0 δ₀ ≤ ‖WithLp.toLp 1 ![P.X (u 0) (u 1), P.Y (u 0) (u 1)]‖ ∧
      P.rho0 δ₀ / 2 ≤ max |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)| := by
  have hl1 : ∀ v : Fin 2 → ℝ, ‖WithLp.toLp 1 v‖ = |v 0| + |v 1| := fun v ↦ by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  rw [hl1] at hu
  simp only [Pi.sub_apply, P.equilibrium_zero, P.equilibrium_one] at hu
  have hsum : |u 0 - P.p| + |u 1 - P.q| ≤
      2 * (|P.X (u 0) (u 1)| + |P.Y (u 0) (u 1)|) / (1 - P.a * P.b) := by
    have hx := P.abs_sub_p_le (u 0) (u 1)
    have hy := P.abs_sub_q_le (u 0) (u 1)
    have hdiv : 2 * (|P.X (u 0) (u 1)| + |P.Y (u 0) (u 1)|) / (1 - P.a * P.b) =
        (|P.X (u 0) (u 1)| + |P.Y (u 0) (u 1)|) / (1 - P.a * P.b) +
          (|P.X (u 0) (u 1)| + |P.Y (u 0) (u 1)|) / (1 - P.a * P.b) := by ring
    linarith
  have hbound := le_trans hu hsum
  rw [le_div_iff₀ P.one_sub_ab_pos] at hbound
  have hXY : P.rho0 δ₀ ≤ |P.X (u 0) (u 1)| + |P.Y (u 0) (u 1)| := by rw [rho0_def]; linarith
  refine ⟨by rw [hl1]; simpa using hXY, ?_⟩
  linarith [le_max_left |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)|,
    le_max_right |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)|]

/-- General norm-equivalence version of `lem_XYxy_a` for any norm on $\mathbb{R}^2$ (represented
via a linear isomorphism `e : (Fin 2 → ℝ) ≃ₗ[ℝ] E` onto a normed space `E`). -/
theorem rem_anynorm_general {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) :
    ∃ c > 0, ∀ δ₀ > 0, ∀ u : Fin 2 → ℝ, δ₀ ≤ ‖e (u - P.equilibrium)‖ →
      c * δ₀ ≤ ‖e ![P.X (u 0) (u 1), P.Y (u 0) (u 1)]‖ ∧
        c * δ₀ / 2 ≤ max |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)| := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w ↦ ![(w 0 - P.a * w 1) / (1 - P.a * P.b),
        (w 1 - P.b * w 0) / (1 - P.a * P.b)]
      map_add' := fun w₁ w₂ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r w ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hL_XY : ∀ u : Fin 2 → ℝ,
      L ![P.X (u 0) (u 1), P.Y (u 0) (u 1)] = P.equilibrium - u := fun u ↦ by
    ext i; fin_cases i
    · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.sub_apply, P.X_sub_a_mul_Y]
      exact mul_div_cancel_left₀ (P.p - u 0) P.one_sub_ab_ne_zero
    · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.sub_apply, P.Y_sub_b_mul_X]
      exact mul_div_cancel_left₀ (P.q - u 1) P.one_sub_ab_ne_zero
  have : FiniteDimensional ℝ E := LinearEquiv.finiteDimensional e
  let T₁ : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (e.toLinearMap.comp (L.comp e.symm.toLinearMap))
  let T₂ : (Fin 2 → ℝ) →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (e.toLinearMap.comp L)
  set M := max 1 (max ‖T₁‖ ‖T₂‖)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨1 / M, div_pos one_pos hM_pos, fun δ₀ hδ₀ u hu ↦ ?_⟩
  set w : Fin 2 → ℝ := ![P.X (u 0) (u 1), P.Y (u 0) (u 1)]
  have hT₁_app : T₁ (e w) = e (P.equilibrium - u) := by
    change e (L (e.symm (e w))) = e (P.equilibrium - u); rw [e.symm_apply_apply, hL_XY]
  have hT₂_app : T₂ w = e (P.equilibrium - u) := by
    change e (L w) = e (P.equilibrium - u); rw [hL_XY]
  have hnorm_sub : ‖e (u - P.equilibrium)‖ = ‖e (P.equilibrium - u)‖ := by
    rw [← neg_sub, map_neg, norm_neg]
  have h1 : δ₀ ≤ M * ‖e w‖ := by
    calc
      δ₀ ≤ ‖e (u - P.equilibrium)‖ := hu
      _ = ‖T₁ (e w)‖ := by rw [hnorm_sub, hT₁_app]
      _ ≤ ‖T₁‖ * ‖e w‖ := T₁.le_opNorm (e w)
      _ ≤ M * ‖e w‖ := mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_right _ _)) (norm_nonneg _)
  have h2 : 1 / M * δ₀ ≤ ‖e w‖ := by
    rwa [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM_pos, mul_comm]
  have h3 : δ₀ ≤ M * ‖w‖ := by
    calc
      δ₀ ≤ ‖e (u - P.equilibrium)‖ := hu
      _ = ‖T₂ w‖ := by rw [hnorm_sub, hT₂_app]
      _ ≤ ‖T₂‖ * ‖w‖ := T₂.le_opNorm w
      _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_max_right _ _)) (norm_nonneg _)
  have h4 : 1 / M * δ₀ ≤ ‖w‖ := by
    rwa [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM_pos, mul_comm]
  have h4_pos : 0 < 1 / M * δ₀ := mul_pos (div_pos one_pos hM_pos) hδ₀
  have hmax : ‖w‖ = max |P.X (u 0) (u 1)| |P.Y (u 0) (u 1)| := by simp [w, norm_fin_two_eq_max]
  exact ⟨h2, by linarith⟩

end AuxiliaryBounds

end RickerParams

end Papers.arxiv_2512_10919
