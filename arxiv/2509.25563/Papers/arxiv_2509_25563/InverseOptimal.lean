module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Velimir Todorovski, Miroslav
   Krstić, "Inverse Optimal Feedback and Gain Margins for Unicycle Stabilization",
   arXiv:2509.25563, https://arxiv.org/abs/2509.25563v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25563.PolarUnicycle
public import Papers.arxiv_2509_25563.LegendreFenchel
public import Mathlib.Basic.Real.Sign

/-!
# Inverse Optimal Feedback Laws, HJB Dissipation, and Horizon Optimality (Section III-B)

This module formalizes the inverse optimal and stabilizing feedback laws, continuity, positive
definiteness, Hamilton–Jacobi–Bellman (HJB) dissipation characterization, and finite- and
infinite-horizon cost optimality from Section III-B (`\label{thrm:IOC}`, Eqs. `(6)`–`(10)`) of Kim,
Todorovski, and Krstić (*Inverse Optimal Feedback and Gain Margins for Unicycle Stabilization*,
`arXiv:2509.25563v1`) under standard Lean axioms (see `InverseOptimalStability.lean` for strict
Lyapunov decay and Global Asymptotic Stability, and `InverseOptimalExamples.lean` for Section
III-A, Section IV Examples 1–4, and Section V Infinite Gain Margin & Actuator Saturation):

- **Inverse optimal & stabilizing feedback laws (Eqs. `(6)`–`(10)`)**:
  `iocOptForwardVel`, `iocOptSteerRate`, `iocOptScaledVel` (`v^*`, `ω^*`, `v^*/ρ`),
  `iocStabForwardVel`, `iocStabSteerRate`, `iocStabScaledVel` (`v`, `ω`, `v/ρ`), state cost
  `iocStateCost`, and running costs `iocRunningCost` / `iocPolarRunningCost`.
- **Continuity & positive definiteness**: continuity in $(\nu_1, \nu_2) \in \mathbb{R}^2$ and on
  $\{\Xi \in \text{PolarState} \mid 0 \le \rho(\Xi)\}$, positive definiteness $l(\Xi) = 0 \iff \Xi =
  0$,
  and meaningful running cost properties (i)–(ii).
- **HJB dissipation & cost optimality**: `ioc_hjb_ineq`, `ioc_hjb_eq_iff`,
  `ioc_polar_hjb_ineq`, `ioc_polar_hjb_eq_iff`, `theorem1_finite_horizon_optimality`,
  `theorem1_opt_finite_horizon_cost`, and `theorem1_infinite_horizon_optimality`.
-/

@[expose] public section

namespace Papers.arxiv_2509_25563

open MeasureTheory Set Filter Topology

/-! ### Auxiliary Sign Identities -/

private theorem abs_mul_sign (x : ℝ) : |x| * Real.sign x = x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; ring
  · simp
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; ring

private theorem mul_sign_self (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

private theorem abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-! ### Section III-B: Inverse Optimal & Stabilizing Feedback Laws and Costs -/

/-- Desingularized inverse optimal forward velocity $u_1^*(\Xi) = v^*(\Xi) / \rho(\Xi) =
-\varepsilon_1(\Xi) (\eta_1')^{-1}(\varepsilon_1(\Xi) |L_{\bar{g}_1}V(\Xi)|)
\mathrm{sgn}(L_{\bar{g}_1}V(\Xi))$ from Eq. `(9a)`. -/
noncomputable def iocOptScaledVel (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ)
    (Ξ : PolarState) : ℝ :=
  -ε₁ Ξ * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) * Real.sign (lieDerivBarG1 Ξ)

/-- Inverse optimal forward velocity $v^*(\Xi) = \rho(\Xi) u_1^*(\Xi)$ from Eq. `(9a)`. -/
noncomputable def iocOptForwardVel (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ)
    (Ξ : PolarState) : ℝ :=
  rho Ξ * iocOptScaledVel a₁ η₁' ε₁ Ξ

/-- Inverse optimal steering rate $\omega^*(\Xi) =
-\varepsilon_2(\Xi) (\eta_2')^{-1}(\varepsilon_2(\Xi) |L_{g_2}V(\Xi)|)
\mathrm{sgn}(L_{g_2}V(\Xi))$ from Eq. `(9b)`. -/
noncomputable def iocOptSteerRate (a₂ : EReal) (η₂' : ℝ → ℝ) (ε₂ : PolarState → ℝ)
    (Ξ : PolarState) : ℝ :=
  -ε₂ Ξ * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) * Real.sign (lieDerivG2 Ξ)

/-- Desingularized stabilizing forward velocity $u_1(\Xi) = v(\Xi) / \rho(\Xi) =
-\varepsilon_1(\Xi) \frac{\ell\eta_1(\varepsilon_1(\Xi) |L_{\bar{g}_1}V(\Xi)|)}
{\varepsilon_1(\Xi) |L_{\bar{g}_1}V(\Xi)|} \mathrm{sgn}(L_{\bar{g}_1}V(\Xi))$
from Eq. `(10a)`. -/
noncomputable def iocStabScaledVel (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ)
    (Ξ : PolarState) : ℝ :=
  -ε₁ Ξ * legendreQuot a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) * Real.sign (lieDerivBarG1 Ξ)

/-- Stabilizing forward velocity $v(\Xi) = \rho(\Xi) u_1(\Xi)$ from Eq. `(10a)`. -/
noncomputable def iocStabForwardVel (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ)
    (Ξ : PolarState) : ℝ :=
  rho Ξ * iocStabScaledVel a₁ η₁' ε₁ Ξ

/-- Stabilizing steering rate $\omega(\Xi) =
-\varepsilon_2(\Xi) \frac{\ell\eta_2(\varepsilon_2(\Xi) |L_{g_2}V(\Xi)|)}
{\varepsilon_2(\Xi) |L_{g_2}V(\Xi)|} \mathrm{sgn}(L_{g_2}V(\Xi))$
from Eq. `(10b)`. -/
noncomputable def iocStabSteerRate (a₂ : EReal) (η₂' : ℝ → ℝ) (ε₂ : PolarState → ℝ)
    (Ξ : PolarState) : ℝ :=
  -ε₂ Ξ * legendreQuot a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) * Real.sign (lieDerivG2 Ξ)

/-- State penalty $l(\Xi) = \ell\eta_1(\varepsilon_1(\Xi)|L_{\bar{g}_1}V(\Xi)|) +
\ell\eta_2(\varepsilon_2(\Xi)|L_{g_2}V(\Xi)|)$ from Eq. `(8)`. -/
noncomputable def iocStateCost (a₁ a₂ : EReal) (η₁' η₂' : ℝ → ℝ) (ε₁ ε₂ : PolarState → ℝ)
    (Ξ : PolarState) : ℝ :=
  legendreTransform a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) +
    legendreTransform a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|)

/-- Desingularized running cost $l(\Xi) + \eta_1(|u_1|/\varepsilon_1(\Xi)) +
\eta_2(|u_2|/\varepsilon_2(\Xi))$ in terms of $(u_1, u_2) = (v/\rho, \omega)$. -/
noncomputable def iocRunningCost (a₁ a₂ : EReal) (η₁ η₁' η₂ η₂' : ℝ → ℝ)
    (ε₁ ε₂ : PolarState → ℝ) (Ξ : PolarState) (u₁ u₂ : ℝ) : ℝ :=
  iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂ Ξ + η₁ (|u₁| / ε₁ Ξ) + η₂ (|u₂| / ε₂ Ξ)

/-- Polar running cost $l(\Xi) + \eta_1(|v|/(\varepsilon_1(\Xi)\rho(\Xi))) +
\eta_2(|\omega|/\varepsilon_2(\Xi))$ from Eq. `(7)`. -/
noncomputable def iocPolarRunningCost (a₁ a₂ : EReal) (η₁ η₁' η₂ η₂' : ℝ → ℝ)
    (ε₁ ε₂ : PolarState → ℝ) (Ξ : PolarState) (v ω : ℝ) : ℝ :=
  iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂ Ξ + η₁ (|v| / (ε₁ Ξ * rho Ξ)) + η₂ (|ω| / ε₂ Ξ)

theorem iocOptScaledVel_def (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ) (Ξ : PolarState) :
    iocOptScaledVel a₁ η₁' ε₁ Ξ =
      -ε₁ Ξ * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) * Real.sign (lieDerivBarG1 Ξ) := rfl

theorem iocOptForwardVel_def (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ) (Ξ : PolarState) :
    iocOptForwardVel a₁ η₁' ε₁ Ξ = rho Ξ * iocOptScaledVel a₁ η₁' ε₁ Ξ := rfl

theorem iocOptForwardVel_eq (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ) (Ξ : PolarState) :
    iocOptForwardVel a₁ η₁' ε₁ Ξ =
      -rho Ξ * ε₁ Ξ * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) *
        Real.sign (lieDerivBarG1 Ξ) := by
  rw [iocOptForwardVel_def, iocOptScaledVel_def]; ring

theorem iocOptSteerRate_def (a₂ : EReal) (η₂' : ℝ → ℝ) (ε₂ : PolarState → ℝ) (Ξ : PolarState) :
    iocOptSteerRate a₂ η₂' ε₂ Ξ =
      -ε₂ Ξ * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) * Real.sign (lieDerivG2 Ξ) := rfl

theorem iocStabScaledVel_def (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ) (Ξ : PolarState) :
    iocStabScaledVel a₁ η₁' ε₁ Ξ =
      -ε₁ Ξ * legendreQuot a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) * Real.sign (lieDerivBarG1 Ξ) := rfl

theorem iocStabForwardVel_def (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ) (Ξ : PolarState) :
    iocStabForwardVel a₁ η₁' ε₁ Ξ = rho Ξ * iocStabScaledVel a₁ η₁' ε₁ Ξ := rfl

theorem iocStabSteerRate_def (a₂ : EReal) (η₂' : ℝ → ℝ) (ε₂ : PolarState → ℝ) (Ξ : PolarState) :
    iocStabSteerRate a₂ η₂' ε₂ Ξ =
      -ε₂ Ξ * legendreQuot a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) * Real.sign (lieDerivG2 Ξ) := rfl

theorem iocStateCost_def (a₁ a₂ : EReal) (η₁' η₂' : ℝ → ℝ) (ε₁ ε₂ : PolarState → ℝ)
    (Ξ : PolarState) :
    iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂ Ξ =
      legendreTransform a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) +
        legendreTransform a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) := rfl

theorem iocRunningCost_def (a₁ a₂ : EReal) (η₁ η₁' η₂ η₂' : ℝ → ℝ) (ε₁ ε₂ : PolarState → ℝ)
    (Ξ : PolarState) (u₁ u₂ : ℝ) :
    iocRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ Ξ u₁ u₂ =
      iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂ Ξ + η₁ (|u₁| / ε₁ Ξ) + η₂ (|u₂| / ε₂ Ξ) := rfl

theorem iocPolarRunningCost_def (a₁ a₂ : EReal) (η₁ η₁' η₂ η₂' : ℝ → ℝ) (ε₁ ε₂ : PolarState → ℝ)
    (Ξ : PolarState) (v ω : ℝ) :
    iocPolarRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ Ξ v ω =
      iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂ Ξ + η₁ (|v| / (ε₁ Ξ * rho Ξ)) + η₂ (|ω| / ε₂ Ξ) := rfl

@[simp]
theorem iocOptScaledVel_zero (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ) :
    iocOptScaledVel a₁ η₁' ε₁ 0 = 0 := by simp [iocOptScaledVel]

@[simp]
theorem iocOptForwardVel_zero (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ) :
    iocOptForwardVel a₁ η₁' ε₁ 0 = 0 := by simp [iocOptForwardVel]

@[simp]
theorem iocOptSteerRate_zero (a₂ : EReal) (η₂' : ℝ → ℝ) (ε₂ : PolarState → ℝ) :
    iocOptSteerRate a₂ η₂' ε₂ 0 = 0 := by simp [iocOptSteerRate]

@[simp]
theorem iocStabScaledVel_zero (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ) :
    iocStabScaledVel a₁ η₁' ε₁ 0 = 0 := by simp [iocStabScaledVel]

@[simp]
theorem iocStabForwardVel_zero (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ) :
    iocStabForwardVel a₁ η₁' ε₁ 0 = 0 := by simp [iocStabForwardVel]

@[simp]
theorem iocStabSteerRate_zero (a₂ : EReal) (η₂' : ℝ → ℝ) (ε₂ : PolarState → ℝ) :
    iocStabSteerRate a₂ η₂' ε₂ 0 = 0 := by simp [iocStabSteerRate]

@[simp]
theorem iocStateCost_zero (a₁ a₂ : EReal) (η₁' η₂' : ℝ → ℝ) (ε₁ ε₂ : PolarState → ℝ) :
    iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂ 0 = 0 := by simp [iocStateCost]

theorem iocOptForwardVel_div_rho (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ)
    {Ξ : PolarState} (hρ : rho Ξ ≠ 0) :
    iocOptForwardVel a₁ η₁' ε₁ Ξ / rho Ξ = iocOptScaledVel a₁ η₁' ε₁ Ξ :=
  mul_div_cancel_left₀ _ hρ

theorem iocStabForwardVel_div_rho (a₁ : EReal) (η₁' : ℝ → ℝ) (ε₁ : PolarState → ℝ)
    {Ξ : PolarState} (hρ : rho Ξ ≠ 0) :
    iocStabForwardVel a₁ η₁' ε₁ Ξ / rho Ξ = iocStabScaledVel a₁ η₁' ε₁ Ξ :=
  mul_div_cancel_left₀ _ hρ

theorem iocPolarRunningCost_eq_iocRunningCost (a₁ a₂ : EReal) (η₁ η₁' η₂ η₂' : ℝ → ℝ)
    (ε₁ ε₂ : PolarState → ℝ) {Ξ : PolarState} (hρ : 0 < rho Ξ) (v ω : ℝ) :
    iocPolarRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ Ξ v ω =
      iocRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ Ξ (v / rho Ξ) ω := by
  rw [iocPolarRunningCost_def, iocRunningCost_def, abs_div, abs_of_pos hρ, div_div, mul_comm]

/-! ### Continuity of Feedback Laws -/

/-- If $f : \mathbb{R} \to \mathbb{R}$ is continuous with $f(0) = 0$, then
$x \mapsto f(|x|) \mathrm{sgn}(x)$ is globally continuous on $\mathbb{R}$. -/
theorem continuous_comp_abs_mul_sign {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    Continuous (fun x ↦ f |x| * Real.sign x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hev : (fun y ↦ f |y| * Real.sign y) =ᶠ[nhds x] fun y ↦ -f (-y) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy ↦ by
        rw [abs_of_neg hy, Real.sign_of_neg hy]; ring
    exact (hf.comp continuous_neg).neg.continuousAt.congr hev.symm
  · rw [ContinuousAt, abs_zero, hf0, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun y : ℝ ↦ ‖f |y|‖) (nhds 0) (nhds 0) := by
      have hc := (hf.comp continuous_abs).norm.continuousAt (x := 0)
      rwa [ContinuousAt, Function.comp_apply, abs_zero, hf0, norm_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ norm_nonneg _) fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sign_le_one y)
  · have hev : (fun y ↦ f |y| * Real.sign y) =ᶠ[nhds x] fun y ↦ f y :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ by
        rw [abs_of_pos hy, Real.sign_of_pos hy, mul_one]
    exact hf.continuousAt.congr hev.symm

private theorem continuous_prod_mul_abs_mul_sign {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) :
    Continuous fun p : ℝ × ℝ ↦ g (p.1 * |p.2|) * Real.sign p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases lt_trichotomy p.2 0 with hlt | hp2 | hgt
  · have hev : (fun q : ℝ × ℝ ↦ g (q.1 * |q.2|) * Real.sign q.2) =ᶠ[nhds p]
        fun q ↦ -g (q.1 * (-q.2)) :=
      Filter.eventuallyEq_of_mem ((continuous_snd.isOpen_preimage _ isOpen_Iio).mem_nhds hlt)
        fun q hq ↦ by rw [abs_of_neg hq, Real.sign_of_neg hq]; ring
    exact (hg.comp (continuous_fst.mul continuous_snd.neg)).neg.continuousAt.congr hev.symm
  · rw [ContinuousAt, hp2, abs_zero, mul_zero, hg0, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun q : ℝ × ℝ ↦ ‖g (q.1 * |q.2|)‖) (nhds p) (nhds 0) := by
      have hca : ContinuousAt (fun q : ℝ × ℝ ↦ ‖g (q.1 * |q.2|)‖) p :=
        (hg.comp (continuous_fst.mul continuous_snd.abs)).norm.continuousAt
      have hv : ‖g (p.1 * |p.2|)‖ = 0 := by rw [hp2, abs_zero, mul_zero, hg0, norm_zero]
      rwa [ContinuousAt, hv] at hca
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ norm_nonneg _) fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sign_le_one q.2)
  · have hev : (fun q : ℝ × ℝ ↦ g (q.1 * |q.2|) * Real.sign q.2) =ᶠ[nhds p]
        fun q ↦ g (q.1 * q.2) :=
      Filter.eventuallyEq_of_mem ((continuous_snd.isOpen_preimage _ isOpen_Ioi).mem_nhds hgt)
        fun q hq ↦ by rw [abs_of_pos hq, Real.sign_of_pos hq, mul_one]
    exact (hg.comp (continuous_fst.mul continuous_snd)).continuousAt.congr hev.symm

/-- **Theorem 1 (Continuity in $(\nu_1, \nu_2)$)**: for fixed $\rho, \varepsilon_1, \varepsilon_2$,
the optimal feedback `(v^*, ω^*)` is continuous in $(\nu_1, \nu_2) \in \mathbb{R}^2$. -/
theorem continuous_iocOpt_in_lieDeriv {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    (ρ ε₁ ε₂ : ℝ) :
    Continuous fun p : ℝ × ℝ ↦
      (-ρ * ε₁ * derivInv a₁ η₁' (ε₁ * |p.1|) * Real.sign p.1,
       -ε₂ * derivInv a₂ η₂' (ε₂ * |p.2|) * Real.sign p.2) := by
  have hc1 := continuous_comp_abs_mul_sign
    ((continuous_derivInv h₁).comp ((continuous_const (y := ε₁)).mul continuous_id))
    (by dsimp; rw [mul_zero, derivInv_zero])
  have hc2 := continuous_comp_abs_mul_sign
    ((continuous_derivInv h₂).comp ((continuous_const (y := ε₂)).mul continuous_id))
    (by dsimp; rw [mul_zero, derivInv_zero])
  refine Continuous.prodMk ?_ ?_
  · have hfn : (fun p : ℝ × ℝ ↦ -ρ * ε₁ * derivInv a₁ η₁' (ε₁ * |p.1|) * Real.sign p.1) =
        fun p ↦ (-ρ * ε₁) * (derivInv a₁ η₁' (ε₁ * |p.1|) * Real.sign p.1) := by ext p; ring
    rw [hfn]; exact continuous_const.mul (hc1.comp continuous_fst)
  · have hfn : (fun p : ℝ × ℝ ↦ -ε₂ * derivInv a₂ η₂' (ε₂ * |p.2|) * Real.sign p.2) =
        fun p ↦ (-ε₂) * (derivInv a₂ η₂' (ε₂ * |p.2|) * Real.sign p.2) := by ext p; ring
    rw [hfn]; exact continuous_const.mul (hc2.comp continuous_snd)

/-- **Theorem 1 (Continuity in $(\nu_1, \nu_2)$)**: for fixed $\rho, \varepsilon_1, \varepsilon_2$,
the stabilizing feedback `(v, ω)` in Eq. `(10)` is continuous in
$(\nu_1, \nu_2) \in \mathbb{R}^2$. -/
theorem continuous_iocStab_in_lieDeriv {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    (ρ ε₁ ε₂ : ℝ) :
    Continuous fun p : ℝ × ℝ ↦
      (-ρ * ε₁ * legendreQuot a₁ η₁' (ε₁ * |p.1|) * Real.sign p.1,
       -ε₂ * legendreQuot a₂ η₂' (ε₂ * |p.2|) * Real.sign p.2) := by
  have hc1 := continuous_comp_abs_mul_sign
    ((continuous_legendreQuot h₁).comp ((continuous_const (y := ε₁)).mul continuous_id))
    (by dsimp; rw [mul_zero, legendreQuot_zero])
  have hc2 := continuous_comp_abs_mul_sign
    ((continuous_legendreQuot h₂).comp ((continuous_const (y := ε₂)).mul continuous_id))
    (by dsimp; rw [mul_zero, legendreQuot_zero])
  refine Continuous.prodMk ?_ ?_
  · have hfn : (fun p : ℝ × ℝ ↦ -ρ * ε₁ * legendreQuot a₁ η₁' (ε₁ * |p.1|) * Real.sign p.1) =
        fun p ↦ (-ρ * ε₁) * (legendreQuot a₁ η₁' (ε₁ * |p.1|) * Real.sign p.1) := by ext p; ring
    rw [hfn]; exact continuous_const.mul (hc1.comp continuous_fst)
  · have hfn : (fun p : ℝ × ℝ ↦ -ε₂ * legendreQuot a₂ η₂' (ε₂ * |p.2|) * Real.sign p.2) =
        fun p ↦ (-ε₂) * (legendreQuot a₂ η₂' (ε₂ * |p.2|) * Real.sign p.2) := by ext p; ring
    rw [hfn]; exact continuous_const.mul (hc2.comp continuous_snd)

theorem continuousOn_iocOptScaledVel {a₁ : EReal} {η₁ η₁' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') {ε₁ : PolarState → ℝ}
    (hε₁ : ContinuousOn ε₁ {x : PolarState | 0 ≤ rho x}) :
    ContinuousOn (iocOptScaledVel a₁ η₁' ε₁) {x : PolarState | 0 ≤ rho x} := by
  have hfn : iocOptScaledVel a₁ η₁' ε₁ =
      fun Ξ ↦ (-ε₁ Ξ) * (derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) *
        Real.sign (lieDerivBarG1 Ξ)) := by ext Ξ; rw [iocOptScaledVel_def]; ring
  rw [hfn]
  exact hε₁.neg.mul
    ((continuous_prod_mul_abs_mul_sign (continuous_derivInv h₁)
      (derivInv_zero a₁ η₁')).comp_continuousOn
      (hε₁.prodMk continuous_lieDerivBarG1.continuousOn))

theorem continuousOn_iocOptForwardVel {a₁ : EReal} {η₁ η₁' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') {ε₁ : PolarState → ℝ}
    (hε₁ : ContinuousOn ε₁ {x : PolarState | 0 ≤ rho x}) :
    ContinuousOn (iocOptForwardVel a₁ η₁' ε₁) {x : PolarState | 0 ≤ rho x} :=
  continuous_rho.continuousOn.mul (continuousOn_iocOptScaledVel h₁ hε₁)

theorem continuousOn_iocOptSteerRate {a₂ : EReal} {η₂ η₂' : ℝ → ℝ}
    (h₂ : AdmissibleCostPenalty a₂ η₂ η₂') {ε₂ : PolarState → ℝ}
    (hε₂ : ContinuousOn ε₂ {x : PolarState | 0 ≤ rho x}) :
    ContinuousOn (iocOptSteerRate a₂ η₂' ε₂) {x : PolarState | 0 ≤ rho x} := by
  have hfn : iocOptSteerRate a₂ η₂' ε₂ =
      fun Ξ ↦ (-ε₂ Ξ) * (derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) *
        Real.sign (lieDerivG2 Ξ)) := by ext Ξ; rw [iocOptSteerRate_def]; ring
  rw [hfn]
  exact hε₂.neg.mul
    ((continuous_prod_mul_abs_mul_sign (continuous_derivInv h₂)
      (derivInv_zero a₂ η₂')).comp_continuousOn
      (hε₂.prodMk continuous_lieDerivG2.continuousOn))

theorem continuousOn_iocStabScaledVel {a₁ : EReal} {η₁ η₁' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') {ε₁ : PolarState → ℝ}
    (hε₁ : ContinuousOn ε₁ {x : PolarState | 0 ≤ rho x}) :
    ContinuousOn (iocStabScaledVel a₁ η₁' ε₁) {x : PolarState | 0 ≤ rho x} := by
  have hfn : iocStabScaledVel a₁ η₁' ε₁ =
      fun Ξ ↦ (-ε₁ Ξ) * (legendreQuot a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) *
        Real.sign (lieDerivBarG1 Ξ)) := by ext Ξ; rw [iocStabScaledVel_def]; ring
  rw [hfn]
  exact hε₁.neg.mul
    ((continuous_prod_mul_abs_mul_sign (continuous_legendreQuot h₁)
      (legendreQuot_zero a₁ η₁')).comp_continuousOn
      (hε₁.prodMk continuous_lieDerivBarG1.continuousOn))

theorem continuousOn_iocStabForwardVel {a₁ : EReal} {η₁ η₁' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') {ε₁ : PolarState → ℝ}
    (hε₁ : ContinuousOn ε₁ {x : PolarState | 0 ≤ rho x}) :
    ContinuousOn (iocStabForwardVel a₁ η₁' ε₁) {x : PolarState | 0 ≤ rho x} :=
  continuous_rho.continuousOn.mul (continuousOn_iocStabScaledVel h₁ hε₁)

theorem continuousOn_iocStabSteerRate {a₂ : EReal} {η₂ η₂' : ℝ → ℝ}
    (h₂ : AdmissibleCostPenalty a₂ η₂ η₂') {ε₂ : PolarState → ℝ}
    (hε₂ : ContinuousOn ε₂ {x : PolarState | 0 ≤ rho x}) :
    ContinuousOn (iocStabSteerRate a₂ η₂' ε₂) {x : PolarState | 0 ≤ rho x} := by
  have hfn : iocStabSteerRate a₂ η₂' ε₂ =
      fun Ξ ↦ (-ε₂ Ξ) * (legendreQuot a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) *
        Real.sign (lieDerivG2 Ξ)) := by ext Ξ; rw [iocStabSteerRate_def]; ring
  rw [hfn]
  exact hε₂.neg.mul
    ((continuous_prod_mul_abs_mul_sign (continuous_legendreQuot h₂)
      (legendreQuot_zero a₂ η₂')).comp_continuousOn
      (hε₂.prodMk continuous_lieDerivG2.continuousOn))

theorem continuousOn_iocStateCost {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ContinuousOn ε₁ {x : PolarState | 0 ≤ rho x})
    (hε₂ : ContinuousOn ε₂ {x : PolarState | 0 ≤ rho x}) :
    ContinuousOn (iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂) {x : PolarState | 0 ≤ rho x} :=
  ((continuous_legendreTransform h₁).comp_continuousOn
    (hε₁.mul continuous_lieDerivBarG1.abs.continuousOn)).add
    ((continuous_legendreTransform h₂).comp_continuousOn
      (hε₂.mul continuous_lieDerivG2.abs.continuousOn))

/-! ### Positive Definiteness and HJB Dissipation Characterization (Theorem 1) -/

theorem iocStateCost_nonneg {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    (ε₁ ε₂ : PolarState → ℝ) (Ξ : PolarState) :
    0 ≤ iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂ Ξ :=
  add_nonneg (legendreTransform_nonneg h₁ _) (legendreTransform_nonneg h₂ _)

/-- **Positive definiteness of $l(\Xi)$**: for $\rho(\Xi) \ge 0$, $l(\Xi) = 0 \iff \Xi = 0$. -/
theorem iocStateCost_eq_zero_iff {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂ Ξ = 0 ↔ Ξ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hΞ ↦ by simp [hΞ]⟩
  rw [iocStateCost_def] at h0
  have ht1 := legendreTransform_nonneg h₁ (ε₁ Ξ * |lieDerivBarG1 Ξ|)
  have ht2 := legendreTransform_nonneg h₂ (ε₂ Ξ * |lieDerivG2 Ξ|)
  have h1z : legendreTransform a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) = 0 := by linarith
  have h2z : legendreTransform a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) = 0 := by linarith
  have hp1 : ¬(0 < ε₁ Ξ * |lieDerivBarG1 Ξ|) := by
    rw [← legendreTransform_pos_iff h₁, h1z]; exact lt_irrefl 0
  have hp2 : ¬(0 < ε₂ Ξ * |lieDerivG2 Ξ|) := by
    rw [← legendreTransform_pos_iff h₂, h2z]; exact lt_irrefl 0
  have hg1 : lieDerivBarG1 Ξ = 0 := by
    by_contra hne; exact hp1 (mul_pos (hε₁ Ξ hρ) (abs_pos.mpr hne))
  have hg2 : lieDerivG2 Ξ = 0 := by
    by_contra hne; exact hp2 (mul_pos (hε₂ Ξ hρ) (abs_pos.mpr hne))
  exact (lieDeriv_eq_zero_iff Ξ).mp ⟨hg1, hg2⟩

/-- **Meaningful cost properties (i) & (ii) (Section III-A)**: for $\rho(\Xi) \ge 0$, the running
cost is nonneg and vanishes if and only if $\Xi = 0$, $u_1 = 0$, and $u_2 = 0$. -/
theorem iocRunningCost_eq_zero_iff {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) {u₁ u₂ : ℝ}
    (hu₁ : inDomain a₁ (|u₁| / ε₁ Ξ)) (hu₂ : inDomain a₂ (|u₂| / ε₂ Ξ)) :
    iocRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ Ξ u₁ u₂ = 0 ↔ Ξ = 0 ∧ u₁ = 0 ∧ u₂ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hΞ, hu1, hu2⟩ ↦ by
    simp [iocRunningCost_def, hΞ, hu1, hu2, h₁.eta_classK.map_zero, h₂.eta_classK.map_zero]⟩
  rw [iocRunningCost_def] at h0
  have hs := iocStateCost_nonneg h₁ h₂ ε₁ ε₂ Ξ
  have hc1 := h₁.eta_classK.nonneg hu₁
  have hc2 := h₂.eta_classK.nonneg hu₂
  have hsz : iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂ Ξ = 0 := by linarith
  have hc1z : η₁ (|u₁| / ε₁ Ξ) = 0 := by linarith
  have hc2z : η₂ (|u₂| / ε₂ Ξ) = 0 := by linarith
  have hΞ0 : Ξ = 0 := (iocStateCost_eq_zero_iff h₁ h₂ hε₁ hε₂ hρ).mp hsz
  have hu1_0 : u₁ = 0 := by
    by_contra hne
    have hpos : 0 < η₁ (|u₁| / ε₁ Ξ) :=
      (h₁.eta_classK.pos_iff hu₁).mpr (div_pos (abs_pos.mpr hne) (hε₁ Ξ hρ))
    linarith
  have hu2_0 : u₂ = 0 := by
    by_contra hne
    have hpos : 0 < η₂ (|u₂| / ε₂ Ξ) :=
      (h₂.eta_classK.pos_iff hu₂).mpr (div_pos (abs_pos.mpr hne) (hε₂ Ξ hρ))
    linarith
  exact ⟨hΞ0, hu1_0, hu2_0⟩

/-- Optimal scaled forward velocity automatically satisfies the domain constraint `[0, a₁)`. -/
theorem iocOpt_scaledVel_inDomain {a₁ : EReal} {η₁ η₁' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') {ε₁ : PolarState → ℝ}
    (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    inDomain a₁ (|iocOptScaledVel a₁ η₁' ε₁ Ξ| / ε₁ Ξ) := by
  rw [iocOptScaledVel_def, abs_mul, abs_mul, abs_neg, abs_of_pos (hε₁ Ξ hρ),
    abs_of_nonneg (derivInv_nonneg h₁ _), mul_assoc, mul_div_cancel_left₀ _ (hε₁ Ξ hρ).ne']
  exact (derivInv_inDomain h₁ _).mono
    (mul_nonneg (derivInv_nonneg h₁ _) (abs_nonneg _))
    (mul_le_of_le_one_right (derivInv_nonneg h₁ _) (abs_sign_le_one _))

/-- Optimal steering rate automatically satisfies the domain constraint `[0, a₂)`. -/
theorem iocOpt_steerRate_inDomain {a₂ : EReal} {η₂ η₂' : ℝ → ℝ}
    (h₂ : AdmissibleCostPenalty a₂ η₂ η₂') {ε₂ : PolarState → ℝ}
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    inDomain a₂ (|iocOptSteerRate a₂ η₂' ε₂ Ξ| / ε₂ Ξ) := by
  rw [iocOptSteerRate_def, abs_mul, abs_mul, abs_neg, abs_of_pos (hε₂ Ξ hρ),
    abs_of_nonneg (derivInv_nonneg h₂ _), mul_assoc, mul_div_cancel_left₀ _ (hε₂ Ξ hρ).ne']
  exact (derivInv_inDomain h₂ _).mono
    (mul_nonneg (derivInv_nonneg h₂ _) (abs_nonneg _))
    (mul_le_of_le_one_right (derivInv_nonneg h₂ _) (abs_sign_le_one _))

theorem lieDerivBarG1_mul_iocOptScaledVel (a₁ : EReal) (η₁' : ℝ → ℝ)
    (ε₁ : PolarState → ℝ) (Ξ : PolarState) :
    lieDerivBarG1 Ξ * iocOptScaledVel a₁ η₁' ε₁ Ξ =
      -(ε₁ Ξ * |lieDerivBarG1 Ξ| * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|)) := by
  rw [iocOptScaledVel_def]
  have := mul_sign_self (lieDerivBarG1 Ξ)
  linear_combination (-ε₁ Ξ * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|)) * this

theorem lieDerivG2_mul_iocOptSteerRate (a₂ : EReal) (η₂' : ℝ → ℝ)
    (ε₂ : PolarState → ℝ) (Ξ : PolarState) :
    lieDerivG2 Ξ * iocOptSteerRate a₂ η₂' ε₂ Ξ =
      -(ε₂ Ξ * |lieDerivG2 Ξ| * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|)) := by
  rw [iocOptSteerRate_def]
  have := mul_sign_self (lieDerivG2 Ξ)
  linear_combination (-ε₂ Ξ * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|)) * this

/-- **Exact HJB / dissipation inequality**: for every admissible $(u_1, u_2)$ and
$\rho(\Xi) \ge 0$, $0 \le L(\Xi, u_1, u_2) + \dot{V}(\Xi, u_1, u_2)$. -/
theorem ioc_hjb_ineq {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) {u₁ u₂ : ℝ}
    (hu₁ : inDomain a₁ (|u₁| / ε₁ Ξ)) (hu₂ : inDomain a₂ (|u₂| / ε₂ Ξ)) :
    0 ≤ iocRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ Ξ u₁ u₂ +
      (lieDerivBarG1 Ξ * u₁ + lieDerivG2 Ξ * u₂) := by
  have hr₁ : 0 ≤ ε₁ Ξ * |lieDerivBarG1 Ξ| := mul_nonneg (hε₁ Ξ hρ).le (abs_nonneg _)
  have hr₂ : 0 ≤ ε₂ Ξ * |lieDerivG2 Ξ| := mul_nonneg (hε₂ Ξ hρ).le (abs_nonneg _)
  have hfy₁ := fenchelYoung_le h₁ hu₁ hr₁
  have hfy₂ := fenchelYoung_le h₂ hu₂ hr₂
  have hm₁ : |u₁| / ε₁ Ξ * (ε₁ Ξ * |lieDerivBarG1 Ξ|) = |lieDerivBarG1 Ξ * u₁| := by
    rw [abs_mul, div_mul_eq_mul_div, mul_comm |u₁| _, mul_assoc,
      mul_div_cancel_left₀ _ (hε₁ Ξ hρ).ne', mul_comm]
  have hm₂ : |u₂| / ε₂ Ξ * (ε₂ Ξ * |lieDerivG2 Ξ|) = |lieDerivG2 Ξ * u₂| := by
    rw [abs_mul, div_mul_eq_mul_div, mul_comm |u₂| _, mul_assoc,
      mul_div_cancel_left₀ _ (hε₂ Ξ hρ).ne', mul_comm]
  rw [hm₁] at hfy₁; rw [hm₂] at hfy₂
  rw [iocRunningCost_def, iocStateCost_def]
  linarith [neg_le_abs (lieDerivBarG1 Ξ * u₁), neg_le_abs (lieDerivG2 Ξ * u₂)]

/-- **Exact HJB / dissipation equality characterization**: for $\rho(\Xi) \ge 0$, equality holds
in the dissipation inequality if and only if $(u_1, u_2) = (u_1^*(\Xi), \omega^*(\Xi))$. -/
theorem ioc_hjb_eq_iff {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) {u₁ u₂ : ℝ}
    (hu₁ : inDomain a₁ (|u₁| / ε₁ Ξ)) (hu₂ : inDomain a₂ (|u₂| / ε₂ Ξ)) :
    iocRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ Ξ u₁ u₂ +
        (lieDerivBarG1 Ξ * u₁ + lieDerivG2 Ξ * u₂) = 0 ↔
      u₁ = iocOptScaledVel a₁ η₁' ε₁ Ξ ∧ u₂ = iocOptSteerRate a₂ η₂' ε₂ Ξ := by
  have hr₁ : 0 ≤ ε₁ Ξ * |lieDerivBarG1 Ξ| := mul_nonneg (hε₁ Ξ hρ).le (abs_nonneg _)
  have hr₂ : 0 ≤ ε₂ Ξ * |lieDerivG2 Ξ| := mul_nonneg (hε₂ Ξ hρ).le (abs_nonneg _)
  have hfy₁ := fenchelYoung_le h₁ hu₁ hr₁
  have hfy₂ := fenchelYoung_le h₂ hu₂ hr₂
  have hm₁ : |u₁| / ε₁ Ξ * (ε₁ Ξ * |lieDerivBarG1 Ξ|) = |lieDerivBarG1 Ξ * u₁| := by
    rw [abs_mul, div_mul_eq_mul_div, mul_comm |u₁| _, mul_assoc,
      mul_div_cancel_left₀ _ (hε₁ Ξ hρ).ne', mul_comm]
  have hm₂ : |u₂| / ε₂ Ξ * (ε₂ Ξ * |lieDerivG2 Ξ|) = |lieDerivG2 Ξ * u₂| := by
    rw [abs_mul, div_mul_eq_mul_div, mul_comm |u₂| _, mul_assoc,
      mul_div_cancel_left₀ _ (hε₂ Ξ hρ).ne', mul_comm]
  have hb₁ : -(lieDerivBarG1 Ξ * u₁) ≤ |lieDerivBarG1 Ξ * u₁| := neg_le_abs _
  have hb₂ : -(lieDerivG2 Ξ * u₂) ≤ |lieDerivG2 Ξ * u₂| := neg_le_abs _
  refine ⟨fun heq ↦ ?_, fun ⟨hu1_eq, hu2_eq⟩ ↦ ?_⟩
  · rw [iocRunningCost_def, iocStateCost_def] at heq
    have hch₁ : |lieDerivBarG1 Ξ * u₁| =
        η₁ (|u₁| / ε₁ Ξ) + legendreTransform a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) := by linarith
    have hch₂ : |lieDerivG2 Ξ * u₂| =
        η₂ (|u₂| / ε₂ Ξ) + legendreTransform a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) := by linarith
    have hsgn₁ : -(lieDerivBarG1 Ξ * u₁) = |lieDerivBarG1 Ξ * u₁| := by linarith
    have hsgn₂ : -(lieDerivG2 Ξ * u₂) = |lieDerivG2 Ξ * u₂| := by linarith
    have habs₁ : |u₁| = ε₁ Ξ * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) := by
      have heq1 := (fenchelYoung_eq_iff h₁ hu₁ hr₁).mp (hm₁.trans hch₁)
      exact ((div_eq_iff (hε₁ Ξ hρ).ne').mp heq1).trans (mul_comm _ _)
    have habs₂ : |u₂| = ε₂ Ξ * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) := by
      have heq2 := (fenchelYoung_eq_iff h₂ hu₂ hr₂).mp (hm₂.trans hch₂)
      exact ((div_eq_iff (hε₂ Ξ hρ).ne').mp heq2).trans (mul_comm _ _)
    constructor
    · rw [iocOptScaledVel_def]
      rcases lt_trichotomy (lieDerivBarG1 Ξ) 0 with hlt | hz | hgt
      · have hu1_nonneg : 0 ≤ u₁ := by
          by_contra hneg; push Not at hneg
          have : 0 < lieDerivBarG1 Ξ * u₁ := mul_pos_of_neg_of_neg hlt hneg
          linarith [abs_of_pos this]
        have ha := abs_of_nonneg hu1_nonneg
        rw [Real.sign_of_neg hlt]; linarith
      · simp [hz] at habs₁; simp [hz, habs₁]
      · have hu1_nonpos : u₁ ≤ 0 := by
          by_contra hpos; push Not at hpos
          have : 0 < lieDerivBarG1 Ξ * u₁ := mul_pos hgt hpos
          linarith [abs_of_pos this]
        have ha := abs_of_nonpos hu1_nonpos
        rw [Real.sign_of_pos hgt]; linarith
    · rw [iocOptSteerRate_def]
      rcases lt_trichotomy (lieDerivG2 Ξ) 0 with hlt | hz | hgt
      · have hu2_nonneg : 0 ≤ u₂ := by
          by_contra hneg; push Not at hneg
          have : 0 < lieDerivG2 Ξ * u₂ := mul_pos_of_neg_of_neg hlt hneg
          linarith [abs_of_pos this]
        have ha := abs_of_nonneg hu2_nonneg
        rw [Real.sign_of_neg hlt]; linarith
      · simp [hz] at habs₂; simp [hz, habs₂]
      · have hu2_nonpos : u₂ ≤ 0 := by
          by_contra hpos; push Not at hpos
          have : 0 < lieDerivG2 Ξ * u₂ := mul_pos hgt hpos
          linarith [abs_of_pos this]
        have ha := abs_of_nonpos hu2_nonpos
        rw [Real.sign_of_pos hgt]; linarith
  · subst hu1_eq; subst hu2_eq
    have heq₁ := (fenchelYoung_eq_iff h₁ (iocOpt_scaledVel_inDomain h₁ hε₁ hρ) hr₁).mpr (by
      rw [iocOptScaledVel_def, abs_mul, abs_mul, abs_neg, abs_of_pos (hε₁ Ξ hρ),
        abs_of_nonneg (derivInv_nonneg h₁ _), mul_assoc,
        mul_div_cancel_left₀ _ (hε₁ Ξ hρ).ne']
      rcases lt_trichotomy (lieDerivBarG1 Ξ) 0 with hlt | hz | hgt
      · rw [Real.sign_of_neg hlt, abs_neg, abs_one, mul_one]
      · simp [hz]
      · rw [Real.sign_of_pos hgt, abs_one, mul_one])
    have heq₂ := (fenchelYoung_eq_iff h₂ (iocOpt_steerRate_inDomain h₂ hε₂ hρ) hr₂).mpr (by
      rw [iocOptSteerRate_def, abs_mul, abs_mul, abs_neg, abs_of_pos (hε₂ Ξ hρ),
        abs_of_nonneg (derivInv_nonneg h₂ _), mul_assoc,
        mul_div_cancel_left₀ _ (hε₂ Ξ hρ).ne']
      rcases lt_trichotomy (lieDerivG2 Ξ) 0 with hlt | hz | hgt
      · rw [Real.sign_of_neg hlt, abs_neg, abs_one, mul_one]
      · simp [hz]
      · rw [Real.sign_of_pos hgt, abs_one, mul_one])
    have hp₁ : |iocOptScaledVel a₁ η₁' ε₁ Ξ| / ε₁ Ξ * (ε₁ Ξ * |lieDerivBarG1 Ξ|) =
        -(lieDerivBarG1 Ξ * iocOptScaledVel a₁ η₁' ε₁ Ξ) := by
      rw [lieDerivBarG1_mul_iocOptScaledVel, iocOptScaledVel_def, abs_mul, abs_mul, abs_neg,
        abs_of_pos (hε₁ Ξ hρ), abs_of_nonneg (derivInv_nonneg h₁ _), mul_assoc,
        mul_div_cancel_left₀ _ (hε₁ Ξ hρ).ne']
      rcases lt_trichotomy (lieDerivBarG1 Ξ) 0 with hlt | hz | hgt
      · rw [Real.sign_of_neg hlt, abs_neg, abs_one]; ring
      · simp [hz]
      · rw [Real.sign_of_pos hgt, abs_one]; ring
    have hp₂ : |iocOptSteerRate a₂ η₂' ε₂ Ξ| / ε₂ Ξ * (ε₂ Ξ * |lieDerivG2 Ξ|) =
        -(lieDerivG2 Ξ * iocOptSteerRate a₂ η₂' ε₂ Ξ) := by
      rw [lieDerivG2_mul_iocOptSteerRate, iocOptSteerRate_def, abs_mul, abs_mul, abs_neg,
        abs_of_pos (hε₂ Ξ hρ), abs_of_nonneg (derivInv_nonneg h₂ _), mul_assoc,
        mul_div_cancel_left₀ _ (hε₂ Ξ hρ).ne']
      rcases lt_trichotomy (lieDerivG2 Ξ) 0 with hlt | hz | hgt
      · rw [Real.sign_of_neg hlt, abs_neg, abs_one]; ring
      · simp [hz]
      · rw [Real.sign_of_pos hgt, abs_one]; ring
    rw [iocRunningCost_def, iocStateCost_def]; linarith

/-- Polar HJB dissipation inequality for $\rho(\Xi) > 0$. -/
theorem ioc_polar_hjb_ineq {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x) {Ξ : PolarState} (hρ : 0 < rho Ξ) {v ω : ℝ}
    (hv : inDomain a₁ (|v| / (ε₁ Ξ * rho Ξ))) (hω : inDomain a₂ (|ω| / ε₂ Ξ)) :
    0 ≤ iocPolarRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ Ξ v ω +
      (lieDerivBarG1 Ξ * (v / rho Ξ) + lieDerivG2 Ξ * ω) := by
  have hu₁ : inDomain a₁ (|v / rho Ξ| / ε₁ Ξ) := by
    rwa [abs_div, abs_of_pos hρ, div_div, mul_comm]
  rw [iocPolarRunningCost_eq_iocRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ hρ]
  exact ioc_hjb_ineq h₁ h₂ hε₁ hε₂ hρ.le hu₁ hω

/-- Polar HJB dissipation equality characterization for $\rho(\Xi) > 0$. -/
theorem ioc_polar_hjb_eq_iff {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x) {Ξ : PolarState} (hρ : 0 < rho Ξ) {v ω : ℝ}
    (hv : inDomain a₁ (|v| / (ε₁ Ξ * rho Ξ))) (hω : inDomain a₂ (|ω| / ε₂ Ξ)) :
    iocPolarRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ Ξ v ω +
        (lieDerivBarG1 Ξ * (v / rho Ξ) + lieDerivG2 Ξ * ω) = 0 ↔
      v = iocOptForwardVel a₁ η₁' ε₁ Ξ ∧ ω = iocOptSteerRate a₂ η₂' ε₂ Ξ := by
  have hu₁ : inDomain a₁ (|v / rho Ξ| / ε₁ Ξ) := by
    rwa [abs_div, abs_of_pos hρ, div_div, mul_comm]
  rw [iocPolarRunningCost_eq_iocRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ hρ,
    ioc_hjb_eq_iff h₁ h₂ hε₁ hε₂ hρ.le hu₁ hω, iocOptForwardVel_def, div_eq_iff hρ.ne', mul_comm]

end Papers.arxiv_2509_25563

end
