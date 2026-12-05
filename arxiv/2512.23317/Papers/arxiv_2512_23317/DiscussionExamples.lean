module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, Shun Sato, Takayasu
   Matsuo, "Essential Convergence Rates of Continuous-Time Models for Optimization Methods",
   arXiv:2512.23317, https://arxiv.org/abs/2512.23317v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23317.Defs
public import Papers.arxiv_2512_23317.SpectralBlocks

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Discussion Examples: Decelerated ODEs and Function-Dependent Step Sizes

Formalization of Section 5.1 and Section 5.2 of Ushiyama, Sato, and Matsuo,
*"Essential Convergence Rates of Continuous-Time Models for Optimization Methods"*
(`arXiv:2512.23317`), under standard Lean axioms:

* **Section 5.1 (Recovering rates from decelerated ODEs)**:
  The quartic objective `quarticObj x = x ^ 4 / 4` and its gradient flow
  $\dot{x} = -x^3$, $x(0) = 1$, whose solution `quarticSol t = (2 * t + 1) ^ (-1/2)` achieves
  `O(1 / t ^ 2)` while its Jacobian spectral radius `3 / (2 * t + 1)` decays to `0` (hence not
  `c`-essential for any `c > 0`). Under the exponential time rescaling
  `quarticRescaling t = (3 / 2) * (exp ((2 / 3) * t) - 1)`, the rescaled gradient flow becomes
  `1`-essential with essential convergence rate `Θ(exp (-(4 / 3) * t))`. We also establish the
  exact discrete growth of linear-stability-constrained step sizes
  `h_k = (r / 3) * (2 * t_k + 1)` and of explicit Euler with `h_k = r / (3 * x_k ^ 2)`.
* **Section 5.2 (Function-dependent step sizes)**:
  The piecewise power objective `fattouchObj L c` (`L > 0`, `c > 3`) in $\mathcal{S}_{0, L}$, a
  counterexample proving that `fattouchSol c t = (2 / (t + 2)) ^ (2 / (c - 2))` fails the
  unshifted 1-essential AGM ODE at every `t > 0`, and the sharp repair showing that
  `(fattouchSol c t, ((c - 3) / (c - 2)) * fattouchSol c t)` solves the shifted 1-essential AGM
  ODE `shiftedNagVec L (fattouchObj L c)` with objective decay exponent `2 * c / (c - 2) → 2` and
  Jacobian spectral radius bounded by `2 / (t + 2) = O(1 / t)`.

## Source correspondence

* `arxiv.tex` Section 5.1 (`\eqref{x3}`, `\eqref{nlin}`, `\eqref{x31}`): `quarticObj`,
  `quarticGradFlow`, `quarticSol`, `isOdeSolution_quarticSol`, `quarticObj_sol_value`,
  `vecFieldSpectralRadius_quarticGradFlow`, `not_isEssentialDynamics_quarticGradFlow`,
  `quarticRescaling`, `isTimeRescaling_quarticRescaling`, `quarticRescaledSol`,
  `isOdeSolution_quarticRescaledSol`, `vecFieldSpectralRadius_quarticRescaled`,
  `isEssentialDynamics_quarticRescaled`, `quarticObj_rescaledSol_bounds`,
  `quartic_linear_stability_exp_growth`, `quarticExplicitEuler_closed_form`.
* `arxiv.tex` Section 5.2 (`\eqref{fattouch}`, `\eqref{NAG2}`): `fattouchObj`, `fattouchGrad`,
  `fattouchObj_smoothStronglyConvex`, `fattouchObj_contDiffAt_Ioo`, `fattouchSol`,
  `fattouchSol_fails_unshifted_nag`, `shiftedNagVec`, `fattouchV`,
  `isOdeSolution_fattouch_shifted`, `fattouchSol_solves_shifted_second_order`,
  `fattouchObj_sol_value`, `tendsto_fattouch_exponent`,
  `vecFieldSpectralRadius_fattouch_O_inv_t`.

## Formalization Notes

* Section 5.1 (L1035): the linear-stability step size `h_k = (r / 3) * (2 * t_k + 1)` grows
  linearly in `t_k`, causing `2 * t_k + 1 = (1 + 2 * r / 3) ^ k` to grow exponentially in `k`
  and yielding exponential decay in `k` (while still obeying Theorem 1 with asymptotic rate
  `(3 / 2) * log (1 + 2 * r / 3) < r`).
* Section 5.2 (L1060–1071): the explicit trajectory `x(t) = (2 / (t + 2)) ^ (2 / (c - 2))` does
  not solve the unshifted AGM ODE (`2 / t` and `t / (2 * L)`) with `(x(0), v(0)) = (1, 1)`; it
  solves the shifted AGM ODE (`2 / (t + 2)` and `(t + 2) / (2 * L)`) with
  `(x(0), v(0)) = (1, (c - 3) / (c - 2))`.
-/

public section

open Filter Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2512_23317

/-! ### Private 1D calculus helpers -/

private theorem gradient_eq_of_hasDerivAt {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    gradient f x = d := by
  have hg : HasGradientAt f d x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h.hasFDerivAt using 1
    ext
    simp [InnerProductSpace.toDual_apply_apply]
  exact hg.gradient

private theorem vecFieldSpectralRadius_real_of_hasDerivAt {g : ℝ → ℝ → ℝ} {y t d : ℝ}
    (hd : HasDerivAt (fun x ↦ g x t) d y) :
    vecFieldSpectralRadius g y t = |d| := by
  have hjac : vecFieldJacobian g y t = d • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
    ext
    rw [vecFieldJacobian_def, ContinuousLinearMap.coe_coe, hd.hasFDerivAt.fderiv]
    simp
  rw [vecFieldSpectralRadius_def, hjac, linearSpectralRadius_smul, linearSpectralRadius_id,
    mul_one]

/-! ### 1. Section 5.1: Quartic gradient flow and exponential time rescaling -/

section Section51

/-- Quartic test objective $f(x) = x^4 / 4$ on $\mathbb{R}$ (`\eqref{x3}`). -/
noncomputable def quarticObj (x : ℝ) : ℝ :=
  x ^ 4 / 4

/-- Definitional unfolding of `quarticObj`. -/
theorem quarticObj_def : quarticObj = fun x ↦ x ^ 4 / 4 := by
  rfl

/-- Pointwise evaluation of `quarticObj`. -/
@[simp, grind =]
theorem quarticObj_apply (x : ℝ) : quarticObj x = x ^ 4 / 4 := by
  rfl

/-- `0` is a global minimizer of `quarticObj`. -/
theorem quarticObj_isMinOn : IsMinOn quarticObj Set.univ 0 := by
  intro x _
  change quarticObj 0 ≤ quarticObj x
  rw [quarticObj_apply, quarticObj_apply]
  have hx : 0 ≤ x ^ 4 := by positivity
  linarith

/-- Derivative of `quarticObj`. -/
theorem hasDerivAt_quarticObj (x : ℝ) : HasDerivAt quarticObj (x ^ 3) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 4) ((4 * x ^ 3) / 4) x :=
    (hasDerivAt_pow 4 x).div_const 4
  have h2 : (4 * x ^ 3) / 4 = x ^ 3 := by ring
  rw [quarticObj_def, ← h2]
  exact h1

/-- Gradient of `quarticObj`. -/
@[simp]
theorem quarticObj_gradient (x : ℝ) : gradient quarticObj x = x ^ 3 :=
  gradient_eq_of_hasDerivAt (hasDerivAt_quarticObj x)

/-- Gradient flow vector field $g[f](x, t) = -\nabla f(x)$ on $\mathbb{R}$. -/
noncomputable def quarticGradFlow (f : ℝ → ℝ) (x _ : ℝ) : ℝ :=
  -gradient f x

/-- Definitional unfolding of `quarticGradFlow`. -/
theorem quarticGradFlow_def : quarticGradFlow = fun f x _ ↦ -gradient f x := by
  rfl

/-- Pointwise evaluation of `quarticGradFlow`. -/
@[simp, grind =]
theorem quarticGradFlow_apply (f : ℝ → ℝ) (x t : ℝ) :
    quarticGradFlow f x t = -gradient f x := by
  rfl

/-- Explicit solution $x(t) = (2t + 1)^{-1/2}$ of `\eqref{x3}`. -/
noncomputable def quarticSol (t : ℝ) : ℝ :=
  (Real.sqrt (2 * t + 1))⁻¹

/-- Definitional unfolding of `quarticSol`. -/
theorem quarticSol_def : quarticSol = fun t ↦ (Real.sqrt (2 * t + 1))⁻¹ := by
  rfl

/-- Pointwise evaluation of `quarticSol`. -/
@[simp, grind =]
theorem quarticSol_apply (t : ℝ) : quarticSol t = (Real.sqrt (2 * t + 1))⁻¹ := by
  rfl

private theorem hasDerivAt_quarticSol {t : ℝ} (ht : 0 < 2 * t + 1) :
    HasDerivAt quarticSol (-(quarticSol t) ^ 3) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s + 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
  have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 * s + 1))
      (2 / (2 * Real.sqrt (2 * t + 1))) t :=
    hlin.sqrt ht.ne'
  have hsq_pos : 0 < Real.sqrt (2 * t + 1) := Real.sqrt_pos.2 ht
  have hinv := hsq.inv hsq_pos.ne'
  rw [quarticSol_def]
  convert hinv using 1
  dsimp only
  field_simp [hsq_pos.ne']

/-- `quarticSol` is a global ODE solution of `\eqref{x3}` with `x(0) = 1`. -/
theorem isOdeSolution_quarticSol :
    IsOdeSolution (quarticGradFlow quarticObj) 1 quarticSol := by
  rw [isOdeSolution_iff]
  refine ⟨by simp [quarticSol_apply], ?_, ?_⟩
  · have hcont : ContinuousAt quarticSol 0 :=
      (hasDerivAt_quarticSol (by norm_num)).continuousAt
    exact hcont.continuousWithinAt
  · intro t ht
    have h2t : 0 < 2 * t + 1 := by linarith [Set.mem_Ioi.1 ht]
    have hd := hasDerivAt_quarticSol h2t
    have hrhs : -(quarticSol t) ^ 3 = quarticGradFlow quarticObj (quarticSol t) t := by
      simp [quarticGradFlow_apply, quarticObj_gradient]
    rw [hrhs] at hd
    exact hd.hasDerivWithinAt

/-- Objective suboptimality along `quarticSol`: $f(x(t)) - f(0) = \frac{1}{4(2t+1)^2}$. -/
theorem quarticObj_sol_value {t : ℝ} (ht : 0 ≤ t) :
    quarticObj (quarticSol t) - quarticObj 0 = 1 / (4 * (2 * t + 1) ^ 2) := by
  have hpos : 0 < 2 * t + 1 := by linarith
  rw [quarticObj_apply, quarticObj_apply, quarticSol_apply]
  have hsq : Real.sqrt (2 * t + 1) ^ 4 = (2 * t + 1) ^ 2 := by
    calc
      Real.sqrt (2 * t + 1) ^ 4 = (Real.sqrt (2 * t + 1) ^ 2) ^ 2 := by ring
      _ = (2 * t + 1) ^ 2 := by rw [Real.sq_sqrt hpos.le]
  rw [inv_pow, hsq]
  field_simp [hpos.ne']
  ring

/-- Spatial Jacobian spectral radius along `quarticSol` (`\eqref{nlin}`):
$\rho(\partial(-x^3)/\partial x)(t) = 3 / (2t + 1)$. -/
theorem vecFieldSpectralRadius_quarticGradFlow {t : ℝ} (ht : 0 ≤ t) :
    vecFieldSpectralRadius (quarticGradFlow quarticObj) (quarticSol t) t = 3 / (2 * t + 1) := by
  have hpos : 0 < 2 * t + 1 := by linarith
  have hd : HasDerivAt (fun x ↦ quarticGradFlow quarticObj x t)
      (-3 * (quarticSol t) ^ 2) (quarticSol t) := by
    have heq : (fun x ↦ quarticGradFlow quarticObj x t) = fun x ↦ -x ^ 3 := by
      ext x; simp [quarticGradFlow_apply, quarticObj_gradient]
    rw [heq]
    have h1 := (hasDerivAt_pow 3 (quarticSol t)).neg
    convert h1 using 1
    ring
  rw [vecFieldSpectralRadius_real_of_hasDerivAt hd, quarticSol_apply, inv_pow,
    Real.sq_sqrt hpos.le]
  have hneg : -3 * (2 * t + 1)⁻¹ ≤ 0 := by
    have : 0 ≤ (2 * t + 1)⁻¹ := inv_nonneg.2 hpos.le
    linarith
  rw [abs_of_nonpos hneg]
  ring

/-- The Jacobian spectral radius of `\eqref{x3}` tends to `0` as `t → ∞`. -/
theorem tendsto_vecFieldSpectralRadius_quarticGradFlow :
    Tendsto (fun t ↦ vecFieldSpectralRadius (quarticGradFlow quarticObj) (quarticSol t) t)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ 3 / (2 * t + 1)) atTop (𝓝 0) := by
    have hden : Tendsto (fun t : ℝ ↦ 2 * t + 1) atTop atTop :=
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (vecFieldSpectralRadius_quarticGradFlow ht).symm

/-- ODE `\eqref{x3}` is not `c`-essential for any `c : ℝ`. -/
theorem not_isEssentialDynamics_quarticGradFlow (c : ℝ) :
    ¬ IsEssentialDynamics {quarticObj} {1} quarticGradFlow (fun _ _ ↦ quarticSol) c := by
  intro h
  rw [isEssentialDynamics_def] at h
  rcases h with ⟨hc, _, hsup, _⟩
  have hlim_enn : Tendsto
      (fun t ↦ ENNReal.ofReal
        (vecFieldSpectralRadius (quarticGradFlow quarticObj) (quarticSol t) t))
      atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp
      tendsto_vecFieldSpectralRadius_quarticGradFlow
    simpa [Function.comp_def] using this
  have hlimsup : Filter.limsup
      (fun t ↦ ENNReal.ofReal
        (vecFieldSpectralRadius (quarticGradFlow quarticObj) (quarticSol t) t))
      atTop = 0 :=
    hlim_enn.limsup_eq
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at hsup
  rw [hlimsup] at hsup
  exact (ENNReal.ofReal_pos.2 hc).ne hsup

/-- Exponential time rescaling $\alpha(t) = \frac{3}{2}(e^{\frac{2}{3}t} - 1)$ (`\eqref{x31}`). -/
noncomputable def quarticRescaling (t : ℝ) : ℝ :=
  (3 / 2) * (Real.exp ((2 / 3) * t) - 1)

/-- Definitional unfolding of `quarticRescaling`. -/
theorem quarticRescaling_def :
    quarticRescaling = fun t ↦ (3 / 2) * (Real.exp ((2 / 3) * t) - 1) := by
  rfl

/-- Pointwise evaluation of `quarticRescaling`. -/
@[simp, grind =]
theorem quarticRescaling_apply (t : ℝ) :
    quarticRescaling t = (3 / 2) * (Real.exp ((2 / 3) * t) - 1) := by
  rfl

/-- Derivative of `quarticRescaling`: $\dot{\alpha}(t) = e^{\frac{2}{3}t}$. -/
theorem hasDerivAt_quarticRescaling (t : ℝ) :
    HasDerivAt quarticRescaling (Real.exp ((2 / 3) * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (2 / 3) * s) (2 / 3) t := by
    simpa using (hasDerivAt_id t).const_mul (2 / 3 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp ((2 / 3) * s) - 1)
      (Real.exp ((2 / 3) * t) * (2 / 3)) t :=
    (h1.exp).sub_const 1
  have h3 := h2.const_mul (3 / 2 : ℝ)
  rw [quarticRescaling_def]
  convert h3 using 1
  ring

/-- `deriv quarticRescaling t = Real.exp ((2 / 3) * t)`. -/
@[simp]
theorem deriv_quarticRescaling (t : ℝ) : deriv quarticRescaling t = Real.exp ((2 / 3) * t) :=
  (hasDerivAt_quarticRescaling t).deriv

/-- `quarticRescaling` is a valid time-rescaling function. -/
theorem isTimeRescaling_quarticRescaling : IsTimeRescaling quarticRescaling := by
  rw [isTimeRescaling_iff]
  refine ⟨by simp [quarticRescaling_apply], ?_, ?_, ?_⟩
  · exact (continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const)).continuousOn
  · intro t _
    exact ⟨(hasDerivAt_quarticRescaling t).differentiableAt,
      by rw [deriv_quarticRescaling]; exact Real.exp_pos _⟩
  · have h1 : Tendsto (fun t : ℝ ↦ (2 / 3) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3)
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp ((2 / 3) * t) - 1) atTop atTop :=
      (Real.tendsto_exp_atTop.comp h1).atTop_add tendsto_const_nhds
    exact h2.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 2)

/-- Explicit solution $x(t) = (3(e^{\frac{2}{3}t} - 1) + 1)^{-1/2}$ of `\eqref{x31}`. -/
noncomputable def quarticRescaledSol (t : ℝ) : ℝ :=
  (Real.sqrt (3 * (Real.exp ((2 / 3) * t) - 1) + 1))⁻¹

/-- Definitional unfolding of `quarticRescaledSol`. -/
theorem quarticRescaledSol_def :
    quarticRescaledSol = fun t ↦ (Real.sqrt (3 * (Real.exp ((2 / 3) * t) - 1) + 1))⁻¹ := by
  rfl

/-- Pointwise evaluation of `quarticRescaledSol`. -/
@[simp, grind =]
theorem quarticRescaledSol_apply (t : ℝ) :
    quarticRescaledSol t = (Real.sqrt (3 * (Real.exp ((2 / 3) * t) - 1) + 1))⁻¹ := by
  rfl

/-- `quarticRescaledSol` equals `quarticSol ∘ quarticRescaling`. -/
theorem quarticRescaledSol_eq_comp (t : ℝ) :
    quarticRescaledSol t = quarticSol (quarticRescaling t) := by
  rw [quarticRescaledSol_apply, quarticSol_apply, quarticRescaling_apply]
  congr 2
  ring

/-- `quarticRescaledSol` is a global ODE solution of the rescaled gradient flow `\eqref{x31}`. -/
theorem isOdeSolution_quarticRescaledSol :
    IsOdeSolution (rescaledVecField quarticRescaling quarticGradFlow quarticObj) 1
      quarticRescaledSol := by
  have hcomp := isOdeSolution_comp_timeRescaling isOdeSolution_quarticSol
    isTimeRescaling_quarticRescaling
  have hsol : quarticRescaledSol = fun t ↦ quarticSol (quarticRescaling t) :=
    funext quarticRescaledSol_eq_comp
  rw [hsol]
  simpa [rescaledVecField_apply] using hcomp

/-- Spatial Jacobian spectral radius along `quarticRescaledSol`:
$\rho = 3 e^{\frac{2}{3}t} / (3(e^{\frac{2}{3}t} - 1) + 1)$. -/
theorem vecFieldSpectralRadius_quarticRescaled {t : ℝ} (ht : 0 ≤ t) :
    vecFieldSpectralRadius (rescaledVecField quarticRescaling quarticGradFlow quarticObj)
      (quarticRescaledSol t) t =
      3 * Real.exp ((2 / 3) * t) / (3 * (Real.exp ((2 / 3) * t) - 1) + 1) := by
  have he : 1 ≤ Real.exp ((2 / 3) * t) := Real.one_le_exp (by positivity)
  have hden : 0 < 3 * (Real.exp ((2 / 3) * t) - 1) + 1 := by linarith
  have hd : HasDerivAt
      (fun x ↦ rescaledVecField quarticRescaling quarticGradFlow quarticObj x t)
      (-3 * Real.exp ((2 / 3) * t) * (quarticRescaledSol t) ^ 2)
      (quarticRescaledSol t) := by
    have heq : (fun x ↦ rescaledVecField quarticRescaling quarticGradFlow quarticObj x t) =
        fun x ↦ Real.exp ((2 / 3) * t) * (-x ^ 3) := by
      ext x
      simp [rescaledVecField_apply, quarticGradFlow_apply, quarticObj_gradient,
        deriv_quarticRescaling]
    rw [heq]
    have h1 := ((hasDerivAt_pow 3 (quarticRescaledSol t)).neg).const_mul
      (Real.exp ((2 / 3) * t))
    convert h1 using 1
    ring
  rw [vecFieldSpectralRadius_real_of_hasDerivAt hd, quarticRescaledSol_apply, inv_pow,
    Real.sq_sqrt hden.le]
  have hneg : -3 * Real.exp ((2 / 3) * t) * (3 * (Real.exp ((2 / 3) * t) - 1) + 1)⁻¹ ≤ 0 := by
    have h1 : 0 ≤ 3 * Real.exp ((2 / 3) * t) := by positivity
    have h2 : 0 ≤ (3 * (Real.exp ((2 / 3) * t) - 1) + 1)⁻¹ := inv_nonneg.2 hden.le
    nlinarith
  rw [abs_of_nonpos hneg]
  ring

/-- The Jacobian spectral radius of `\eqref{x31}` converges to `1` as `t → ∞`. -/
theorem tendsto_vecFieldSpectralRadius_quarticRescaled :
    Tendsto (fun t ↦ vecFieldSpectralRadius
        (rescaledVecField quarticRescaling quarticGradFlow quarticObj)
        (quarticRescaledSol t) t)
      atTop (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((2 / 3) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3))
  have hinv : Tendsto (fun t : ℝ ↦ (Real.exp ((2 / 3) * t))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hexp
  have hlim : Tendsto (fun t : ℝ ↦ 3 / (3 - 2 * (Real.exp ((2 / 3) * t))⁻¹)) atTop (𝓝 1) := by
    have hden : Tendsto (fun t : ℝ ↦ 3 - 2 * (Real.exp ((2 / 3) * t))⁻¹) atTop (𝓝 3) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul 2)
    have hdiv : Tendsto (fun t : ℝ ↦ 3 / (3 - 2 * (Real.exp ((2 / 3) * t))⁻¹))
        atTop (𝓝 (3 / 3)) :=
      (tendsto_const_nhds (x := (3 : ℝ))).div hden (by norm_num)
    simpa using hdiv
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [vecFieldSpectralRadius_quarticRescaled ht]
  have hexp_ne : Real.exp ((2 / 3) * t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp_ne]
  ring

/-- The rescaled quartic gradient flow `\eqref{x31}` is `1`-essential. -/
theorem isEssentialDynamics_quarticRescaled :
    IsEssentialDynamics {quarticObj} {1} (rescaledVecField quarticRescaling quarticGradFlow)
      (fun _ _ ↦ quarticRescaledSol) 1 := by
  have hlim_enn : Tendsto
      (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius
        (rescaledVecField quarticRescaling quarticGradFlow quarticObj)
        (quarticRescaledSol t) t))
      atTop (𝓝 (ENNReal.ofReal 1)) :=
    (ENNReal.continuous_ofReal.tendsto 1).comp tendsto_vecFieldSpectralRadius_quarticRescaled
  have hlimsup : Filter.limsup
      (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius
        (rescaledVecField quarticRescaling quarticGradFlow quarticObj)
        (quarticRescaledSol t) t))
      atTop = ENNReal.ofReal 1 :=
    hlim_enn.limsup_eq
  have hmem : (quarticObj, (1 : ℝ)) ∈
      convergingDomain {quarticObj} {1} (rescaledVecField quarticRescaling quarticGradFlow)
        (fun _ _ ↦ quarticRescaledSol) := by
    rw [mem_convergingDomain_iff]
    exact ⟨rfl, rfl, 1, tendsto_vecFieldSpectralRadius_quarticRescaled⟩
  refine isEssentialDynamics_of_ub_of_lb zero_lt_one ⟨(quarticObj, 1), hmem⟩ ?_ ?_
  · intro f hf y₀ hy₀
    rw [Set.mem_singleton_iff] at hf hy₀
    subst hf; subst hy₀
    exact hlimsup.le
  · exact le_iSup₂_of_le (quarticObj, (1 : ℝ)) hmem hlimsup.ge

/-- Exact objective suboptimality along `quarticRescaledSol`. -/
theorem quarticObj_rescaledSol_value {t : ℝ} (ht : 0 ≤ t) :
    quarticObj (quarticRescaledSol t) - quarticObj 0 =
      1 / (4 * (3 * (Real.exp ((2 / 3) * t) - 1) + 1) ^ 2) := by
  have he : 1 ≤ Real.exp ((2 / 3) * t) := Real.one_le_exp (by positivity)
  have hden : 0 < 3 * (Real.exp ((2 / 3) * t) - 1) + 1 := by linarith
  rw [quarticObj_apply, quarticObj_apply, quarticRescaledSol_apply]
  have hsq : Real.sqrt (3 * (Real.exp ((2 / 3) * t) - 1) + 1) ^ 4 =
      (3 * (Real.exp ((2 / 3) * t) - 1) + 1) ^ 2 := by
    calc
      Real.sqrt (3 * (Real.exp ((2 / 3) * t) - 1) + 1) ^ 4 =
          (Real.sqrt (3 * (Real.exp ((2 / 3) * t) - 1) + 1) ^ 2) ^ 2 := by ring
      _ = (3 * (Real.exp ((2 / 3) * t) - 1) + 1) ^ 2 := by rw [Real.sq_sqrt hden.le]
  rw [inv_pow, hsq]
  field_simp [hden.ne']
  ring

/-- Essential convergence rate bounds for `\eqref{x31}`:
$\frac{1}{36} e^{-\frac{4}{3}t} \le f(x(t)) - f(0) \le \frac{1}{4} e^{-\frac{4}{3}t}$ for
$t \ge 0$. -/
theorem quarticObj_rescaledSol_bounds {t : ℝ} (ht : 0 ≤ t) :
    (1 / 36) * Real.exp (-(4 / 3) * t) ≤ quarticObj (quarticRescaledSol t) - quarticObj 0 ∧
      quarticObj (quarticRescaledSol t) - quarticObj 0 ≤ (1 / 4) * Real.exp (-(4 / 3) * t) := by
  rw [quarticObj_rescaledSol_value ht]
  set E : ℝ := Real.exp ((2 / 3) * t)
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hEpos : 0 < E := Real.exp_pos _
  have hEsq : E ^ 2 = (Real.exp (-(4 / 3) * t))⁻¹ := by
    rw [← Real.exp_neg, sq, ← Real.exp_add]
    congr 1
    ring
  have hD_lo : E ≤ 3 * (E - 1) + 1 := by linarith
  have hD_hi : 3 * (E - 1) + 1 ≤ 3 * E := by linarith
  have hDpos : 0 < 3 * (E - 1) + 1 := by linarith
  have hDsq_lo : E ^ 2 ≤ (3 * (E - 1) + 1) ^ 2 := by nlinarith
  have hDsq_hi : (3 * (E - 1) + 1) ^ 2 ≤ 9 * E ^ 2 := by nlinarith
  have hexp_inv : Real.exp (-(4 / 3) * t) = (E ^ 2)⁻¹ := by
    rw [hEsq, inv_inv]
  rw [hexp_inv]
  constructor
  · have h4 : 4 * (3 * (E - 1) + 1) ^ 2 ≤ 36 * E ^ 2 := by linarith
    have hpos1 : 0 < 4 * (3 * (E - 1) + 1) ^ 2 := by positivity
    calc
      (1 / 36) * (E ^ 2)⁻¹ = (36 * E ^ 2)⁻¹ := by field_simp [hEpos.ne']
      _ ≤ (4 * (3 * (E - 1) + 1) ^ 2)⁻¹ := inv_anti₀ hpos1 h4
      _ = 1 / (4 * (3 * (E - 1) + 1) ^ 2) := by ring
  · have h4 : 4 * E ^ 2 ≤ 4 * (3 * (E - 1) + 1) ^ 2 := by linarith
    have hpos1 : 0 < 4 * E ^ 2 := by positivity
    calc
      1 / (4 * (3 * (E - 1) + 1) ^ 2) = (4 * (3 * (E - 1) + 1) ^ 2)⁻¹ := by ring
      _ ≤ (4 * E ^ 2)⁻¹ := inv_anti₀ hpos1 h4
      _ = (1 / 4) * (E ^ 2)⁻¹ := by field_simp [hEpos.ne']

/-- Inverse time-rescaling $\alpha^{-1}(u) = \frac{3}{2} \log(1 + \frac{2}{3} u)$ of
`quarticRescaling`. -/
noncomputable def quarticRescalingInv (u : ℝ) : ℝ :=
  (3 / 2) * Real.log (1 + (2 / 3) * u)

/-- Definitional unfolding of `quarticRescalingInv`. -/
theorem quarticRescalingInv_def :
    quarticRescalingInv = fun u ↦ (3 / 2) * Real.log (1 + (2 / 3) * u) := by
  rfl

/-- Pointwise evaluation of `quarticRescalingInv`. -/
@[simp, grind =]
theorem quarticRescalingInv_apply (u : ℝ) :
    quarticRescalingInv u = (3 / 2) * Real.log (1 + (2 / 3) * u) := by
  rfl

/-- `quarticRescaling` composed with `quarticRescalingInv` is the identity on `[0, ∞)`. -/
theorem quarticRescaling_quarticRescalingInv {u : ℝ} (hu : 0 ≤ u) :
    quarticRescaling (quarticRescalingInv u) = u := by
  have hpos : 0 < 1 + (2 / 3) * u := by linarith
  rw [quarticRescaling_apply, quarticRescalingInv_apply]
  have hmul : (2 / 3) * ((3 / 2) * Real.log (1 + (2 / 3) * u)) = Real.log (1 + (2 / 3) * u) := by
    ring
  rw [hmul, Real.exp_log hpos]
  ring

/-- `quarticRescalingInv` composed with `quarticRescaling` is the identity on `ℝ`. -/
theorem quarticRescalingInv_quarticRescaling (t : ℝ) :
    quarticRescalingInv (quarticRescaling t) = t := by
  rw [quarticRescalingInv_apply, quarticRescaling_apply]
  have harg : 1 + (2 / 3) * ((3 / 2) * (Real.exp ((2 / 3) * t) - 1)) = Real.exp ((2 / 3) * t) := by
    ring
  rw [harg, Real.log_exp]
  ring

/-- Discrete time grid `t_0 = 0`, `t_{k+1} = t_k + (r / 3) * (2 * t_k + 1)` generated by taking
maximal linear-stability step sizes `h_k = (r / 3) * (2 * t_k + 1)` for `\eqref{x3}`. -/
noncomputable def quarticLinStabTime (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => quarticLinStabTime r k + (r / 3) * (2 * quarticLinStabTime r k + 1)

/-- Initial grid time `quarticLinStabTime r 0 = 0`. -/
@[simp]
theorem quarticLinStabTime_zero (r : ℝ) : quarticLinStabTime r 0 = 0 := by
  rfl

/-- Recursive step `quarticLinStabTime r (k + 1)`. -/
@[simp]
theorem quarticLinStabTime_succ (r : ℝ) (k : ℕ) :
    quarticLinStabTime r (k + 1) =
      quarticLinStabTime r k + (r / 3) * (2 * quarticLinStabTime r k + 1) := by
  rfl

/-- Linear-stability step-size behavior for `\eqref{x3}`: with `h_k = (r / 3) * (2 * t_k + 1)`
(satisfying `h_k * ρ(t_k) = r`), `2 * t_k + 1` grows exponentially as `(1 + 2 * r / 3) ^ k`,
the continuous solution evaluated at `t_k` decays exponentially in `k`, and the rescaled time
per step `α⁻¹(t_k) / k` converges to `(3 / 2) * log (1 + 2 * r / 3) ∈ (0, r)`. -/
theorem quartic_linear_stability_exp_growth {r : ℝ} (hr : 0 < r) :
    (∀ k : ℕ, 2 * quarticLinStabTime r k + 1 = (1 + 2 * r / 3) ^ k) ∧
    (∀ k : ℕ, quarticObj (quarticSol (quarticLinStabTime r k)) - quarticObj 0 =
      (1 / 4) * (1 + 2 * r / 3) ^ (-2 * (k : ℤ))) ∧
    Tendsto (fun k : ℕ ↦ quarticRescalingInv (quarticLinStabTime r k) / (k : ℝ)) atTop
      (𝓝 ((3 / 2) * Real.log (1 + 2 * r / 3))) ∧
    0 < (3 / 2) * Real.log (1 + 2 * r / 3) ∧
    (3 / 2) * Real.log (1 + 2 * r / 3) < r := by
  set q : ℝ := 1 + 2 * r / 3
  have hq1 : 1 < q := by simp only [q]; linarith
  have hq0 : 0 < q := by linarith
  have hpow : ∀ k : ℕ, 2 * quarticLinStabTime r k + 1 = q ^ k := by
    intro k
    induction k with
    | zero => simp [q]
    | succ k ih =>
      rw [quarticLinStabTime_succ, pow_succ]
      have hfac : 2 * (quarticLinStabTime r k + (r / 3) * (2 * quarticLinStabTime r k + 1)) + 1 =
          (2 * quarticLinStabTime r k + 1) * q := by
        simp only [q]; ring
      rw [hfac, ih]
  have ht_nonneg : ∀ k : ℕ, 0 ≤ quarticLinStabTime r k := by
    intro k
    have h1 : (1 : ℝ) ≤ q ^ k := one_le_pow₀ hq1.le
    linarith [hpow k]
  have hval : ∀ k : ℕ, quarticObj (quarticSol (quarticLinStabTime r k)) - quarticObj 0 =
      (1 / 4) * q ^ (-2 * (k : ℤ)) := by
    intro k
    rw [quarticObj_sol_value (ht_nonneg k), hpow k]
    have hzk : q ^ (-2 * (k : ℤ)) = ((q ^ k) ^ 2)⁻¹ := by
      rw [show (-2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        pow_mul', sq]
    rw [hzk]
    ring
  have hlim : Tendsto (fun k : ℕ ↦ quarticRescalingInv (quarticLinStabTime r k) / (k : ℝ))
      atTop (𝓝 ((3 / 2) * Real.log q)) := by
    have hqinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
    have hqinv_nonneg : 0 ≤ q⁻¹ := inv_nonneg.2 hq0.le
    have hpow_zero : Tendsto (fun k : ℕ ↦ (q⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hqinv_nonneg hqinv_lt
    have hinner : Tendsto (fun k : ℕ ↦ (2 * (q⁻¹) ^ k + 1) / 3) atTop (𝓝 (1 / 3)) := by
      simpa using ((hpow_zero.const_mul 2).add (tendsto_const_nhds (x := (1 : ℝ)))).div_const 3
    have hlog_inner : Tendsto (fun k : ℕ ↦ Real.log ((2 * (q⁻¹) ^ k + 1) / 3))
        atTop (𝓝 (Real.log (1 / 3))) :=
      (Real.continuousAt_log (by norm_num : (1 / 3 : ℝ) ≠ 0)).tendsto.comp hinner
    have hdiv_zero : Tendsto
        (fun k : ℕ ↦ (3 / 2) * Real.log ((2 * (q⁻¹) ^ k + 1) / 3) / (k : ℝ))
        atTop (𝓝 0) :=
      (hlog_inner.const_mul (3 / 2 : ℝ)).div_atTop tendsto_natCast_atTop_atTop
    have hsum : Tendsto
        (fun k : ℕ ↦ (3 / 2) * Real.log q +
          (3 / 2) * Real.log ((2 * (q⁻¹) ^ k + 1) / 3) / (k : ℝ))
        atTop (𝓝 ((3 / 2) * Real.log q)) := by
      simpa using tendsto_const_nhds.add hdiv_zero
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [quarticRescalingInv_apply]
    have htk : quarticLinStabTime r k = (q ^ k - 1) / 2 := by linarith [hpow k]
    have harg : 1 + (2 / 3) * quarticLinStabTime r k = q ^ k * ((2 * (q⁻¹) ^ k + 1) / 3) := by
      rw [htk]
      have hmul : q ^ k * (q⁻¹) ^ k = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow]
      calc
        1 + (2 / 3) * ((q ^ k - 1) / 2) = (2 + q ^ k) / 3 := by ring
        _ = (2 * (q ^ k * (q⁻¹) ^ k) + q ^ k) / 3 := by rw [hmul]; ring
        _ = q ^ k * ((2 * (q⁻¹) ^ k + 1) / 3) := by ring
    have hfac_pos : 0 < (2 * (q⁻¹) ^ k + 1) / 3 := by positivity
    rw [harg, Real.log_mul (pow_pos hq0 k).ne' hfac_pos.ne', Real.log_pow]
    field_simp [hk_ne]
  have hlog_pos : 0 < (3 / 2) * Real.log q := by
    have := Real.log_pos hq1
    positivity
  have hlog_lt : (3 / 2) * Real.log q < r := by
    have hlt := Real.log_lt_sub_one_of_pos hq0 hq1.ne'
    simp only [q] at hlt ⊢
    linarith
  exact ⟨hpow, hval, hlim, hlog_pos, hlog_lt⟩

/-- Explicit Euler iteration `x_{k+1} = x_k - h_k * x_k ^ 3` on `\eqref{x3}` with `x_0 = 1` and
linear-stability step size `h_k = r / (3 * x_k ^ 2)`. -/
noncomputable def quarticExplicitEuler (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let x := quarticExplicitEuler r k
    x - (r / (3 * x ^ 2)) * x ^ 3

/-- Initial iterate `quarticExplicitEuler r 0 = 1`. -/
@[simp]
theorem quarticExplicitEuler_zero (r : ℝ) : quarticExplicitEuler r 0 = 1 := by
  rfl

/-- Recursive step `quarticExplicitEuler r (k + 1)`. -/
@[simp]
theorem quarticExplicitEuler_succ (r : ℝ) (k : ℕ) :
    quarticExplicitEuler r (k + 1) =
      quarticExplicitEuler r k -
        (r / (3 * (quarticExplicitEuler r k) ^ 2)) * (quarticExplicitEuler r k) ^ 3 := by
  rfl

/-- Explicit Euler on `\eqref{x3}` with linear-stability step size `h_k = r / (3 * x_k ^ 2)`
(`0 < r ≤ 2`) satisfies `h_k * (-3 * x_k ^ 2) = -r` (inside explicit Euler's stability region
`‖1 + z‖ ≤ 1`), `x_k = (1 - r / 3) ^ k`, and exponential objective decay
`f(x_k) - f(0) = (1 / 4) * (1 - r / 3) ^ (4 * k)`. -/
theorem quarticExplicitEuler_closed_form {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) (k : ℕ) :
    quarticExplicitEuler r k = (1 - r / 3) ^ k ∧
    quarticObj (quarticExplicitEuler r k) - quarticObj 0 = (1 / 4) * (1 - r / 3) ^ (4 * k) ∧
    ‖(1 : ℂ) + (-r : ℂ)‖ ≤ 1 := by
  have hbase : 0 < 1 - r / 3 := by linarith
  have hx : ∀ n : ℕ, quarticExplicitEuler r n = (1 - r / 3) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [quarticExplicitEuler_succ, ih, pow_succ]
      have hne : (1 - r / 3) ^ n ≠ 0 := (pow_pos hbase n).ne'
      field_simp [hne]
      ring
  refine ⟨hx k, ?_, ?_⟩
  · rw [hx k, quarticObj_apply, quarticObj_apply]
    rw [← pow_mul, mul_comm k 4]
    ring
  · have hcast : (1 : ℂ) + (-r : ℂ) = ((1 - r : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith

end Section51

/-! ### 2. Section 5.2: Piecewise power objective and shifted AGM ODE -/

section Section52

/-- Piecewise power objective `\eqref{fattouch}` on `ℝ` for `L > 0` and `c > 3`:
$f(x) = \frac{L(c-3)}{c(c-2)^2} |x|^c$ for $|x| \le 1$, extended linearly for $|x| > 1$. -/
noncomputable def fattouchObj (L c x : ℝ) : ℝ :=
  if |x| ≤ 1 then
    L * (c - 3) / (c * (c - 2) ^ 2) * |x| ^ c
  else
    L * (c - 3) / (c * (c - 2) ^ 2) * (c * (|x| - 1) + 1)

/-- Definitional unfolding of `fattouchObj`. -/
theorem fattouchObj_def (L c : ℝ) :
    fattouchObj L c = fun x ↦
      if |x| ≤ 1 then
        L * (c - 3) / (c * (c - 2) ^ 2) * |x| ^ c
      else
        L * (c - 3) / (c * (c - 2) ^ 2) * (c * (|x| - 1) + 1) := by
  rfl

/-- Pointwise evaluation of `fattouchObj`. -/
@[simp, grind =]
theorem fattouchObj_apply (L c x : ℝ) :
    fattouchObj L c x =
      if |x| ≤ 1 then
        L * (c - 3) / (c * (c - 2) ^ 2) * |x| ^ c
      else
        L * (c - 3) / (c * (c - 2) ^ 2) * (c * (|x| - 1) + 1) := by
  rfl

/-- `fattouchObj L c 0 = 0` for `c > 3`. -/
theorem fattouchObj_zero {L c : ℝ} (hc : 3 < c) : fattouchObj L c 0 = 0 := by
  have hc0 : c ≠ 0 := by linarith
  simp [fattouchObj_apply, Real.zero_rpow hc0]

/-- `fattouchObj L c` is even: `fattouchObj L c (-x) = fattouchObj L c x`. -/
theorem fattouchObj_neg (L c x : ℝ) : fattouchObj L c (-x) = fattouchObj L c x := by
  simp [fattouchObj_apply]

/-- `0` is a global minimizer of `fattouchObj L c` for `L > 0` and `c > 3`. -/
theorem fattouchObj_isMinOn {L c : ℝ} (hL : 0 < L) (hc : 3 < c) :
    IsMinOn (fattouchObj L c) Set.univ 0 := by
  intro x _
  change fattouchObj L c 0 ≤ fattouchObj L c x
  rw [fattouchObj_zero hc, fattouchObj_apply]
  have hC : 0 ≤ L * (c - 3) / (c * (c - 2) ^ 2) := by
    have h1 : 0 < c - 3 := by linarith
    have h2 : 0 < c := by linarith
    have h3 : 0 < (c - 2) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  split_ifs with hx
  · exact mul_nonneg hC (Real.rpow_nonneg (abs_nonneg x) c)
  · push Not at hx
    have hlin : 0 ≤ c * (|x| - 1) + 1 := by nlinarith
    exact mul_nonneg hC hlin

/-- Exact derivative of `fattouchObj L c` on `ℝ`. -/
noncomputable def fattouchGrad (L c x : ℝ) : ℝ :=
  L * (c - 3) / (c - 2) ^ 2 *
    if |x| ≤ 1 then
      if 0 ≤ x then |x| ^ (c - 1) else -(|x| ^ (c - 1))
    else
      if 0 ≤ x then 1 else -1

/-- Definitional unfolding of `fattouchGrad`. -/
theorem fattouchGrad_def (L c : ℝ) :
    fattouchGrad L c = fun x ↦
      L * (c - 3) / (c - 2) ^ 2 *
        if |x| ≤ 1 then
          if 0 ≤ x then |x| ^ (c - 1) else -(|x| ^ (c - 1))
        else
          if 0 ≤ x then 1 else -1 := by
  rfl

/-- Pointwise evaluation of `fattouchGrad`. -/
@[simp, grind =]
theorem fattouchGrad_apply (L c x : ℝ) :
    fattouchGrad L c x =
      L * (c - 3) / (c - 2) ^ 2 *
        if |x| ≤ 1 then
          if 0 ≤ x then |x| ^ (c - 1) else -(|x| ^ (c - 1))
        else
          if 0 ≤ x then 1 else -1 := by
  rfl

/-- `fattouchGrad L c` is odd: `fattouchGrad L c (-x) = -fattouchGrad L c x`. -/
theorem fattouchGrad_neg {L c : ℝ} (hc : 3 < c) (x : ℝ) :
    fattouchGrad L c (-x) = -fattouchGrad L c x := by
  rw [fattouchGrad_apply, fattouchGrad_apply, abs_neg]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : 0 ≤ -x := by linarith
    have hnot : ¬ (0 ≤ x) := not_le.2 hx
    by_cases hx1 : |x| ≤ 1 <;> simp only [hx1, hnx, hnot, ↓reduceIte] <;> ring
  · have hc1 : c - 1 ≠ 0 := by linarith
    simp [Real.zero_rpow hc1]
  · have hnx : ¬ (0 ≤ -x) := by linarith
    have hx0 : 0 ≤ x := hx.le
    by_cases hx1 : |x| ≤ 1 <;> simp only [hx1, hnx, hx0, ↓reduceIte] <;> ring

private theorem hasDerivAt_fattouchObj_nonneg {L c x : ℝ} (hc : 3 < c) (hx : 0 ≤ x) :
    HasDerivAt (fattouchObj L c) (fattouchGrad L c x) x := by
  set C : ℝ := L * (c - 3) / (c * (c - 2) ^ 2)
  have hc0 : c ≠ 0 := by linarith
  have hc1_pos : 0 < c - 1 := by linarith
  have hCc : C * c = L * (c - 3) / (c - 2) ^ 2 := by
    simp only [C]
    field_simp [hc0]
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hg0 : fattouchGrad L c 0 = 0 := by
      simp [fattouchGrad_apply, Real.zero_rpow hc1_pos.ne']
    rw [hg0, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ C * (t⁻¹ * |t| ^ c)) (𝓝[≠] 0) (𝓝 0) := by
      have hnorm : Tendsto (fun t : ℝ ↦ |C| * |t| ^ (c - 1)) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ |t| ^ (c - 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (c - 1))) := by
          simpa [Function.comp_def] using
            ((Real.continuous_rpow_const hc1_pos.le).comp continuous_abs).tendsto 0
        rw [Real.zero_rpow hc1_pos.ne'] at h1
        simpa using (h1.mono_left nhdsWithin_le_nhds).const_mul |C|
      refine squeeze_zero_norm' ?_ hnorm
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := ht
      have ht_abs_pos : 0 < |t| := abs_pos.2 ht_ne
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv,
        abs_of_nonneg (Real.rpow_nonneg ht_abs_pos.le c)]
      have hpow : |t|⁻¹ * |t| ^ c = |t| ^ (c - 1) := by
        calc
          |t|⁻¹ * |t| ^ c = |t| ^ (-1 : ℝ) * |t| ^ c := by rw [Real.rpow_neg_one]
          _ = |t| ^ (-1 + c) := (Real.rpow_add ht_abs_pos (-1) c).symm
          _ = |t| ^ (c - 1) := by congr 1; ring
      rw [hpow]
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    simp only [smul_eq_mul, zero_add]
    rw [fattouchObj_zero hc, sub_zero, fattouchObj_apply]
    simp only [ht.le, ↓reduceIte, C]
    ring
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hpow : HasDerivAt (fun y : ℝ ↦ C * y ^ c) (C * (c * x ^ (c - 1))) x :=
        (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).const_mul C
      have hev : fattouchObj L c =ᶠ[𝓝 x] fun y : ℝ ↦ C * y ^ c := by
        filter_upwards [Ioo_mem_nhds hx_pos hx1] with y hy
        have hC : L * (c - 3) / (c * (c - 2) ^ 2) = C := rfl
        simp only [fattouchObj_apply, abs_of_pos hy.1, hy.2.le, ↓reduceIte, hC]
      have hd := hpow.congr_of_eventuallyEq hev
      convert hd using 1
      simp only [fattouchGrad_apply, abs_of_pos hx_pos, hx1.le, hx_pos.le, ↓reduceIte, ← hCc]
      ring
    · have hval : fattouchGrad L c 1 = C * c := by
        simp only [fattouchGrad_apply, abs_one, le_rfl, zero_le_one, ↓reduceIte, Real.one_rpow,
          mul_one, hCc]
      rw [hval]
      have hleft : HasDerivWithinAt (fattouchObj L c) (C * c) (Set.Iic 1) 1 := by
        have hpow : HasDerivAt (fun y : ℝ ↦ C * y ^ c) (C * (c * (1 : ℝ) ^ (c - 1))) 1 :=
          (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).const_mul C
        have hpow' : HasDerivWithinAt (fun y : ℝ ↦ C * y ^ c) (C * c) (Set.Iic 1) 1 := by
          simpa [Real.one_rpow] using hpow.hasDerivWithinAt
        refine hpow'.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.2 le_rfl)
        filter_upwards
          [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))]
          with y hy
        have hy1 : y ≤ 1 := hy.1
        have hy0 : 0 < y := hy.2
        have hC : L * (c - 3) / (c * (c - 2) ^ 2) = C := rfl
        simp only [fattouchObj_apply, abs_of_pos hy0, hy1, ↓reduceIte, hC]
      have hright : HasDerivWithinAt (fattouchObj L c) (C * c) (Set.Ici 1) 1 := by
        have hlin : HasDerivAt (fun y : ℝ ↦ C * (c * (y - 1) + 1)) (C * c) 1 := by
          have h1 : HasDerivAt (fun y : ℝ ↦ c * (y - 1) + 1) c 1 := by
            simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul c).add_const 1
          exact h1.const_mul C
        refine hlin.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.2 le_rfl)
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hy1 : (1 : ℝ) ≤ y := hy
        have hy_pos : 0 < y := by linarith
        rw [fattouchObj_apply, abs_of_pos hy_pos]
        rcases hy1.eq_or_lt with rfl | hgt
        · simp [C]
        · simp only [not_le.2 hgt, ↓reduceIte]; rfl
      have huniv : Set.Iic (1 : ℝ) ∪ Set.Ici 1 = Set.univ := Set.Iic_union_Ici
      have hu : HasDerivWithinAt (fattouchObj L c) (C * c) (Set.Iic 1 ∪ Set.Ici 1) 1 :=
        hleft.union hright
      rwa [huniv, hasDerivWithinAt_univ] at hu
    · have hlin : HasDerivAt (fun y : ℝ ↦ C * (c * (y - 1) + 1)) (C * c) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ c * (y - 1) + 1) c x := by
          simpa using (((hasDerivAt_id x).sub_const 1).const_mul c).add_const 1
        exact h1.const_mul C
      have hev : fattouchObj L c =ᶠ[𝓝 x] fun y : ℝ ↦ C * (c * (y - 1) + 1) := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        have hy1 : 1 < y := hy
        have hy_pos : 0 < y := by linarith
        have hC : L * (c - 3) / (c * (c - 2) ^ 2) = C := rfl
        simp only [fattouchObj_apply, abs_of_pos hy_pos, not_le.2 hy1, ↓reduceIte, hC]
      have hd := hlin.congr_of_eventuallyEq hev
      convert hd using 1
      simp only [fattouchGrad_apply, abs_of_pos hx_pos, not_le.2 hx1, hx_pos.le, ↓reduceIte,
        mul_one, hCc]

/-- `fattouchObj L c` is differentiable everywhere on `ℝ` with derivative `fattouchGrad L c`. -/
theorem hasDerivAt_fattouchObj {L c : ℝ} (hc : 3 < c) (x : ℝ) :
    HasDerivAt (fattouchObj L c) (fattouchGrad L c x) x := by
  rcases le_total 0 x with hx | hx
  · exact hasDerivAt_fattouchObj_nonneg hc hx
  · have hnx : 0 ≤ -x := by linarith
    have hd := (hasDerivAt_fattouchObj_nonneg (L := L) hc hnx).comp x (hasDerivAt_neg x)
    have heq : (fun y : ℝ ↦ fattouchObj L c (-y)) = fattouchObj L c :=
      funext (fattouchObj_neg L c)
    change HasDerivAt (fun y : ℝ ↦ fattouchObj L c (-y)) _ x at hd
    rw [heq, fattouchGrad_neg hc x] at hd
    convert hd using 1
    ring

/-- Gradient of `fattouchObj L c` on `ℝ` equals `fattouchGrad L c`. -/
@[simp]
theorem fattouchObj_gradient {L c : ℝ} (hc : 3 < c) (x : ℝ) :
    gradient (fattouchObj L c) x = fattouchGrad L c x :=
  gradient_eq_of_hasDerivAt (hasDerivAt_fattouchObj hc x)

private noncomputable def fattouchPhi (c x : ℝ) : ℝ :=
  if |x| ≤ 1 then
    if 0 ≤ x then |x| ^ (c - 1) else -(|x| ^ (c - 1))
  else
    if 0 ≤ x then 1 else -1

private theorem fattouchGrad_eq_mul_phi (L c x : ℝ) :
    fattouchGrad L c x = L * (c - 3) / (c - 2) ^ 2 * fattouchPhi c x := by
  rfl

private theorem fattouchPhi_neg {c : ℝ} (hc : 3 < c) (x : ℝ) :
    fattouchPhi c (-x) = -fattouchPhi c x := by
  simp only [fattouchPhi, abs_neg]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : 0 ≤ -x := by linarith
    have hnot : ¬ (0 ≤ x) := not_le.2 hx
    by_cases hx1 : |x| ≤ 1 <;> simp only [hx1, hnx, hnot, ↓reduceIte] <;> ring
  · have hc1 : c - 1 ≠ 0 := by linarith
    simp [Real.zero_rpow hc1]
  · have hnx : ¬ (0 ≤ -x) := by linarith
    have hx0 : 0 ≤ x := hx.le
    by_cases hx1 : |x| ≤ 1 <;> simp only [hx1, hnx, hx0, ↓reduceIte]

private theorem fattouchPhi_nonneg {c x : ℝ} (hx : 0 ≤ x) : 0 ≤ fattouchPhi c x := by
  simp only [fattouchPhi, hx, ↓reduceIte]
  split_ifs
  · exact Real.rpow_nonneg (abs_nonneg x) _
  · exact zero_le_one

private theorem fattouchPhi_mono_nonneg {c x y : ℝ} (hc : 3 < c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    fattouchPhi c x ≤ fattouchPhi c y := by
  have hy : 0 ≤ y := hx.trans hxy
  have hc1 : 0 ≤ c - 1 := by linarith
  simp only [fattouchPhi, hx, hy, ↓reduceIte, abs_of_nonneg hx, abs_of_nonneg hy]
  split_ifs with hx1 hy1 hy1
  · exact Real.rpow_le_rpow hx hxy hc1
  · calc
      x ^ (c - 1) ≤ 1 ^ (c - 1) := Real.rpow_le_rpow hx hx1 hc1
      _ = 1 := Real.one_rpow _
  · linarith
  · exact le_rfl

private theorem monotone_fattouchPhi {c : ℝ} (hc : 3 < c) : Monotone (fattouchPhi c) := by
  intro x y hxy
  rcases le_total 0 x with hx | hx
  · exact fattouchPhi_mono_nonneg hc hx hxy
  · rcases le_total 0 y with hy | hy
    · have h1 : fattouchPhi c x ≤ 0 := by
        have := fattouchPhi_nonneg (c := c) (show 0 ≤ -x by linarith)
        rw [fattouchPhi_neg hc] at this
        linarith
      exact h1.trans (fattouchPhi_nonneg hy)
    · have hmono := fattouchPhi_mono_nonneg hc (show 0 ≤ -y by linarith) (show -y ≤ -x by linarith)
      rw [fattouchPhi_neg hc, fattouchPhi_neg hc] at hmono
      linarith

private theorem rpow_sub_le_of_Icc {c x y : ℝ} (hc : 3 < c) (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy1 : y ≤ 1) : y ^ (c - 1) - x ^ (c - 1) ≤ (c - 1) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hc1 : 0 < c - 1 := by linarith
  have hc2 : 0 < c - 2 := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (c - 1)) (Set.Icc x y) :=
    (Real.continuous_rpow_const hc1.le).continuousOn
  have hdiff : ∀ t ∈ Set.Ioo x y,
      HasDerivAt (fun s : ℝ ↦ s ^ (c - 1)) ((c - 1) * t ^ (c - 2)) t := by
    intro t ht
    have ht_pos : 0 < t := hx0.trans_lt ht.1
    have hd := Real.hasDerivAt_rpow_const (p := c - 1) (Or.inl ht_pos.ne')
    convert hd using 1
    congr 2
    ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (c - 1))
    (fun t ↦ (c - 1) * t ^ (c - 2)) hlt hcont hdiff
  have hξ_pos : 0 < ξ := hx0.trans_lt hξ.1
  have hξ_le1 : ξ ≤ 1 := hξ.2.le.trans hy1
  have hpow_le : ξ ^ (c - 2) ≤ 1 := by
    calc
      ξ ^ (c - 2) ≤ 1 ^ (c - 2) := Real.rpow_le_rpow hξ_pos.le hξ_le1 hc2.le
      _ = 1 := Real.one_rpow _
  have hslope' : y ^ (c - 1) - x ^ (c - 1) = (c - 1) * ξ ^ (c - 2) * (y - x) := by
    have hne : y - x ≠ 0 := (sub_pos.2 hlt).ne'
    field_simp [hne] at hslope
    linarith
  rw [hslope']
  have hmul : (c - 1) * ξ ^ (c - 2) ≤ c - 1 := by nlinarith
  exact mul_le_mul_of_nonneg_right hmul (sub_nonneg.2 hxy)

private theorem fattouchPhi_sub_le_nonneg {c x y : ℝ} (hc : 3 < c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    fattouchPhi c y - fattouchPhi c x ≤ (c - 1) * (y - x) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hc1 : 0 < c - 1 := by linarith
  simp only [fattouchPhi, hx, hy, ↓reduceIte, abs_of_nonneg hx, abs_of_nonneg hy]
  split_ifs with hy1 hx1 hx1
  · exact rpow_sub_le_of_Icc hc hx hxy hy1
  · linarith
  · have h1 := rpow_sub_le_of_Icc hc hx hx1 le_rfl
    rw [Real.one_rpow] at h1
    push Not at hy1
    nlinarith
  · rw [sub_self]
    positivity

private theorem fattouchPhi_lipschitz {c : ℝ} (hc : 3 < c) (x y : ℝ) :
    |fattouchPhi c x - fattouchPhi c y| ≤ (c - 1) * |x - y| := by
  have hstep : ∀ a b : ℝ, a ≤ b → fattouchPhi c b - fattouchPhi c a ≤ (c - 1) * (b - a) := by
    intro a b hab
    rcases le_total 0 a with ha | ha
    · exact fattouchPhi_sub_le_nonneg hc ha hab
    · rcases le_total 0 b with hb | hb
      · have h1 := fattouchPhi_sub_le_nonneg hc le_rfl hb
        have h2 := fattouchPhi_sub_le_nonneg hc le_rfl (show 0 ≤ -a by linarith)
        have h0 : fattouchPhi c 0 = 0 := by
          have hc1 : c - 1 ≠ 0 := by linarith
          simp [fattouchPhi, Real.zero_rpow hc1]
        rw [h0, sub_zero, sub_zero] at h1 h2
        rw [fattouchPhi_neg hc] at h2
        linarith
      · have h1 := fattouchPhi_sub_le_nonneg hc (show 0 ≤ -b by linarith)
          (show -b ≤ -a by linarith)
        rw [fattouchPhi_neg hc, fattouchPhi_neg hc] at h1
        linarith
  rcases le_total x y with hxy | hyx
  · have hmono : fattouchPhi c x ≤ fattouchPhi c y := monotone_fattouchPhi hc hxy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hmono), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hxy)]
    exact hstep x y hxy
  · have hmono : fattouchPhi c y ≤ fattouchPhi c x := monotone_fattouchPhi hc hyx
    rw [abs_of_nonneg (sub_nonneg.2 hmono), abs_of_nonneg (sub_nonneg.2 hyx)]
    exact hstep y x hyx

/-- `fattouchObj L c` belongs to $\mathcal{S}_{0, L}$ (convex and `L`-smooth) for `L > 0` and
`c > 3`. -/
theorem fattouchObj_smoothStronglyConvex {L c : ℝ} (hL : 0 < L) (hc : 3 < c) :
    SmoothStronglyConvex 0 L (fattouchObj L c) := by
  rw [smoothStronglyConvex_iff, strongConvexOn_zero, TauCeti.hasLipschitzGrad_iff]
  have hC : 0 ≤ L * (c - 3) / (c - 2) ^ 2 := by
    have h1 : 0 < c - 3 := by linarith
    have h2 : 0 < (c - 2) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  have hmono : Monotone (fattouchGrad L c) := by
    intro x y hxy
    rw [fattouchGrad_eq_mul_phi, fattouchGrad_eq_mul_phi]
    exact mul_le_mul_of_nonneg_left (monotone_fattouchPhi hc hxy) hC
  have hconv : ConvexOn ℝ Set.univ (fattouchObj L c) := by
    refine Monotone.convexOn_univ_of_deriv
      (fun x ↦ (hasDerivAt_fattouchObj hc x).differentiableAt) ?_
    rwa [show deriv (fattouchObj L c) = fattouchGrad L c from
      funext fun x ↦ (hasDerivAt_fattouchObj hc x).deriv]
  refine ⟨hconv, hL.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [fattouchObj_gradient hc x]
    convert (hasDerivAt_fattouchObj hc x).hasFDerivAt using 1
    ext
    simp
  · rw [fattouchObj_gradient hc x, fattouchObj_gradient hc y, Real.norm_eq_abs, Real.norm_eq_abs,
      fattouchGrad_eq_mul_phi, fattouchGrad_eq_mul_phi, ← mul_sub, abs_mul, abs_of_nonneg hC]
    have hlip := fattouchPhi_lipschitz hc x y
    have hconst : L * (c - 3) / (c - 2) ^ 2 * (c - 1) ≤ L := by
      have hd : 0 < (c - 2) ^ 2 := sq_pos_of_pos (by linarith)
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      have hsub : (c - 3) * (c - 1) = (c - 2) ^ 2 - 1 := by ring
      nlinarith
    calc
      L * (c - 3) / (c - 2) ^ 2 * |fattouchPhi c x - fattouchPhi c y|
          ≤ L * (c - 3) / (c - 2) ^ 2 * ((c - 1) * |x - y|) :=
        mul_le_mul_of_nonneg_left hlip hC
      _ = L * (c - 3) / (c - 2) ^ 2 * (c - 1) * |x - y| := by ring
      _ ≤ L * |x - y| := mul_le_mul_of_nonneg_right hconst (abs_nonneg _)

/-- On `(0, 1)`, `fattouchObj L c` is `C^2` with exact second derivative
`L * (c - 3) * (c - 1) / (c - 2) ^ 2 * x ^ (c - 2)`. -/
theorem fattouchObj_contDiffAt_Ioo {L c x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    ContDiffAt ℝ 2 (fattouchObj L c) x ∧
      deriv (fattouchGrad L c) x = L * (c - 3) * (c - 1) / (c - 2) ^ 2 * x ^ (c - 2) := by
  set C : ℝ := L * (c - 3) / (c * (c - 2) ^ 2)
  have hev_f : fattouchObj L c =ᶠ[𝓝 x] fun y : ℝ ↦ C * y ^ c := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hC : L * (c - 3) / (c * (c - 2) ^ 2) = C := rfl
    simp only [fattouchObj_apply, abs_of_pos hy.1, hy.2.le, ↓reduceIte, hC]
  have hc2 : ContDiffAt ℝ 2 (fattouchObj L c) x := by
    have hpow : ContDiffAt ℝ 2 (fun y : ℝ ↦ C * y ^ c) x :=
      contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hx.1.ne')
    exact hpow.congr_of_eventuallyEq hev_f
  have hev_g : fattouchGrad L c =ᶠ[𝓝 x] fun y : ℝ ↦ L * (c - 3) / (c - 2) ^ 2 * y ^ (c - 1) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    simp only [fattouchGrad_apply, abs_of_pos hy.1, hy.2.le, hy.1.le, ↓reduceIte]
  have hdg : HasDerivAt (fattouchGrad L c)
      (L * (c - 3) * (c - 1) / (c - 2) ^ 2 * x ^ (c - 2)) x := by
    have hpow : HasDerivAt (fun y : ℝ ↦ L * (c - 3) / (c - 2) ^ 2 * y ^ (c - 1))
        (L * (c - 3) / (c - 2) ^ 2 * ((c - 1) * x ^ (c - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (p := c - 1) (Or.inl hx.1.ne')).const_mul _
    have hcongr := hpow.congr_of_eventuallyEq hev_g
    convert hcongr using 1
    have hsub : c - 1 - 1 = c - 2 := by ring
    rw [hsub]
    ring
  exact ⟨hc2, hdg.deriv⟩

/-- Explicit trajectory $x(t) = (2 / (t + 2))^{2 / (c - 2)}$ from Section 5.2 (L1070). -/
noncomputable def fattouchSol (c t : ℝ) : ℝ :=
  (2 / (t + 2)) ^ (2 / (c - 2))

/-- Definitional unfolding of `fattouchSol`. -/
theorem fattouchSol_def (c : ℝ) : fattouchSol c = fun t ↦ (2 / (t + 2)) ^ (2 / (c - 2)) := by
  rfl

/-- Pointwise evaluation of `fattouchSol`. -/
@[simp, grind =]
theorem fattouchSol_apply (c t : ℝ) : fattouchSol c t = (2 / (t + 2)) ^ (2 / (c - 2)) := by
  rfl

private theorem fattouchSol_mem_Ioo {c t : ℝ} (hc : 3 < c) (ht : 0 < t) :
    fattouchSol c t ∈ Set.Ioo 0 1 := by
  have hp : 0 < 2 / (c - 2) := div_pos two_pos (by linarith)
  have hbase_pos : 0 < 2 / (t + 2) := div_pos two_pos (by linarith)
  have hbase_lt1 : 2 / (t + 2) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  rw [fattouchSol_apply]
  refine ⟨Real.rpow_pos_of_pos hbase_pos _, ?_⟩
  exact Real.rpow_lt_one hbase_pos.le hbase_lt1 hp

private theorem fattouchSol_eq_mul_rpow {c t : ℝ} (ht : 0 < t + 2) :
    fattouchSol c t = (2 : ℝ) ^ (2 / (c - 2)) * (t + 2) ^ (-(2 / (c - 2))) := by
  rw [fattouchSol_apply, Real.div_rpow (by norm_num) ht.le, div_eq_mul_inv, Real.rpow_neg ht.le]

private theorem hasDerivAt_fattouchSol {c t : ℝ} (hc : 3 < c) (ht : 0 < t + 2) :
    HasDerivAt (fattouchSol c) (-(2 / ((c - 2) * (t + 2))) * fattouchSol c t) t := by
  set p : ℝ := 2 / (c - 2)
  have hev : fattouchSol c =ᶠ[𝓝 t] fun s : ℝ ↦ (2 : ℝ) ^ p * (s + 2) ^ (-p) := by
    filter_upwards [Ioi_mem_nhds (show -2 < t by linarith)] with s hs
    have hs' : -2 < s := hs
    exact fattouchSol_eq_mul_rpow (by linarith)
  have hlin : HasDerivAt (fun s : ℝ ↦ s + 2) 1 t := (hasDerivAt_id t).add_const 2
  have hpow : HasDerivAt (fun s : ℝ ↦ (s + 2) ^ (-p)) ((-p) * (t + 2) ^ (-p - 1) * 1) t :=
    HasDerivAt.comp (h := fun s ↦ s + 2) t
      (Real.hasDerivAt_rpow_const (x := t + 2) (p := -p) (Or.inl ht.ne')) hlin
  have hmul := (hpow.const_mul ((2 : ℝ) ^ p)).congr_of_eventuallyEq hev
  convert hmul using 1
  rw [fattouchSol_eq_mul_rpow ht]
  have hsplit : (t + 2) ^ (-p - 1) = (t + 2) ^ (-p) * (t + 2)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
  rw [hsplit]
  have hc2 : c - 2 ≠ 0 := by linarith
  simp only [p]
  field_simp [hc2, ht.ne']

private theorem hasDerivAt_deriv_fattouchSol {c t : ℝ} (hc : 3 < c) (ht : 0 < t + 2) :
    HasDerivAt (deriv (fattouchSol c))
      (2 * c / ((c - 2) ^ 2 * (t + 2) ^ 2) * fattouchSol c t) t := by
  have hev : deriv (fattouchSol c) =ᶠ[𝓝 t]
      fun s : ℝ ↦ -(2 / (c - 2)) * ((s + 2)⁻¹ * fattouchSol c s) := by
    filter_upwards [Ioi_mem_nhds (show -2 < t by linarith)] with s hs
    have hs' : -2 < s := hs
    rw [(hasDerivAt_fattouchSol hc (by linarith)).deriv]
    have hc2 : c - 2 ≠ 0 := by linarith
    have hs2 : s + 2 ≠ 0 := by linarith
    field_simp [hc2, hs2]
  have hinv : HasDerivAt (fun s : ℝ ↦ (s + 2)⁻¹) (-((t + 2) ^ 2)⁻¹) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s + 2) 1 t := (hasDerivAt_id t).add_const 2
    convert h1.inv ht.ne' using 1
    ring
  have hprod := hinv.mul (hasDerivAt_fattouchSol hc ht)
  have hmul := (hprod.const_mul (-(2 / (c - 2)))).congr_of_eventuallyEq hev
  convert hmul using 1
  have hc2 : c - 2 ≠ 0 := by linarith
  field_simp [hc2, ht.ne']
  ring

private theorem fattouchSol_rpow_sub_two {c t : ℝ} (hc : 3 < c) (ht : 0 < t + 2) :
    (fattouchSol c t) ^ (c - 2) = 4 / (t + 2) ^ 2 := by
  have hbase : 0 ≤ 2 / (t + 2) := div_nonneg (by norm_num) ht.le
  have hc2 : c - 2 ≠ 0 := by linarith
  rw [fattouchSol_apply, ← Real.rpow_mul hbase, div_mul_cancel₀ 2 hc2, Real.rpow_two, div_pow]
  norm_num

private theorem fattouchObj_gradient_at_sol {L c t : ℝ} (hc : 3 < c) (ht : 0 < t) :
    gradient (fattouchObj L c) (fattouchSol c t) =
      L * (4 * (c - 3) / ((c - 2) ^ 2 * (t + 2) ^ 2)) * fattouchSol c t := by
  have hmem := fattouchSol_mem_Ioo hc ht
  simp only [fattouchObj_gradient hc, fattouchGrad_apply, abs_of_pos hmem.1, hmem.2.le, hmem.1.le,
    ↓reduceIte]
  have hpow : (fattouchSol c t) ^ (c - 1) = (fattouchSol c t) ^ (c - 2) * fattouchSol c t := by
    calc
      (fattouchSol c t) ^ (c - 1) = (fattouchSol c t) ^ ((c - 2) + 1) := by congr 1; ring
      _ = (fattouchSol c t) ^ (c - 2) * (fattouchSol c t) ^ (1 : ℝ) :=
        Real.rpow_add hmem.1 (c - 2) 1
      _ = (fattouchSol c t) ^ (c - 2) * fattouchSol c t := by rw [Real.rpow_one]
  rw [hpow, fattouchSol_rpow_sub_two hc (by linarith)]
  have hc2 : c - 2 ≠ 0 := by linarith
  have ht2 : t + 2 ≠ 0 := by linarith
  field_simp [hc2, ht2]

/-- Shifted second-order AGM ODE satisfied by `fattouchSol c` for all `L > 0`, `c > 3`, `t > 0`:
$\ddot{x}(t) + \frac{3}{t+2}\dot{x}(t) + \frac{1}{L}\nabla f(x(t)) = 0$. -/
theorem fattouchSol_solves_shifted_second_order {L c t : ℝ} (hL : 0 < L) (hc : 3 < c)
    (ht : 0 < t) :
    deriv (deriv (fattouchSol c)) t + (3 / (t + 2)) * deriv (fattouchSol c) t +
      (1 / L) * gradient (fattouchObj L c) (fattouchSol c t) = 0 := by
  have ht2 : 0 < t + 2 := by linarith
  have hc2 : c - 2 ≠ 0 := by linarith
  rw [(hasDerivAt_deriv_fattouchSol hc ht2).deriv, (hasDerivAt_fattouchSol hc ht2).deriv,
    fattouchObj_gradient_at_sol hc ht]
  field_simp [hL.ne', hc2, ht2.ne']
  ring

/-- Case-1 erratum counterexample (L1060–1071): for every `L > 0`, `c > 3`, and `t > 0`,
`fattouchSol c` fails the unshifted 1-essential AGM ODE `\eqref{NAG2}` with strictly negative
residual `-(12 / ((c - 2) * t * (t + 2) ^ 2)) * fattouchSol c t`. -/
theorem fattouchSol_fails_unshifted_nag {L c t : ℝ} (hL : 0 < L) (hc : 3 < c) (ht : 0 < t) :
    deriv (deriv (fattouchSol c)) t + (3 / t) * deriv (fattouchSol c) t +
        (1 / L) * gradient (fattouchObj L c) (fattouchSol c t) =
      -(12 / ((c - 2) * t * (t + 2) ^ 2)) * fattouchSol c t ∧
    deriv (deriv (fattouchSol c)) t + (3 / t) * deriv (fattouchSol c) t +
        (1 / L) * gradient (fattouchObj L c) (fattouchSol c t) < 0 := by
  have ht2 : 0 < t + 2 := by linarith
  have hc2 : 0 < c - 2 := by linarith
  have hshifted := fattouchSol_solves_shifted_second_order hL hc ht
  have hd1 := (hasDerivAt_fattouchSol hc ht2).deriv
  have heq : deriv (deriv (fattouchSol c)) t + (3 / t) * deriv (fattouchSol c) t +
        (1 / L) * gradient (fattouchObj L c) (fattouchSol c t) =
      -(12 / ((c - 2) * t * (t + 2) ^ 2)) * fattouchSol c t := by
    have hdiff : deriv (deriv (fattouchSol c)) t + (3 / t) * deriv (fattouchSol c) t +
          (1 / L) * gradient (fattouchObj L c) (fattouchSol c t) =
        (3 / t - 3 / (t + 2)) * deriv (fattouchSol c) t := by
      linarith
    rw [hdiff, hd1]
    field_simp [hc2.ne', ht.ne', ht2.ne']
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hx_pos : 0 < fattouchSol c t := (fattouchSol_mem_Ioo hc ht).1
  have hcoeff : 0 < 12 / ((c - 2) * t * (t + 2) ^ 2) := by positivity
  nlinarith

/-- Shifted 1-essential AGM first-order vector field on `ℝ × ℝ`:
$\dot{x} = \frac{2}{t+2}(v - x)$, $\dot{v} = -\frac{t+2}{2L} \nabla f(x)$. -/
noncomputable def shiftedNagVec (L : ℝ) (f : ℝ → ℝ) (y : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((2 / (t + 2)) * (y.2 - y.1), -((t + 2) / (2 * L)) * gradient f y.1)

/-- Definitional unfolding of `shiftedNagVec`. -/
theorem shiftedNagVec_def (L : ℝ) (f : ℝ → ℝ) :
    shiftedNagVec L f =
      fun y t ↦ ((2 / (t + 2)) * (y.2 - y.1), -((t + 2) / (2 * L)) * gradient f y.1) := by
  rfl

/-- Pointwise evaluation of `shiftedNagVec`. -/
@[simp, grind =]
theorem shiftedNagVec_apply (L : ℝ) (f : ℝ → ℝ) (y : ℝ × ℝ) (t : ℝ) :
    shiftedNagVec L f y t =
      ((2 / (t + 2)) * (y.2 - y.1), -((t + 2) / (2 * L)) * gradient f y.1) := by
  rfl

/-- Momentum trajectory $v(t) = \frac{c - 3}{c - 2} x(t)$ paired with `fattouchSol c`. -/
noncomputable def fattouchV (c t : ℝ) : ℝ :=
  ((c - 3) / (c - 2)) * fattouchSol c t

/-- Definitional unfolding of `fattouchV`. -/
theorem fattouchV_def (c : ℝ) : fattouchV c = fun t ↦ ((c - 3) / (c - 2)) * fattouchSol c t := by
  rfl

/-- Pointwise evaluation of `fattouchV`. -/
@[simp, grind =]
theorem fattouchV_apply (c t : ℝ) : fattouchV c t = ((c - 3) / (c - 2)) * fattouchSol c t := by
  rfl

/-- Sharp repair for `\eqref{NAG2}`: `(fattouchSol c, fattouchV c)` is a global ODE solution of
`shiftedNagVec L (fattouchObj L c)` with initial state `(1, (c - 3) / (c - 2))`. -/
theorem isOdeSolution_fattouch_shifted {L c : ℝ} (hL : 0 < L) (hc : 3 < c) :
    IsOdeSolution (shiftedNagVec L (fattouchObj L c)) (1, (c - 3) / (c - 2))
      (fun t ↦ (fattouchSol c t, fattouchV c t)) := by
  rw [isOdeSolution_iff]
  have hc2 : c - 2 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · ext
    · simp [fattouchSol_apply]
    · simp [fattouchV_apply, fattouchSol_apply]
  · have hcx : ContinuousAt (fattouchSol c) 0 :=
      (hasDerivAt_fattouchSol hc (by norm_num)).continuousAt
    have hcv : ContinuousAt (fattouchV c) 0 :=
      continuousAt_const.mul hcx
    exact (hcx.prodMk hcv).continuousWithinAt
  · intro t ht
    have ht_pos : 0 < t := Set.mem_Ioi.1 ht
    have ht2 : 0 < t + 2 := by linarith
    have hdx : HasDerivAt (fattouchSol c)
        ((2 / (t + 2)) * (fattouchV c t - fattouchSol c t)) t := by
      convert hasDerivAt_fattouchSol hc ht2 using 1
      rw [fattouchV_apply]
      field_simp [hc2, ht2.ne']
      ring
    have hdv : HasDerivAt (fattouchV c)
        (-((t + 2) / (2 * L)) * gradient (fattouchObj L c) (fattouchSol c t)) t := by
      have h1 : HasDerivAt (fattouchV c)
          (((c - 3) / (c - 2)) * (-(2 / ((c - 2) * (t + 2))) * fattouchSol c t)) t :=
        (hasDerivAt_fattouchSol hc ht2).const_mul ((c - 3) / (c - 2))
      convert h1 using 1
      rw [fattouchObj_gradient_at_sol hc ht_pos]
      field_simp [hL.ne', hc2, ht2.ne']
      ring
    convert (hdx.hasFDerivAt.prodMk hdv.hasFDerivAt).hasDerivAt.hasDerivWithinAt using 1
    simp [shiftedNagVec_apply]

/-- Objective value along `fattouchSol c` (L1074):
$f(x(t)) - f(0) = \frac{L(c-3)}{c(c-2)^2} \left(\frac{2}{t+2}\right)^{\frac{2c}{c-2}}$ for
$t \ge 0$. -/
theorem fattouchObj_sol_value {L c t : ℝ} (hc : 3 < c) (ht : 0 ≤ t) :
    fattouchObj L c (fattouchSol c t) - fattouchObj L c 0 =
      (L * (c - 3) / (c * (c - 2) ^ 2)) * (2 / (t + 2)) ^ (2 * c / (c - 2)) := by
  have hp : 0 ≤ 2 / (c - 2) := div_nonneg (by norm_num) (by linarith)
  have hbase_pos : 0 < 2 / (t + 2) := div_pos two_pos (by linarith)
  have hbase_le1 : 2 / (t + 2) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hsol_pos : 0 < fattouchSol c t := Real.rpow_pos_of_pos hbase_pos _
  have hsol_le1 : fattouchSol c t ≤ 1 := Real.rpow_le_one hbase_pos.le hbase_le1 hp
  have habs : |fattouchSol c t| ≤ 1 := by rwa [abs_of_pos hsol_pos]
  rw [fattouchObj_zero hc, sub_zero, fattouchObj_apply]
  split_ifs
  rw [abs_of_pos hsol_pos, fattouchSol_apply, ← Real.rpow_mul hbase_pos.le]
  congr 2
  ring

/-- The decay exponent `2 * c / (c - 2)` tends to `2` as `c → ∞` (L1076). -/
theorem tendsto_fattouch_exponent :
    Tendsto (fun c : ℝ ↦ 2 * c / (c - 2)) atTop (𝓝 2) := by
  have hinv : Tendsto (fun c : ℝ ↦ c⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun c : ℝ ↦ 2 / (1 - 2 * c⁻¹)) atTop (𝓝 2) := by
    have hden : Tendsto (fun c : ℝ ↦ 1 - 2 * c⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul 2)
    have hdiv : Tendsto (fun c : ℝ ↦ 2 / (1 - 2 * c⁻¹)) atTop (𝓝 (2 / 1)) :=
      (tendsto_const_nhds (x := (2 : ℝ))).div hden one_ne_zero
    simpa using hdiv
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with c hc
  have hc0 : c ≠ 0 := by linarith
  have hc2 : c - 2 ≠ 0 := by linarith
  field_simp [hc0, hc2]

/-- Jacobian spectral radius along the shifted AGM trajectory for `fattouchObj L c` satisfies
$\rho(\partial g[f]/\partial y) \le \frac{2}{t + 2} = O(1 / t)$ for all `t > 0` (L1078). -/
theorem vecFieldSpectralRadius_fattouch_O_inv_t {L c t : ℝ} (hL : 0 < L) (hc : 3 < c)
    (ht : 0 < t) :
    vecFieldSpectralRadius (shiftedNagVec L (fattouchObj L c))
      (fattouchSol c t, fattouchV c t) t ≤ 2 / (t + 2) := by
  have ht2 : 0 < t + 2 := by linarith
  have hmem := fattouchSol_mem_Ioo hc ht
  have hcf := fattouchObj_contDiffAt_Ioo (L := L) (c := c) hmem
  set x : ℝ := fattouchSol c t
  set h : ℝ := L * (c - 3) * (c - 1) / (c - 2) ^ 2 * x ^ (c - 2)
  have hgrad_deriv : HasDerivAt (gradient (fattouchObj L c)) h x := by
    have heq : gradient (fattouchObj L c) = fattouchGrad L c :=
      funext (fattouchObj_gradient hc)
    rw [heq]
    have hdiff : DifferentiableAt ℝ (fattouchGrad L c) x := by
      have hfd := hcf.1.hasFDerivAt_gradient
      rw [heq] at hfd
      exact hfd.differentiableAt
    simpa [h, hcf.2] using hdiff.hasDerivAt
  have hjac : vecFieldJacobian (shiftedNagVec L (fattouchObj L c))
      (x, fattouchV c t) t =
      blockTwoOp (h • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
        (-(2 / (t + 2))) (2 / (t + 2)) (-((t + 2) / (2 * L))) 0 0 0 := by
    have hfst : HasFDerivAt (fun y : ℝ × ℝ ↦ (2 / (t + 2)) * (y.2 - y.1))
        ((2 / (t + 2)) • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ))
        (x, fattouchV c t) :=
      ((hasFDerivAt_snd (𝕜 := ℝ)).sub (hasFDerivAt_fst (𝕜 := ℝ))).const_smul (2 / (t + 2))
    have hgrad_fderiv : HasFDerivAt (fun y : ℝ × ℝ ↦ gradient (fattouchObj L c) y.1)
        ((h • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
        (x, fattouchV c t) := by
      have h1 : HasFDerivAt (gradient (fattouchObj L c)) (h • ContinuousLinearMap.id ℝ ℝ) x := by
        convert hgrad_deriv.hasFDerivAt using 1
        ext
        simp
      exact h1.comp (x, fattouchV c t) (hasFDerivAt_fst (𝕜 := ℝ))
    have hsnd : HasFDerivAt
        (fun y : ℝ × ℝ ↦ -((t + 2) / (2 * L)) * gradient (fattouchObj L c) y.1)
        (-((t + 2) / (2 * L)) •
          ((h • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))
        (x, fattouchV c t) :=
      hgrad_fderiv.const_smul (-((t + 2) / (2 * L)))
    have hpair := hfst.prodMk hsnd
    have heq : (fun z : ℝ × ℝ ↦ shiftedNagVec L (fattouchObj L c) z t) =
        fun y : ℝ × ℝ ↦
          ((2 / (t + 2)) * (y.2 - y.1), -((t + 2) / (2 * L)) * gradient (fattouchObj L c) y.1) :=
      rfl
    rw [vecFieldJacobian_def, heq, hpair.fderiv]
    refine LinearMap.ext fun ⟨dx, dv⟩ ↦ Prod.ext ?_ ?_
    · simp [blockTwoOp_apply]; ring
    · simp [blockTwoOp_apply]
  rw [vecFieldSpectralRadius_def, hjac]
  refine linearSpectralRadius_le_of_forall_mem (div_nonneg (by norm_num) ht2.le) fun z hz ↦ ?_
  rw [mem_complexifiedSpectrum_blockTwoOp_iff] at hz
  obtain ⟨lam, hlam, hpoly⟩ := hz
  have hlam_eq : lam = (h : ℂ) := by
    have hbase : (h • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).baseChange ℂ =
        algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ ℝ)) (h : ℂ) := by
      refine LinearMap.ext fun u ↦ TensorProduct.inductionOn u ?_ ?_
      · intro a v
        simp only [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
          Module.algebraMap_end_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        rw [Complex.real_smul, smul_eq_mul]
      · intro u₁ u₂ ih₁ ih₂
        rw [map_add, map_add, ih₁, ih₂]
    rw [Dynamics.mem_complexifiedSpectrum_iff, hbase, spectrum.mem_iff] at hlam
    by_contra hne
    have hsub : lam - (h : ℂ) ≠ 0 := sub_ne_zero.2 hne
    have hu : IsUnit (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ ℝ)) (lam - (h : ℂ))) :=
      (Ne.isUnit hsub).map _
    rw [map_sub] at hu
    exact hlam hu
  rw [hlam_eq] at hpoly
  set γ : ℝ := 4 * (c - 3) * (c - 1) / (c - 2) ^ 2
  have hγ0 : 0 ≤ γ := by
    have h1 : 0 < c - 3 := by linarith
    have h2 : 0 < c - 1 := by linarith
    have h3 : 0 < (c - 2) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  have hγ4 : γ ≤ 4 := by
    have h3 : 0 < (c - 2) ^ 2 := sq_pos_of_pos (by linarith)
    rw [div_le_iff₀ h3]
    have hid : (c - 3) * (c - 1) = (c - 2) ^ 2 - 1 := by ring
    nlinarith
  have hquad : z ^ 2 + ((2 / (t + 2) : ℝ) : ℂ) * z +
      ((2 / (t + 2) : ℝ) : ℂ) * ((2 / (t + 2) : ℝ) : ℂ) * (γ : ℂ) / 4 = 0 := by
    have hh : h / L = (2 / (t + 2)) * (2 / (t + 2)) * γ / 4 := by
      simp only [h, γ, x]
      rw [fattouchSol_rpow_sub_two hc ht2]
      have hc2 : c - 2 ≠ 0 := by linarith
      field_simp [hL.ne', hc2, ht2.ne']
      ring
    have hcoeff : -((2 / (t + 2)) * (-((t + 2) / (2 * L)) * h)) =
        (2 / (t + 2)) * (2 / (t + 2)) * γ / 4 := by
      rw [← hh]
      field_simp [hL.ne', ht2.ne']
    have hcoeffC : (-(((2 / (t + 2) : ℝ) : ℂ) * ((-((t + 2) / (2 * L)) : ℝ) * (h : ℂ)))) =
        ((2 / (t + 2) : ℝ) : ℂ) * ((2 / (t + 2) : ℝ) : ℂ) * (γ : ℂ) / 4 := by
      exact_mod_cast hcoeff
    push_cast at hpoly hcoeffC ⊢
    simp only [zero_add, zero_mul, sub_zero] at hpoly
    linear_combination hpoly - hcoeffC
  have hbound := norm_le_of_nag_quadratic (a := 2 / (t + 2)) (d := 2 / (t + 2)) (α := 1)
    (lam := γ) (L := 4) zero_lt_one (div_nonneg (by norm_num) ht2.le) (by ring) hγ0 hγ4 hquad
  have hmax : max (2 / (t + 2)) (2 / (t + 2) / 2 * Real.sqrt (4 / 1)) = 2 / (t + 2) := by
    have hsq4 : Real.sqrt (4 / 1) = 2 := by
      rw [div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq4]
    have hmul : 2 / (t + 2) / 2 * 2 = 2 / (t + 2) := by ring
    rw [hmul, max_self]
  rwa [hmax] at hbound

end Section52

end Papers.arxiv_2512_23317
