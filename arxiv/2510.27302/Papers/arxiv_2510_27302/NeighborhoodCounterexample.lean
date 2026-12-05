module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill A. Chertoganov, Valery I. Shipalov,
   "High-precision newton-kantorovich method for nonlinear integral equations",
   arXiv:2510.27302, https://arxiv.org/abs/2510.27302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.NewtonKantorovich
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2510_27302.VolterraOperator

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2510_27302.VolterraCalculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Volterra Counterexample for the Omitted Initial-Neighborhood Condition

Constructs a standing-assumption-compliant nonlinear Volterra integral equation on
`C(Set.Icc (0 : ℝ) 1, ℝ)` (wired directly to `volterraResidual` and `volterraLinearDerivCLM`)
demonstrating under standard Lean axioms that the initial-error inequality
`L * M * ‖u₀ - uStar‖ < 1` in Theorem 3.1 of `arXiv:2510.27302v1` does not imply quadratic
convergence when the initial iterate `u₀` lies outside the neighborhood `U` on which `F'` is
`L`-Lipschitz.

## Main declarations

* Autonomous kernel and derivative:
  `counterexampleKernel`, `counterexampleKernelDeriv`, `hasDerivAt_counterexampleKernel`,
  `continuousOn_counterexampleKernel_triple`, `continuousOn_counterexampleKernelDeriv_triple`,
  `lipschitz_counterexampleKernel`, `lipschitz_counterexampleKernelDeriv`,
  `lipschitzOn_counterexampleKernelDeriv_small`.
* Volterra residual operator on `C(Set.Icc (0 : ℝ) 1, ℝ)` and global uniqueness of `0`:
  `counterexampleResidual`, `counterexampleResidual_eq_volterraResidual`,
  `counterexampleResidual_zero`, `counterexampleResidual_eq_zero_iff`.
* Fréchet differentiability, global invertibility, uniform inverse bound, and local Lipschitz
  estimate:
  `counterexampleFDeriv`, `hasFDerivAt_counterexampleResidual`, `fderiv_counterexampleResidual`,
  `isInvertible_fderiv_counterexampleResidual`, `norm_inverse_fderiv_counterexampleResidual_le`,
  `norm_fderiv_counterexampleResidual_sub_le_on_ball`.
* First Newton iterate and counterexample witness:
  `counterexampleResidual_newtonIter_one`,
  `exists_volterra_counterexample_without_init_mem_neighborhood`.

## Source correspondence

* Section 3, Theorem 3.1 and Step 3 of the proof in
  `template.tex` (lines 196–248, `arXiv:2510.27302v1`).

## Formalization Notes

* In Theorem 3.1 (`template.tex:196–248`, `arXiv:2510.27302v1`), invertibility and Lipschitz
  continuity of $F'$ are stated on a neighborhood $U$ of the exact solution $u^\ast$, while the
  initial-error condition $L M \|u_0 - u^\ast\|_\infty < 1$ does not explicitly require $u_0 \in U$
  even though Step 3 (`template.tex:245`) applies the neighborhood Lipschitz bound along the
  segment $[u^\ast, u_n]$. For the smooth Volterra equation
  $u(t) - \int_0^t u(s)^3 / (1 + u(s)^2)\,ds = 0$ on $[0, 1]$ with
  $U = \overline{B}(0, 1/100)$, $L = 3/50$, and $u_0 \equiv 1$, all standing hypotheses of
  Section 2 and Theorem 3.1 hold with $L M \|u_0 - 0\|_\infty < 1$, yet $u_0 \notin U$ and
  $\|u_1 - 0\|_\infty > \frac{1}{2} L M \|u_0 - 0\|_\infty^2$, as established in
  `exists_volterra_counterexample_without_init_mem_neighborhood`.
-/

public section

namespace TauCeti
export PaperLib.Optimization (newtonStep newtonIter)
end TauCeti

namespace Papers.arxiv_2510_27302

open Filter MeasureTheory Metric Set Topology intervalIntegral

/-! ### Volterra Counterexample for the Omitted Neighborhood Hypothesis -/

section VolterraCounterexample

/-- Autonomous Volterra kernel $K(t, s, w) = w^3 / (1 + w^2)$ used to witness failure of
the quadratic estimate when the initial iterate lies outside the Lipschitz neighborhood. -/
noncomputable def counterexampleKernel (w : ℝ) : ℝ := w ^ 3 / (1 + w ^ 2)

/-- Definitional formula of `counterexampleKernel`. -/
theorem counterexampleKernel_def (w : ℝ) : counterexampleKernel w = w ^ 3 / (1 + w ^ 2) := by rfl

@[simp, grind =]
theorem counterexampleKernel_zero : counterexampleKernel 0 = 0 := by simp [counterexampleKernel_def]

@[simp, grind =]
theorem counterexampleKernel_one : counterexampleKernel 1 = 1 / 2 := by
  norm_num [counterexampleKernel_def]

/-- Exact derivative $K_w(t, s, w) = w^2 (3 + w^2) / (1 + w^2)^2$ of `counterexampleKernel`. -/
noncomputable def counterexampleKernelDeriv (w : ℝ) : ℝ := w ^ 2 * (3 + w ^ 2) / (1 + w ^ 2) ^ 2

/-- Definitional formula of `counterexampleKernelDeriv`. -/
theorem counterexampleKernelDeriv_def (w : ℝ) :
    counterexampleKernelDeriv w = w ^ 2 * (3 + w ^ 2) / (1 + w ^ 2) ^ 2 := by rfl

@[simp, grind =]
theorem counterexampleKernelDeriv_zero : counterexampleKernelDeriv 0 = 0 := by
  simp [counterexampleKernelDeriv_def]

@[simp, grind =]
theorem counterexampleKernelDeriv_one : counterexampleKernelDeriv 1 = 1 := by
  norm_num [counterexampleKernelDeriv_def]

/-- Differentiability of `counterexampleKernel` everywhere on `ℝ`. -/
theorem hasDerivAt_counterexampleKernel (w : ℝ) :
    HasDerivAt counterexampleKernel (counterexampleKernelDeriv w) w := by
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * w ^ 2) w := by simpa using hasDerivAt_pow 3 w
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_const w 1).fun_add (hasDerivAt_pow 2 w)
  refine (hnum.fun_div hden (by positivity)).congr_deriv ?_
  rw [counterexampleKernelDeriv_def]; ring

/-- Continuity of `counterexampleKernel` on `ℝ`. -/
theorem continuous_counterexampleKernel : Continuous counterexampleKernel :=
  (continuous_pow 3).div (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity

/-- Continuity of `counterexampleKernelDeriv` on `ℝ`. -/
theorem continuous_counterexampleKernelDeriv : Continuous counterexampleKernelDeriv :=
  ((continuous_pow 2).mul (continuous_const.add (continuous_pow 2))).div
    ((continuous_const.add (continuous_pow 2)).pow 2) fun _ ↦ by positivity

/-- Continuity of `(t, s, w) ↦ counterexampleKernel w` on `[0, 1] × [0, 1] × ℝ`. -/
theorem continuousOn_counterexampleKernel_triple :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ counterexampleKernel p.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
  (continuous_counterexampleKernel.comp (continuous_snd.comp continuous_snd)).continuousOn

/-- Continuity of `(t, s, w) ↦ counterexampleKernelDeriv w` on `[0, 1] × [0, 1] × ℝ`. -/
theorem continuousOn_counterexampleKernelDeriv_triple :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ counterexampleKernelDeriv p.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
  (continuous_counterexampleKernelDeriv.comp (continuous_snd.comp continuous_snd)).continuousOn

/-- Nonnegativity `0 ≤ counterexampleKernelDeriv w` for all `w : ℝ`. -/
theorem counterexampleKernelDeriv_nonneg (w : ℝ) : 0 ≤ counterexampleKernelDeriv w := by
  rw [counterexampleKernelDeriv_def]; positivity

/-- Uniform global bound `counterexampleKernelDeriv w ≤ 9 / 8` for all `w : ℝ`. -/
theorem counterexampleKernelDeriv_le (w : ℝ) : counterexampleKernelDeriv w ≤ 9 / 8 := by
  rw [counterexampleKernelDeriv_def, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (w ^ 2 - 3)]

/-- Global `(9 / 8)`-Lipschitz bound for `counterexampleKernel` on `ℝ`. -/
theorem lipschitz_counterexampleKernel (w₁ w₂ : ℝ) :
    |counterexampleKernel w₁ - counterexampleKernel w₂| ≤ (9 / 8) * |w₁ - w₂| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hasDerivAt_counterexampleKernel x).differentiableAt)
    (fun x _ ↦ by
      rw [Real.norm_eq_abs, (hasDerivAt_counterexampleKernel x).deriv,
        abs_of_nonneg (counterexampleKernelDeriv_nonneg x)]
      exact counterexampleKernelDeriv_le x)
    convex_univ (mem_univ w₂) (mem_univ w₁)
  simpa only [Real.norm_eq_abs] using h

private lemma hasDerivAt_counterexampleKernelDeriv (w : ℝ) :
    HasDerivAt counterexampleKernelDeriv (2 * w * (3 - w ^ 2) / (1 + w ^ 2) ^ 3) w := by
  have hden : 1 + w ^ 2 ≠ 0 := by positivity
  have ha : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
  have hb : HasDerivAt (fun x : ℝ ↦ 3 + x ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_const w 3).fun_add (hasDerivAt_pow 2 w)
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_const w 1).fun_add (hasDerivAt_pow 2 w)
  refine ((ha.fun_mul hb).fun_div (hbase.fun_pow 2) (pow_ne_zero 2 hden)).congr_deriv ?_
  field_simp [hden]; ring

/-- Global `3`-Lipschitz bound for `counterexampleKernelDeriv` on `ℝ`. -/
theorem lipschitz_counterexampleKernelDeriv (w₁ w₂ : ℝ) :
    |counterexampleKernelDeriv w₁ - counterexampleKernelDeriv w₂| ≤ 3 * |w₁ - w₂| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (C := 3)
    (fun x _ ↦ (hasDerivAt_counterexampleKernelDeriv x).differentiableAt)
    (fun x _ ↦ by
      rw [Real.norm_eq_abs, (hasDerivAt_counterexampleKernelDeriv x).deriv,
        abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 + x ^ 2) ^ 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by positivity)]
      have h1 : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      have h2 : |3 - x ^ 2| ≤ 3 * (1 + x ^ 2) := by rw [abs_le]; constructor <;> nlinarith
      nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (by positivity), sq_nonneg (1 + x ^ 2),
        sq_nonneg x])
    convex_univ (mem_univ w₂) (mem_univ w₁)
  simpa only [Real.norm_eq_abs] using h

/-- Local `(3 / 50)`-Lipschitz bound for `counterexampleKernelDeriv` on `[-1 / 100, 1 / 100]`. -/
theorem lipschitzOn_counterexampleKernelDeriv_small {w₁ w₂ : ℝ}
    (hw₁ : |w₁| ≤ 1 / 100) (hw₂ : |w₂| ≤ 1 / 100) :
    |counterexampleKernelDeriv w₁ - counterexampleKernelDeriv w₂| ≤ (3 / 50) * |w₁ - w₂| := by
  have h := (convex_Icc (-(1 / 100 : ℝ)) (1 / 100)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := counterexampleKernelDeriv) (C := 3 / 50)
    (fun x _ ↦ (hasDerivAt_counterexampleKernelDeriv x).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (1 + x ^ 2) ^ 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by positivity)]
      have hx_abs : |x| ≤ 1 / 100 := abs_le.mpr hx
      have hnum1 : |3 - x ^ 2| ≤ 3 := by
        rw [abs_of_nonneg (by nlinarith [hx.1, hx.2])]; linarith [sq_nonneg x]
      have hden1 : 1 ≤ (1 + x ^ 2) ^ 3 := one_le_pow₀ (by linarith [sq_nonneg x])
      nlinarith [abs_nonneg x, abs_nonneg (3 - x ^ 2)])
    (abs_le.mp hw₂) (abs_le.mp hw₁)
  simpa only [Real.norm_eq_abs] using h

/-- Nonlinear Volterra residual on `C(Set.Icc (0 : ℝ) 1, ℝ)` for `T = 1`, `b = 0`, and kernel
`K(t, s, w) = w ^ 3 / (1 + w ^ 2)`. -/
noncomputable def counterexampleResidual
    (u : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  volterraResidual zero_le_one 0 (fun _ _ w ↦ counterexampleKernel w)
    continuousOn_counterexampleKernel_triple u

/-- Identification of `counterexampleResidual` with the general Volterra residual operator
`volterraResidual`. -/
theorem counterexampleResidual_eq_volterraResidual :
    counterexampleResidual =
      volterraResidual zero_le_one 0 (fun _ _ w ↦ counterexampleKernel w)
        continuousOn_counterexampleKernel_triple := by rfl

/-- Pointwise evaluation formula for `counterexampleResidual`. -/
@[simp, grind =]
theorem counterexampleResidual_apply (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    counterexampleResidual u t =
      u t - ∫ s in (0 : ℝ)..(t : ℝ), counterexampleKernel (u (Set.projIcc 0 1 zero_le_one s)) := by
  simp only [counterexampleResidual, volterraResidual_apply, sub_zero]

/-- Definitional formula for `counterexampleResidual`. -/
theorem counterexampleResidual_def (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (counterexampleResidual u : Set.Icc (0 : ℝ) 1 → ℝ) = fun t ↦
      u t - ∫ s in (0 : ℝ)..(t : ℝ), counterexampleKernel (u (Set.projIcc 0 1 zero_le_one s)) :=
  funext fun t ↦ counterexampleResidual_apply u t

/-- Zero is a root of `counterexampleResidual`. -/
@[simp, grind =]
theorem counterexampleResidual_zero : counterexampleResidual 0 = 0 := by
  ext t; simp

/-- Global uniqueness of the root `0` for `counterexampleResidual` on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
@[simp, grind =]
theorem counterexampleResidual_eq_zero_iff (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    counterexampleResidual u = 0 ↔ u = 0 :=
  ⟨fun hroot ↦ eq_of_volterraResidual_eq_zero_of_lipschitzOn zero_le_one 0
    (fun _ _ w ↦ counterexampleKernel w) continuousOn_counterexampleKernel_triple
    hroot counterexampleResidual_zero (L := 9 / 8)
    fun _ _ _ _ ↦ lipschitz_counterexampleKernel _ _,
  fun h ↦ h ▸ counterexampleResidual_zero⟩

/-- Fréchet derivative operator of `counterexampleResidual` at `u : C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
noncomputable def counterexampleFDeriv (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  volterraLinearDerivCLM zero_le_one (fun _ _ w ↦ counterexampleKernelDeriv w)
    continuousOn_counterexampleKernelDeriv_triple u

/-- Pointwise evaluation formula for `counterexampleFDeriv`. -/
@[simp, grind =]
theorem counterexampleFDeriv_apply (u v : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    counterexampleFDeriv u v t =
      v t - ∫ s in (0 : ℝ)..(t : ℝ),
        counterexampleKernelDeriv (u (Set.projIcc 0 1 zero_le_one s)) *
          v (Set.projIcc 0 1 zero_le_one s) :=
  volterraLinearDerivCLM_apply zero_le_one (fun _ _ w ↦ counterexampleKernelDeriv w)
    continuousOn_counterexampleKernelDeriv_triple u v t

/-- Definitional pointwise characterization of `counterexampleFDeriv`. -/
theorem counterexampleFDeriv_def (u v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (counterexampleFDeriv u v : Set.Icc (0 : ℝ) 1 → ℝ) = fun t ↦
      v t - ∫ s in (0 : ℝ)..(t : ℝ),
        counterexampleKernelDeriv (u (Set.projIcc 0 1 zero_le_one s)) *
          v (Set.projIcc 0 1 zero_le_one s) :=
  funext fun t ↦ counterexampleFDeriv_apply u v t

/-- Exact Fréchet differentiability of `counterexampleResidual` at every
`u : C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem hasFDerivAt_counterexampleResidual (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    HasFDerivAt counterexampleResidual (counterexampleFDeriv u) u :=
  hasFDerivAt_volterraResidual zero_le_one 0
    (fun _ _ w ↦ counterexampleKernel w)
    (fun _ _ w ↦ counterexampleKernelDeriv w)
    continuousOn_counterexampleKernel_triple
    continuousOn_counterexampleKernelDeriv_triple
    (fun _ _ _ _ w ↦ hasDerivAt_counterexampleKernel w) u

/-- Formula for `fderiv ℝ counterexampleResidual u` at every `u : C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
@[simp, grind =]
theorem fderiv_counterexampleResidual (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    fderiv ℝ counterexampleResidual u = counterexampleFDeriv u :=
  (hasFDerivAt_counterexampleResidual u).fderiv

/-- Global invertibility of `fderiv ℝ counterexampleResidual u` for all
`u : C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem isInvertible_fderiv_counterexampleResidual (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (fderiv ℝ counterexampleResidual u).IsInvertible := by
  rw [fderiv_counterexampleResidual]
  exact isInvertible_volterraLinearDerivCLM zero_le_one
    (fun _ _ w ↦ counterexampleKernelDeriv w)
    continuousOn_counterexampleKernelDeriv_triple u

/-- Uniform global operator-norm bound `‖(fderiv ℝ counterexampleResidual u).inverse‖ ≤ exp (9 / 8)`
for every `u : C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem norm_inverse_fderiv_counterexampleResidual_le (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖(fderiv ℝ counterexampleResidual u).inverse‖ ≤ Real.exp (9 / 8) := by
  rw [fderiv_counterexampleResidual]
  simpa only [counterexampleFDeriv,
    mul_one] using norm_inverse_volterraLinearDerivCLM_le zero_le_one
    (fun _ _ w ↦ counterexampleKernelDeriv w)
    continuousOn_counterexampleKernelDeriv_triple u (B := 9 / 8)
    fun _ _ _ _ ↦ by
      rw [abs_of_nonneg (counterexampleKernelDeriv_nonneg _)]
      exact counterexampleKernelDeriv_le _

/-- Local `(3 / 50)`-Lipschitz bound for `fderiv ℝ counterexampleResidual` on
`Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) (1 / 100)`. -/
theorem norm_fderiv_counterexampleResidual_sub_le_on_ball
    {u₁ u₂ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hu₁ : u₁ ∈ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) (1 / 100))
    (hu₂ : u₂ ∈ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) (1 / 100)) :
    ‖fderiv ℝ counterexampleResidual u₁ - fderiv ℝ counterexampleResidual u₂‖ ≤
      (3 / 50) * ‖u₁ - u₂‖ := by
  rw [fderiv_counterexampleResidual, fderiv_counterexampleResidual]
  simpa only [counterexampleFDeriv, one_mul] using
    norm_volterraLinearDerivCLM_sub_le_of_closedBall zero_le_one
      (fun _ _ w ↦ counterexampleKernelDeriv w)
      continuousOn_counterexampleKernelDeriv_triple
      (u₀ := 0) (r := 1 / 100) (L_K := 3 / 50)
      (fun _ _ _ _ _ _ hw₁ hw₂ ↦ by
        simp only [ContinuousMap.zero_apply, sub_zero] at hw₁ hw₂
        exact lipschitzOn_counterexampleKernelDeriv_small hw₁ hw₂)
      hu₁ hu₂

private lemma newtonIter_zero' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x₀ : E) :
    PaperLib.Optimization.newtonIter f x₀ 0 = x₀ := by
  simp only [PaperLib.Optimization.newtonIter_def, Function.iterate_zero_apply]

private lemma newtonIter_succ' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x₀ : E) (k : ℕ) :
    PaperLib.Optimization.newtonIter f x₀ (k + 1) =
      PaperLib.Optimization.newtonStep f (PaperLib.Optimization.newtonIter f x₀ k) := by
  simp only [PaperLib.Optimization.newtonIter_def, Function.iterate_succ_apply']

/-- Exact closed-form formula for the first Newton iterate of `counterexampleResidual` starting from
the constant function `1`: `u₁(t) = (1 - exp t) / 2`. -/
theorem counterexampleResidual_newtonIter_one (t : Set.Icc (0 : ℝ) 1) :
    TauCeti.newtonIter counterexampleResidual (ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1) 1 t =
      (1 - Real.exp (t : ℝ)) / 2 := by
  let u₀ : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1
  let u₁ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    { toFun := fun s ↦ (1 - Real.exp (s : ℝ)) / 2, continuous_toFun := by fun_prop }
  have hres : counterexampleResidual u₀ =
      { toFun := fun s : Set.Icc (0 : ℝ) 1 ↦ 1 - (s : ℝ) / 2
        continuous_toFun := by fun_prop } := by
    ext s
    simp only [counterexampleResidual_apply, ContinuousMap.coe_mk, u₀, ContinuousMap.const_apply,
      counterexampleKernel_one, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have hlin : fderiv ℝ counterexampleResidual u₀ (u₀ - u₁) = counterexampleResidual u₀ := by
    rw [fderiv_counterexampleResidual, hres]
    ext s
    have hcongr :
        (∫ x in (0 : ℝ)..(s : ℝ),
          counterexampleKernelDeriv (u₀ (Set.projIcc 0 1 zero_le_one x)) *
            (u₀ - u₁) (Set.projIcc 0 1 zero_le_one x)) =
          ∫ x in (0 : ℝ)..(s : ℝ), (1 + Real.exp x) / 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le s.2.1] at hx
      have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans s.2.2⟩
      simp only [u₀, u₁, ContinuousMap.sub_apply, ContinuousMap.const_apply,
        counterexampleKernelDeriv_one, one_mul, ContinuousMap.coe_mk,
        Set.projIcc_of_mem zero_le_one hx1]
      ring
    have hint_ev : (∫ x in (0 : ℝ)..(s : ℝ), (1 + Real.exp x) / 2) =
        ((s : ℝ) + Real.exp (s : ℝ)) / 2 - 1 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ by simpa using ((hasDerivAt_id x).fun_add (Real.hasDerivAt_exp x)).div_const 2)
        ((by fun_prop : Continuous fun x : ℝ ↦ (1 + Real.exp x) / 2).intervalIntegrable _ _)]
      norm_num
    simp only [counterexampleFDeriv_apply, ContinuousMap.sub_apply, u₀, u₁,
      ContinuousMap.const_apply, ContinuousMap.coe_mk] at hcongr ⊢
    rw [hcongr, hint_ev]; ring
  have hstep : TauCeti.newtonIter counterexampleResidual u₀ 1 = u₁ := by
    rw [newtonIter_succ', newtonIter_zero', PaperLib.Optimization.newtonStep_def]
    have hinv_eq := congrArg (fderiv ℝ counterexampleResidual u₀).inverse hlin
    rw [(isInvertible_fderiv_counterexampleResidual u₀).inverse_apply_self] at hinv_eq
    rw [← hinv_eq]; abel
  rw [hstep]; rfl

/-- **Counterexample to the omitted neighborhood hypothesis**: for the Volterra equation on `[0, 1]`
with `b = 0` and smooth, globally `(9 / 8)`-Lipschitz kernel
`counterexampleKernel w = w ^ 3 / (1 + w ^ 2)`:
* `uStar = 0` is the unique global solution;
* `counterexampleResidual` is Fréchet differentiable everywhere with globally invertible derivative;
* `fderiv ℝ counterexampleResidual` is `(3 / 50)`-Lipschitz on `Metric.closedBall 0 (1 / 100)`;
* for `u₀ ≡ 1`, `M = sSup_n ‖[F'(u_n)]⁻¹‖` is finite (`≤ exp (9 / 8)`) and `L * M * ‖u₀ - 0‖ < 1`,
  yet `u₀ ∉ Metric.closedBall 0 (1 / 100)` and `(1 / 2 * L * M) * ‖u₀ - 0‖ ^ 2 < ‖u₁ - 0‖`. -/
theorem exists_volterra_counterexample_without_init_mem_neighborhood :
    ∃ (u₀ : C(Set.Icc (0 : ℝ) 1, ℝ)) (r L M : ℝ),
      0 < r ∧ 0 < L ∧ 0 ≤ M ∧
      counterexampleResidual 0 = 0 ∧
      (∀ u : C(Set.Icc (0 : ℝ) 1, ℝ), counterexampleResidual u = 0 ↔ u = 0) ∧
      (∀ u : C(Set.Icc (0 : ℝ) 1, ℝ),
        DifferentiableAt ℝ counterexampleResidual u ∧
        (fderiv ℝ counterexampleResidual u).IsInvertible) ∧
      (∀ u₁ ∈ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) r,
        ∀ u₂ ∈ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) r,
        ‖fderiv ℝ counterexampleResidual u₁ - fderiv ℝ counterexampleResidual u₂‖ ≤
          L * ‖u₁ - u₂‖) ∧
      BddAbove (Set.range fun n : ℕ ↦
        ‖(fderiv ℝ counterexampleResidual
          (TauCeti.newtonIter counterexampleResidual u₀ n)).inverse‖) ∧
      M = sSup (Set.range fun n : ℕ ↦
        ‖(fderiv ℝ counterexampleResidual
          (TauCeti.newtonIter counterexampleResidual u₀ n)).inverse‖) ∧
      L * M * ‖u₀ - 0‖ < 1 ∧
      u₀ ∉ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) r ∧
      (1 / 2 * L * M) * ‖u₀ - 0‖ ^ 2 <
        ‖TauCeti.newtonIter counterexampleResidual u₀ 1 - 0‖ := by
  let u₀ : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1
  let M : ℝ := sSup (Set.range fun n : ℕ ↦
    ‖(fderiv ℝ counterexampleResidual (TauCeti.newtonIter counterexampleResidual u₀ n)).inverse‖)
  have hu₀_norm : ‖u₀‖ = 1 :=
    le_antisymm ((ContinuousMap.norm_le _ zero_le_one).2 fun _ ↦ by simp [u₀]) (by simp [u₀])
  have hbdd : BddAbove (Set.range fun n : ℕ ↦
      ‖(fderiv ℝ counterexampleResidual
        (TauCeti.newtonIter counterexampleResidual u₀ n)).inverse‖) :=
    ⟨Real.exp (9 / 8), by rintro _ ⟨n, rfl⟩; exact norm_inverse_fderiv_counterexampleResidual_le _⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hM_le_exp : M ≤ Real.exp (9 / 8) :=
    csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨n, rfl⟩; exact norm_inverse_fderiv_counterexampleResidual_le _)
  have hexp_lt_nine : Real.exp (9 / 8) < 9 := by
    have h1 : Real.exp (9 / 8) < Real.exp (1 + 1) := Real.exp_strictMono (by norm_num)
    rw [Real.exp_add] at h1
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have hM_lt_nine : M < 9 := hM_le_exp.trans_lt hexp_lt_nine
  have hinit : (3 / 50 : ℝ) * M * ‖u₀ - 0‖ < 1 := by rw [sub_zero, hu₀_norm, mul_one]; nlinarith
  have hu₀_not : u₀ ∉ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) (1 / 100) := by
    rw [mem_closedBall_zero_iff, hu₀_norm]; norm_num
  have hu₁_gt : (1 / 2 * (3 / 50 : ℝ) * M) * ‖u₀ - 0‖ ^ 2 <
      ‖TauCeti.newtonIter counterexampleResidual u₀ 1 - 0‖ := by
    have hlhs : (1 / 2 * (3 / 50 : ℝ) * M) * ‖u₀ - 0‖ ^ 2 < 27 / 100 := by
      rw [sub_zero, hu₀_norm]; nlinarith
    have hrhs : (1 / 2 : ℝ) < ‖TauCeti.newtonIter counterexampleResidual u₀ 1 - 0‖ := by
      let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
      have hpt := (TauCeti.newtonIter counterexampleResidual u₀ 1).norm_coe_le_norm t₁
      rw [counterexampleResidual_newtonIter_one t₁, Real.norm_eq_abs,
        abs_of_neg (by dsimp only [t₁]; linarith [Real.exp_one_gt_two])] at hpt
      rw [sub_zero]; dsimp only [t₁] at hpt; linarith [Real.exp_one_gt_two]
    linarith
  refine ⟨u₀, 1 / 100, 3 / 50, M, by norm_num, by norm_num, hM0, counterexampleResidual_zero,
    counterexampleResidual_eq_zero_iff,
    fun u ↦ ⟨(hasFDerivAt_counterexampleResidual u).differentiableAt,
      isInvertible_fderiv_counterexampleResidual u⟩,
    fun u₁ hu₁ u₂ hu₂ ↦ norm_fderiv_counterexampleResidual_sub_le_on_ball hu₁ hu₂,
    hbdd, rfl, hinit, hu₀_not, hu₁_gt⟩

end VolterraCounterexample

end Papers.arxiv_2510_27302
