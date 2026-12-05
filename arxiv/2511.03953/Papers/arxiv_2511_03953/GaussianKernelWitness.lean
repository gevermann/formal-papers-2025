module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Taposh Banerjee, Vahid Tarokh,
   "Conditional Score Learning for Quickest Change Detection in Markov Transition Kernels",
   arXiv:2511.03953 (v1), https://arxiv.org/abs/2511.03953. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2511_03953.ChangePointModel
public import Papers.arxiv_2511_03953.ConditionalScore
public import Papers.arxiv_2511_03953.FalseAlarmAndDelay

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Section 8.1 Gaussian Markov Kernel Score & Joint Non-Vacuity Witnesses

This module formalizes:
1. **Section 8.1 (`Eqs. (35)–(36)`)**: The discrete-time isotropic Gaussian Markov transition
   kernel density
   $$p(y \mid x) = (2\pi\sigma^2)^{-d/2} \exp\!\left(-\frac{\|y - \mu(x)\|^2}{2\sigma^2}\right)$$
   on `EuclideanSpace ℝ (Fin d)` and its closed-form conditional score
   $$\nabla_y \log p(y \mid x) = -\frac{1}{\sigma^2}(y - \mu(x)),$$
   specialized to the Langevin-type nonlinear drift
   $\mu(x) = x + (f(x) - \nabla V(x))$ of `Eq. (35)`.
2. **Section 2 conditional drift `1/2` factor counterexample (`Eqs. (5)–(8)`)**: Concrete
   evaluation on 1D unit-variance Gaussians $p_0 = \mathcal{N}(0, 1)$ and $p_1 = \mathcal{N}(1, 1)$
   on `EuclideanSpace ℝ (Fin 1)` proving $D_F(p_0 \| p_1) = 1$ while
   $\mathbb{E}_{p_0}[s(Y; p_0, p_1)] = -\frac{1}{2} = -\frac{1}{2} D_F(p_0 \| p_1) \ne -1$.
3. **Theorem 6.2 non-integer summation limit counterexample (unnumbered `align*` display
   following `Eq. (27)`)**: Concrete evaluation at $A = 2 > 1$ proving
   $L^* = (-1 + \sqrt{17})/2 \in (1, 2) \setminus \mathbb{N}$ while its integer floor
   $\lfloor L^* \rfloor = 1$ satisfies the exact $\frac{2\sqrt{2}}{3}\sqrt{A}$ lower bound.
4. **Joint non-vacuity witness for Theorems 6.2 & 7.1**: A concrete state-dependent two-state
   Markov chain (`Bool`) with Doeblin minorization (`l = 1`, `λ = 1/2`), pre-change drift
   `-1/4`, and post-change drift `+1/4` satisfying all hypotheses of
   `mtbfa_exponential_lower_bound`, `detection_delay_nonasymptotic_upper_bound`, and
   `detection_delay_asymptotic_upper_bound` simultaneously.

## Main declarations

* `gaussianTransitionDensity`, `gaussianTransitionDensity_pos`,
  `log_gaussianTransitionDensity`, `hasGradientAt_log_gaussianTransitionDensity`,
  `gradient_log_gaussianTransitionDensity`: isotropic Gaussian transition density and its
  closed-form conditional score (`Section 8.1`, `Eq. (36)`).
* `langevinNonlinearDrift`, `langevinPotentialGrad`, `langevinTransitionMean`,
  `gradient_log_langevinGaussianTransitionDensity`: nonlinear Langevin drift specialization
  (`Section 8.1`, `Eq. (35)`).
* `gaussian_conditional_drift_half_factor_counterexample`: 1D Gaussian counterexample for the
  missing `1/2` factor in `Eqs. (5)–(8)` (`\label{eq:key_identity_general}`–
  `\label{eq:positive_drift_general}`).
* `theorem62_noninteger_limit_counterexample`: concrete $A = 2$ counterexample for the real-valued
  upper summation limit $L^*$ in the unnumbered `align*` display following `Eq. (27)`
  (`\label{thm:false_alarm_lower_bound}`).
* `witnessUniformBool`, `witnessPreKernel`, `witnessPostKernel`, `witnessScoreDiff`,
  `witness_joint_main_theorems_nonvacuous`: non-trivial two-state Markov chain satisfying
  Theorems 6.2 and 7.1 simultaneously.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.03953v1`), Section 8.1:
* `Eq. (35)`: `langevinNonlinearDrift`, `langevinPotentialGrad`, `langevinTransitionMean`.
* `Eq. (36)`: `hasGradientAt_log_gaussianTransitionDensity`,
  `gradient_log_gaussianTransitionDensity`, `gradient_log_langevinGaussianTransitionDensity`.

## Formalization notes

* `gaussian_conditional_drift_half_factor_counterexample` and
  `theorem62_noninteger_limit_counterexample` provide the constructive counterexamples for
  Notes 1 and 2 in `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_03953

/-! ### 1. Gaussian Markov Transition Kernel & Closed-Form Score (Section 8.1, Eqs. (35)–(36)) -/

section GaussianKernelScore

/-- **Isotropic Gaussian Markov transition density** (`Section 8.1`):
$$p(y \mid x) = (2\pi\sigma^2)^{-d/2} \exp\!\left(-\frac{\|y - \mu(x)\|^2}{2\sigma^2}\right)$$
on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def gaussianTransitionDensity {d : ℕ} (σ : ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - μ x‖ ^ 2 / (2 * σ ^ 2))

theorem gaussianTransitionDensity_pos {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianTransitionDensity σ μ x y := by
  unfold gaussianTransitionDensity
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem log_gaussianTransitionDensity {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    Real.log (gaussianTransitionDensity σ μ x y) =
      -(d : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) - ‖y - μ x‖ ^ 2 / (2 * σ ^ 2) := by
  have hbase : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  unfold gaussianTransitionDensity
  rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hbase _)) (ne_of_gt (Real.exp_pos _)),
    Real.log_rpow hbase, Real.log_exp]
  ring

private lemma hasGradientAt_norm_sub_sq {d : ℕ}
    (c y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - c‖ ^ 2) ((2 : ℝ) • (y - c)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
    (hasFDerivAt_id y).sub_const c
  have hinner := hsub.inner ℝ hsub
  have heq_fn : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - c‖ ^ 2) =
      (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ (z - c) (z - c)) := by
    ext z; exact (real_inner_self_eq_norm_sq (z - c)).symm
  rw [heq_fn]
  convert hinner using 1
  ext v
  simp only [map_smul, map_sub, smul_apply, sub_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
  rw [← inner_sub_left, real_inner_comm (y - c) v, two_mul]

/-- **Closed-form conditional score of an isotropic Gaussian transition kernel** (`Eq. (36)`):
$$\nabla_y \log p(y \mid x) = -\frac{1}{\sigma^2}(y - \mu(x)).$$ -/
theorem hasGradientAt_log_gaussianTransitionDensity {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z ↦ Real.log (gaussianTransitionDensity σ μ x z))
      (-((σ ^ 2)⁻¹) • (y - μ x)) y := by
  have heq : (fun z ↦ Real.log (gaussianTransitionDensity σ μ x z)) =
      (fun z ↦ -(d : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) +
        (-((2 * σ ^ 2)⁻¹)) • ‖z - μ x‖ ^ 2) := by
    ext z
    rw [log_gaussianTransitionDensity hσ, smul_eq_mul]
    ring
  rw [heq]
  have hsq : HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - μ x‖ ^ 2)
      ((2 : ℝ) • (y - μ x)) y := hasGradientAt_norm_sub_sq (μ x) y
  have h1 := (hsq.const_smul (-((2 * σ ^ 2)⁻¹))).const_add
    (-(d : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2))
  have hsc : (-((2 * σ ^ 2)⁻¹)) * (2 : ℝ) = -((σ ^ 2)⁻¹) := by
    field_simp [ne_of_gt hσ]
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h1 using 1
  simp only [map_smul, smul_smul, hsc]
  exact Iff.rfl

theorem gradient_log_gaussianTransitionDensity {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ Real.log (gaussianTransitionDensity σ μ x z)) y =
      -((σ ^ 2)⁻¹) • (y - μ x) :=
  (hasGradientAt_log_gaussianTransitionDensity hσ μ x y).gradient

/-- Coordinatewise hyperbolic-tangent nonlinear drift $f(x)_i = \alpha \tanh(x_i)$
(`Section 8.1`). -/
@[expose] def langevinNonlinearDrift {d : ℕ} (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ α * Real.tanh (x i))

/-- Smoothed potential gradient
$(\nabla V(x))_i = (x_i - c_i) / \sqrt{(x_i - c_i)^2 + \varepsilon^2}$ (`Section 8.1`). -/
@[expose] def langevinPotentialGrad {d : ℕ} (shift : EuclideanSpace ℝ (Fin d)) (eps : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (x i - shift i) / Real.sqrt ((x i - shift i) ^ 2 + eps ^ 2))

/-- Transition mean $\mu(x) = x + (f(x) - \nabla V(x))$ from `Eq. (35)`. -/
@[expose] def langevinTransitionMean {d : ℕ} (α : ℝ)
    (shift : EuclideanSpace ℝ (Fin d)) (eps : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + (langevinNonlinearDrift α x - langevinPotentialGrad shift eps x)

/-- **Equation (36) verbatim**: conditional score of the synthetic Gaussian Markov kernel with
nonlinear Langevin mean $\mu(x) = x + (f(x) - \nabla V(x))$,
$$\nabla_y \log p(y \mid x) = -\frac{1}{\sigma^2}\big(y - x - (f(x) - \nabla V(x))\big).$$ -/
theorem gradient_log_langevinGaussianTransitionDensity {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (α : ℝ) (shift : EuclideanSpace ℝ (Fin d)) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    gradient
      (fun z ↦ Real.log (gaussianTransitionDensity σ (langevinTransitionMean α shift eps) x z))
      y =
      -((σ ^ 2)⁻¹) •
        (y - x - (langevinNonlinearDrift α x - langevinPotentialGrad shift eps x)) := by
  rw [gradient_log_gaussianTransitionDensity hσ]
  dsimp only [langevinTransitionMean]
  rw [sub_add_eq_sub_sub]

end GaussianKernelScore

/-! ### 2. Concrete Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

private lemma gaussianTransitionDensity_one_eq_gaussianPDFReal (t : ℝ) :
    gaussianTransitionDensity 1 (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0
      (WithLp.toLp 2 (fun _ ↦ t)) = gaussianPDFReal 0 1 t := by
  have hnorm : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
      t ^ 2 := by
    rw [sub_zero, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hrpow : (2 * Real.pi * (1 : ℝ) ^ 2) ^ (-((1 : ℕ) : ℝ) / 2) =
      1 / Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) := by
    have h1 : (2 * Real.pi * (1 : ℝ) ^ 2) = 2 * Real.pi := by ring
    have h2 : (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) = 2 * Real.pi := by norm_num
    rw [h1, h2, Nat.cast_one, show -(1 : ℝ) / 2 = -((1 / 2 : ℝ)) by ring,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
  unfold gaussianTransitionDensity gaussianPDFReal
  rw [hnorm, hrpow]
  simp [sub_zero]

private lemma integral_euclidean1_gaussian_eq (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin 1),
      gaussianTransitionDensity 1 (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 y * g y) =
      ∫ t : ℝ, g (WithLp.toLp 2 (fun _ ↦ t)) ∂(gaussianReal 0 1) := by
  have htoLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 1)
  have huniq : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  rw [← htoLp.integral_comp', ← huniq.symm.integral_comp']
  have hfun :
      (fun t : ℝ ↦
        gaussianTransitionDensity 1 (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0
            ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
              ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t)) *
          g ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
            ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t))) =
      fun t : ℝ ↦ gaussianPDFReal 0 1 t • g (WithLp.toLp 2 (fun _ ↦ t)) := by
    ext t
    have hpt : (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
        ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t) = WithLp.toLp 2 (fun _ ↦ t) := rfl
    rw [hpt, gaussianTransitionDensity_one_eq_gaussianPDFReal, smul_eq_mul]
  rw [hfun, ← integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]

/-- **Counterexample for Section 2 (`Eqs. (5)–(8)`) missing `1/2` factor**:
on `EuclideanSpace ℝ (Fin 1)`, take the unit-variance Gaussian transition densities
$p_0(y \mid x) = \mathcal{N}(y; 0, 1)$ and $p_1(y \mid x) = \mathcal{N}(y; 1, 1)$. Then:
1. $D_F(p_0 \| p_1 \mid ()) = 1$,
2. $\int p_0(y \mid ())\, s(y, (); p_0, p_1)\,dy = -\frac{1}{2}
   = -\frac{1}{2} D_F(p_0 \| p_1 \mid ())$,
3. $\int p_0(y \mid ())\, s(y, (); p_0, p_1)\,dy \ne -D_F(p_0 \| p_1 \mid ()) = -1$,
disproving the unscaled factor $1$ written in `Eqs. (5)–(8)`
(`main.tex:177–200`). -/
theorem gaussian_conditional_drift_half_factor_counterexample :
    let p₀ : Unit → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ y ↦ gaussianTransitionDensity 1 (fun _ ↦ 0) 0 y
    let p₁ : Unit → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ y ↦
        gaussianTransitionDensity 1 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) 0 y
    condFisherDiv p₀ p₁ volume () = 1 ∧
    (∫ y : EuclideanSpace ℝ (Fin 1), p₀ () y * hyvarinenDiff p₀ p₁ () y) = -(1 / 2 : ℝ) ∧
    (∫ y : EuclideanSpace ℝ (Fin 1), p₀ () y * hyvarinenDiff p₀ p₁ () y) =
      -(1 / 2 : ℝ) * condFisherDiv p₀ p₁ volume () ∧
    (∫ y : EuclideanSpace ℝ (Fin 1), p₀ () y * hyvarinenDiff p₀ p₁ () y) ≠
      -condFisherDiv p₀ p₁ volume () := by
  intro p₀ p₁
  let μ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hscore₀ : ∀ y : EuclideanSpace ℝ (Fin 1), condScore p₀ () y = -y := by
    intro y
    rw [condScore_def, gradient_log_gaussianTransitionDensity zero_lt_one]
    simp
  have hscore₁ : ∀ y : EuclideanSpace ℝ (Fin 1), condScore p₁ () y = -(y - μ₁) := by
    intro y
    rw [condScore_def, gradient_log_gaussianTransitionDensity zero_lt_one]
    simp [μ₁]
  have hdiff_score : ∀ y : EuclideanSpace ℝ (Fin 1),
      ‖condScore p₀ () y - condScore p₁ () y‖ ^ 2 = 1 := by
    intro y
    rw [hscore₀, hscore₁]
    have hvec : -y - -(y - μ₁) = -μ₁ := by abel
    rw [hvec, norm_neg, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [μ₁]
  have hhyv : ∀ y : EuclideanSpace ℝ (Fin 1),
      hyvarinenDiff p₀ p₁ () y = y 0 - (1 / 2 : ℝ) := by
    intro y
    have hlap₀ : partialDeriv 0 (fun z ↦ condScore p₀ () z 0) y = -1 := by
      have hfn : (fun t : ℝ ↦ condScore p₀ () (y + t • EuclideanSpace.single 0 1) 0) =
          fun t : ℝ ↦ -(y 0) - t := by
        ext t
        rw [hscore₀]
        simp [sub_eq_add_neg, add_comm]
      rw [partialDeriv_def, hfn]
      have hd : HasDerivAt (fun t : ℝ ↦ -(y 0) - t) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (-(y 0))
      exact hd.deriv
    have hlap₁ : partialDeriv 0 (fun z ↦ condScore p₁ () z 0) y = -1 := by
      have hfn : (fun t : ℝ ↦ condScore p₁ () (y + t • EuclideanSpace.single 0 1) 0) =
          fun t : ℝ ↦ -(y 0 - 1) - t := by
        ext t
        rw [hscore₁]
        simp [μ₁, sub_eq_add_neg, add_left_comm, add_comm]
      rw [partialDeriv_def, hfn]
      have hd : HasDerivAt (fun t : ℝ ↦ -(y 0 - 1) - t) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (-(y 0 - 1))
      exact hd.deriv
    rw [hyvarinenDiff_def, condHyvarinenScore_def, condHyvarinenScore_def,
      Fin.sum_univ_one, Fin.sum_univ_one, hlap₀, hlap₁, hscore₀, hscore₁]
    have hn₀ : ‖-y‖ ^ 2 = (y 0) ^ 2 := by
      rw [norm_neg, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    have hn₁ : ‖-(y - μ₁)‖ ^ 2 = (y 0 - 1) ^ 2 := by
      rw [norm_neg, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [μ₁, Real.norm_eq_abs, sq_abs]
    rw [hn₀, hn₁]
    ring
  have hfisher : condFisherDiv p₀ p₁ volume () = 1 := by
    rw [condFisherDiv_def]
    simp_rw [hdiff_score]
    dsimp only [p₀]
    rw [integral_euclidean1_gaussian_eq]
    simp
  have hdrift : (∫ y : EuclideanSpace ℝ (Fin 1), p₀ () y * hyvarinenDiff p₀ p₁ () y) =
      -(1 / 2 : ℝ) := by
    simp_rw [hhyv]
    dsimp only [p₀]
    rw [integral_euclidean1_gaussian_eq]
    have hsub : (∫ t : ℝ, ((WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) 0 - (1 / 2 : ℝ))
          ∂(gaussianReal 0 1)) =
        (∫ t : ℝ, t ∂(gaussianReal 0 1)) - ∫ _t : ℝ, (1 / 2 : ℝ) ∂(gaussianReal 0 1) :=
      integral_sub (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1) (integrable_const _)
    rw [hsub, integral_id_gaussianReal]
    simp
  refine ⟨hfisher, hdrift, ?_, ?_⟩
  · rw [hfisher, hdrift]; norm_num
  · rw [hfisher, hdrift]; norm_num

/-- **Counterexample for Theorem 6.2 (unnumbered `align*` display following `Eq. (27)`)
non-integer upper limit $L^*$**:
at $A = 2 > 1$, the continuous optimizer $L^* = (-1 + \sqrt{1 + 8A})/2 = (-1 + \sqrt{17})/2$
lies strictly in $(1, 2)$ and is therefore not an integer, whereas its integer floor
$L = \lfloor L^* \rfloor = 1$ yields a well-defined integer sum
$3/2 \ge \frac{2\sqrt{2}}{3}\sqrt{2} = 4/3$. -/
theorem theorem62_noninteger_limit_counterexample :
    let Lstar : ℝ := (-1 + Real.sqrt (1 + 8 * (2 : ℝ))) / 2
    1 < Lstar ∧
    Lstar < 2 ∧
    (∀ n : ℕ, (n : ℝ) ≠ Lstar) ∧
    ⌊Lstar⌋₊ = 1 ∧
    (2 * Real.sqrt 2 / 3) * Real.sqrt 2 ≤
      1 + ∑ N ∈ Finset.Icc 1 ⌊Lstar⌋₊, (1 - (N : ℝ) * ((N : ℝ) + 1) / (2 * 2)) := by
  intro Lstar
  have hsqrt_gt_3 : 3 < Real.sqrt 17 := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt_5 : Real.sqrt 17 < 5 := by
    have h25 : (5 : ℝ) = Real.sqrt 25 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h25]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hL1 : (1 : ℝ) < Lstar := by
    change (1 : ℝ) < (-1 + Real.sqrt (1 + 8 * (2 : ℝ))) / 2
    norm_num
    linarith
  have hL2 : Lstar < (2 : ℝ) := by
    change (-1 + Real.sqrt (1 + 8 * (2 : ℝ))) / 2 < (2 : ℝ)
    norm_num
    linarith
  have hnot_nat : ∀ n : ℕ, (n : ℝ) ≠ Lstar := by
    intro n hn
    have h1 : ((1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hn ▸ hL1
    have h2 : (n : ℝ) < ((2 : ℕ) : ℝ) := by exact_mod_cast hn ▸ hL2
    have hn1 : 1 < n := Nat.cast_lt.mp h1
    have hn2 : n < 2 := Nat.cast_lt.mp h2
    omega
  have hfloor : ⌊Lstar⌋₊ = 1 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by exact_mod_cast hL1.le, by exact_mod_cast hL2⟩
  refine ⟨hL1, hL2, hnot_nat, hfloor, ?_⟩
  exact (floor_opt_quadratic_sum_bound (A := 2) (by norm_num)).2

end ErrataCounterexamples

/-! ### 3. Joint Non-Vacuity Witness for Theorems 6.2 & 7.1 -/

section NonVacuityWitness

/-- Uniform probability measure on `Bool`. -/
@[expose] def witnessUniformBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance instIsProbabilityMeasureWitnessUniformBool :
    IsProbabilityMeasure witnessUniformBool where
  measure_univ := by
    simp only [witnessUniformBool, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

/-- Pre-change state-dependent binary Markov kernel (`3/4` stay probability, `1/4` switch). -/
@[expose] def witnessPreKernel : Kernel Bool Bool where
  toFun b := if b then
    (3 / 4 : ℝ≥0∞) • Measure.dirac true + (1 / 4 : ℝ≥0∞) • Measure.dirac false
  else
    (1 / 4 : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false
  measurable' := Measurable.of_discrete

/-- Post-change state-dependent binary Markov kernel (`1/4` stay probability, `3/4` switch). -/
@[expose] def witnessPostKernel : Kernel Bool Bool where
  toFun b := if b then
    (1 / 4 : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false
  else
    (3 / 4 : ℝ≥0∞) • Measure.dirac true + (1 / 4 : ℝ≥0∞) • Measure.dirac false
  measurable' := Measurable.of_discrete

private lemma ennreal_three_fourths_add_one_fourth :
    (3 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := by
  rw [← ENNReal.add_div]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

instance instIsMarkovKernelWitnessPreKernel : IsMarkovKernel witnessPreKernel where
  isProbabilityMeasure b := by
    refine ⟨?_⟩
    cases b <;>
      simp only [witnessPreKernel, Kernel.coe_mk, ↓reduceIte, Bool.false_eq_true,
        add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    · rw [add_comm]; exact ennreal_three_fourths_add_one_fourth
    · exact ennreal_three_fourths_add_one_fourth

instance instIsMarkovKernelWitnessPostKernel : IsMarkovKernel witnessPostKernel where
  isProbabilityMeasure b := by
    refine ⟨?_⟩
    cases b <;>
      simp only [witnessPostKernel, Kernel.coe_mk, ↓reduceIte, Bool.false_eq_true,
        add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    · exact ennreal_three_fourths_add_one_fourth
    · rw [add_comm]; exact ennreal_three_fourths_add_one_fourth

/-- Score-difference test function on `Bool × Bool`: `-1/2` on repeated states, `+1/2` on
transitions. -/
@[expose] def witnessScoreDiff (p : Bool × Bool) : ℝ :=
  if p.1 = p.2 then (-1 / 2 : ℝ) else (1 / 2 : ℝ)

private lemma witnessUniformBool_singleton (b : Bool) :
    witnessUniformBool {b} = (1 / 2 : ℝ≥0∞) := by
  cases b <;> simp [witnessUniformBool]

private lemma witnessPreKernel_singleton (x y : Bool) :
    witnessPreKernel x {y} = if x = y then (3 / 4 : ℝ≥0∞) else (1 / 4 : ℝ≥0∞) := by
  cases x <;> cases y <;> simp [witnessPreKernel]

private lemma witnessPostKernel_singleton (x y : Bool) :
    witnessPostKernel x {y} = if x = y then (1 / 4 : ℝ≥0∞) else (3 / 4 : ℝ≥0∞) := by
  cases x <;> cases y <;> simp [witnessPostKernel]

private lemma witnessPreKernel_doeblin :
    IsDoeblinMinorized (witnessPreKernel ^ 1) (1 / 2) witnessUniformBool := by
  classical
  rw [isDoeblinMinorized_iff]
  refine ⟨by norm_num, inferInstance, fun x A hA ↦ ?_⟩
  rw [pow_one]
  have hsum_pre : witnessPreKernel x A =
      ∑ y : Bool, if y ∈ A then witnessPreKernel x {y} else 0 := by
    rw [← Measure.tsum_indicator_apply_singleton (witnessPreKernel x) A hA, tsum_fintype]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ A <;> simp [hy]
  have hsum_unif : witnessUniformBool A =
      ∑ y : Bool, if y ∈ A then witnessUniformBool {y} else 0 := by
    rw [← Measure.tsum_indicator_apply_singleton witnessUniformBool A hA, tsum_fintype]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ A <;> simp [hy]
  rw [hsum_pre, hsum_unif, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : y ∈ A
  · simp only [hy, ↓reduceIte, witnessPreKernel_singleton, witnessUniformBool_singleton]
    cases x <;> cases y <;>
      refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp ?_ <;>
      simp <;> norm_num
  · simp [hy]

private lemma witnessPostKernel_doeblin :
    IsDoeblinMinorized (witnessPostKernel ^ 1) (1 / 2) witnessUniformBool := by
  classical
  rw [isDoeblinMinorized_iff]
  refine ⟨by norm_num, inferInstance, fun x A hA ↦ ?_⟩
  rw [pow_one]
  have hsum_post : witnessPostKernel x A =
      ∑ y : Bool, if y ∈ A then witnessPostKernel x {y} else 0 := by
    rw [← Measure.tsum_indicator_apply_singleton (witnessPostKernel x) A hA, tsum_fintype]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ A <;> simp [hy]
  have hsum_unif : witnessUniformBool A =
      ∑ y : Bool, if y ∈ A then witnessUniformBool {y} else 0 := by
    rw [← Measure.tsum_indicator_apply_singleton witnessUniformBool A hA, tsum_fintype]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ A <;> simp [hy]
  rw [hsum_post, hsum_unif, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : y ∈ A
  · simp only [hy, ↓reduceIte, witnessPostKernel_singleton, witnessUniformBool_singleton]
    cases x <;> cases y <;>
      refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp ?_ <;>
      simp <;> norm_num
  · simp [hy]

private lemma witnessUniformBool_bind_pre :
    witnessUniformBool.bind witnessPreKernel = witnessUniformBool := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _),
    lintegral_fintype, Fintype.sum_bool]
  cases y <;>
    simp only [witnessUniformBool_singleton, witnessPreKernel_singleton, Bool.true_eq_false,
      ↓reduceIte] <;>
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_ <;>
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul] <;>
    simp <;> norm_num

private lemma witnessUniformBool_bind_post :
    witnessUniformBool.bind witnessPostKernel = witnessUniformBool := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _),
    lintegral_fintype, Fintype.sum_bool]
  cases y <;>
    simp only [witnessUniformBool_singleton, witnessPostKernel_singleton, Bool.true_eq_false,
      ↓reduceIte] <;>
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_ <;>
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul] <;>
    simp <;> norm_num

private lemma witness_marginal_pre (t : ℕ) :
    (noChangeLaw witnessPreKernel witnessUniformBool).map (fun ω ↦ ω t) = witnessUniformBool := by
  induction t with
  | zero =>
    rw [noChangeLaw_def, markovChainLaw_map_eval_zero]
  | succ t ih =>
    have hpair := markovChainLaw_map_pair_succ (ν := witnessUniformBool) (κ := witnessPreKernel) t
    have hcomp : (fun ω : ℕ → Bool ↦ ω (t + 1)) =
        Prod.snd ∘ fun ω : ℕ → Bool ↦ (ω t, ω (t + 1)) := rfl
    rw [noChangeLaw_def, congr_arg (fun f ↦ Measure.map f _) hcomp,
      ← Measure.map_map (μ := markovChainLaw witnessUniformBool witnessPreKernel) measurable_snd
        ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))), hpair]
    change ((Measure.map (fun x ↦ x t)
      (markovChainLaw witnessUniformBool witnessPreKernel)) ⊗ₘ witnessPreKernel).snd =
      witnessUniformBool
    rw [Measure.snd_compProd, ← noChangeLaw_def, ih, witnessUniformBool_bind_pre]

private lemma witness_marginal_post (t : ℕ) :
    (noChangeLaw witnessPostKernel witnessUniformBool).map (fun ω ↦ ω t) = witnessUniformBool := by
  induction t with
  | zero =>
    rw [noChangeLaw_def, markovChainLaw_map_eval_zero]
  | succ t ih =>
    have hpair := markovChainLaw_map_pair_succ (ν := witnessUniformBool) (κ := witnessPostKernel) t
    have hcomp : (fun ω : ℕ → Bool ↦ ω (t + 1)) =
        Prod.snd ∘ fun ω : ℕ → Bool ↦ (ω t, ω (t + 1)) := rfl
    rw [noChangeLaw_def, congr_arg (fun f ↦ Measure.map f _) hcomp,
      ← Measure.map_map (μ := markovChainLaw witnessUniformBool witnessPostKernel) measurable_snd
        ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))), hpair]
    change ((Measure.map (fun x ↦ x t)
      (markovChainLaw witnessUniformBool witnessPostKernel)) ⊗ₘ witnessPostKernel).snd =
      witnessUniformBool
    rw [Measure.snd_compProd, ← noChangeLaw_def, ih, witnessUniformBool_bind_post]

private lemma witness_compProd_pre_real (p : Bool × Bool) :
    (witnessUniformBool ⊗ₘ witnessPreKernel).real {p} =
      if p.1 = p.2 then (3 / 8 : ℝ) else (1 / 8 : ℝ) := by
  rw [Measure.real, Measure.compProd_apply (measurableSet_singleton p), lintegral_fintype,
    Fintype.sum_bool]
  rcases p with ⟨a, b⟩
  have hsing (x : Bool) : (Prod.mk x ⁻¹' ({(a, b)} : Set (Bool × Bool))) =
      if x = a then {b} else ∅ := by
    ext y
    cases x <;> cases a <;> cases y <;> cases b <;> simp
  simp_rw [hsing]
  cases a <;> cases b <;>
    simp [witnessUniformBool_singleton, witnessPreKernel_singleton] <;>
    norm_num

private lemma witness_compProd_post_real (p : Bool × Bool) :
    (witnessUniformBool ⊗ₘ witnessPostKernel).real {p} =
      if p.1 = p.2 then (1 / 8 : ℝ) else (3 / 8 : ℝ) := by
  rw [Measure.real, Measure.compProd_apply (measurableSet_singleton p), lintegral_fintype,
    Fintype.sum_bool]
  rcases p with ⟨a, b⟩
  have hsing (x : Bool) : (Prod.mk x ⁻¹' ({(a, b)} : Set (Bool × Bool))) =
      if x = a then {b} else ∅ := by
    ext y
    cases x <;> cases a <;> cases y <;> cases b <;> simp
  simp_rw [hsing]
  cases a <;> cases b <;>
    simp [witnessUniformBool_singleton, witnessPostKernel_singleton] <;>
    norm_num

/-- **Joint non-vacuity witness** (`Section 6` & `Section 7`): on the state-dependent binary
Markov chain `(witnessPreKernel, witnessPostKernel)` with stationary distribution
`witnessUniformBool` and truncation level `M = 1`, all hypotheses of
`mtbfa_exponential_lower_bound` (`Theorem 6.2`), `detection_delay_nonasymptotic_upper_bound`
(`Theorem 7.1`, non-asymptotic bound following `Eq. (34)`), and
`detection_delay_asymptotic_upper_bound` (`Theorem 7.1`, asymptotic bound following `Eq. (34)`)
hold simultaneously, yielding explicit finite non-trivial bounds at threshold `b = 13 > μ = 12`. -/
theorem witness_joint_main_theorems_nonvacuous :
    (witnessPreKernel false ≠ witnessPreKernel true) ∧
    (ENNReal.ofReal ((2 * Real.sqrt 2 / 3) * Real.exp (4 * (1 / 4) * (13 - 12) / 12 ^ 2)) ≤
      mtbfa (truncatedSCUSUM witnessScoreDiff 1 13) witnessPreKernel witnessUniformBool) ∧
    (mtbfa (truncatedSCUSUM witnessScoreDiff 1 13) witnessPostKernel witnessUniformBool < ⊤) := by
  have hnoniid : witnessPreKernel false ≠ witnessPreKernel true := by
    intro h
    have h0 := congr_arg (fun m : Measure Bool ↦ (m {false}).toReal) h
    simp [witnessPreKernel_singleton] at h0
    norm_num at h0
  have htrunc_eq : ∀ p, truncateScore 1 (witnessScoreDiff p) = witnessScoreDiff p := by
    intro ⟨a, b⟩
    cases a <;> cases b <;>
      simp [truncateScore_def, witnessScoreDiff] <;> norm_num
  have hdrift_pre : ∀ t : ℕ,
      ∫ ω, truncateScore 1 (witnessScoreDiff (pairProcessOfPath ω t))
        ∂(noChangeLaw witnessPreKernel witnessUniformBool) = -(1 / 4 : ℝ) := by
    intro t
    simp_rw [htrunc_eq]
    have hmap : (noChangeLaw witnessPreKernel witnessUniformBool).map (pairProcessOfPath · t) =
        witnessUniformBool ⊗ₘ witnessPreKernel := by
      rw [noChangeLaw_def]
      exact (markovChainLaw_map_pair_succ (ν := witnessUniformBool) (κ := witnessPreKernel) t).trans
        (by rw [← noChangeLaw_def, witness_marginal_pre t])
    rw [← integral_map (measurable_pairProcessOfPath_eval t).aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable), hmap,
      integral_fintype (by exact Integrable.of_finite)]
    simp [Fintype.sum_prod_type, witness_compProd_pre_real, witnessScoreDiff]
    norm_num
  have hdrift_post : ∀ t : ℕ,
      ∫ ω, truncateScore 1 (witnessScoreDiff (pairProcessOfPath ω t))
        ∂(noChangeLaw witnessPostKernel witnessUniformBool) = (1 / 4 : ℝ) := by
    intro t
    simp_rw [htrunc_eq]
    have hmap : (noChangeLaw witnessPostKernel witnessUniformBool).map (pairProcessOfPath · t) =
        witnessUniformBool ⊗ₘ witnessPostKernel := by
      rw [noChangeLaw_def]
      exact
        (markovChainLaw_map_pair_succ (ν := witnessUniformBool) (κ := witnessPostKernel) t).trans
          (by rw [← noChangeLaw_def, witness_marginal_post t])
    rw [← integral_map (measurable_pairProcessOfPath_eval t).aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable), hmap,
      integral_fintype (by exact Integrable.of_finite)]
    simp [Fintype.sum_prod_type, witness_compProd_post_real, witnessScoreDiff]
    norm_num
  have hfa := mtbfa_exponential_lower_bound witnessUniformBool witnessPreKernel
    witnessPreKernel_doeblin (by norm_num) Measurable.of_discrete (by norm_num)
    (by norm_num) hdrift_pre (b := 13) (by norm_num)
  have hdel := (detection_delay_asymptotic_upper_bound witnessUniformBool witnessPostKernel
    witnessPostKernel_doeblin (by norm_num) Measurable.of_discrete (by norm_num)
    (by norm_num) hdrift_post).1 13 (by norm_num)
  refine ⟨hnoniid, ?_, hdel⟩
  convert hfa using 4
  norm_num

end NonVacuityWitness

end Papers.arxiv_2511_03953
