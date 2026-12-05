module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Utkarsh, Daniel M. Abrams,
   "Information Criteria Fail for Dynamical Systems: Sampling Rate and Dimension Dependence",
   arXiv:2511.14931 (v1), https://arxiv.org/abs/2511.14931. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2511_14931.GaussianAIC

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Simple Harmonic Oscillator Sampling, Aliasing, and Fixed-Window Scaling Laws

Formalization of the oscillatory and bounded-variance dynamical regimes from `arXiv:2511.14931v1`
under standard Lean axioms.

We establish:
1. **Simple harmonic oscillator ODE and IVP uniqueness**: the exact trajectory
   $x(t) = A \cos(\omega t + \varphi)$ (`shoTrajectory`), first and second time derivatives solving
   $\ddot{x}(t) = -\omega^2 x(t)$, quadratic energy conservation (`sho_energy_conserved`), and
   global initial-value uniqueness (`eq_shoTrajectory_of_second_order_ode`).
2. **Exact discrete moments of uniformly sampled oscillations**: closed-form expressions for the
   sample mean (`sampleMean_sampledSHO`), second moment (`sampleMean_sq_sampledSHO`), and
   noiseless residual-sum-of-squares reduction (`deltaRSS_noiseless_sampledSHO`) of
   $s_j = A \cos(j\varphi)$ over $M > 0$ samples.
3. **Quantitative $O(1/M)$ convergence, aliasing sharpness, and fixed-$M$ oversampling failure**:
   explicit non-asymptotic bound $|\mathrm{Var}[s] - A^2/2| \le O(1/M)$
   (`abs_empiricalVariance_sampledSHO_sub_le`), asymptotic convergence to $A^2/2$ when
   $\sin \varphi \neq 0$ (`tendsto_empiricalVariance_sampledSHO`), exact strobe aliasing at
   $\varphi = 2\pi k$ giving zero variance (`empiricalVariance_sampledSHO_two_pi_int`) and Nyquist
   aliasing at $\varphi = (2k+1)\pi$ for even $M$ giving variance $A^2$
   (`empiricalVariance_sampledSHO_odd_pi_even`), plus vanishing signal variance and eventual
   noise-model preference as $f \to \infty$ at fixed sample count $M$
   (`tendsto_empiricalVariance_sampledSHO_atTop_freq`, `eventually_sho_fixedM_prefers_noise`).
4. **Fixed-window crossover laws and general ergodic critical-noise scaling**: asymptotic
   $\Delta\mathrm{RSS}$ and $\Delta\mathrm{AIC}$, crossover frequency `shoCriticalFreq`,
   $\sqrt{t_{\max} f / 8}$ critical noise ratio `shoCriticalNoiseRatio`, exact sign/root
   characterizations, $\sqrt{f}$ scaling, numerical Fig. 2 benchmarks, and the $\sigma_c \sim
   \sqrt{M}$ critical-noise scaling limit for general trajectories with convergent sampling
   variance (`tendsto_ergodic_criticalNoiseStd_div_sqrt`).

## Main declarations

- `Papers.arxiv_2511_14931.shoTrajectory`,
  `Papers.arxiv_2511_14931.hasDerivAt_shoTrajectory`,
  `Papers.arxiv_2511_14931.hasDerivAt_deriv_shoTrajectory`,
  `Papers.arxiv_2511_14931.sho_energy_conserved`,
  `Papers.arxiv_2511_14931.eq_shoTrajectory_of_second_order_ode`: SHO ODE solution, energy
  conservation, and IVP uniqueness.
- `Papers.arxiv_2511_14931.sampledSHO`,
  `Papers.arxiv_2511_14931.sampleMean_sampledSHO`,
  `Papers.arxiv_2511_14931.sampleMean_sq_sampledSHO`,
  `Papers.arxiv_2511_14931.deltaRSS_noiseless_sampledSHO`: exact discrete moments and
  noiseless $\Delta\mathrm{RSS}$.
- `Papers.arxiv_2511_14931.abs_empiricalVariance_sampledSHO_sub_le`,
  `Papers.arxiv_2511_14931.tendsto_empiricalVariance_sampledSHO`,
  `Papers.arxiv_2511_14931.empiricalVariance_sampledSHO_two_pi_int`,
  `Papers.arxiv_2511_14931.empiricalVariance_sampledSHO_odd_pi_even`,
  `Papers.arxiv_2511_14931.tendsto_empiricalVariance_sampledSHO_atTop_freq`,
  `Papers.arxiv_2511_14931.eventually_sho_fixedM_prefers_noise`: convergence, aliasing
  counterexamples, and fixed-$M$ oversampling failure.
- `Papers.arxiv_2511_14931.shoAsymptoticDeltaRSS`,
  `Papers.arxiv_2511_14931.shoAsymptoticDeltaAIC`,
  `Papers.arxiv_2511_14931.shoCriticalFreq`,
  `Papers.arxiv_2511_14931.shoCriticalNoiseRatio`,
  `Papers.arxiv_2511_14931.shoCriticalNoiseRatio_mul_freq`,
  `Papers.arxiv_2511_14931.shoCriticalNoiseRatio_fig2_low`,
  `Papers.arxiv_2511_14931.shoCriticalNoiseRatio_fig2_high`,
  `Papers.arxiv_2511_14931.tendsto_ergodic_criticalNoiseStd_div_sqrt`: fixed-window SHO
  crossovers and general bounded-variance scaling law.

## Source correspondence

From `Utkarsh.tex` (`arXiv:2511.14931v1`):

- Section II, oscillatory systems and `\label{fig:sho_samplingfreq}`, Eq. `\label{eq:shonoisefreq}`
  (lines 119--144): `shoTrajectory`, `sho_energy_conserved`, `eq_shoTrajectory_of_second_order_ode`,
  `shoCriticalNoiseRatio`, `shoCriticalNoiseRatio_mul_freq`, `shoCriticalNoiseRatio_fig2_low`,
  `shoCriticalNoiseRatio_fig2_high`, `tendsto_empiricalVariance_sampledSHO_atTop_freq`,
  `eventually_sho_fixedM_prefers_noise`, `eventually_sho_fixedM_gaussianAIC_prefers_noise`.
- Section II, bounded-variance / deterministic-chaos regime (lines 145--150):
  `criticalNoiseStd_eq_iff`, `tendsto_ergodic_criticalNoiseStd_div_sqrt`,
  `tendsto_sho_criticalNoiseStd_div_sqrt`.
- Appendix A.2, Simple Harmonic Oscillator (lines 297--303): `sampledSHO`,
  `sampleMean_sampledSHO`, `sampleMean_sq_sampledSHO`, `deltaRSS_noiseless_sampledSHO`,
  `gaussianAIC_sub_noiseless_sampledSHO`, `abs_empiricalVariance_sampledSHO_sub_le`,
  `tendsto_empiricalVariance_sampledSHO`, `empiricalVariance_sampledSHO_two_pi_int`,
  `empiricalVariance_sampledSHO_odd_pi_even`, `shoAsymptoticDeltaRSS`, `shoAsymptoticDeltaAIC`,
  `shoCriticalFreq`, and the crossover equivalence theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_14931

/-! ### Simple Harmonic Oscillator ODE and Initial-Value Uniqueness -/

section HarmonicOscillatorODE

/-- Exact simple harmonic oscillator trajectory $x(t) = A \cos(\omega t + \varphi)$. -/
noncomputable def shoTrajectory (A ω φ t : ℝ) : ℝ :=
  A * Real.cos (ω * t + φ)

/-- Unfolding identity for `shoTrajectory`. -/
lemma shoTrajectory_def (A ω φ t : ℝ) :
    shoTrajectory A ω φ t = A * Real.cos (ω * t + φ) := by
  rfl

/-- At $t = 0$, `shoTrajectory A ω φ 0` evaluates to $A \cos \varphi$. -/
@[simp]
lemma shoTrajectory_zero (A ω φ : ℝ) : shoTrajectory A ω φ 0 = A * Real.cos φ := by
  simp [shoTrajectory_def]

/-- First time derivative of `shoTrajectory`: $\dot{x}(t) = -A\omega \sin(\omega t + \varphi)$. -/
theorem hasDerivAt_shoTrajectory (A ω φ t : ℝ) :
    HasDerivAt (shoTrajectory A ω φ) (-A * ω * Real.sin (ω * t + φ)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s + φ) (ω * 1) t :=
    ((hasDerivAt_id t).const_mul ω).add_const φ
  have hcos := (Real.hasDerivAt_cos (ω * t + φ)).comp t hlin
  exact (hcos.const_mul A).congr_deriv (by ring)

/-- Explicit formula for the derivative function `deriv (shoTrajectory A ω φ)`. -/
theorem deriv_shoTrajectory (A ω φ : ℝ) :
    deriv (shoTrajectory A ω φ) = fun t ↦ -A * ω * Real.sin (ω * t + φ) := by
  ext t
  exact (hasDerivAt_shoTrajectory A ω φ t).deriv

/-- Second time derivative of `shoTrajectory`, verifying the harmonic oscillator ODE
$\ddot{x}(t) = -\omega^2 x(t)$. -/
theorem hasDerivAt_deriv_shoTrajectory (A ω φ t : ℝ) :
    HasDerivAt (deriv (shoTrajectory A ω φ)) (-ω ^ 2 * shoTrajectory A ω φ t) t := by
  rw [deriv_shoTrajectory]
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s + φ) (ω * 1) t :=
    ((hasDerivAt_id t).const_mul ω).add_const φ
  have hsin := (Real.hasDerivAt_sin (ω * t + φ)).comp t hlin
  exact (hsin.const_mul (-A * ω)).congr_deriv (by rw [shoTrajectory_def]; ring)

/-- Conservation of total quadratic energy $\omega^2 x(t)^2 + v(t)^2$ along any everywhere
differentiable solution $(x, v)$ of the first-order system $\dot{x} = v$, $\dot{v} = -\omega^2 x$.
-/
theorem sho_energy_conserved {x v : ℝ → ℝ} {ω : ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-ω ^ 2 * x t) t) (t : ℝ) :
    ω ^ 2 * (x t) ^ 2 + (v t) ^ 2 = ω ^ 2 * (x 0) ^ 2 + (v 0) ^ 2 := by
  let E : ℝ → ℝ := fun s ↦ ω ^ 2 * (x s) ^ 2 + (v s) ^ 2
  have hE : ∀ s, HasDerivAt E 0 s := by
    intro s
    have hx2 : HasDerivAt (fun u ↦ (x u) ^ 2) ((2 : ℕ) * x s ^ (2 - 1) * v s) s :=
      (hx s).pow 2
    have hv2 : HasDerivAt (fun u ↦ (v u) ^ 2) ((2 : ℕ) * v s ^ (2 - 1) * (-ω ^ 2 * x s)) s :=
      (hv s).pow 2
    exact ((hx2.const_mul (ω ^ 2)).add hv2).congr_deriv (by simp; ring)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hE s).differentiableAt)
    (fun s ↦ (hE s).deriv) t 0

/-- Global initial-value uniqueness on $\mathbb{R}$ for the second-order harmonic oscillator ODE
$\dot{x} = v$, $\dot{v} = -\omega^2 x$ ($\omega \neq 0$) with initial state
$x(0) = A \cos \varphi$ and $v(0) = -A \omega \sin \varphi$. -/
theorem eq_shoTrajectory_of_second_order_ode {x v : ℝ → ℝ} {A ω φ : ℝ} (hω : ω ≠ 0)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-ω ^ 2 * x t) t)
    (hx0 : x 0 = A * Real.cos φ) (hv0 : v 0 = -A * ω * Real.sin φ) :
    x = shoTrajectory A ω φ := by
  let y : ℝ → ℝ := shoTrajectory A ω φ
  let w : ℝ → ℝ := fun t ↦ -A * ω * Real.sin (ω * t + φ)
  have hy : ∀ t, HasDerivAt y (w t) t := hasDerivAt_shoTrajectory A ω φ
  have hw : ∀ t, HasDerivAt w (-ω ^ 2 * y t) t := by
    intro t
    have hder := hasDerivAt_deriv_shoTrajectory A ω φ t
    rw [deriv_shoTrajectory] at hder
    exact hder
  let d : ℝ → ℝ := fun t ↦ x t - y t
  let u : ℝ → ℝ := fun t ↦ v t - w t
  have hd : ∀ t, HasDerivAt d (u t) t := fun t ↦ (hx t).sub (hy t)
  have hu : ∀ t, HasDerivAt u (-ω ^ 2 * d t) t := by
    intro t
    exact ((hv t).sub (hw t)).congr_deriv (by ring)
  ext t
  have hE := sho_energy_conserved hd hu t
  have hd0 : d 0 = 0 := by
    change x 0 - shoTrajectory A ω φ 0 = 0
    rw [hx0, shoTrajectory_zero, sub_self]
  have hu0 : u 0 = 0 := by
    change v 0 - (-A * ω * Real.sin (ω * 0 + φ)) = 0
    rw [hv0, mul_zero, zero_add, sub_self]
  have hsum : ω ^ 2 * (d t) ^ 2 + (u t) ^ 2 = 0 := by
    rw [hE, hd0, hu0]
    ring
  have h1 : 0 ≤ ω ^ 2 * (d t) ^ 2 := by positivity
  have h2 : 0 ≤ (u t) ^ 2 := sq_nonneg _
  have hzero : ω ^ 2 * (d t) ^ 2 = 0 := by linarith
  have hsq : (d t) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hω)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end HarmonicOscillatorODE

/-! ### Uniformly Sampled SHO Trajectory and Exact Discrete Moments -/

section DiscreteMoments

/-- Discrete trajectory of $M$ uniformly sampled SHO values $s_j = A \cos(j \varphi)$ for
$j \in \{0, \dots, M - 1\}$. -/
noncomputable def sampledSHO (M : ℕ) (A φ : ℝ) : Fin M → ℝ :=
  fun j ↦ A * Real.cos ((j : ℝ) * φ)

/-- Unfolding identity for `sampledSHO`. -/
lemma sampledSHO_def (M : ℕ) (A φ : ℝ) :
    sampledSHO M A φ = fun j : Fin M ↦ A * Real.cos ((j : ℝ) * φ) := by
  rfl

/-- Pointwise evaluation of `sampledSHO`. -/
@[simp]
lemma sampledSHO_apply (M : ℕ) (A φ : ℝ) (j : Fin M) :
    sampledSHO M A φ j = A * Real.cos ((j : ℝ) * φ) := by
  rfl

/-- Compatibility of `sampledSHO` with `shoTrajectory` at uniform sampling times $t_j = j / f$
and zero initial phase. -/
lemma sampledSHO_eq_shoTrajectory (M : ℕ) (A ω f : ℝ) (j : Fin M) :
    sampledSHO M A (ω / f) j = shoTrajectory A ω 0 ((j : ℝ) / f) := by
  rw [sampledSHO_apply, shoTrajectory_def, add_zero]
  ring_nf

/-- Amplitude factorization of `sampledSHO` as scalar multiplication of the unit-amplitude
oscillation. -/
lemma sampledSHO_eq_smul (M : ℕ) (A φ : ℝ) :
    sampledSHO M A φ = A • sampledSHO M 1 φ := by
  ext j
  simp

private lemma sum_range_cos_mul_sin (M : ℕ) (θ : ℝ) :
    ∑ j ∈ Finset.range M, 2 * Real.cos ((j : ℝ) * θ) * Real.sin (θ / 2) =
      Real.sin (((M : ℝ) - 1 / 2) * θ) + Real.sin (θ / 2) := by
  induction M with
  | zero =>
      simp only [Finset.sum_range_zero, Nat.cast_zero, zero_sub]
      rw [show -(1 / 2 : ℝ) * θ = -(θ / 2) by ring, Real.sin_neg]
      ring
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      have h1 : (((M : ℝ) + 1 - 1 / 2) * θ) = (M : ℝ) * θ + θ / 2 := by ring
      have h2 : (((M : ℝ) - 1 / 2) * θ) = (M : ℝ) * θ - θ / 2 := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring

private lemma sum_range_cos (M : ℕ) {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    ∑ j ∈ Finset.range M, Real.cos ((j : ℝ) * θ) =
      Real.sin ((M : ℝ) * θ / 2) * Real.cos (((M : ℝ) - 1) * θ / 2) / Real.sin (θ / 2) := by
  have htel := sum_range_cos_mul_sin M θ
  have hleft :
      ∑ j ∈ Finset.range M, 2 * Real.cos ((j : ℝ) * θ) * Real.sin (θ / 2) =
        2 * Real.sin (θ / 2) * ∑ j ∈ Finset.range M, Real.cos ((j : ℝ) * θ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hright :
      Real.sin (((M : ℝ) - 1 / 2) * θ) + Real.sin (θ / 2) =
        2 * Real.sin ((M : ℝ) * θ / 2) * Real.cos (((M : ℝ) - 1) * θ / 2) := by
    have h1 : (((M : ℝ) - 1 / 2) * θ) = (M : ℝ) * θ / 2 + ((M : ℝ) - 1) * θ / 2 := by ring
    have h2 : θ / 2 = (M : ℝ) * θ / 2 - ((M : ℝ) - 1) * θ / 2 := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  rw [hleft, hright] at htel
  have h2sin : 2 * Real.sin (θ / 2) ≠ 0 := mul_ne_zero two_ne_zero hsin
  calc
    ∑ j ∈ Finset.range M, Real.cos ((j : ℝ) * θ)
        = (2 * Real.sin (θ / 2) * ∑ j ∈ Finset.range M, Real.cos ((j : ℝ) * θ)) /
            (2 * Real.sin (θ / 2)) := by
          rw [mul_div_cancel_left₀ _ h2sin]
    _ = (2 * Real.sin ((M : ℝ) * θ / 2) * Real.cos (((M : ℝ) - 1) * θ / 2)) /
          (2 * Real.sin (θ / 2)) := by rw [htel]
    _ = Real.sin ((M : ℝ) * θ / 2) * Real.cos (((M : ℝ) - 1) * θ / 2) / Real.sin (θ / 2) := by
          field_simp [hsin]

/-- Exact closed-form discrete sample mean of $s_j = A \cos(j \varphi)$ for
$\sin(\varphi/2) \neq 0$:
$\frac{A}{M} \sin(M\varphi/2) \cos[(M-1)\varphi/2] / \sin(\varphi/2)$. -/
theorem sampleMean_sampledSHO {M : ℕ} (hM : 0 < M) (A : ℝ) {φ : ℝ} (hsin : Real.sin (φ / 2) ≠ 0) :
    Statistics.sampleMean (sampledSHO M A φ) =
      (A / (M : ℝ)) *
        (Real.sin ((M : ℝ) * φ / 2) * Real.cos (((M : ℝ) - 1) * φ / 2) / Real.sin (φ / 2)) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Statistics.sampleMean_def, Fintype.card_fin]
  have hsum :
      ∑ j : Fin M, sampledSHO M A φ j = A * ∑ j ∈ Finset.range M, Real.cos ((j : ℝ) * φ) := by
    simp only [sampledSHO_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ A * Real.cos ((j : ℝ) * φ)), Finset.mul_sum]
  rw [hsum, sum_range_cos M hsin]
  field_simp [hM0, hsin]

private lemma cos_sq_eq (θ : ℝ) : (Real.cos θ) ^ 2 = 1 / 2 + 1 / 2 * Real.cos (2 * θ) := by
  linarith [Real.cos_two_mul θ]

/-- Exact closed-form discrete second moment of $s_j = A \cos(j \varphi)$ for $\sin \varphi \neq 0$:
$\frac{1}{2}A^2 + \frac{1}{2}A^2 M^{-1} \sin(M\varphi) \cos[(M-1)\varphi] / \sin \varphi$. -/
theorem sampleMean_sq_sampledSHO {M : ℕ} (hM : 0 < M) (A : ℝ) {φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    Statistics.sampleMean (fun j : Fin M ↦ (sampledSHO M A φ j) ^ 2) =
      (1 / 2) * A ^ 2 +
        (1 / 2) * A ^ 2 * (M : ℝ)⁻¹ *
          (Real.sin ((M : ℝ) * φ) * Real.cos (((M : ℝ) - 1) * φ) / Real.sin φ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsin_half : Real.sin (2 * φ / 2) ≠ 0 := by
    simpa [mul_div_cancel_left₀ _ two_ne_zero] using hsin
  rw [Statistics.sampleMean_def, Fintype.card_fin]
  have hsum :
      (∑ j : Fin M, (sampledSHO M A φ j) ^ 2) =
        (M : ℝ) * ((1 / 2) * A ^ 2) +
          (1 / 2) * A ^ 2 * ∑ j ∈ Finset.range M, Real.cos ((j : ℝ) * (2 * φ)) := by
    have hpt : ∀ j : Fin M,
        (sampledSHO M A φ j) ^ 2 =
          (1 / 2) * A ^ 2 + (1 / 2) * A ^ 2 * Real.cos ((j : ℝ) * (2 * φ)) := by
      intro j
      rw [sampledSHO_apply, mul_pow, cos_sq_eq]
      ring_nf
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Real.cos ((j : ℝ) * (2 * φ)))]
  rw [hsum, sum_range_cos M hsin_half]
  have hmul1 : (M : ℝ) * (2 * φ) / 2 = (M : ℝ) * φ := by ring
  have hmul2 : ((M : ℝ) - 1) * (2 * φ) / 2 = ((M : ℝ) - 1) * φ := by ring
  have hmul3 : 2 * φ / 2 = φ := by ring
  rw [hmul1, hmul2, hmul3]
  field_simp [hM0, hsin]

/-- For noiseless shifted SHO observations $x_j = A \cos(j \varphi) + \mu$ ($M > 0$), the
residual-sum-of-squares reduction $\mathrm{RSS}_{\mathrm{noise}}(\bar{x}) -
\mathrm{RSS}_{\mathrm{SHO}}$ equals $M \mathrm{Var}[s]$. -/
theorem deltaRSS_noiseless_sampledSHO {M : ℕ} (hM : 0 < M) (A φ μ : ℝ) :
    let x : Fin M → ℝ := fun j ↦ sampledSHO M A φ j + μ
    Statistics.residualSumSquares x (fun _ ↦ Statistics.sampleMean x) -
        Statistics.residualSumSquares x (fun j ↦ A * Real.cos ((j : ℝ) * φ) + μ) =
      (M : ℝ) * empiricalVariance (sampledSHO M A φ) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  intro x
  have hx_eq : (fun j : Fin M ↦ A * Real.cos ((j : ℝ) * φ) + μ) = x := rfl
  rw [hx_eq, Statistics.residualSumSquares_self, sub_zero,
    ← Statistics.totalSumSquares_eq_residualSumSquares]
  change Statistics.totalSumSquares (fun j ↦ sampledSHO M A φ j + μ) = _
  rw [Statistics.totalSumSquares_add_const, ← card_mul_empiricalVariance_eq_totalSumSquares,
    Fintype.card_fin]

/-- Exact Gaussian AIC difference comparing the four-parameter SHO model against the two-parameter
pure-noise model on noiseless observations $x_j = A \cos(j\varphi) + \mu$ ($M > 0$) with common
noise standard deviation $\sigma$: $4 - M \mathrm{Var}[s] / \sigma^2$. -/
theorem gaussianAIC_sub_noiseless_sampledSHO {M : ℕ} (hM : 0 < M) (A φ μ σ : ℝ) :
    let x : Fin M → ℝ := fun j ↦ sampledSHO M A φ j + μ
    gaussianAIC 4 x (fun j ↦ A * Real.cos ((j : ℝ) * φ) + μ) σ -
        gaussianAIC 2 x (fun _ ↦ Statistics.sampleMean x) σ =
      4 - (M : ℝ) * empiricalVariance (sampledSHO M A φ) / σ ^ 2 := by
  intro x
  rw [gaussianAIC_sub_same_sigma, deltaRSS_noiseless_sampledSHO hM A φ μ]
  norm_num

end DiscreteMoments

/-! ### Quantitative $O(1/M)$ Variance Convergence, Aliasing Sharpness, and Fixed-$M$ Failure -/

section VarianceConvergenceAndAliasing

private lemma sin_half_ne_zero_of_sin_ne_zero {φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    Real.sin (φ / 2) ≠ 0 := by
  intro h0
  apply hsin
  have h2 : φ = 2 * (φ / 2) := by ring
  rw [h2, Real.sin_two_mul, h0]
  ring

/-- Non-asymptotic $O(1/M)$ error bound for the discrete SHO empirical variance when
$\sin \varphi \neq 0$:
$\left|\mathrm{Var}[s] - \frac{A^2}{2}\right| \le \frac{A^2}{2M|\sin\varphi|} +
\frac{A^2}{M^2 \sin^2(\varphi/2)}$. -/
theorem abs_empiricalVariance_sampledSHO_sub_le {M : ℕ} (hM : 0 < M) (A : ℝ) {φ : ℝ}
    (hsin : Real.sin φ ≠ 0) :
    |empiricalVariance (sampledSHO M A φ) - A ^ 2 / 2| ≤
      A ^ 2 / (2 * (M : ℝ) * |Real.sin φ|) + A ^ 2 / ((M : ℝ) ^ 2 * (Real.sin (φ / 2)) ^ 2) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsin_half : Real.sin (φ / 2) ≠ 0 := sin_half_ne_zero_of_sin_ne_zero hsin
  rw [empiricalVariance_eq_sampleMean_sq_sub_sq_sampleMean,
    sampleMean_sq_sampledSHO hM A hsin, sampleMean_sampledSHO hM A hsin_half]
  set t₁ : ℝ :=
    (1 / 2) * A ^ 2 * (M : ℝ)⁻¹ *
      (Real.sin ((M : ℝ) * φ) * Real.cos (((M : ℝ) - 1) * φ) / Real.sin φ)
  set t₂ : ℝ :=
    ((A / (M : ℝ)) *
      (Real.sin ((M : ℝ) * φ / 2) * Real.cos (((M : ℝ) - 1) * φ / 2) / Real.sin (φ / 2))) ^ 2
  have hdiff : (1 / 2) * A ^ 2 + t₁ - t₂ - A ^ 2 / 2 = t₁ - t₂ := by ring
  rw [hdiff]
  have ht₁_eq :
      t₁ = (A ^ 2 * (Real.sin ((M : ℝ) * φ) * Real.cos (((M : ℝ) - 1) * φ))) /
        (2 * (M : ℝ) * Real.sin φ) := by
    simp only [t₁]
    field_simp [hM_pos.ne', hsin]
  have ht₁_bound : |t₁| ≤ A ^ 2 / (2 * (M : ℝ) * |Real.sin φ|) := by
    rw [ht₁_eq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg A), abs_mul,
      abs_mul (2 * (M : ℝ)), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))]
    have hs := Real.abs_sin_le_one ((M : ℝ) * φ)
    have hc := Real.abs_cos_le_one (((M : ℝ) - 1) * φ)
    have htrig : |Real.sin ((M : ℝ) * φ)| * |Real.cos (((M : ℝ) - 1) * φ)| ≤ 1 :=
      (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans (by simpa using hs)
    have hnum : A ^ 2 * (|Real.sin ((M : ℝ) * φ)| * |Real.cos (((M : ℝ) - 1) * φ)|) ≤ A ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left htrig (sq_nonneg A)
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have ht₂_eq :
      t₂ = (A ^ 2 * ((Real.sin ((M : ℝ) * φ / 2)) ^ 2 * (Real.cos (((M : ℝ) - 1) * φ / 2)) ^ 2)) /
        ((M : ℝ) ^ 2 * (Real.sin (φ / 2)) ^ 2) := by
    simp only [t₂]
    field_simp [hM_pos.ne', hsin_half]
  have ht₂_bound : |t₂| ≤ A ^ 2 / ((M : ℝ) ^ 2 * (Real.sin (φ / 2)) ^ 2) := by
    rw [abs_of_nonneg (sq_nonneg _), ht₂_eq]
    have hs2 : (Real.sin ((M : ℝ) * φ / 2)) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
    have hc2 : (Real.cos (((M : ℝ) - 1) * φ / 2)) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
    have htrig :
        (Real.sin ((M : ℝ) * φ / 2)) ^ 2 * (Real.cos (((M : ℝ) - 1) * φ / 2)) ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)).trans (by simpa using hs2)
    have hnum :
        A ^ 2 * ((Real.sin ((M : ℝ) * φ / 2)) ^ 2 * (Real.cos (((M : ℝ) - 1) * φ / 2)) ^ 2) ≤
          A ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left htrig (sq_nonneg A)
    exact div_le_div_of_nonneg_right hnum (by positivity)
  exact (abs_sub t₁ t₂).trans (add_le_add ht₁_bound ht₂_bound)

/-- Asymptotic convergence of the discrete SHO empirical variance to $A^2 / 2$ as $M \to \infty$
whenever $\sin \varphi \neq 0$. -/
theorem tendsto_empiricalVariance_sampledSHO (A : ℝ) {φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    Filter.Tendsto (fun M : ℕ ↦ empiricalVariance (sampledSHO M A φ))
      Filter.atTop (nhds (A ^ 2 / 2)) := by
  have h1 : Filter.Tendsto (fun M : ℕ ↦ (A ^ 2 / (2 * |Real.sin φ|)) / (M : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun M : ℕ ↦ (A ^ 2 / (Real.sin (φ / 2)) ^ 2) / ((M : ℝ) ^ 2))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hsum :
      Filter.Tendsto
        (fun M : ℕ ↦
          A ^ 2 / (2 * (M : ℝ) * |Real.sin φ|) + A ^ 2 / ((M : ℝ) ^ 2 * (Real.sin (φ / 2)) ^ 2))
        Filter.atTop (nhds 0) := by
    have hadd := h1.add h2
    rw [add_zero] at hadd
    refine hadd.congr fun M ↦ ?_
    ring
  have habs :
      Filter.Tendsto (fun M : ℕ ↦ |empiricalVariance (sampledSHO M A φ) - A ^ 2 / 2|)
        Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hsum
    refine Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩
    exact abs_empiricalVariance_sampledSHO_sub_le hM A hsin
  exact tendsto_iff_norm_sub_tendsto_zero.mpr habs

/-- Strobe-aliasing sharpness counterexample: when $\varphi = 2\pi k$ ($k \in \mathbb{Z}$), every
discrete sample equals $A$, so the empirical variance vanishes identically for all $M$. -/
theorem empiricalVariance_sampledSHO_two_pi_int (M : ℕ) (A : ℝ) (k : ℤ) :
    empiricalVariance (sampledSHO M A (2 * Real.pi * (k : ℝ))) = 0 := by
  have hconst : sampledSHO M A (2 * Real.pi * (k : ℝ)) = fun _ ↦ A := by
    ext j
    rw [sampledSHO_apply]
    have harg : (j : ℝ) * (2 * Real.pi * (k : ℝ)) =
        0 + (((j : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_zero, mul_one]
  rw [hconst, empiricalVariance_const]

private lemma sum_range_neg_one_pow_even (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp [pow_add]

/-- Nyquist-aliasing sharpness counterexample: when $\varphi = (2k + 1)\pi$ ($k \in \mathbb{Z}$) and
the sample count $M = 2m$ ($m > 0$) is even, the discrete samples alternate $\pm A$ with zero
sample mean and empirical variance $A^2$ (double the generic asymptotic variance $A^2 / 2$). -/
theorem empiricalVariance_sampledSHO_odd_pi_even {m : ℕ} (hm : 0 < m) (A : ℝ) (k : ℤ) :
    empiricalVariance (sampledSHO (2 * m) A ((2 * (k : ℝ) + 1) * Real.pi)) = A ^ 2 := by
  have : Nonempty (Fin (2 * m)) := Fin.pos_iff_nonempty.mp (Nat.mul_pos (by norm_num) hm)
  have hval : ∀ j : Fin (2 * m),
      sampledSHO (2 * m) A ((2 * (k : ℝ) + 1) * Real.pi) j = A * (-1 : ℝ) ^ (j : ℕ) := by
    intro j
    rw [sampledSHO_apply]
    have harg : (j : ℝ) * ((2 * (k : ℝ) + 1) * Real.pi) =
        ((j : ℕ) : ℝ) * Real.pi + (((j : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_nat_mul_pi]
  have hmean :
      Statistics.sampleMean (sampledSHO (2 * m) A ((2 * (k : ℝ) + 1) * Real.pi)) = 0 := by
    rw [Statistics.sampleMean_def]
    have hsum :
        (∑ j : Fin (2 * m), sampledSHO (2 * m) A ((2 * (k : ℝ) + 1) * Real.pi) j) = 0 := by
      simp_rw [hval]
      rw [← Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (-1 : ℝ) ^ j),
        sum_range_neg_one_pow_even m, mul_zero]
    rw [hsum, zero_div]
  have hsq :
      Statistics.sampleMean
          (fun j : Fin (2 * m) ↦ (sampledSHO (2 * m) A ((2 * (k : ℝ) + 1) * Real.pi) j) ^ 2) =
        A ^ 2 := by
    have hconst :
        (fun j : Fin (2 * m) ↦ (sampledSHO (2 * m) A ((2 * (k : ℝ) + 1) * Real.pi) j) ^ 2) =
          fun _ ↦ A ^ 2 := by
      ext j
      rw [hval j, mul_pow, ← pow_mul, mul_comm (j : ℕ) 2, pow_mul]
      norm_num
    rw [hconst, Statistics.sampleMean_const]
  rw [empiricalVariance_eq_sampleMean_sq_sub_sq_sampleMean, hsq, hmean]
  ring

/-- Fixed-$M$ oversampling collapse: for any fixed sample count $M$, the discrete SHO empirical
variance vanishes as the sampling frequency $f \to \infty$ because all $M$ samples concentrate near
the initial value $A$. -/
theorem tendsto_empiricalVariance_sampledSHO_atTop_freq (M : ℕ) (A ω : ℝ) :
    Filter.Tendsto (fun f : ℝ ↦ empiricalVariance (sampledSHO M A (ω / f)))
      Filter.atTop (nhds 0) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [empiricalVariance_def]
  · have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hpt : ∀ j : Fin M,
        Filter.Tendsto (fun f : ℝ ↦ sampledSHO M A (ω / f) j) Filter.atTop (nhds A) := by
      intro j
      have hid : Filter.Tendsto (fun f : ℝ ↦ f) Filter.atTop Filter.atTop := Filter.tendsto_id
      have harg : Filter.Tendsto (fun f : ℝ ↦ (j : ℝ) * (ω / f)) Filter.atTop (nhds 0) := by
        simpa [mul_zero] using
          tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hid)
      have hcos :
          Filter.Tendsto (fun f : ℝ ↦ Real.cos ((j : ℝ) * (ω / f))) Filter.atTop (nhds 1) := by
        have hc := Real.continuous_cos.continuousAt.tendsto.comp harg
        rw [Real.cos_zero] at hc
        exact hc
      simpa [sampledSHO_apply, mul_one] using tendsto_const_nhds.mul hcos
    have hmean :
        Filter.Tendsto (fun f : ℝ ↦ Statistics.sampleMean (sampledSHO M A (ω / f)))
          Filter.atTop (nhds A) := by
      simp_rw [Statistics.sampleMean_def, Fintype.card_fin]
      have hsum :
          Filter.Tendsto (fun f : ℝ ↦ ∑ j : Fin M, sampledSHO M A (ω / f) j)
            Filter.atTop (nhds ((M : ℝ) * A)) := by
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          tendsto_finsetSum Finset.univ fun j _ ↦ hpt j
      simpa [mul_div_cancel_left₀ _ hM0] using hsum.div_const (M : ℝ)
    have htss :
        Filter.Tendsto (fun f : ℝ ↦ Statistics.totalSumSquares (sampledSHO M A (ω / f)))
          Filter.atTop (nhds 0) := by
      simp_rw [Statistics.totalSumSquares_def]
      have hterm : ∀ j : Fin M,
          Filter.Tendsto
            (fun f : ℝ ↦
              (sampledSHO M A (ω / f) j - Statistics.sampleMean (sampledSHO M A (ω / f))) ^ 2)
            Filter.atTop (nhds 0) := by
        intro j
        simpa [sub_self] using ((hpt j).sub hmean).pow 2
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
    simp_rw [empiricalVariance_def, Fintype.card_fin]
    simpa [zero_div] using htss.div_const (M : ℝ)

/-- Fixed-$M$ oversampling pathology: for any fixed sample count $M$ and positive noise scale
$\sigma > 0$, sufficiently high sampling frequencies $f$ satisfy
$0 < 4 - M \mathrm{Var}[s] / \sigma^2$, so AIC favors the pure-noise null model over the true
SHO model. -/
theorem eventually_sho_fixedM_prefers_noise (M : ℕ) (A ω : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ f : ℝ in Filter.atTop,
      0 < 4 - (M : ℝ) * empiricalVariance (sampledSHO M A (ω / f)) / σ ^ 2 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hmul :
      Filter.Tendsto (fun f : ℝ ↦ (M : ℝ) * empiricalVariance (sampledSHO M A (ω / f)))
        Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul (tendsto_empiricalVariance_sampledSHO_atTop_freq M A ω)
  have hev : ∀ᶠ f : ℝ in Filter.atTop,
      (M : ℝ) * empiricalVariance (sampledSHO M A (ω / f)) < 4 * σ ^ 2 :=
    hmul.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 4 * σ ^ 2))
  refine hev.mono fun f hf ↦ ?_
  rw [sub_pos, div_lt_iff₀ hσ2]
  exact hf

/-- Direct `gaussianAIC` formulation of fixed-$M$ oversampling failure: for $M > 0$ samples,
offset $\mu$, and common noise scale $\sigma > 0$, sufficiently high sampling frequencies $f$ yield
strictly smaller Gaussian AIC for the pure-noise null model than for the true SHO model. -/
theorem eventually_sho_fixedM_gaussianAIC_prefers_noise {M : ℕ} (hM : 0 < M)
    (A ω μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ f : ℝ in Filter.atTop,
      let x : Fin M → ℝ := fun j ↦ sampledSHO M A (ω / f) j + μ
      gaussianAIC 2 x (fun _ ↦ Statistics.sampleMean x) σ <
        gaussianAIC 4 x (fun j ↦ A * Real.cos ((j : ℝ) * (ω / f)) + μ) σ := by
  refine (eventually_sho_fixedM_prefers_noise M A ω hσ).mono fun f hf ↦ ?_
  intro x
  rw [← sub_pos, gaussianAIC_sub_noiseless_sampledSHO hM A (ω / f) μ σ]
  exact hf

end VarianceConvergenceAndAliasing

/-! ### Fixed-Window Crossover Laws, Fig. 2 Benchmarks, and Ergodic-Variance Scaling -/

section FixedWindowAndErgodicScaling

/-- Asymptotic noiseless SHO residual-sum-of-squares reduction
$\Delta\mathrm{RSS} = t_{\max} f A^2 / 2$ over a fixed observation window $t_{\max}$ at sampling
frequency $f$. -/
noncomputable def shoAsymptoticDeltaRSS (tmax f A : ℝ) : ℝ :=
  tmax * f * A ^ 2 / 2

/-- Unfolding identity for `shoAsymptoticDeltaRSS`. -/
lemma shoAsymptoticDeltaRSS_def (tmax f A : ℝ) :
    shoAsymptoticDeltaRSS tmax f A = tmax * f * A ^ 2 / 2 := by
  rfl

/-- Asymptotic fixed-window SHO AIC difference
$\Delta\mathrm{AIC} = 4 - t_{\max} f A^2 / (2\sigma^2)$ between the four-parameter SHO model and
the two-parameter pure-noise null model. -/
noncomputable def shoAsymptoticDeltaAIC (tmax f A σ : ℝ) : ℝ :=
  4 - shoAsymptoticDeltaRSS tmax f A / σ ^ 2

/-- Unfolding identity for `shoAsymptoticDeltaAIC`. -/
lemma shoAsymptoticDeltaAIC_def (tmax f A σ : ℝ) :
    shoAsymptoticDeltaAIC tmax f A σ = 4 - shoAsymptoticDeltaRSS tmax f A / σ ^ 2 := by
  rfl

/-- Fixed-window SHO crossover sampling frequency $f_c = 8\sigma^2 / (t_{\max} A^2)$. -/
noncomputable def shoCriticalFreq (tmax A σ : ℝ) : ℝ :=
  8 * σ ^ 2 / (tmax * A ^ 2)

/-- Unfolding identity for `shoCriticalFreq`. -/
lemma shoCriticalFreq_def (tmax A σ : ℝ) :
    shoCriticalFreq tmax A σ = 8 * σ ^ 2 / (tmax * A ^ 2) := by
  rfl

/-- Fixed-window SHO critical noise-to-amplitude ratio $(\sigma/A)_c = \sqrt{t_{\max} f / 8}$. -/
noncomputable def shoCriticalNoiseRatio (tmax f : ℝ) : ℝ :=
  Real.sqrt (tmax * f / 8)

/-- Unfolding identity for `shoCriticalNoiseRatio`. -/
lemma shoCriticalNoiseRatio_def (tmax f : ℝ) :
    shoCriticalNoiseRatio tmax f = Real.sqrt (tmax * f / 8) := by
  rfl

/-- Exact crossover-frequency root characterization: `shoAsymptoticDeltaAIC tmax f A σ = 0` holds
if and only if `f = shoCriticalFreq tmax A σ` (for $t_{\max}, A, \sigma > 0$). -/
theorem shoAsymptoticDeltaAIC_eq_zero_iff_freq {tmax f A σ : ℝ}
    (ht : 0 < tmax) (hA : 0 < A) (hσ : 0 < σ) :
    shoAsymptoticDeltaAIC tmax f A σ = 0 ↔ f = shoCriticalFreq tmax A σ := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have htA2 : tmax * A ^ 2 ≠ 0 := mul_ne_zero ht.ne' (pow_ne_zero 2 hA.ne')
  rw [shoAsymptoticDeltaAIC_def, shoAsymptoticDeltaRSS_def, shoCriticalFreq_def, sub_eq_zero,
    eq_comm, div_eq_iff hσ2]
  constructor <;> intro h
  · rw [eq_div_iff htA2]
    linarith
  · rw [h]
    field_simp [htA2]
    norm_num

/-- Exact critical-noise-ratio root characterization: `shoAsymptoticDeltaAIC tmax f A σ = 0` holds
if and only if $\sigma / A = \sqrt{t_{\max} f / 8}$ (for $t_{\max}, f, A, \sigma > 0$). -/
theorem shoAsymptoticDeltaAIC_eq_zero_iff_noiseRatio {tmax f A σ : ℝ}
    (ht : 0 < tmax) (hf : 0 < f) (hA : 0 < A) (hσ : 0 < σ) :
    shoAsymptoticDeltaAIC tmax f A σ = 0 ↔ σ / A = shoCriticalNoiseRatio tmax f := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA.ne'
  have hratio_nn : 0 ≤ σ / A := div_nonneg hσ.le hA.le
  have hrad_nn : 0 ≤ tmax * f / 8 := div_nonneg (mul_nonneg ht.le hf.le) (by norm_num)
  rw [shoAsymptoticDeltaAIC_def, shoAsymptoticDeltaRSS_def, shoCriticalNoiseRatio_def,
    sub_eq_zero, eq_comm, div_eq_iff hσ2,
    eq_comm.trans (Real.sqrt_eq_iff_eq_sq hrad_nn hratio_nn)]
  constructor <;> intro h
  · have hmul : (σ / A) ^ 2 * A ^ 2 = (tmax * f / 8) * A ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ hA2]
      linarith
    exact (mul_right_cancel₀ hA2 hmul).symm
  · have hmul : (tmax * f / 8) * (8 * A ^ 2) = (σ / A) ^ 2 * (8 * A ^ 2) := by
      rw [h]
    rw [div_pow] at hmul
    field_simp [hA2] at hmul ⊢
    linarith

/-- Exact super-critical frequency characterization: the SHO model is strictly favored
(`shoAsymptoticDeltaAIC tmax f A σ < 0`) if and only if $f > f_c$
(for $t_{\max}, A, \sigma > 0$). -/
theorem shoAsymptoticDeltaAIC_lt_zero_iff_freq {tmax f A σ : ℝ}
    (ht : 0 < tmax) (hA : 0 < A) (hσ : 0 < σ) :
    shoAsymptoticDeltaAIC tmax f A σ < 0 ↔ shoCriticalFreq tmax A σ < f := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have htA2 : 0 < tmax * A ^ 2 := mul_pos ht (sq_pos_of_pos hA)
  rw [shoAsymptoticDeltaAIC_def, shoAsymptoticDeltaRSS_def, shoCriticalFreq_def, sub_lt_zero,
    lt_div_iff₀ hσ2, div_lt_iff₀ htA2]
  constructor <;> intro h <;> linarith

/-- Exact sub-critical noise-ratio characterization: the SHO model is strictly favored
(`shoAsymptoticDeltaAIC tmax f A σ < 0`) if and only if $\sigma / A < (\sigma / A)_c$
(for $t_{\max}, f, A, \sigma > 0$). -/
theorem shoAsymptoticDeltaAIC_lt_zero_iff_noiseRatio {tmax f A σ : ℝ}
    (ht : 0 < tmax) (hf : 0 < f) (hA : 0 < A) (hσ : 0 < σ) :
    shoAsymptoticDeltaAIC tmax f A σ < 0 ↔ σ / A < shoCriticalNoiseRatio tmax f := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA
  have hratio_nn : 0 ≤ σ / A := div_nonneg hσ.le hA.le
  have hrad_nn : 0 ≤ tmax * f / 8 := div_nonneg (mul_nonneg ht.le hf.le) (by norm_num)
  rw [shoAsymptoticDeltaAIC_def, shoAsymptoticDeltaRSS_def, shoCriticalNoiseRatio_def, sub_lt_zero,
    lt_div_iff₀ hσ2, ← sq_lt_sq₀ hratio_nn (Real.sqrt_nonneg _), Real.sq_sqrt hrad_nn, div_pow]
  constructor <;> intro h
  · rw [div_lt_div_iff₀ hA2 (by norm_num)]
    linarith
  · rw [div_lt_div_iff₀ hA2 (by norm_num)] at h
    linarith

/-- Square-root frequency scaling law: multiplying the sampling frequency by $c \ge 0$ scales the
critical noise-to-amplitude ratio by $\sqrt{c}$. -/
theorem shoCriticalNoiseRatio_mul_freq {tmax c f : ℝ}
    (ht : 0 ≤ tmax) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    shoCriticalNoiseRatio tmax (c * f) = Real.sqrt c * shoCriticalNoiseRatio tmax f := by
  have htf : 0 ≤ tmax * f / 8 := div_nonneg (mul_nonneg ht hf) (by norm_num)
  have htcf : 0 ≤ tmax * (c * f) / 8 :=
    div_nonneg (mul_nonneg ht (mul_nonneg hc hf)) (by norm_num)
  rw [shoCriticalNoiseRatio_def, shoCriticalNoiseRatio_def]
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [Real.sq_sqrt htcf, mul_pow, Real.sq_sqrt hc, Real.sq_sqrt htf]
  ring

/-- Low-frequency Fig. 2 numerical benchmark ($t_{\max} = 1000$, $f = 0.1$):
$(\sigma / A)_c \in (3.5, 3.6)$. -/
theorem shoCriticalNoiseRatio_fig2_low :
    7 / 2 < shoCriticalNoiseRatio 1000 (1 / 10) ∧
      shoCriticalNoiseRatio 1000 (1 / 10) < 36 / 10 := by
  rw [shoCriticalNoiseRatio_def]
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- High-frequency Fig. 2 numerical benchmark ($t_{\max} = 1000$, $f = 10$):
$(\sigma / A)_c \in (35, 36)$. -/
theorem shoCriticalNoiseRatio_fig2_high :
    35 < shoCriticalNoiseRatio 1000 10 ∧ shoCriticalNoiseRatio 1000 10 < 36 := by
  rw [shoCriticalNoiseRatio_def]
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Critical noise standard deviation characterization for a general model comparison with
complexity gap $\Delta k > 0$ and signal variance $V \ge 0$: the AIC crossover equation
$2\Delta k - M V / \sigma^2 = 0$ ($\sigma > 0$) holds if and only if
$\sigma = \sqrt{M V / (2\Delta k)}$. -/
theorem criticalNoiseStd_eq_iff (M : ℕ) {V Δk σ : ℝ} (hΔk : 0 < Δk) (hσ : 0 < σ) :
    2 * Δk - (M : ℝ) * V / σ ^ 2 = 0 ↔ σ = Real.sqrt ((M : ℝ) * V / (2 * Δk)) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have h2Δk : 2 * Δk ≠ 0 := by linarith
  rw [sub_eq_zero, eq_comm, div_eq_iff hσ2]
  constructor <;> intro h
  · have hsq : σ ^ 2 = (M : ℝ) * V / (2 * Δk) := by
      rw [eq_div_iff h2Δk]
      linarith
    rw [← hsq, Real.sqrt_sq hσ.le]
  · have hpos_arg : 0 < (M : ℝ) * V / (2 * Δk) := by
      by_contra hle
      push Not at hle
      rw [Real.sqrt_eq_zero_of_nonpos hle] at h
      exact hσ.ne' h
    have hsq : σ ^ 2 = (M : ℝ) * V / (2 * Δk) := by
      rw [h, Real.sq_sqrt hpos_arg.le]
    rw [hsq]
    field_simp [h2Δk]

/-- General $\sqrt{M}$ critical-noise scaling law for deterministic trajectories with convergent
sampling variance: for any trajectory $X : \mathbb{R} \to \mathbb{R}$, complexity gap
$\Delta k > 0$, and sampling schedule $f : \mathbb{N} \to \mathbb{R}$ whose sample variances
$V(M) = \mathrm{Var}[X(j / f(M))]$ converge to $V_\infty > 0$, the normalized critical noise level
$\sigma_c(M) / \sqrt{M} = \sqrt{M V(M) / (2\Delta k)} / \sqrt{M}$ converges to
$\sqrt{V_\infty / (2\Delta k)}$ as $M \to \infty$. -/
theorem tendsto_ergodic_criticalNoiseStd_div_sqrt
    (X : ℝ → ℝ) (f : ℕ → ℝ) {Δk V_inf : ℝ} (hΔk : 0 < Δk) (hV_inf : 0 < V_inf)
    (hV : Filter.Tendsto (fun M : ℕ ↦ empiricalVariance (fun j : Fin M ↦ X ((j : ℝ) / f M)))
      Filter.atTop (nhds V_inf)) :
    Filter.Tendsto
      (fun M : ℕ ↦
        Real.sqrt ((M : ℝ) * empiricalVariance (fun j : Fin M ↦ X ((j : ℝ) / f M)) /
          (2 * Δk)) / Real.sqrt (M : ℝ))
      Filter.atTop (nhds (Real.sqrt (V_inf / (2 * Δk)))) := by
  have h2Δk : 0 < 2 * Δk := by linarith
  have hevV : ∀ᶠ M : ℕ in Filter.atTop,
      0 < empiricalVariance (fun j : Fin M ↦ X ((j : ℝ) / f M)) :=
    hV.eventually (Ioi_mem_nhds hV_inf)
  have hlim :
      Filter.Tendsto
        (fun M : ℕ ↦ Real.sqrt (empiricalVariance (fun j : Fin M ↦ X ((j : ℝ) / f M)) / (2 * Δk)))
        Filter.atTop (nhds (Real.sqrt (V_inf / (2 * Δk)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (hV.div_const (2 * Δk))
  refine hlim.congr' ?_
  refine (hevV.and (Filter.eventually_ge_atTop 1)).mono fun M ⟨hVM, hM⟩ ↦ ?_
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have h1_nn : 0 ≤ empiricalVariance (fun j : Fin M ↦ X ((j : ℝ) / f M)) / (2 * Δk) :=
    div_nonneg hVM.le h2Δk.le
  have h2_nn :
      0 ≤ (M : ℝ) * empiricalVariance (fun j : Fin M ↦ X ((j : ℝ) / f M)) / (2 * Δk) :=
    div_nonneg (mul_nonneg hM_pos.le hVM.le) h2Δk.le
  dsimp only
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _)
    (div_nonneg (Real.sqrt_nonneg _) hsqrt_pos.le)).mp ?_
  rw [Real.sq_sqrt h1_nn, div_pow, Real.sq_sqrt h2_nn, Real.sq_sqrt hM_pos.le]
  field_simp [hM_pos.ne']

/-- Specialization of `tendsto_ergodic_criticalNoiseStd_div_sqrt` to the simple harmonic oscillator
$X(t) = A \cos(\omega t)$ ($A \neq 0$) at constant sampling frequency $f_0$ with
$\sin(\omega / f_0) \neq 0$ and complexity gap $\Delta k = 2$, recovering the asymptotic normalized
critical noise $\sqrt{A^2 / 8}$. -/
theorem tendsto_sho_criticalNoiseStd_div_sqrt
    {A ω f₀ : ℝ} (hA : A ≠ 0) (hsin : Real.sin (ω / f₀) ≠ 0) :
    Filter.Tendsto
      (fun M : ℕ ↦
        Real.sqrt ((M : ℝ) * empiricalVariance (sampledSHO M A (ω / f₀)) / (2 * 2)) /
          Real.sqrt (M : ℝ))
      Filter.atTop (nhds (Real.sqrt ((A ^ 2 / 2) / (2 * 2)))) := by
  have hV_inf : 0 < A ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hA) (by norm_num)
  have hV :
      Filter.Tendsto
        (fun M : ℕ ↦
          empiricalVariance (fun j : Fin M ↦ shoTrajectory A ω 0 ((j : ℝ) / f₀)))
        Filter.atTop (nhds (A ^ 2 / 2)) := by
    have hcongr :
        (fun M : ℕ ↦
          empiricalVariance (fun j : Fin M ↦ shoTrajectory A ω 0 ((j : ℝ) / f₀))) =
        fun M : ℕ ↦ empiricalVariance (sampledSHO M A (ω / f₀)) := by
      ext M
      congr 1
      ext j
      exact (sampledSHO_eq_shoTrajectory M A ω f₀ j).symm
    rw [hcongr]
    exact tendsto_empiricalVariance_sampledSHO A hsin
  have hgen := tendsto_ergodic_criticalNoiseStd_div_sqrt
    (shoTrajectory A ω 0) (fun _ ↦ f₀) (by norm_num : (0 : ℝ) < 2) hV_inf hV
  refine hgen.congr fun M ↦ ?_
  have hfun : (fun j : Fin M ↦ shoTrajectory A ω 0 ((j : ℝ) / f₀)) = sampledSHO M A (ω / f₀) := by
    ext j
    exact (sampledSHO_eq_shoTrajectory M A ω f₀ j).symm
  rw [hfun]

end FixedWindowAndErgodicScaling

end Papers.arxiv_2511_14931
