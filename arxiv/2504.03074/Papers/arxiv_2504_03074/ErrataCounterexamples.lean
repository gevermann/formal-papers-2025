module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Jeffrey W. Banks, William D.
   Henshaw, Donald W. Schwendeman, "An Optimal O(N) Helmholtz Solver for Complex Geometry using
   WaveHoltz and Overset Grids", arXiv:2504.03074, https://arxiv.org/abs/2504.03074. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CosineFilter
public import Papers.arxiv_2504_03074.ContinuousWaveHoltz
public import Papers.arxiv_2504_03074.Defs
public import Papers.arxiv_2504_03074.DiscreteTimeCorrections
public import Papers.arxiv_2504_03074.PollutionAndDispersion

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Counterexamples for Compiled-Source Discrepancies in `arXiv:2504.03074`

Compiling counterexamples under standard Lean axioms on genuine canonical carriers witnessing the
discrepancies recorded in `README.md#formalization-notes` for `arXiv:2504.03074v1`:

1. Continuous filter sine closed form (`continuousAnalysis.tex`): missing factor of $1/2$ in the
   $\alpha / \lambda$ term (`erratum_continuous_beta_closed_form`).
2. Fully discrete modal analysis (`discreteAnalysis.tex`): initial condition
   (`erratum_discrete_modal_ic`), explicit forced modal ODE
   (`erratum_discrete_particular_freq_explicit`), non-resonance condition
   $\lambda_{h,m} \neq \omega_{e/i}$ vs $\lambda_{h,m} \neq \omega$
   (`erratum_explicit_nonresonance_resonant_at_omega`,
   `erratum_implicit_nonresonance_resonant_at_omega`), explicit $N_t = 3$ zero mode
   (`erratum_explicit_Nt_three_zero_mode`), and implicit upper limit $\omega_i N_t / 4$ vs
   $\omega N_t / 4$ (`erratum_implicit_upper_bound`).
3. Discrete sinc and derivative (`discreteBeta.tex`): aliasing at $m = N_t$
   (`erratum_discreteSinc_mul_Nt_ne_zero`) and printed derivative at $\lambda = \omega$
   (`erratum_discreteBeta_printed_deriv`).
4. Pollution error and high-order symbol (`pollution.tex`): $|\cos(bL)|$ vs $|\cos(\kappa b)|$
   (`erratum_pollution_homog_factor`) and order-$2$ discrete symbol
   (`erratum_pollution_order2_symbol`).
5. Fourth-order Cartesian CFL constant (`numericalApproach.tex`): $C_{2,4} = \sqrt{3}/2$ vs $3/4$
   (`erratum_cfl_order4_constant`).
-/

public section

namespace Papers.arxiv_2504_03074

open Real
open scoped Real

/-! ### Erratum 1: Continuous cosine filter sine closed form -/

/-- At $\omega = 2$, $N_p = 1$ ($\bar{T} = \pi$), $\alpha = 1/2$, and $\lambda = 1/2$, the exact
continuous cosine filter equals $-19/(15\pi)$, whereas the printed sine formula with
$\alpha / \lambda$ instead of $\alpha / (2\lambda)$ evaluates to $-34/(15\pi)$. -/
theorem erratum_continuous_beta_closed_form :
    let ω : ℝ := 2
    let Tbar : ℝ := waveHoltzFinalTime ω 1
    let α : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    cosineFilter ω Tbar α lam = -(19 / (15 * π)) ∧
      (2 / Tbar) * sin (lam * Tbar) * (lam / (lam ^ 2 - ω ^ 2) - α / lam) = -(34 / (15 * π)) ∧
      cosineFilter ω Tbar α lam ≠
        (2 / Tbar) * sin (lam * Tbar) * (lam / (lam ^ 2 - ω ^ 2) - α / lam) := by
  dsimp only
  have hTbar : waveHoltzFinalTime 2 1 = π := by rw [waveHoltzFinalTime_apply]; ring
  have hval : cosineFilter 2 (waveHoltzFinalTime 2 1) (1 / 2) (1 / 2) = -(19 / (15 * π)) := by
    rw [cosineFilter_eq_sin_mul_corrected (by norm_num) (le_refl 1) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num), hTbar, show (1 / 2 : ℝ) * π = π / 2 by ring,
      sin_pi_div_two]; ring
  have hprinted :
      (2 / waveHoltzFinalTime 2 1) * sin ((1 / 2) * waveHoltzFinalTime 2 1) *
        ((1 / 2) / ((1 / 2) ^ 2 - 2 ^ 2) - (1 / 2) / (1 / 2)) = -(34 / (15 * π)) := by
    rw [hTbar, show (1 / 2 : ℝ) * π = π / 2 by ring, sin_pi_div_two]; ring
  refine ⟨hval, hprinted, ?_⟩
  rw [hval, hprinted]
  intro h
  have hmul := congr_arg (fun x ↦ x * (15 * π)) h
  field_simp [pi_ne_zero] at hmul
  linarith

/-! ### Erratum 2: Fully discrete modal solution, non-resonance, and implicit upper limit -/

/-- For $\hat{u} = 1$ and $\hat{v} = 0$, the printed modal formula
$\hat{u}\cos(\omega_e t_0) + \hat{v}\cos(\lambda_e t_0)$ evaluates to $1 \neq \hat{v}$, violating
the initial condition $W^0 = \hat{v}$. -/
theorem erratum_discrete_modal_ic (ωe lam_e : ℝ) :
    let uHat : ℝ := 1
    let vHat : ℝ := 0
    uHat * cos (ωe * 0) + vHat * cos (lam_e * 0) = 1 ∧
      uHat * cos (ωe * 0) + vHat * cos (lam_e * 0) ≠ vHat := by
  simp

/-- For $\omega = 1$, $N_t = 10$, $\lambda = 2$, and $\hat{f} = 1$, the modified explicit
frequency satisfies $1 < \omega_e < 2$ (so $\omega_e^2 - \lambda^2 \neq 0$), and the printed
particular mode $W_p^n = (\omega_e^2 - \lambda^2)^{-1} \cos(\omega_e n \Delta t)$ fails the
explicit discrete modal ODE at $n = 0$. -/
theorem erratum_discrete_particular_freq_explicit :
    let dt := explicitTimeStep 1 10
    let ωe := explicitModifiedFreq 1 10
    let uPrinted : ℝ := 1 / (ωe ^ 2 - 2 ^ 2)
    let Wp : ℤ → ℝ := fun n ↦ uPrinted * cos (ωe * ((n : ℝ) * dt))
    ωe ^ 2 - 2 ^ 2 ≠ 0 ∧
      secondOrderDiff dt Wp 0 ≠ -(2 ^ 2) * Wp 0 - 1 * cos 0 := by
  dsimp only
  set dt := explicitTimeStep 1 10
  set ωe := explicitModifiedFreq 1 10
  have hdt_pos : 0 < dt := explicitTimeStep_pos zero_lt_one (by decide)
  have hωe_gt : 1 < ωe := lt_explicitModifiedFreq zero_lt_one (by decide)
  have hωe_lt : ωe < 2 := by
    have hx_pos : (0 : ℝ) < π / 10 := by positivity
    have hx_lt : π / 10 < 1 := by linarith [pi_lt_four]
    have hsin_gt : π / 20 < sin (π / 10) := by
      have h1 := sin_gt_sub_cube hx_pos
      have hsq : (π / 10) ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg (π / 10)]
    have hsin_pos : 0 < sin (π / 10) := by linarith
    rw [show ωe = 2 * π / (10 * ((2 / 1) * sin (π / 10))) by
      simp only [ωe, explicitModifiedFreq_apply, explicitTimeStep_apply]; push_cast; rfl,
      div_lt_iff₀ (by positivity)]
    linarith
  have hden_ne : ωe ^ 2 - 2 ^ 2 ≠ 0 := by nlinarith
  refine ⟨hden_ne, fun hode ↦ ?_⟩
  have hdisp : 4 * sin (ωe * dt / 2) ^ 2 / dt ^ 2 = 1 ^ 2 := by
    rw [show 4 * sin (ωe * dt / 2) ^ 2 / dt ^ 2 = (sin (ωe * dt / 2) / (dt / 2)) ^ 2 by
      field_simp [hdt_pos.ne']; ring, explicitModifiedFreq_dispersion zero_lt_one (by decide)]
  have hfac :
      secondOrderDiff dt (fun n ↦ (1 / (ωe ^ 2 - 2 ^ 2)) * cos (ωe * ((n : ℝ) * dt))) 0 =
        (1 / (ωe ^ 2 - 2 ^ 2)) * secondOrderDiff dt (fun n ↦ cos ((ωe * dt) * (n : ℝ))) 0 := by
    have harg : ∀ k : ℤ, ωe * ((k : ℝ) * dt) = (ωe * dt) * (k : ℝ) := fun k ↦ by ring
    simp only [secondOrderDiff_apply, harg]; ring
  rw [hfac, secondOrderDiff_cos, hdisp] at hode
  simp only [Int.cast_zero, zero_mul, mul_zero, cos_zero, mul_one] at hode
  have hmul := congr_arg (fun x ↦ x * (ωe ^ 2 - 2 ^ 2)) hode
  field_simp [hden_ne] at hmul
  nlinarith

/-- For $\omega = 1$ and $N_t = 10$ in the explicit scheme, the resonant eigenvalue $\lambda = 1$
satisfies the CFL bound $0 \le \lambda \Delta t \le 2$ and the printed condition
$\lambda \neq \omega_e$, yet $\omega^2 - \lambda^2 = 0$ and $|\beta_d(\lambda^e)| = 1$. -/
theorem erratum_explicit_nonresonance_resonant_at_omega :
    let ω : ℝ := 1
    let dt := explicitTimeStep ω 10
    let ωe := explicitModifiedFreq ω 10
    let Ttilde := waveHoltzPeriod ωe
    let αd := optimalDiscreteFilterAlpha (ωe * dt)
    let lam : ℝ := 1
    (0 ≤ lam ∧ lam * dt ≤ 2) ∧ lam ≠ ωe ∧ ω ^ 2 - lam ^ 2 = 0 ∧
      |discreteCosineFilter ωe Ttilde αd dt 10
        (fun n ↦ dt * uniformTrapWeight 10 n) (explicitAdjustedEig dt lam)| = 1 := by
  dsimp only
  set dt := explicitTimeStep 1 10
  set ωe := explicitModifiedFreq 1 10
  have hdt_pos : 0 < dt := explicitTimeStep_pos zero_lt_one (by decide)
  have hωe_gt : 1 < ωe := lt_explicitModifiedFreq zero_lt_one (by decide)
  have hcfl : 1 * dt ≤ 2 := by
    rw [one_mul, show dt = (2 / 1) * sin (π / 10) by
      simp only [dt, explicitTimeStep_apply]; push_cast; rfl]
    nlinarith [sin_le_one (π / 10)]
  have hadj : explicitAdjustedEig dt 1 = ωe :=
    (explicitModifiedFreq_eq_arcsin zero_lt_one (by decide)).symm
  have hT : waveHoltzPeriod ωe = ((10 : ℕ) : ℝ) * dt :=
    explicitModifiedPeriod_eq (Nt := 10) zero_lt_one (by decide)
  have hθ : ωe * dt = 2 * π / ((10 : ℕ) : ℝ) :=
    explicitModifiedFreq_mul_timeStep (Nt := 10) zero_lt_one (by decide)
  have hself :
      discreteCosineFilter ωe (waveHoltzPeriod ωe) (optimalDiscreteFilterAlpha (ωe * dt)) dt 10
        (fun n ↦ dt * uniformTrapWeight 10 n) ωe = 1 := by
    refine discreteCosineFilter_uniformTrap_self (Np := 1) (by decide) hdt_pos.ne' hT ?_ ?_ _
    · rw [hθ]; push_cast; ring
    · rw [hθ]; push_cast; exact ⟨by positivity, by linarith [pi_pos]⟩
  refine ⟨⟨by norm_num, hcfl⟩, hωe_gt.ne, by norm_num, ?_⟩
  rw [hadj, hself, abs_one]

/-- For $\omega = 1$ and $N_t = 5$ in the implicit scheme, the resonant eigenvalue $\lambda = 1$
satisfies the printed condition $\lambda \neq \omega_i$, yet $\omega^2 - \lambda^2 = 0$ and
$|\beta_d(\lambda^i)| = 1$. -/
theorem erratum_implicit_nonresonance_resonant_at_omega :
    let ω : ℝ := 1
    let dt := implicitTimeStep ω 5
    let ωi := implicitModifiedFreq ω 5
    let Ttilde := waveHoltzPeriod ωi
    let αd := optimalDiscreteFilterAlpha (ωi * dt)
    let lam : ℝ := 1
    lam ≠ ωi ∧ ω ^ 2 - lam ^ 2 = 0 ∧
      |discreteCosineFilter ωi Ttilde αd dt 5
        (fun n ↦ dt * uniformTrapWeight 5 n) (implicitAdjustedEig dt lam)| = 1 := by
  dsimp only
  set dt := implicitTimeStep 1 5
  set ωi := implicitModifiedFreq 1 5
  have hdt_pos : 0 < dt := implicitTimeStep_pos zero_lt_one (by decide)
  have hωi_lt : ωi < 1 := implicitModifiedFreq_lt zero_lt_one (by decide)
  have hadj : implicitAdjustedEig dt 1 = ωi :=
    (implicitModifiedFreq_eq_arccos zero_lt_one (by decide)).symm
  have hT : waveHoltzPeriod ωi = ((5 : ℕ) : ℝ) * dt :=
    implicitModifiedPeriod_eq (Nt := 5) zero_lt_one (by decide)
  have hθ : ωi * dt = 2 * π / ((5 : ℕ) : ℝ) :=
    implicitModifiedFreq_mul_timeStep (Nt := 5) zero_lt_one (by decide)
  have hself :
      discreteCosineFilter ωi (waveHoltzPeriod ωi) (optimalDiscreteFilterAlpha (ωi * dt)) dt 5
        (fun n ↦ dt * uniformTrapWeight 5 n) ωi = 1 := by
    refine discreteCosineFilter_uniformTrap_self (Np := 1) (by decide) hdt_pos.ne' hT ?_ ?_ _
    · rw [hθ]; push_cast; ring
    · rw [hθ]; push_cast; exact ⟨by positivity, by linarith [pi_pos]⟩
  refine ⟨hωi_lt.ne', by norm_num, ?_⟩
  rw [hadj, hself, abs_one]

/-- For the explicit scheme with $\omega = 1$ and $N_t = 3$, the optimal filter weight is
$\alpha_d = -1$ and the discrete cosine filter evaluates to $\beta_d(0) = 1$, even though
$0 \neq \omega$ and $0 \neq \omega_e$. -/
theorem erratum_explicit_Nt_three_zero_mode :
    let ω : ℝ := 1
    let dt := explicitTimeStep ω 3
    let ωe := explicitModifiedFreq ω 3
    let Ttilde := waveHoltzPeriod ωe
    let αd := tan (ωe * dt / 2) / tan (ωe * dt)
    αd = -1 ∧
      discreteCosineFilter ωe Ttilde αd dt 3 (fun n ↦ dt * uniformTrapWeight 3 n) 0 = 1 ∧
      (0 : ℝ) ≠ ω ∧ (0 : ℝ) ≠ ωe := by
  dsimp only
  set dt := explicitTimeStep 1 3
  set ωe := explicitModifiedFreq 1 3
  have hdt_pos : 0 < dt := explicitTimeStep_pos zero_lt_one (by decide)
  have hωe_pos : 0 < ωe := explicitModifiedFreq_pos zero_lt_one (by decide)
  have hT : waveHoltzPeriod ωe = ((3 : ℕ) : ℝ) * dt :=
    explicitModifiedPeriod_eq (Nt := 3) zero_lt_one (by decide)
  have hθ : ωe * dt = 2 * π / 3 := by
    have h := explicitModifiedFreq_mul_timeStep (Nt := 3) zero_lt_one (by decide)
    push_cast at h
    exact h
  have hα : tan (ωe * dt / 2) / tan (ωe * dt) = -1 := by
    rw [hθ, show 2 * π / 3 / 2 = π / 3 by ring, show 2 * π / 3 = π - π / 3 by ring,
      tan_pi_sub, div_neg, div_self (tan_pos_of_pos_of_lt_pi_div_two (by positivity)
        (by linarith [pi_pos])).ne']
  have hval :
      discreteCosineFilter ωe (waveHoltzPeriod ωe) (tan (ωe * dt / 2) / tan (ωe * dt)) dt 3
        (fun n ↦ dt * uniformTrapWeight 3 n) 0 = 1 := by
    rw [hα, discreteCosineFilter_uniformTrap_eq (by decide) hdt_pos.ne' hT 0]
    simp only [sub_zero, add_zero, zero_mul]
    have hsin : sin (ωe * dt / 2) ≠ 0 := by
      rw [hθ, show 2 * π / 3 / 2 = π / 3 by ring, sin_pi_div_three]; positivity
    have hsum1 : trapezoidalCosSum 3 (ωe * dt) = 0 :=
      trapezoidalCosSum_eq_zero_of_mul_eq_two_pi_int (by decide) hsin
        ⟨1, by rw [hθ]; push_cast; ring⟩
    have hsum0 : trapezoidalCosSum 3 0 = 3 := by
      simpa using trapezoidalCosSum_of_mul_eq_two_pi_int (N := 3) (by decide) ⟨0, by simp⟩
    rw [hsum1, hsum0]; norm_num
  exact ⟨hα, hval, by norm_num, hωe_pos.ne⟩

/-- For $\omega = 1$ and $N_t = 5$, every implicit adjusted eigenvalue satisfies
$\lambda^i < \omega_i N_t / 4$, and this true upper limit $\omega_i N_t / 4$ is strictly smaller
than the printed bound $\omega N_t / 4$. -/
theorem erratum_implicit_upper_bound :
    (∀ lam : ℝ,
      implicitAdjustedEig (implicitTimeStep 1 5) lam < implicitModifiedFreq 1 5 * (5 : ℝ) / 4) ∧
      implicitModifiedFreq 1 5 * (5 : ℝ) / 4 < 1 * (5 : ℝ) / 4 := by
  have hdt_pos : 0 < implicitTimeStep 1 5 := implicitTimeStep_pos zero_lt_one (by decide)
  have hωi_lt : implicitModifiedFreq 1 5 < 1 := implicitModifiedFreq_lt zero_lt_one (by decide)
  refine ⟨fun lam ↦ ?_, by linarith⟩
  rw [implicitAdjustedEig_apply]
  have harg_pos : 0 < 1 / (1 + (lam * implicitTimeStep 1 5) ^ 2 / 2) := by positivity
  have harg_le : 1 / (1 + (lam * implicitTimeStep 1 5) ^ 2 / 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [sq_nonneg (lam * implicitTimeStep 1 5)])
  have harccos : arccos (1 / (1 + (lam * implicitTimeStep 1 5) ^ 2 / 2)) < π / 2 := by
    rw [← arccos_zero]
    exact strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, harg_le⟩ harg_pos
  have hlim : (1 / implicitTimeStep 1 5) * (π / 2) = implicitModifiedFreq 1 5 * (5 : ℝ) / 4 := by
    rw [implicitModifiedFreq_apply]; push_cast; field_simp [hdt_pos.ne']; ring
  rw [← hlim]
  exact mul_lt_mul_of_pos_left harccos (by positivity)

/-! ### Erratum 3: Discrete sinc aliasing and intermediate derivative at resonance -/

/-- At $\omega = 1$ and $N_t = 5$, the sampling harmonic $m = N_t$ gives
$\mathrm{sinc}_d(N_t \omega, T) = 1 \neq 0$, refuting the unqualified claim that
$\mathrm{sinc}_d(m\omega, T) = 0$ for all $m \ge 1$. -/
theorem erratum_discreteSinc_mul_Nt_ne_zero :
    let ω : ℝ := 1
    let T : ℝ := waveHoltzPeriod ω
    discreteSinc ((5 : ℕ) * ω) T 5 = 1 ∧ discreteSinc ((5 : ℕ) * ω) T 5 ≠ 0 := by
  have h := discreteSinc_mul_Nt_omega_eq_one (ω := 1) (Nt := 5) zero_lt_one (by decide)
  exact ⟨h, by rw [h]; norm_num⟩

/-- At $\omega = 1$, $N_t = 5$, $T = 2\pi$, and $\Delta t = T / 5$, the printed intermediate
derivative expression vanishes at $\alpha = 1$ and is nonzero at
$\alpha_d = \alpha_{\mathrm{opt}}(\omega\Delta t)$, whereas the true derivative of
$\beta_d(\lambda)$ at $\lambda = \omega$ vanishes at $\alpha = \alpha_d$. -/
theorem erratum_discreteBeta_printed_deriv :
    let ω : ℝ := 1
    let T : ℝ := waveHoltzPeriod ω
    let dt : ℝ := T / 5
    let αd : ℝ := optimalDiscreteFilterAlpha (ω * dt)
    let printedDeriv : ℝ → ℝ := fun α ↦
      (ω * cos (2 * ω * T)) / (T * (tan (ω * dt) / (dt / 2))) -
        α * (ω * cos (ω * T)) / (T * (tan (ω * dt) / (dt / 2)))
    printedDeriv 1 = 0 ∧ printedDeriv αd ≠ 0 ∧
      deriv (discreteCosineFilter ω T αd dt 5 (fun n ↦ dt * uniformTrapWeight 5 n)) ω = 0 := by
  dsimp only
  have hT : waveHoltzPeriod 1 = 2 * π := by rw [waveHoltzPeriod_apply]; ring
  have hT_pos : 0 < waveHoltzPeriod 1 := waveHoltzPeriod_pos zero_lt_one
  have hcos1 : cos (1 * waveHoltzPeriod 1) = 1 := by rw [hT, one_mul, cos_two_pi]
  have hcos2 : cos (2 * 1 * waveHoltzPeriod 1) = 1 := by
    rw [hT, show 2 * (1 : ℝ) * (2 * π) = (2 : ℕ) * (2 * π) by push_cast; ring,
      cos_nat_mul_two_pi]
  have htan_pos : 0 < tan (1 * (waveHoltzPeriod 1 / 5)) := by
    rw [one_mul, hT]
    exact tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [pi_pos])
  have hden_pos : 0 < waveHoltzPeriod 1 *
      (tan (1 * (waveHoltzPeriod 1 / 5)) / (waveHoltzPeriod 1 / 5 / 2)) := by
    positivity
  have hα_lt : optimalDiscreteFilterAlpha (1 * (waveHoltzPeriod 1 / 5)) < 1 := by
    rw [optimalDiscreteFilterAlpha_def, one_mul, hT]
    have hcos_pos : 0 < cos (2 * π / 5) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    rw [div_lt_one (by linarith)]; linarith
  have hderiv :
      deriv (discreteCosineFilter 1 (waveHoltzPeriod 1)
        (optimalDiscreteFilterAlpha (1 * (waveHoltzPeriod 1 / 5)))
        (waveHoltzPeriod 1 / 5) 5
        (fun n ↦ (waveHoltzPeriod 1 / 5) * uniformTrapWeight 5 n)) 1 = 0 :=
    (deriv_discreteCosineFilter_self_eq_zero_iff zero_lt_one (by decide) rfl
      (by push_cast; rfl)).mpr rfl
  refine ⟨?_, ?_, hderiv⟩
  · rw [hcos1, hcos2]; ring
  · rw [hcos1, hcos2, mul_one, mul_one, ← sub_div, ne_eq, div_eq_zero_iff]
    push Not
    exact ⟨by linarith, hden_pos.ne'⟩

/-! ### Erratum 4: Pollution homogeneous prefactor and high-order discrete symbol -/

/-- On $[a, b] = [0, 1]$ with $k = 2$, $\kappa = \pi$, $N = 10$, $\Delta x = 1/10$,
$\tilde{k} = \frac{2}{\Delta x}\arcsin(k\Delta x / 2)$, and $j = 5$, the printed prefactor
$|\cos(b(b-a))| = |\cos 1|$ is strictly smaller than $|\cos(\kappa b)| = 1$, and the exact
scaled homogeneous error term $E_j^a$ differs from the printed formula using $|\cos(bL)|$. -/
theorem erratum_pollution_homog_factor :
    let a : ℝ := 0
    let b : ℝ := 1
    let k : ℝ := 2
    let κ : ℝ := π
    let N : ℕ := 10
    let dx : ℝ := 1 / 10
    let kTilde : ℝ := explicitAdjustedEig dx k
    let j : ℤ := 5
    (|cos (b * (b - a))| : ℝ) < |cos (κ * b)| ∧
      (|cos (b * (b - a))| : ℝ) ≠ |cos (κ * b)| ∧
      |discreteParticular k κ dx a N *
          (sin (kTilde * (discreteNode a dx j - a)) / sin (kTilde * (b - a))) -
        modelParticular k κ b *
          (sin (k * (discreteNode a dx j - a)) / sin (k * (b - a)))| /
        pollutionNormScale k κ (b - a) ≠
      |cos (b * (b - a))| *
        |ampRatio k κ dx kTilde (b - a) * sin (kTilde * (discreteNode a dx j - a)) -
          sin (k * (discreteNode a dx j - a))| := by
  dsimp only
  have hcos_lt : |cos (1 * (1 - 0))| < |cos (π * 1)| := by
    rw [sub_zero, mul_one, mul_one, cos_pi, abs_neg, abs_one]
    have hpos : 0 < cos 1 :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
    rw [abs_of_pos hpos]
    calc cos 1 < cos 0 := strictAntiOn_cos ⟨le_refl 0, pi_pos.le⟩
            ⟨by norm_num, by linarith [pi_gt_three]⟩ zero_lt_one
      _ = 1 := cos_zero
  refine ⟨hcos_lt, hcos_lt.ne, ?_⟩
  set kTilde : ℝ := explicitAdjustedEig (1 / 10) 2
  have hk_eq : kTilde = 20 * arcsin (1 / 10) := by
    rw [show kTilde = explicitAdjustedEig (1 / 10) 2 from rfl, explicitAdjustedEig_apply]
    norm_num
  have hk_gt : 2 < kTilde := by
    rw [hk_eq]
    have hlt : (1 / 10 : ℝ) < arcsin (1 / 10) := calc
      (1 / 10 : ℝ) = arcsin (sin (1 / 10)) :=
        (arcsin_sin (by linarith [pi_pos]) (by linarith [pi_gt_three])).symm
      _ < arcsin (1 / 10) := strictMonoOn_arcsin
        ⟨by linarith [neg_one_le_sin (1 / 10)], sin_le_one _⟩ ⟨by norm_num, by norm_num⟩
        (sin_lt (by norm_num))
    linarith
  have hk_lt : kTilde < 11 / 5 := by
    rw [hk_eq]
    have hsin : (1 / 10 : ℝ) < sin (11 / 100) := by
      have h1 := sin_gt_sub_cube (x := 11 / 100) (by norm_num); linarith
    have hlt : arcsin (1 / 10) < 11 / 100 := calc
      arcsin (1 / 10) < arcsin (sin (11 / 100)) := strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩
        ⟨by linarith [neg_one_le_sin (11 / 100)], sin_le_one _⟩ hsin
      _ = 11 / 100 := arcsin_sin (by linarith [pi_pos]) (by linarith [pi_gt_three])
    linarith
  have hκt_lt : discreteForcingWavenumber π (1 / 10) < π := by
    rw [discreteForcingWavenumber_apply]
    linarith [sin_lt (x := π * (1 / 10) / 2) (by positivity)]
  have hκt_gt : 2 < discreteForcingWavenumber π (1 / 10) := by
    rw [discreteForcingWavenumber_apply]
    have h1 := sin_gt_sub_cube (x := π * (1 / 10) / 2) (by positivity)
    have hpi2 : π ^ 2 < 16 := by nlinarith [pi_gt_three, pi_lt_four]
    nlinarith [pi_gt_three, pi_lt_four]
  have hsin2_pos : 0 < sin 2 := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
  have hsin_kt_pos : 0 < sin kTilde :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three])
  have hsin_kt_lt : sin kTilde < sin 2 := by
    rw [← sin_pi_sub kTilde, ← sin_pi_sub 2]
    exact strictMonoOn_sin ⟨by linarith [pi_gt_three], by linarith [pi_lt_four]⟩
      ⟨by linarith [pi_gt_three], by linarith [pi_lt_four]⟩ (by linarith)
  have hA_gt : 1 < ampRatio 2 π (1 / 10) kTilde (1 - 0) := by
    rw [ampRatio_apply, sub_zero, mul_one, mul_one]
    have hr1 : 1 < (2 ^ 2 - π ^ 2) / (2 ^ 2 - discreteForcingWavenumber π (1 / 10) ^ 2) := by
      rw [one_lt_div_of_neg (by nlinarith)]; nlinarith
    have hr2 : 1 < sin 2 / sin kTilde := (one_lt_div hsin_kt_pos).mpr hsin_kt_lt
    nlinarith
  have hnode : discreteNode 0 (1 / 10) 5 - 0 = 1 / 2 := by
    rw [discreteNode_apply]; push_cast; norm_num
  have hsin_mid_gt : sin 1 < sin (kTilde * (1 / 2)) :=
    strictMonoOn_sin ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
      ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ (by linarith)
  have hsin1_pos : 0 < sin 1 := sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [pi_gt_three])
  have hfac_pos :
      0 < |ampRatio 2 π (1 / 10) kTilde (1 - 0) * sin (kTilde * (discreteNode 0 (1 / 10) 5 - 0)) -
        sin (2 * (discreteNode 0 (1 / 10) 5 - 0))| := by
    rw [hnode, show (2 : ℝ) * (1 / 2) = 1 by norm_num]; exact abs_pos.mpr (by nlinarith)
  have heq := (homogErrorA_eq_corrected (a := 0) (b := 1) (k := 2) (κ := π) (dx := 1 / 10)
    (kTilde := kTilde) (N := 10) (by decide) (by norm_num) (by nlinarith [pi_gt_three])
    (by simpa using hsin2_pos.ne') 5).1
  rw [heq]
  exact (mul_lt_mul_of_pos_right hcos_lt hfac_pos).ne'

/-- At $p = 2$, $\Delta x = 1$, and $\tilde{k} = \pi / 2$, the printed high-order symbol sum
with upper index $p/2$ and alternating sign evaluates to $5/3$, whereas the true second-order
discrete symbol equals $2$. -/
theorem erratum_pollution_order2_symbol :
    let p : ℕ := 2
    let dx : ℝ := 1
    let kTilde : ℝ := π / 2
    (4 * sin (kTilde * dx / 2) ^ 2 / dx ^ 2) *
        ∑ μ ∈ Finset.range (p / 2 + 1),
          secondDerivCoeff μ * (-(4 * sin (kTilde * dx / 2) ^ 2)) ^ μ = 5 / 3 ∧
      highOrderSecondDiffSymbol (p / 2) (kTilde * dx) / dx ^ 2 = 2 ∧
      (4 * sin (kTilde * dx / 2) ^ 2 / dx ^ 2) *
          ∑ μ ∈ Finset.range (p / 2 + 1),
            secondDerivCoeff μ * (-(4 * sin (kTilde * dx / 2) ^ 2)) ^ μ ≠
        highOrderSecondDiffSymbol (p / 2) (kTilde * dx) / dx ^ 2 := by
  dsimp only
  have hsin_sq : sin (π / 2 * 1 / 2) ^ 2 = 1 / 2 := by
    rw [show π / 2 * 1 / 2 = π / 4 by ring, sin_pi_div_four, div_pow, sq_sqrt (by norm_num)]
    norm_num
  have hprinted :
      (4 * sin (π / 2 * 1 / 2) ^ 2 / 1 ^ 2) *
          ∑ μ ∈ Finset.range (2 / 2 + 1),
            secondDerivCoeff μ * (-(4 * sin (π / 2 * 1 / 2) ^ 2)) ^ μ = 5 / 3 := by
    rw [show (2 / 2 + 1 : ℕ) = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one,
      secondDerivCoeff_values.1, secondDerivCoeff_values.2.1, hsin_sq]; norm_num
  have htrue : highOrderSecondDiffSymbol (2 / 2) (π / 2 * 1) / 1 ^ 2 = 2 := by
    rw [show (2 / 2 : ℕ) = 1 by decide, highOrderSecondDiffSymbol_one, hsin_sq]; norm_num
  exact ⟨hprinted, htrue, by rw [hprinted, htrue]; norm_num⟩

/-! ### Erratum 5: Fourth-order Cartesian CFL constant -/

/-- In 1D with $c = 1$, $\Delta x = 1$, and $\Delta t = \sqrt{4/5}$, the squared Cartesian CFL
expression equals $4/5 < \sqrt{3}/2$ (satisfying the printed bound with $C_{2,4} = \sqrt{3}/2$),
yet at the Nyquist wavenumber $\xi = \pi$ the fourth-order amplification parameter is
$\Delta t^2 \lambda^2(\pi) = 64/15 > 4$, so the explicit $(2, 4)$ leapfrog scheme is unstable. -/
theorem erratum_cfl_order4_constant :
    let c : ℝ := 1
    let dx : Fin 1 → ℝ := fun _ ↦ 1
    let dt : ℝ := sqrt (4 / 5)
    let ξ : Fin 1 → ℝ := fun _ ↦ π
    c ^ 2 * dt ^ 2 * (∑ m : Fin 1, 1 / dx m ^ 2) < sqrt 3 / 2 ∧
      dt ^ 2 * cartesianWaveSymbolSq 2 c dx ξ = 64 / 15 ∧
      4 < dt ^ 2 * cartesianWaveSymbolSq 2 c dx ξ ∧
      ¬ (∀ W : ℕ → ℝ,
          (∀ n : ℕ,
            W (n + 2) - (2 - dt ^ 2 * cartesianWaveSymbolSq 2 c dx ξ) * W (n + 1) + W n = 0) →
          ∃ M : ℝ, ∀ n : ℕ, |W n| ≤ M) := by
  dsimp only
  have hdt_sq : sqrt (4 / 5) ^ 2 = 4 / 5 := sq_sqrt (by norm_num)
  have hcfl : (1 : ℝ) ^ 2 * sqrt (4 / 5) ^ 2 * (∑ _m : Fin 1, (1 : ℝ) / 1 ^ 2) < sqrt 3 / 2 := by
    rw [hdt_sq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_pow, div_one,
      nsmul_eq_mul, Nat.cast_one, mul_one, one_mul]
    have hs3 : 0 < sqrt 3 ∧ sqrt 3 ^ 2 = 3 := ⟨sqrt_pos.mpr (by norm_num), sq_sqrt (by norm_num)⟩
    nlinarith [hs3.1, hs3.2]
  have hsym :
      sqrt (4 / 5) ^ 2 * cartesianWaveSymbolSq 2 1 (fun _ : Fin 1 ↦ 1) (fun _ ↦ π) = 64 / 15 := by
    rw [hdt_sq, cartesianWaveSymbolSq_apply]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_pow, div_one,
      nsmul_eq_mul, Nat.cast_one, mul_one, one_mul, highOrderSecondDiffSymbol_two, sin_pi_div_two]
    norm_num
  have hgt :
      4 < sqrt (4 / 5) ^ 2 * cartesianWaveSymbolSq 2 1 (fun _ : Fin 1 ↦ 1) (fun _ ↦ π) := by
    rw [hsym]; norm_num
  refine ⟨hcfl, hsym, hgt, ?_⟩
  rw [leapfrog_all_solutions_bounded_iff]
  intro h; linarith [h.2]

end Papers.arxiv_2504_03074
