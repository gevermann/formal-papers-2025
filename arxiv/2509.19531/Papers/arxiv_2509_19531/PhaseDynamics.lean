module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeff Moehlis, Michael Zimet, and Faranak Rajabi, "Nearly Optimal Chaotic Desynchronization of
Neural Oscillators", arXiv:2509.19531 (v1), https://arxiv.org/abs/2509.19531v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2509_19531/README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage

import PaperLib.Dynamics.PhaseReduction.Isochrons
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Phase-Reduced Oscillator Dynamics, Finite-Time Lyapunov Exponent, and Phase Response Curves

Single-oscillator phase-reduced dynamics, two-oscillator phase difference evolution, finite-time
Lyapunov exponent, nonlinear-to-linearized variational approximation, and benchmark phase response
curves from `arXiv:2509.19531v1`:

1. **Single-neuron phase-reduced model**: natural angular frequency $\omega = 2\pi / T$, capacitive
   input $u(t) = I(t) / C$, phase velocity $\omega + Z(\theta) u(t)$, phase trajectories,
   projection from perturbed state dynamics, global Lipschitz regularity of $2\pi$-periodic $C^1$
   PRCs, canonical trajectories `phaseTraj`, and small-input linear-phase bounds.
2. **Two identical oscillators and finite-time Lyapunov exponent**: phase difference
   $\phi = \theta_2 - \theta_1$, exact phase-difference ODE, synchronization invariance,
   non-collision, strict order preservation, quadratic Taylor remainder, finite-time Lyapunov
   exponent $\Lambda$, linearized variational solutions, Grönwall $O(\phi_0^2)$ terminal error
   bound, and sensitivity derivative $e^{\Lambda T}$ at $\phi_0 = 0$.
3. **Benchmark phase response curves**: sinusoidal (`sinPRC`), SNIPER (`sniperPRC`), and
   $M$-harmonic Fourier (`fourierPRC`) PRCs with real-analyticity, $2\pi$-periodicity, parity,
   derivatives, and non-constancy.

## Main declarations

- `angularFreq`, `capacitiveInput`, `phaseRHS`, `IsPhaseTrajectoryOn`, `phaseTraj`,
  `hasDerivAt_phase_of_directionalPerturbation`, `isPhaseTrajectoryOn_comp_phaseMap`,
  `exists_abs_le_of_periodic`, `periodic_deriv_of_periodic`,
  `continuous_and_periodic_deriv_of_contDiff_two_pi`,
  `exists_abs_deriv_le_of_contDiff_periodic`, `exists_lipschitzWith_of_contDiff_periodic`,
  `isPhaseTrajectoryOn_phaseTraj`, `eqOn_phaseTraj_of_isPhaseTrajectoryOn`,
  `linear_phase_approx_bounds`.
- `phaseDiff`, `hasDerivWithinAt_phaseDiff`, `phaseDiff_eq_zero_of_eq_zero`,
  `phaseDiff_ne_zero_of_ne_zero`, `lt_of_isPhaseTrajectoryOn_of_lt`,
  `abs_phaseDiffRHS_sub_linearized_le`, `finiteTimeLyapunovExp`, `IsLinearizedPhaseDiffOn`,
  `exists_phaseTraj_sub_exp_lyapunov_le_sq`, `hasDerivAt_phaseTraj_shift_zero`.
- `sinPRC`, `sniperPRC`, `fourierPRC`, `exists_ne_sinPRC`, `exists_ne_sniperPRC`,
  `exists_ne_fourierPRC`, `exists_phaseDynamics_benchmark`.

## Source correspondence

Sections II--III of `arXiv:2509.19531v1` (`cdc25.tex`):
- `\label{PRCeq}`: `angularFreq`, `angularFreq_pos`, `angularFreq_mul_period`,
  `period_eq_two_pi_div_angularFreq`, `capacitiveInput`, `capacitiveInput_one`, `phaseRHS`,
  `IsPhaseTrajectoryOn`, `isPhaseTrajectoryOn_unforced`, `unforced_angularFreq_steers_two_pi`,
  `phaseTraj`, `hasDerivAt_phase_of_directionalPerturbation`, `isPhaseTrajectoryOn_phaseTraj`,
  `isPhaseTrajectoryOn_comp_phaseMap`, `eqOn_phaseTraj_of_isPhaseTrajectoryOn`.
- `\label{theta_approx}`: `abs_sub_linear_le_of_isPhaseTrajectoryOn`,
  `sq_sub_linear_le_of_isPhaseTrajectoryOn`, `linear_phase_approx_bounds`.
- `\label{basedyn}`: `phaseDiff`, `hasDerivWithinAt_phaseDiff`, `phaseDiff_eq_zero_of_eq_zero`,
  `phaseDiff_ne_zero_of_ne_zero`, `lt_of_isPhaseTrajectoryOn_of_lt`, `phaseDiff_pos_of_lt`.
- `\label{phieq}`: `abs_prc_taylor_remainder_le`, `abs_phaseDiffRHS_sub_linearized_le`,
  `IsLinearizedPhaseDiffOn`, `isLinearizedPhaseDiffOn_mul_exp`,
  `IsLinearizedPhaseDiffOn.eq_mul_exp_integral`.
- `\label{lyapexp2}`: `finiteTimeLyapunovExp`, `finiteTimeLyapunovExp_eq_periodAverage`,
  `finiteTimeLyapunovExp_zero_control`, `IsLinearizedPhaseDiffOn.eval_period_eq_mul_exp_lyapunov`,
  `exists_phaseTraj_sub_exp_lyapunov_le_sq`, `hasDerivAt_phaseTraj_shift_zero`.
- `\label{desync}`: `sinPRC`, `sniperPRC`, `fourierPRC`, `contDiff_sinPRC`,
  `contDiff_sniperPRC`, `contDiff_fourierPRC`, `periodic_sinPRC`, `periodic_sniperPRC`,
  `periodic_fourierPRC`, `deriv_sinPRC`, `deriv_deriv_sinPRC`, `deriv_sniperPRC`,
  `deriv_deriv_sniperPRC`, `deriv_fourierPRC`, `exists_ne_sinPRC`, `exists_ne_sniperPRC`,
  `exists_ne_fourierPRC`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2509_19531

open Dynamics MeasureTheory Set
open scoped NNReal Topology

/-! ### 1. Single-Neuron Phase-Reduced Model -/

/-- Natural angular frequency $\omega = 2\pi / T$ for natural period $T \in \mathbb{R}$ ($0$ when
$T = 0$). -/
noncomputable def angularFreq (T : ℝ) : ℝ := 2 * Real.pi / T

theorem angularFreq_def (T : ℝ) : angularFreq T = 2 * Real.pi / T := rfl

/-- For any positive natural period $T > 0$, the angular frequency $2\pi / T$ is positive. -/
theorem angularFreq_pos {T : ℝ} (hT : 0 < T) : 0 < angularFreq T := div_pos Real.two_pi_pos hT

/-- Over one nonzero period $T \ne 0$, the angular frequency accumulates total phase $2\pi$. -/
theorem angularFreq_mul_period {T : ℝ} (hT : T ≠ 0) : angularFreq T * T = 2 * Real.pi :=
  div_mul_cancel₀ (2 * Real.pi) hT

/-- Recovering the positive period $T > 0$ from its angular frequency $\omega = 2\pi / T$. -/
theorem period_eq_two_pi_div_angularFreq {T : ℝ} (hT : 0 < T) :
    T = 2 * Real.pi / angularFreq T :=
  eq_div_of_mul_eq (angularFreq_pos hT).ne'
    ((mul_comm T (angularFreq T)).trans (angularFreq_mul_period hT.ne'))

/-- Effective control input $u(t) = I(t) / C$ scaling injected current $I(t)$ by capacitance $C$. -/
noncomputable def capacitiveInput (C : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ := I t / C

theorem capacitiveInput_def (C : ℝ) (I : ℝ → ℝ) (t : ℝ) : capacitiveInput C I t = I t / C := rfl

@[simp, grind =]
theorem capacitiveInput_apply (C : ℝ) (I : ℝ → ℝ) (t : ℝ) : capacitiveInput C I t = I t / C := rfl

/-- Unit membrane capacitance $C = 1$ leaves the current input unchanged. -/
theorem capacitiveInput_one (I : ℝ → ℝ) : capacitiveInput 1 I = I := by funext t; simp

/-- Right-hand side $\omega + Z(\theta) u(t)$ of the single-oscillator phase-reduced ODE. -/
def phaseRHS (ω : ℝ) (Z u : ℝ → ℝ) (t θ : ℝ) : ℝ := ω + Z θ * u t

theorem phaseRHS_def (ω : ℝ) (Z u : ℝ → ℝ) (t θ : ℝ) : phaseRHS ω Z u t θ = ω + Z θ * u t := rfl

@[simp, grind =]
theorem phaseRHS_apply (ω : ℝ) (Z u : ℝ → ℝ) (t θ : ℝ) : phaseRHS ω Z u t θ = ω + Z θ * u t := rfl

@[simp]
theorem phaseRHS_zero_control (ω : ℝ) (Z : ℝ → ℝ) :
    phaseRHS ω Z (fun _ ↦ 0) = fun _ _ ↦ ω := by funext t θ; simp

/-- A curve $\theta : \mathbb{R} \to \mathbb{R}$ solves $\dot{\theta}(t) = \omega + Z(\theta(t))
u(t)$ on $[a, b]$ if its within-interval derivative equals `phaseRHS ω Z u t (θ t)` on $[a, b]$. -/
def IsPhaseTrajectoryOn (ω : ℝ) (Z u θ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt θ (phaseRHS ω Z u t (θ t)) (Icc a b) t

theorem isPhaseTrajectoryOn_def (ω : ℝ) (Z u θ : ℝ → ℝ) (a b : ℝ) :
    IsPhaseTrajectoryOn ω Z u θ a b =
      ∀ t ∈ Icc a b, HasDerivWithinAt θ (phaseRHS ω Z u t (θ t)) (Icc a b) t := rfl

@[simp, grind =]
theorem isPhaseTrajectoryOn_iff (ω : ℝ) (Z u θ : ℝ → ℝ) (a b : ℝ) :
    IsPhaseTrajectoryOn ω Z u θ a b ↔
      ∀ t ∈ Icc a b, HasDerivWithinAt θ (phaseRHS ω Z u t (θ t)) (Icc a b) t := Iff.rfl

/-- Every phase trajectory on $[a, b]$ is continuous on $[a, b]$. -/
theorem IsPhaseTrajectoryOn.continuousOn {ω : ℝ} {Z u θ : ℝ → ℝ} {a b : ℝ}
    (h : IsPhaseTrajectoryOn ω Z u θ a b) : ContinuousOn θ (Icc a b) :=
  fun t ht ↦ (h t ht).continuousWithinAt

/-- Restricting a phase trajectory on $[a, b]$ to a subinterval $[c, d] \subseteq [a, b]$. -/
theorem IsPhaseTrajectoryOn.mono {ω : ℝ} {Z u θ : ℝ → ℝ} {a b c d : ℝ}
    (h : IsPhaseTrajectoryOn ω Z u θ a b) (hsub : Icc c d ⊆ Icc a b) :
    IsPhaseTrajectoryOn ω Z u θ c d := fun t ht ↦ (h t (hsub ht)).mono hsub

/-- Interior differentiability of a phase trajectory at every $t \in (a, b)$. -/
theorem IsPhaseTrajectoryOn.hasDerivAt {ω : ℝ} {Z u θ : ℝ → ℝ} {a b t : ℝ}
    (h : IsPhaseTrajectoryOn ω Z u θ a b) (ht : t ∈ Ioo a b) :
    HasDerivAt θ (phaseRHS ω Z u t (θ t)) t :=
  (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Under zero control $u \equiv 0$, $t \mapsto \theta_0 + \omega t$ solves the phase equation on
$[a, b]$. -/
theorem isPhaseTrajectoryOn_unforced (ω : ℝ) (Z : ℝ → ℝ) (θ₀ a b : ℝ) :
    IsPhaseTrajectoryOn ω Z (fun _ ↦ 0) (fun t ↦ θ₀ + ω * t) a b := fun t _ ↦
  ((((hasDerivAt_id' t).const_mul ω).const_add θ₀).congr_deriv
    (by simp only [phaseRHS_apply]; ring)).hasDerivWithinAt

/-- For $T > 0$ and $\omega = 2\pi / T$, the unforced trajectory $t \mapsto \omega t$ solves the
phase equation on $[0, T]$ and steers phase $0$ at $t = 0$ to $2\pi$ at $t = T$. -/
theorem unforced_angularFreq_steers_two_pi {T : ℝ} (hT : 0 < T) (Z : ℝ → ℝ) :
    IsPhaseTrajectoryOn (angularFreq T) Z (fun _ ↦ 0) (fun t ↦ angularFreq T * t) 0 T ∧
      angularFreq T * (0 : ℝ) = 0 ∧ angularFreq T * T = 2 * Real.pi := by
  refine ⟨?_, mul_zero _, angularFreq_mul_period hT.ne'⟩
  simpa only [zero_add] using isPhaseTrajectoryOn_unforced (angularFreq T) Z 0 0 T

/-- Pointwise phase reduction along a directionally perturbed state trajectory: if
$x'(t) = F(x(t)) + u(t) \cdot e_I$ at $t$ and differentiable $\Theta : E \to \mathbb{R}$ satisfies
$D\Theta(x(t))(F(x(t))) = \omega$ and $D\Theta(x(t))(e_I) = Z(\Theta(x(t)))$, then
$\theta(s) = \Theta(x(s))$ has derivative $\omega + Z(\theta(t)) u(t)$ at $t$. -/
theorem hasDerivAt_phase_of_directionalPerturbation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℝ → E} {F : E → E} {e_I : E} {Θ : E → ℝ} {Z u : ℝ → ℝ} {ω t : ℝ}
    (hx : HasDerivAt x (F (x t) + u t • e_I) t) (hΘ : DifferentiableAt ℝ Θ (x t))
    (hω : fderiv ℝ Θ (x t) (F (x t)) = ω) (hZ : fderiv ℝ Θ (x t) e_I = Z (Θ (x t))) :
    HasDerivAt (fun s ↦ Θ (x s)) (phaseRHS ω Z u t (Θ (x t))) t := by
  have hp := hx.phase_of_perturbed (P := fun _ s ↦ u s • e_I) hΘ.hasFDerivAt hω
  exact hp.congr_deriv (by rw [map_smul, smul_eq_mul, hZ, mul_comm]; rfl)

/-- Interval phase reduction from a perturbed state evolution $x'(t) = F(x(t)) + u(t) \cdot e_I$ on
$[a, b]$ along a differentiable phase map $\Theta : E \to \mathbb{R}$. -/
theorem isPhaseTrajectoryOn_comp_phaseMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {F : E → E} {e_I : E} {Θ : E → ℝ} {Z u : ℝ → ℝ} {ω a b : ℝ}
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (F (x t) + u t • e_I) t)
    (hΘ : ∀ t ∈ Icc a b, DifferentiableAt ℝ Θ (x t))
    (hω : ∀ t ∈ Icc a b, fderiv ℝ Θ (x t) (F (x t)) = ω)
    (hZ : ∀ t ∈ Icc a b, fderiv ℝ Θ (x t) e_I = Z (Θ (x t))) :
    IsPhaseTrajectoryOn ω Z u (fun t ↦ Θ (x t)) a b := fun t ht ↦
  (hasDerivAt_phase_of_directionalPerturbation (hx t ht) (hΘ t ht) (hω t ht)
    (hZ t ht)).hasDerivWithinAt

/-- Every continuous periodic function on $\mathbb{R}$ with period $P > 0$ is globally bounded. -/
theorem exists_abs_le_of_periodic {Z : ℝ → ℝ} {P : ℝ} (hP : 0 < P) (hZ : Continuous Z)
    (hper : Function.Periodic Z P) : ∃ M ≥ 0, ∀ θ, |Z θ| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 P) hZ.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun θ ↦ ?_⟩
  let k : ℤ := ⌊θ / P⌋
  have hk_le : (k : ℝ) * P ≤ θ := (le_div_iff₀ hP).mp (Int.floor_le (θ / P))
  have hk_lt : θ < ((k : ℝ) + 1) * P := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (θ / P))
  have hshift : Z (θ - (k : ℝ) * P) = Z θ := by
    simpa only [zsmul_eq_mul] using hper.sub_int_mul_eq (x := θ) k
  rw [← hshift, ← Real.norm_eq_abs]
  exact (hC (θ - (k : ℝ) * P) ⟨by linarith, by linarith⟩).trans (le_max_left C 0)

/-- The derivative of a $P$-periodic function $Z : \mathbb{R} \to \mathbb{R}$ is $P$-periodic. -/
theorem periodic_deriv_of_periodic {Z : ℝ → ℝ} {P : ℝ} (hper : Function.Periodic Z P) :
    Function.Periodic (deriv Z) P := fun θ ↦ by
  have hfun : (fun x ↦ Z (x + P)) = Z := funext hper
  simpa only [hfun] using (deriv_comp_add_const Z P θ).symm

/-- If $Z : \mathbb{R} \to \mathbb{R}$ is $C^1$ and $2\pi$-periodic, then $Z'$ is continuous and
$2\pi$-periodic. -/
theorem continuous_and_periodic_deriv_of_contDiff_two_pi {Z : ℝ → ℝ} (hZ : ContDiff ℝ 1 Z)
    (hper : Function.Periodic Z (2 * Real.pi)) :
    Continuous (deriv Z) ∧ Function.Periodic (deriv Z) (2 * Real.pi) :=
  ⟨hZ.continuous_deriv le_rfl, periodic_deriv_of_periodic hper⟩

/-- Every $2\pi$-periodic $C^1$ phase response curve has a globally bounded first derivative. -/
theorem exists_abs_deriv_le_of_contDiff_periodic {Z : ℝ → ℝ} (hZ : ContDiff ℝ 1 Z)
    (hper : Function.Periodic Z (2 * Real.pi)) : ∃ L ≥ 0, ∀ θ, |deriv Z θ| ≤ L :=
  exists_abs_le_of_periodic Real.two_pi_pos (hZ.continuous_deriv le_rfl)
    (periodic_deriv_of_periodic hper)

/-- Every $2\pi$-periodic $C^1$ phase response curve is globally Lipschitz on $\mathbb{R}$. -/
theorem exists_lipschitzWith_of_contDiff_periodic {Z : ℝ → ℝ} (hZ : ContDiff ℝ 1 Z)
    (hper : Function.Periodic Z (2 * Real.pi)) : ∃ K : ℝ≥0, LipschitzWith K Z := by
  obtain ⟨L, hL0, hL⟩ := exists_abs_deriv_le_of_contDiff_periodic hZ hper
  refine ⟨L.toNNReal, lipschitzWith_of_nnNorm_deriv_le (hZ.differentiable one_ne_zero) fun θ ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal L hL0]; exact hL θ

private lemma exists_bounds_and_lip_phaseRHS {ω T : ℝ} {Z u : ℝ → ℝ}
    (hZ : ContDiff ℝ 1 Z) (hper : Function.Periodic Z (2 * Real.pi))
    (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (Function.uncurry (phaseRHS ω Z u)) (Icc 0 T ×ˢ univ) ∧
      ∃ L ≥ 0, ∃ Mu ≥ 0, (∀ θ, |deriv Z θ| ≤ L) ∧ (∀ t ∈ Icc 0 T, |u t| ≤ Mu) ∧
        ∀ t ∈ Icc 0 T, ∀ x y, ‖phaseRHS ω Z u t x - phaseRHS ω Z u t y‖ ≤ (L * Mu) * ‖x - y‖ := by
  have hcont : ContinuousOn (Function.uncurry (phaseRHS ω Z u)) (Icc 0 T ×ˢ univ) :=
    continuousOn_const.add (((hZ.continuous.comp continuous_snd).continuousOn).mul
      (hu.comp continuousOn_fst fun _ hp ↦ hp.1))
  obtain ⟨L, hL0, hL⟩ := exists_abs_deriv_le_of_contDiff_periodic hZ hper
  obtain ⟨Mu_raw, hMu_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  let Mu : ℝ := max Mu_raw 0
  have hMu : ∀ t ∈ Icc 0 T, |u t| ≤ Mu := fun t ht ↦
    (Real.norm_eq_abs (u t) ▸ hMu_raw t ht).trans (le_max_left Mu_raw 0)
  refine ⟨hcont, L, hL0, Mu, le_max_right Mu_raw 0, hL, hMu, fun t ht x y ↦ ?_⟩
  have hZ_lip : ‖Z x - Z y‖ ≤ L * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hZ.differentiable one_ne_zero z)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hL z) (mem_univ y) (mem_univ x)
  have hdiff : phaseRHS ω Z u t x - phaseRHS ω Z u t y = (Z x - Z y) * u t := by
    simp only [phaseRHS_apply]; ring
  rw [hdiff, norm_mul, Real.norm_eq_abs (u t)]
  exact (mul_le_mul hZ_lip (hMu t ht) (abs_nonneg _)
    (mul_nonneg hL0 (norm_nonneg _))).trans_eq (by ring)

/-- Canonical solution trajectory $t \mapsto \theta(t)$ on $[0, T]$ of $\dot{\theta}(t) = \omega +
Z(\theta(t)) u(t)$ with $\theta(0) = \theta_0$, constructed via `ODE.nonautFlow`. -/
noncomputable def phaseTraj (ω : ℝ) (Z u : ℝ → ℝ) (T θ₀ t : ℝ) : ℝ :=
  ODE.nonautFlow (phaseRHS ω Z u) 0 T 0 θ₀ t

theorem phaseTraj_def (ω : ℝ) (Z u : ℝ → ℝ) (T θ₀ t : ℝ) :
    phaseTraj ω Z u T θ₀ t = ODE.nonautFlow (phaseRHS ω Z u) 0 T 0 θ₀ t := rfl

/-- Initial value of `phaseTraj` at $t = 0$ for any $T \ge 0$. -/
@[simp, grind =]
theorem phaseTraj_zero (ω : ℝ) (Z u : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (θ₀ : ℝ) :
    phaseTraj ω Z u T θ₀ 0 = θ₀ :=
  ODE.nonautFlow_init (phaseRHS ω Z u) ⟨le_rfl, hT⟩ θ₀

/-- Continuity of `phaseTraj` on $[0, T]$ for a $2\pi$-periodic $C^1$ PRC and continuous control. -/
theorem continuousOn_phaseTraj {ω T : ℝ} (hT : 0 ≤ T) {Z u : ℝ → ℝ}
    (hZ : ContDiff ℝ 1 Z) (hper : Function.Periodic Z (2 * Real.pi))
    (hu : ContinuousOn u (Icc 0 T)) (θ₀ : ℝ) :
    ContinuousOn (phaseTraj ω Z u T θ₀) (Icc 0 T) := by
  obtain ⟨hcont, L, _, Mu, _, _, _, hlip⟩ := exists_bounds_and_lip_phaseRHS hZ hper hu
  exact ODE.continuousOn_nonautFlow ⟨le_rfl, hT⟩ hcont hlip θ₀

/-- Existence of phase trajectories: for $T \ge 0$, $2\pi$-periodic $C^1$ PRC $Z$, and continuous
$u$ on $[0, T]$, `phaseTraj ω Z u T θ₀` solves $\dot{\theta} = \omega + Z(\theta) u(t)$ on
$[0, T]$. -/
theorem isPhaseTrajectoryOn_phaseTraj {ω T : ℝ} (hT : 0 ≤ T) {Z u : ℝ → ℝ}
    (hZ : ContDiff ℝ 1 Z) (hper : Function.Periodic Z (2 * Real.pi))
    (hu : ContinuousOn u (Icc 0 T)) (θ₀ : ℝ) :
    IsPhaseTrajectoryOn ω Z u (phaseTraj ω Z u T θ₀) 0 T := by
  obtain ⟨hcont, L, _, Mu, _, _, _, hlip⟩ := exists_bounds_and_lip_phaseRHS hZ hper hu
  exact fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hT⟩ hcont hlip θ₀ ht

/-- Uniqueness of phase trajectories on $[0, T]$: any `IsPhaseTrajectoryOn ω Z u θ 0 T` with
$\theta(0) = \theta_0$ agrees with `phaseTraj ω Z u T θ₀` throughout $[0, T]$. -/
theorem eqOn_phaseTraj_of_isPhaseTrajectoryOn {ω T θ₀ : ℝ} (hT : 0 ≤ T) {Z u θ : ℝ → ℝ}
    (hZ : ContDiff ℝ 1 Z) (hper : Function.Periodic Z (2 * Real.pi))
    (hu : ContinuousOn u (Icc 0 T)) (hθ : IsPhaseTrajectoryOn ω Z u θ 0 T) (hθ0 : θ 0 = θ₀) :
    EqOn θ (phaseTraj ω Z u T θ₀) (Icc 0 T) := by
  obtain ⟨hcont, L, _, Mu, _, _, _, hlip⟩ := exists_bounds_and_lip_phaseRHS hZ hper hu
  exact ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hT⟩ hcont hlip hθ.continuousOn hθ0 hθ

/-- Small-input $L^1$ linear-phase deviation bound: for any phase trajectory $\theta$ on $[0, T]$
with $\theta(0) = 0$, continuous $u$ on $[0, T]$, and $|Z(x)| \le M$, $|\theta(t) - \omega t| \le
M \int_0^t |u(s)|\,ds$ for all $t \in [0, T]$. -/
theorem abs_sub_linear_le_of_isPhaseTrajectoryOn {ω T M : ℝ} (hT : 0 ≤ T) {Z u θ : ℝ → ℝ}
    (hθ : IsPhaseTrajectoryOn ω Z u θ 0 T) (hθ0 : θ 0 = 0) (hu : ContinuousOn u (Icc 0 T))
    (hZ : ∀ x, |Z x| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |θ t - ω * t| ≤ M * ∫ s in (0 : ℝ)..t, |u s| := by
  let v : ℝ → ℝ := fun r ↦ |u (projIcc 0 T hT r)|
  have hv_cont : Continuous v :=
    (continuous_abs.comp_continuousOn hu).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := hT))) fun r ↦ (projIcc 0 T hT r).2
  let f : ℝ → ℝ := fun s ↦ θ s - ω * s
  let B : ℝ → ℝ := fun s ↦ M * ∫ r in (0 : ℝ)..s, v r
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    hθ.continuousOn.sub (continuousOn_const.mul continuousOn_id)
  have hf_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (Z (θ s) * u s) (Ici s) s := fun s hs ↦ by
    have hθs : HasDerivWithinAt θ (ω + Z (θ s) * u s) (Ici s) s :=
      (hθ s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
    have hlin : HasDerivWithinAt (fun r ↦ ω * r) ω (Ici s) s :=
      (((hasDerivAt_id' s).const_mul ω).congr_deriv (mul_one ω)).hasDerivWithinAt
    exact (hθs.fun_sub hlin).congr_deriv (add_sub_cancel_left _ _)
  have hB_deriv : ∀ s, HasDerivAt B (M * v s) s := fun s ↦
    (hv_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul M
  have hbound : ∀ s ∈ Ico 0 T, ‖Z (θ s) * u s‖ ≤ M * v s := fun s hs ↦ by
    simp only [v, projIcc_of_mem hT (Ico_subset_Icc_self hs), Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hZ (θ s)) (abs_nonneg (u s))
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary hf_cont hf_deriv
    (by simp [f, B, hθ0]) hB_deriv hbound ht
  have hB_eq : B t = M * ∫ s in (0 : ℝ)..t, |u s| :=
    congrArg (M * ·) (intervalIntegral.integral_congr fun s hs ↦ by
      simp only [v, projIcc_of_mem hT (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht hs)])
  simpa only [f, Real.norm_eq_abs, hB_eq] using hle

/-- Cauchy--Schwarz quadratic bound for the small-input linear-phase approximation:
$(\theta(t) - \omega t)^2 \le t M^2 \int_0^t u(s)^2\,ds$ for all $t \in [0, T]$. -/
theorem sq_sub_linear_le_of_isPhaseTrajectoryOn {ω T M : ℝ} (hT : 0 ≤ T) {Z u θ : ℝ → ℝ}
    (hθ : IsPhaseTrajectoryOn ω Z u θ 0 T) (hθ0 : θ 0 = 0) (hu : ContinuousOn u (Icc 0 T))
    (hZ : ∀ x, |Z x| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (θ t - ω * t) ^ 2 ≤ t * M ^ 2 * ∫ s in (0 : ℝ)..t, (u s) ^ 2 := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [hθ0]
  · have hu_t : ContinuousOn u (Icc 0 t) := hu.mono (Icc_subset_Icc_right ht.2)
    have habs_int : IntervalIntegrable (fun s ↦ |u s|) volume 0 t :=
      (continuous_abs.comp_continuousOn hu_t).intervalIntegrable_of_Icc ht.1
    have hsq_int : IntervalIntegrable (fun s ↦ (u s) ^ 2) volume 0 t :=
      (hu_t.pow 2).intervalIntegrable_of_Icc ht.1
    set A : ℝ := ∫ s in (0 : ℝ)..t, |u s|
    set E : ℝ := ∫ s in (0 : ℝ)..t, (u s) ^ 2
    have hquad_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (t * |u s| - A) ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
    have hfun : (fun s ↦ (t * |u s| - A) ^ 2) =
        fun s ↦ (t ^ 2 * (u s) ^ 2 - 2 * t * A * |u s|) + A ^ 2 := funext fun s ↦ by
      calc (t * |u s| - A) ^ 2 = t ^ 2 * |u s| ^ 2 - 2 * t * A * |u s| + A ^ 2 := by ring
        _ = (t ^ 2 * (u s) ^ 2 - 2 * t * A * |u s|) + A ^ 2 := by rw [sq_abs]
    have h1 := hsq_int.const_mul (t ^ 2)
    have h2 := habs_int.const_mul (2 * t * A)
    rw [hfun, intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hquad_nn
    have hcs : A ^ 2 ≤ t * E := by
      have hsub := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * (t * E - A ^ 2)) ht_pos
      linarith
    have hsq_le := pow_le_pow_left₀ (abs_nonneg _)
      (abs_sub_linear_le_of_isPhaseTrajectoryOn hT hθ hθ0 hu hZ ht) 2
    rw [sq_abs] at hsq_le
    calc (θ t - ω * t) ^ 2 ≤ (M * A) ^ 2 := hsq_le
      _ = M ^ 2 * A ^ 2 := by ring
      _ ≤ M ^ 2 * (t * E) := mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
      _ = t * M ^ 2 * E := by ring

/-- Combined $L^1$ and $L^2$ bounds for the small-input linear-phase approximation
$\theta(t) \approx \omega t$ on $[0, T]$. -/
theorem linear_phase_approx_bounds {ω T M : ℝ} (hT : 0 ≤ T) {Z u θ : ℝ → ℝ}
    (hθ : IsPhaseTrajectoryOn ω Z u θ 0 T) (hθ0 : θ 0 = 0) (hu : ContinuousOn u (Icc 0 T))
    (hZ : ∀ x, |Z x| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |θ t - ω * t| ≤ M * ∫ s in (0 : ℝ)..t, |u s| ∧
      (θ t - ω * t) ^ 2 ≤ t * M ^ 2 * ∫ s in (0 : ℝ)..t, (u s) ^ 2 :=
  ⟨abs_sub_linear_le_of_isPhaseTrajectoryOn hT hθ hθ0 hu hZ ht,
    sq_sub_linear_le_of_isPhaseTrajectoryOn hT hθ hθ0 hu hZ ht⟩

/-! ### 2. Two Identical Oscillators, Phase Difference, and Finite-Time Lyapunov Exponent -/

/-- Instantaneous phase difference $\phi(t) = \theta_2(t) - \theta_1(t)$ between two oscillators. -/
def phaseDiff (θ₁ θ₂ : ℝ → ℝ) (t : ℝ) : ℝ := θ₂ t - θ₁ t

theorem phaseDiff_def (θ₁ θ₂ : ℝ → ℝ) (t : ℝ) : phaseDiff θ₁ θ₂ t = θ₂ t - θ₁ t := rfl

@[simp, grind =]
theorem phaseDiff_apply (θ₁ θ₂ : ℝ → ℝ) (t : ℝ) : phaseDiff θ₁ θ₂ t = θ₂ t - θ₁ t := rfl

/-- Exact phase-difference ODE for two identical oscillators driven by a common stimulus $u(t)$:
$\dot{\phi}(t) = (Z(\theta_2(t)) - Z(\theta_1(t))) u(t)$ on $[a, b]$. -/
theorem hasDerivWithinAt_phaseDiff {ω a b : ℝ} {Z u θ₁ θ₂ : ℝ → ℝ}
    (h₁ : IsPhaseTrajectoryOn ω Z u θ₁ a b) (h₂ : IsPhaseTrajectoryOn ω Z u θ₂ a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (phaseDiff θ₁ θ₂) ((Z (θ₂ t) - Z (θ₁ t)) * u t) (Icc a b) t :=
  ((h₂ t ht).fun_sub (h₁ t ht)).congr_deriv (by simp only [phaseRHS_apply]; ring)

/-- Zero-separation invariance: identical oscillators with a $2\pi$-periodic $C^1$ PRC and common
continuous stimulus on $[0, T]$ starting with $\theta_1(0) = \theta_2(0)$ stay synchronized. -/
theorem phaseDiff_eq_zero_of_eq_zero {ω T : ℝ} (hT : 0 ≤ T) {Z u θ₁ θ₂ : ℝ → ℝ}
    (hZ : ContDiff ℝ 1 Z) (hper : Function.Periodic Z (2 * Real.pi))
    (hu : ContinuousOn u (Icc 0 T)) (h₁ : IsPhaseTrajectoryOn ω Z u θ₁ 0 T)
    (h₂ : IsPhaseTrajectoryOn ω Z u θ₂ 0 T) (heq0 : θ₁ 0 = θ₂ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    phaseDiff θ₁ θ₂ t = 0 := by
  have h1 := eqOn_phaseTraj_of_isPhaseTrajectoryOn hT hZ hper hu h₁ rfl ht
  have h2 := eqOn_phaseTraj_of_isPhaseTrajectoryOn hT hZ hper hu h₂ heq0.symm ht
  simp only [phaseDiff_apply, h1, h2, sub_self]

/-- Non-collision of distinct trajectories: if $\theta_1(0) \ne \theta_2(0)$, then under common
continuous forcing on $[0, T]$ with a $2\pi$-periodic $C^1$ PRC, $\phi(t) \ne 0$ on $[0, T]$. -/
theorem phaseDiff_ne_zero_of_ne_zero {ω T : ℝ} (hT : 0 ≤ T) {Z u θ₁ θ₂ : ℝ → ℝ}
    (hZ : ContDiff ℝ 1 Z) (hper : Function.Periodic Z (2 * Real.pi))
    (hu : ContinuousOn u (Icc 0 T)) (h₁ : IsPhaseTrajectoryOn ω Z u θ₁ 0 T)
    (h₂ : IsPhaseTrajectoryOn ω Z u θ₂ 0 T) (hne : θ₁ 0 ≠ θ₂ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    phaseDiff θ₁ θ₂ t ≠ 0 := by
  obtain ⟨hcont, L, _, Mu, _, _, _, hlip⟩ := exists_bounds_and_lip_phaseRHS (ω := ω) hZ hper hu
  have h1 := eqOn_phaseTraj_of_isPhaseTrajectoryOn hT hZ hper hu h₁ rfl ht
  have h2 := eqOn_phaseTraj_of_isPhaseTrajectoryOn hT hZ hper hu h₂ rfl ht
  have hlow := ODE.exp_neg_mul_norm_sub_le_nonautFlow ⟨le_rfl, hT⟩ ht hcont hlip (θ₂ 0) (θ₁ 0)
  have hpos : 0 < Real.exp (-(L * Mu) * |t - 0|) * ‖θ₂ 0 - θ₁ 0‖ :=
    mul_pos (Real.exp_pos _) (norm_sub_pos_iff.mpr hne.symm)
  intro hzero
  rw [phaseDiff_apply, h1, h2, phaseTraj_def, phaseTraj_def] at hzero
  rw [hzero, norm_zero] at hlow
  exact lt_irrefl (0 : ℝ) (hpos.trans_le hlow)

/-- Strict phase-order preservation: if $\theta_1(0) < \theta_2(0)$, then $\theta_1(t) <
\theta_2(t)$ for all $t \in [0, T]$ under common continuous forcing and $2\pi$-periodic $C^1$
PRC. -/
theorem lt_of_isPhaseTrajectoryOn_of_lt {ω T : ℝ} (hT : 0 ≤ T) {Z u θ₁ θ₂ : ℝ → ℝ}
    (hZ : ContDiff ℝ 1 Z) (hper : Function.Periodic Z (2 * Real.pi))
    (hu : ContinuousOn u (Icc 0 T)) (h₁ : IsPhaseTrajectoryOn ω Z u θ₁ 0 T)
    (h₂ : IsPhaseTrajectoryOn ω Z u θ₂ 0 T) (hlt : θ₁ 0 < θ₂ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    θ₁ t < θ₂ t := by
  by_contra hnot
  have hcont : ContinuousOn (phaseDiff θ₁ θ₂) (Icc 0 t) :=
    (h₂.continuousOn.sub h₁.continuousOn).mono (Icc_subset_Icc_right ht.2)
  have hmem : (0 : ℝ) ∈ phaseDiff θ₁ θ₂ '' Icc 0 t := intermediate_value_Icc' ht.1 hcont
    ⟨by simp only [phaseDiff_apply]; linarith, by simp only [phaseDiff_apply]; linarith⟩
  rcases hmem with ⟨s, hs, hs0⟩
  exact phaseDiff_ne_zero_of_ne_zero hT hZ hper hu h₁ h₂ hlt.ne ⟨hs.1, hs.2.trans ht.2⟩ hs0

/-- Strict positivity of $\phi(t) = \theta_2(t) - \theta_1(t)$ on $[0, T]$ when
$\theta_1(0) < \theta_2(0)$. -/
theorem phaseDiff_pos_of_lt {ω T : ℝ} (hT : 0 ≤ T) {Z u θ₁ θ₂ : ℝ → ℝ}
    (hZ : ContDiff ℝ 1 Z) (hper : Function.Periodic Z (2 * Real.pi))
    (hu : ContinuousOn u (Icc 0 T)) (h₁ : IsPhaseTrajectoryOn ω Z u θ₁ 0 T)
    (h₂ : IsPhaseTrajectoryOn ω Z u θ₂ 0 T) (hlt : θ₁ 0 < θ₂ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < phaseDiff θ₁ θ₂ t :=
  sub_pos.mpr (lt_of_isPhaseTrajectoryOn_of_lt hT hZ hper hu h₁ h₂ hlt ht)

/-- Quadratic first-order Taylor remainder bound for a $C^2$ PRC $Z$ with $|Z''(x)| \le M_2$. -/
theorem abs_prc_taylor_remainder_le {Z : ℝ → ℝ} {M₂ : ℝ} (hZ : ContDiff ℝ 2 Z)
    (hZ'' : ∀ x, |deriv (deriv Z) x| ≤ M₂) (θ_val φ_val : ℝ) :
    |Z (θ_val + φ_val) - Z θ_val - deriv Z θ_val * φ_val| ≤ (1 / 2) * M₂ * φ_val ^ 2 := by
  have hZ1 : ContDiff ℝ 1 Z := hZ.of_le one_le_two
  have hZ'_diff : Differentiable ℝ (deriv Z) :=
    ((contDiff_succ_iff_deriv.mp hZ).2.2).differentiable one_ne_zero
  have hZ'_lip : ∀ x y, |deriv Z x - deriv Z y| ≤ M₂ * |x - y| := fun x y ↦ by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hZ'_diff z)
        (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hZ'' z) (mem_univ y) (mem_univ x)
  let g : ℝ → ℝ := fun s ↦ Z (θ_val + s * φ_val) - Z θ_val - s * (deriv Z θ_val * φ_val)
  let B : ℝ → ℝ := fun s ↦ (1 / 2) * M₂ * φ_val ^ 2 * (s * s)
  have hg_deriv : ∀ s, HasDerivAt g ((deriv Z (θ_val + s * φ_val) - deriv Z θ_val) * φ_val) s := by
    intro s
    have h_in : HasDerivAt (fun r ↦ θ_val + r * φ_val) φ_val s :=
      (((hasDerivAt_id' s).mul_const φ_val).const_add θ_val).congr_deriv (one_mul φ_val)
    have h1 := (hZ1.differentiable one_ne_zero (θ_val + s * φ_val)).hasDerivAt.comp s h_in
    have h2 : HasDerivAt (fun r ↦ r * (deriv Z θ_val * φ_val)) (deriv Z θ_val * φ_val) s :=
      ((hasDerivAt_id' s).mul_const (deriv Z θ_val * φ_val)).congr_deriv (one_mul _)
    exact ((h1.sub_const (Z θ_val)).fun_sub h2).congr_deriv (sub_mul _ _ _).symm
  have hB_deriv : ∀ s, HasDerivAt B (M₂ * φ_val ^ 2 * s) s := fun s ↦
    (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).const_mul
      ((1 / 2) * M₂ * φ_val ^ 2)).congr_deriv (by ring)
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖(deriv Z (θ_val + s * φ_val) - deriv Z θ_val) * φ_val‖ ≤ M₂ * φ_val ^ 2 * s := fun s hs ↦ by
    have hlip_s := hZ'_lip (θ_val + s * φ_val) θ_val
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1] at hlip_s
    rw [Real.norm_eq_abs, abs_mul]
    calc |deriv Z (θ_val + s * φ_val) - deriv Z θ_val| * |φ_val|
        ≤ (M₂ * (s * |φ_val|)) * |φ_val| := mul_le_mul_of_nonneg_right hlip_s (abs_nonneg φ_val)
      _ = M₂ * |φ_val| ^ 2 * s := by ring
      _ = M₂ * φ_val ^ 2 * s := by rw [sq_abs]
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) (by simp [g, B]) hB_deriv hbound ⟨zero_le_one, le_rfl⟩
  simpa only [g, B, one_mul, mul_one, Real.norm_eq_abs] using hle

/-- Quadratic Taylor remainder bound for the phase-difference ODE right-hand side:
$|(Z(\theta + \phi) - Z(\theta)) u - Z'(\theta) u \phi| \le \frac{1}{2} M_2 |u| \phi^2$. -/
theorem abs_phaseDiffRHS_sub_linearized_le {Z : ℝ → ℝ} {M₂ : ℝ} (hZ : ContDiff ℝ 2 Z)
    (hZ'' : ∀ x, |deriv (deriv Z) x| ≤ M₂) (θ_val φ_val u_val : ℝ) :
    |(Z (θ_val + φ_val) - Z θ_val) * u_val - deriv Z θ_val * u_val * φ_val| ≤
      (1 / 2) * M₂ * |u_val| * φ_val ^ 2 := by
  have hrew : (Z (θ_val + φ_val) - Z θ_val) * u_val - deriv Z θ_val * u_val * φ_val =
      (Z (θ_val + φ_val) - Z θ_val - deriv Z θ_val * φ_val) * u_val := by ring
  rw [hrew, abs_mul]
  exact (mul_le_mul_of_nonneg_right (abs_prc_taylor_remainder_le hZ hZ'' θ_val φ_val)
    (abs_nonneg u_val)).trans_eq (by ring)

/-- Finite-time Lyapunov exponent $\Lambda = T^{-1} \int_0^T Z'(\theta(s)) u(s)\,ds$ over horizon
$T$. -/
noncomputable def finiteTimeLyapunovExp (T : ℝ) (Z θ u : ℝ → ℝ) : ℝ :=
  T⁻¹ * ∫ s in (0 : ℝ)..T, deriv Z (θ s) * u s

theorem finiteTimeLyapunovExp_def (T : ℝ) (Z θ u : ℝ → ℝ) :
    finiteTimeLyapunovExp T Z θ u = T⁻¹ * ∫ s in (0 : ℝ)..T, deriv Z (θ s) * u s := rfl

/-- Identification of `finiteTimeLyapunovExp` with `Dynamics.periodAverage`. -/
theorem finiteTimeLyapunovExp_eq_periodAverage (T : ℝ) (Z θ u : ℝ → ℝ) :
    finiteTimeLyapunovExp T Z θ u = periodAverage T (fun s ↦ deriv Z (θ s) * u s) :=
  (periodAverage_def T (fun s ↦ deriv Z (θ s) * u s)).symm

/-- With zero stimulus $u \equiv 0$, the finite-time Lyapunov exponent vanishes identically. -/
@[simp, grind =]
theorem finiteTimeLyapunovExp_zero_control (T : ℝ) (Z θ : ℝ → ℝ) :
    finiteTimeLyapunovExp T Z θ (fun _ ↦ 0) = 0 := by simp [finiteTimeLyapunovExp_def]

/-- For nonzero period $T \ne 0$, $\Lambda T = \int_0^T Z'(\theta(s)) u(s)\,ds$. -/
theorem finiteTimeLyapunovExp_mul_period {T : ℝ} (hT : T ≠ 0) (Z θ u : ℝ → ℝ) :
    finiteTimeLyapunovExp T Z θ u * T = ∫ s in (0 : ℝ)..T, deriv Z (θ s) * u s := by
  rw [finiteTimeLyapunovExp_def, mul_comm, ← mul_assoc, mul_inv_cancel₀ hT, one_mul]

/-- A function $\psi : \mathbb{R} \to \mathbb{R}$ solves the linearized variational equation
$\dot{\psi}(t) = Z'(\theta(t)) u(t) \psi(t)$ within $[a, b]$. -/
def IsLinearizedPhaseDiffOn (Z θ u ψ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt ψ (deriv Z (θ t) * u t * ψ t) (Icc a b) t

theorem isLinearizedPhaseDiffOn_def (Z θ u ψ : ℝ → ℝ) (a b : ℝ) :
    IsLinearizedPhaseDiffOn Z θ u ψ a b =
      ∀ t ∈ Icc a b, HasDerivWithinAt ψ (deriv Z (θ t) * u t * ψ t) (Icc a b) t := rfl

@[simp, grind =]
theorem isLinearizedPhaseDiffOn_iff (Z θ u ψ : ℝ → ℝ) (a b : ℝ) :
    IsLinearizedPhaseDiffOn Z θ u ψ a b ↔
      ∀ t ∈ Icc a b, HasDerivWithinAt ψ (deriv Z (θ t) * u t * ψ t) (Icc a b) t := Iff.rfl

/-- Explicit exponential solution $\psi(t) = \phi_0 \exp(\int_0^t Z'(\theta(s)) u(s)\,ds)$ of the
linearized variational equation on $[0, T]$. -/
theorem isLinearizedPhaseDiffOn_mul_exp {T : ℝ} (hT : 0 ≤ T) {Z θ u : ℝ → ℝ}
    (hg : ContinuousOn (fun s ↦ deriv Z (θ s) * u s) (Icc 0 T)) (φ₀ : ℝ) :
    IsLinearizedPhaseDiffOn Z θ u
      (fun t ↦ φ₀ * Real.exp (∫ s in (0 : ℝ)..t, deriv Z (θ s) * u s)) 0 T := by
  let gExt : ℝ → ℝ := fun r ↦ deriv Z (θ (projIcc 0 T hT r)) * u (projIcc 0 T hT r)
  have hgExt : Continuous gExt :=
    hg.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
      fun r ↦ (projIcc 0 T hT r).2
  let ψExt : ℝ → ℝ := fun r ↦ φ₀ * Real.exp (∫ s in (0 : ℝ)..r, gExt s)
  have hEq : EqOn (fun t ↦ φ₀ * Real.exp (∫ s in (0 : ℝ)..t, deriv Z (θ s) * u s)) ψExt
      (Icc 0 T) := fun t ht ↦
    congrArg (fun x ↦ φ₀ * Real.exp x) (intervalIntegral.integral_congr fun s hs ↦ by
      simp only [gExt, projIcc_of_mem hT (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht hs)])
  intro t ht
  have hprim : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, gExt s) (deriv Z (θ t) * u t) t := by
    simpa only [gExt, projIcc_of_mem hT ht] using
      (hgExt.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hd : HasDerivAt ψExt (deriv Z (θ t) * u t *
      (φ₀ * Real.exp (∫ s in (0 : ℝ)..t, deriv Z (θ s) * u s))) t :=
    (((hprim.exp).const_mul φ₀).congr_deriv (calc
      φ₀ * (Real.exp (∫ s in (0 : ℝ)..t, gExt s) * (deriv Z (θ t) * u t))
          = deriv Z (θ t) * u t * ψExt t := by dsimp only [ψExt]; ring
      _ = deriv Z (θ t) * u t * (φ₀ * Real.exp (∫ s in (0 : ℝ)..t, deriv Z (θ s) * u s)) := by
            rw [← hEq ht]))
  exact hd.hasDerivWithinAt.congr (fun _ hs ↦ hEq hs) (hEq ht)

/-- Integrating-factor formula for any solution of `IsLinearizedPhaseDiffOn` on $[0, T]$. -/
theorem IsLinearizedPhaseDiffOn.eq_mul_exp_integral {T : ℝ} (hT : 0 ≤ T) {Z θ u ψ : ℝ → ℝ}
    (hg : ContinuousOn (fun s ↦ deriv Z (θ s) * u s) (Icc 0 T))
    (hψ : IsLinearizedPhaseDiffOn Z θ u ψ 0 T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ψ t = ψ 0 * Real.exp (∫ s in (0 : ℝ)..t, deriv Z (θ s) * u s) := by
  have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg
    (fun s hs ↦ (hψ s hs).congr_deriv (smul_eq_mul _ _).symm) ⟨le_rfl, hT⟩ ht
  rw [h, smul_eq_mul, mul_comm]

/-- Terminal value $\psi(T) = \psi(0) e^{\Lambda T}$ of a linearized trajectory for $T \ne 0$. -/
theorem IsLinearizedPhaseDiffOn.eval_period_eq_mul_exp_lyapunov {T : ℝ} (hT : 0 ≤ T)
    (hT_ne : T ≠ 0) {Z θ u ψ : ℝ → ℝ}
    (hg : ContinuousOn (fun s ↦ deriv Z (θ s) * u s) (Icc 0 T))
    (hψ : IsLinearizedPhaseDiffOn Z θ u ψ 0 T) :
    ψ T = ψ 0 * Real.exp (finiteTimeLyapunovExp T Z θ u * T) := by
  rw [hψ.eq_mul_exp_integral hT hg ⟨hT, le_rfl⟩, finiteTimeLyapunovExp_mul_period hT_ne]

private lemma gronwallBound_zero_le_mul_exp_local {K ε τ : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound 0 K ε τ ≤ ε * τ * Real.exp (K * τ) := by
  unfold gronwallBound; split_ifs with hK0
  · simp [hK0]
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hexp : Real.exp (K * τ) - 1 ≤ K * τ * Real.exp (K * τ) := by
      have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * τ)))
        (Real.exp_pos (K * τ)).le
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith
    calc 0 * Real.exp (K * τ) + ε / K * (Real.exp (K * τ) - 1)
        = ε / K * (Real.exp (K * τ) - 1) := by ring
      _ ≤ ε / K * (K * τ * Real.exp (K * τ)) :=
          mul_le_mul_of_nonneg_left hexp (div_nonneg hε hKpos.le)
      _ = ε * τ * Real.exp (K * τ) := by field_simp

/-- Nonlinear-to-linearized $O(\phi_0^2)$ terminal error bound over one period $T > 0$: for a
$2\pi$-periodic $C^2$ PRC $Z$, continuous stimulus $u$ on $[0, T]$, and baseline initial phase
$\theta_0$, the exact nonlinear phase difference $\theta_2(T) - \theta_1(T)$ starting from
$\theta_0 + \phi_0$ and $\theta_0$ differs from $\phi_0 e^{\Lambda T}$ by at most $C \phi_0^2$
for all $\phi_0 \in \mathbb{R}$. -/
theorem exists_phaseTraj_sub_exp_lyapunov_le_sq {T : ℝ} (hT : 0 < T) {ω : ℝ} {Z u : ℝ → ℝ}
    (hZ : ContDiff ℝ 2 Z) (hper : Function.Periodic Z (2 * Real.pi))
    (hu : ContinuousOn u (Icc 0 T)) (θ₀ : ℝ) :
    ∃ C ≥ 0, ∀ φ₀ : ℝ,
      |phaseTraj ω Z u T (θ₀ + φ₀) T - phaseTraj ω Z u T θ₀ T -
          φ₀ * Real.exp (finiteTimeLyapunovExp T Z (phaseTraj ω Z u T θ₀) u * T)| ≤
        C * φ₀ ^ 2 := by
  have hZ1 : ContDiff ℝ 1 Z := hZ.of_le one_le_two
  obtain ⟨hF_cont, L, hL0, Mu, hMu0, hL, hMu, hF_lip⟩ :=
    exists_bounds_and_lip_phaseRHS (ω := ω) hZ1 hper hu
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_abs_deriv_le_of_contDiff_periodic
    ((contDiff_succ_iff_deriv.mp hZ).2.2) (periodic_deriv_of_periodic hper)
  let K : ℝ := L * Mu
  have hK0 : 0 ≤ K := mul_nonneg hL0 hMu0
  let θ₁ : ℝ → ℝ := phaseTraj ω Z u T θ₀
  have hθ₁_traj := isPhaseTrajectoryOn_phaseTraj (ω := ω) hT.le hZ1 hper hu θ₀
  have hg_cont : ContinuousOn (fun s ↦ deriv Z (θ₁ s) * u s) (Icc 0 T) :=
    ((hZ1.continuous_deriv le_rfl).comp_continuousOn hθ₁_traj.continuousOn).mul hu
  let B₁ : ℝ := Real.exp (K * T)
  let C₀ : ℝ := (1 / 2) * M₂ * Mu * B₁ ^ 2
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀ * T * Real.exp (K * T), by positivity, fun φ₀ ↦ ?_⟩
  let θ₂ : ℝ → ℝ := phaseTraj ω Z u T (θ₀ + φ₀)
  have hθ₂_traj := isPhaseTrajectoryOn_phaseTraj (ω := ω) hT.le hZ1 hper hu (θ₀ + φ₀)
  let ψ : ℝ → ℝ := fun t ↦ φ₀ * Real.exp (∫ s in (0 : ℝ)..t, deriv Z (θ₁ s) * u s)
  have hψ_lin := isLinearizedPhaseDiffOn_mul_exp hT.le hg_cont φ₀
  let err : ℝ → ℝ := fun t ↦ phaseDiff θ₁ θ₂ t - ψ t
  have herr_cont : ContinuousOn err (Icc 0 T) :=
    (hθ₂_traj.continuousOn.sub hθ₁_traj.continuousOn).sub fun t ht ↦
      (hψ_lin t ht).continuousWithinAt
  have herr_zero : ‖err 0‖ ≤ 0 := by simp [err, ψ, θ₁, θ₂, phaseTraj_zero _ _ _ hT.le]
  have herr_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt err ((Z (θ₂ t) - Z (θ₁ t)) * u t - deriv Z (θ₁ t) * u t * ψ t) t := fun t ht ↦
    ((hasDerivWithinAt_phaseDiff hθ₁_traj hθ₂_traj (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).fun_sub
      ((hψ_lin t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have herr_bound : ∀ t ∈ Ioo 0 T,
      ‖(Z (θ₂ t) - Z (θ₁ t)) * u t - deriv Z (θ₁ t) * u t * ψ t‖ ≤ K * ‖err t‖ + C₀ * φ₀ ^ 2 := by
    intro t ht
    have ht_mem : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hsep : |phaseDiff θ₁ θ₂ t| ≤ |φ₀| * B₁ := by
      have hd := ODE.dist_nonautFlow_self_le ⟨le_rfl, hT.le⟩ ht_mem hF_cont hF_lip (θ₀ + φ₀) θ₀
      have hexp_le : Real.exp (K * |t - 0|) ≤ B₁ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by rw [sub_zero, abs_of_nonneg ht_mem.1]; exact ht_mem.2) hK0)
      have hd' : |phaseDiff θ₁ θ₂ t| ≤ |φ₀| * Real.exp (K * |t - 0|) := by
        simpa only [Real.dist_eq, add_sub_cancel_left, phaseDiff_apply, θ₁, θ₂, phaseTraj_def]
          using hd
      exact hd'.trans (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg φ₀))
    have hsep_sq : (phaseDiff θ₁ θ₂ t) ^ 2 ≤ B₁ ^ 2 * φ₀ ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hsep 2
      rw [sq_abs, mul_pow, sq_abs, mul_comm] at hsq; exact hsq
    have hsplit : (Z (θ₂ t) - Z (θ₁ t)) * u t - deriv Z (θ₁ t) * u t * ψ t =
        deriv Z (θ₁ t) * u t * err t + ((Z (θ₁ t + phaseDiff θ₁ θ₂ t) - Z (θ₁ t)) * u t -
          deriv Z (θ₁ t) * u t * phaseDiff θ₁ θ₂ t) := by
      have hθ₂_eq : θ₁ t + phaseDiff θ₁ θ₂ t = θ₂ t := by simp [phaseDiff_apply]
      rw [hθ₂_eq]; simp only [err]; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, ← Real.norm_eq_abs (err t)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hL (θ₁ t)) (hMu t ht_mem) (abs_nonneg _) hL0) (norm_nonneg _)
    · rw [Real.norm_eq_abs]
      calc |(Z (θ₁ t + phaseDiff θ₁ θ₂ t) - Z (θ₁ t)) * u t -
            deriv Z (θ₁ t) * u t * phaseDiff θ₁ θ₂ t|
          ≤ (1 / 2) * M₂ * |u t| * (phaseDiff θ₁ θ₂ t) ^ 2 :=
            abs_phaseDiffRHS_sub_linearized_le hZ hM₂ (θ₁ t) (phaseDiff θ₁ θ₂ t) (u t)
        _ ≤ (1 / 2) * M₂ * Mu * (B₁ ^ 2 * φ₀ ^ 2) := by gcongr; exact hMu t ht_mem
        _ = C₀ * φ₀ ^ 2 := by ring
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le ⟨le_rfl, hT.le⟩ herr_cont herr_deriv
    herr_zero herr_bound T ⟨hT.le, le_rfl⟩
  rw [sub_zero, abs_of_pos hT] at hgr
  have hgr' := hgr.trans (gronwallBound_zero_le_mul_exp_local hK0 (mul_nonneg hC₀ (sq_nonneg φ₀)))
  have hψT : ψ T = φ₀ * Real.exp (finiteTimeLyapunovExp T Z θ₁ u * T) := by
    simp only [ψ, finiteTimeLyapunovExp_mul_period hT.ne']
  calc |phaseTraj ω Z u T (θ₀ + φ₀) T - phaseTraj ω Z u T θ₀ T -
        φ₀ * Real.exp (finiteTimeLyapunovExp T Z (phaseTraj ω Z u T θ₀) u * T)|
      = ‖err T‖ := by simp only [err, phaseDiff_apply, hψT, θ₁, θ₂, Real.norm_eq_abs]
    _ ≤ (C₀ * φ₀ ^ 2) * T * Real.exp (K * T) := hgr'
    _ = C₀ * T * Real.exp (K * T) * φ₀ ^ 2 := by ring

/-- Exact sensitivity derivative at zero initial phase separation: for $T > 0$, $2\pi$-periodic
$C^2$ PRC $Z$, and continuous control $u$ on $[0, T]$, $\phi_0 \mapsto \theta(T; \theta_0 +
\phi_0)$ has derivative $e^{\Lambda T}$ at $\phi_0 = 0$. -/
theorem hasDerivAt_phaseTraj_shift_zero {T : ℝ} (hT : 0 < T) {ω : ℝ} {Z u : ℝ → ℝ}
    (hZ : ContDiff ℝ 2 Z) (hper : Function.Periodic Z (2 * Real.pi))
    (hu : ContinuousOn u (Icc 0 T)) (θ₀ : ℝ) :
    HasDerivAt (fun φ₀ ↦ phaseTraj ω Z u T (θ₀ + φ₀) T)
      (Real.exp (finiteTimeLyapunovExp T Z (phaseTraj ω Z u T θ₀) u * T)) 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_phaseTraj_sub_exp_lyapunov_le_sq hT hZ hper hu θ₀
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hδ_pos : 0 < c / (C + 1) := div_pos hc (by linarith)
  filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with φ₀ hφ₀
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hφ₀
  simp only [add_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
  calc |phaseTraj ω Z u T (θ₀ + φ₀) T - phaseTraj ω Z u T θ₀ T -
        φ₀ * Real.exp (finiteTimeLyapunovExp T Z (phaseTraj ω Z u T θ₀) u * T)|
      ≤ C * φ₀ ^ 2 := hC φ₀
    _ = (C * |φ₀|) * |φ₀| := by rw [← sq_abs]; ring
    _ ≤ (C * (c / (C + 1))) * |φ₀| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ₀.le hC0) (abs_nonneg φ₀)
    _ ≤ c * |φ₀| := mul_le_mul_of_nonneg_right
        (by rw [show C * (c / (C + 1)) = c * (C / (C + 1)) by ring]
            exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
              hc.le).trans_eq (mul_one c)) (abs_nonneg φ₀)

/-! ### 3. Benchmark Phase Response Curves -/

/-- Sinusoidal phase response curve $Z_{\sin}(\theta) = \frac{1}{2} \sin\theta$. -/
noncomputable def sinPRC (θ : ℝ) : ℝ := (1 / 2 : ℝ) * Real.sin θ

theorem sinPRC_def (θ : ℝ) : sinPRC θ = (1 / 2 : ℝ) * Real.sin θ := rfl

/-- `sinPRC` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_sinPRC : ContDiff ℝ ⊤ sinPRC := contDiff_const.mul Real.contDiff_sin

/-- `sinPRC` is $2\pi$-periodic. -/
theorem periodic_sinPRC : Function.Periodic sinPRC (2 * Real.pi) :=
  fun θ ↦ by simp [sinPRC_def, Real.sin_add_two_pi]

@[simp, grind =]
theorem sinPRC_zero : sinPRC 0 = 0 := by simp [sinPRC_def]

/-- Odd symmetry of `sinPRC`. -/
theorem sinPRC_neg (θ : ℝ) : sinPRC (-θ) = -sinPRC θ := by
  simp only [sinPRC_def, Real.sin_neg, mul_neg]

@[simp]
theorem deriv_sinPRC : deriv sinPRC = fun θ ↦ (1 / 2 : ℝ) * Real.cos θ := by
  funext θ; exact ((Real.hasDerivAt_sin θ).const_mul (1 / 2 : ℝ)).deriv

/-- Second derivative of `sinPRC`: $Z_{\sin}''(\theta) = -\frac{1}{2} \sin\theta$. -/
theorem deriv_deriv_sinPRC : deriv (deriv sinPRC) = fun θ ↦ -((1 / 2 : ℝ) * Real.sin θ) := by
  rw [deriv_sinPRC]; funext θ
  exact (((Real.hasDerivAt_cos θ).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv

/-- Non-constancy witness for `sinPRC`. -/
theorem exists_ne_sinPRC : ∃ θ₁ θ₂, sinPRC θ₁ ≠ sinPRC θ₂ := ⟨0, Real.pi / 2, by simp [sinPRC_def]⟩

/-- SNIPER phase response curve $Z_{\mathrm{sniper}}(\theta) = \frac{3}{10} (1 - \cos\theta)$. -/
noncomputable def sniperPRC (θ : ℝ) : ℝ := (3 / 10 : ℝ) * (1 - Real.cos θ)

theorem sniperPRC_def (θ : ℝ) : sniperPRC θ = (3 / 10 : ℝ) * (1 - Real.cos θ) := rfl

/-- `sniperPRC` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_sniperPRC : ContDiff ℝ ⊤ sniperPRC :=
  contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)

/-- `sniperPRC` is $2\pi$-periodic. -/
theorem periodic_sniperPRC : Function.Periodic sniperPRC (2 * Real.pi) :=
  fun θ ↦ by simp [sniperPRC_def, Real.cos_add_two_pi]

@[simp, grind =]
theorem sniperPRC_zero : sniperPRC 0 = 0 := by simp [sniperPRC_def]

/-- Even symmetry of `sniperPRC`. -/
theorem sniperPRC_neg (θ : ℝ) : sniperPRC (-θ) = sniperPRC θ := by
  simp only [sniperPRC_def, Real.cos_neg]

/-- Type-I nonnegativity of `sniperPRC` for all $\theta \in \mathbb{R}$. -/
theorem sniperPRC_nonneg (θ : ℝ) : 0 ≤ sniperPRC θ := by
  rw [sniperPRC_def]; exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one θ))

@[simp]
theorem deriv_sniperPRC : deriv sniperPRC = fun θ ↦ (3 / 10 : ℝ) * Real.sin θ := by
  funext θ
  have hsub : HasDerivAt (fun x ↦ 1 - Real.cos x) (Real.sin θ) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).fun_sub (Real.hasDerivAt_cos θ)).congr_deriv (by ring)
  exact (hsub.const_mul (3 / 10 : ℝ)).deriv

/-- Second derivative of `sniperPRC`: $Z_{\mathrm{sniper}}''(\theta) = \frac{3}{10} \cos\theta$. -/
theorem deriv_deriv_sniperPRC : deriv (deriv sniperPRC) = fun θ ↦ (3 / 10 : ℝ) * Real.cos θ := by
  rw [deriv_sniperPRC]; funext θ; exact ((Real.hasDerivAt_sin θ).const_mul (3 / 10 : ℝ)).deriv

/-- Non-constancy witness for `sniperPRC`. -/
theorem exists_ne_sniperPRC : ∃ θ₁ θ₂, sniperPRC θ₁ ≠ sniperPRC θ₂ :=
  ⟨0, Real.pi, by norm_num [sniperPRC_def, Real.cos_zero, Real.cos_pi]⟩

/-- Finite $M$-harmonic Fourier phase response curve
$Z(\theta) = a_0 + \sum_{k=1}^M (a_k \cos(k\theta) + b_k \sin(k\theta))$. -/
noncomputable def fourierPRC (M : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  a₀ + ∑ k ∈ Finset.Icc 1 M, (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ))

theorem fourierPRC_def (M : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) :
    fourierPRC M a₀ a b θ =
      a₀ + ∑ k ∈ Finset.Icc 1 M,
        (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ)) := rfl

@[simp, grind =]
theorem fourierPRC_zero_harmonics (a₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) :
    fourierPRC 0 a₀ a b θ = a₀ := by simp [fourierPRC_def]

/-- Every finite-harmonic Fourier PRC `fourierPRC M a₀ a b` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_fourierPRC (M : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    ContDiff ℝ ⊤ (fourierPRC M a₀ a b) :=
  contDiff_const.add <| ContDiff.sum fun _ _ ↦
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- Every finite-harmonic Fourier PRC `fourierPRC M a₀ a b` is $2\pi$-periodic. -/
theorem periodic_fourierPRC (M : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    Function.Periodic (fourierPRC M a₀ a b) (2 * Real.pi) := fun θ ↦ by
  simp only [fourierPRC_def]; refine congrArg (a₀ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [mul_add, Real.cos_periodic.nat_mul k ((k : ℝ) * θ), Real.sin_periodic.nat_mul k ((k : ℝ) * θ)]

private lemma hasDerivAt_fourierTerm (a b : ℕ → ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun x ↦ a k * Real.cos ((k : ℝ) * x) + b k * Real.sin ((k : ℝ) * x))
      ((k : ℝ) * b k * Real.cos ((k : ℝ) * θ) - (k : ℝ) * a k * Real.sin ((k : ℝ) * θ)) θ := by
  have hk := ((hasDerivAt_id' θ).const_mul (k : ℝ)).congr_deriv (mul_one _)
  exact ((((Real.hasDerivAt_cos ((k : ℝ) * θ)).scomp θ hk).const_mul (a k)).fun_add
    (((Real.hasDerivAt_sin ((k : ℝ) * θ)).scomp θ hk).const_mul (b k))).congr_deriv
    (by simp only [smul_eq_mul]; ring)

/-- Termwise derivative of the finite-harmonic Fourier PRC `fourierPRC M a₀ a b`. -/
theorem deriv_fourierPRC (M : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) :
    deriv (fourierPRC M a₀ a b) θ =
      ∑ k ∈ Finset.Icc 1 M,
        ((k : ℝ) * b k * Real.cos ((k : ℝ) * θ) - (k : ℝ) * a k * Real.sin ((k : ℝ) * θ)) :=
  ((HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_fourierTerm a b k θ).const_add a₀).deriv

private lemma integral_sin_int_mul (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * θ) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x ↦ -(Real.cos ((n : ℝ) * x)) / (n : ℝ)) (Real.sin ((n : ℝ) * θ)) θ :=
      fun θ _ ↦ ((((Real.hasDerivAt_cos ((n : ℝ) * θ)).scomp θ
        (((hasDerivAt_id' θ).const_mul (n : ℝ)).congr_deriv (mul_one _))).neg).div_const
        (n : ℝ)).congr_deriv (by simp only [smul_eq_mul]; field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, Real.cos_zero,
      show Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 by
        simpa only [zero_add, zsmul_eq_mul, Real.cos_zero] using Real.cos_periodic.int_mul n 0,
      sub_self]

private lemma integral_cos_int_mul_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ Real.sin ((n : ℝ) * x) / (n : ℝ)) (Real.cos ((n : ℝ) * θ)) θ :=
    fun θ _ ↦ (((Real.hasDerivAt_sin ((n : ℝ) * θ)).scomp θ
      (((hasDerivAt_id' θ).const_mul (n : ℝ)).congr_deriv (mul_one _))).div_const
      (n : ℝ)).congr_deriv (by simp only [smul_eq_mul]; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, Real.sin_zero,
    show Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 by
      simpa only [zero_add, zsmul_eq_mul, Real.sin_zero] using Real.sin_periodic.int_mul n 0,
    sub_self]

private lemma integral_cos_mul_cos {k m : ℕ} (hm : 1 ≤ m) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) =
      if k = m then Real.pi else 0 := by
  have hprod : (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) =
      fun θ ↦ (1 / 2 : ℝ) * (Real.cos ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ) +
        Real.cos ((((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * θ)) := funext fun θ ↦ by
    have hc1 := Real.cos_sub ((k : ℝ) * θ) ((m : ℝ) * θ)
    have hc2 := Real.cos_add ((k : ℝ) * θ) ((m : ℝ) * θ)
    push_cast; rw [sub_mul, add_mul]; linarith
  have hplus := integral_cos_int_mul_of_ne_zero (n := (k : ℤ) + (m : ℤ)) (by omega)
  rw [hprod, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hplus, add_zero]
  split_ifs with hkm
  · subst hkm; simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  · rw [integral_cos_int_mul_of_ne_zero (by omega), mul_zero]

private lemma integral_sin_mul_cos (k m : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) = 0 := by
  have hprod : (fun θ : ℝ ↦ Real.sin ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) =
      fun θ ↦ (1 / 2 : ℝ) * (Real.sin ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ) +
        Real.sin ((((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * θ)) := funext fun θ ↦ by
    have hs1 := Real.sin_sub ((k : ℝ) * θ) ((m : ℝ) * θ)
    have hs2 := Real.sin_add ((k : ℝ) * θ) ((m : ℝ) * θ)
    push_cast; rw [sub_mul, add_mul]; linarith
  rw [hprod, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sin_int_mul, integral_sin_int_mul, add_zero, mul_zero]

private lemma integral_sin_mul_sin {k m : ℕ} (hm : 1 ≤ m) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ)) =
      if k = m then Real.pi else 0 := by
  have hprod : (fun θ : ℝ ↦ Real.sin ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ)) =
      fun θ ↦ (1 / 2 : ℝ) * (Real.cos ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ) -
        Real.cos ((((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * θ)) := funext fun θ ↦ by
    have hc1 := Real.cos_sub ((k : ℝ) * θ) ((m : ℝ) * θ)
    have hc2 := Real.cos_add ((k : ℝ) * θ) ((m : ℝ) * θ)
    push_cast; rw [sub_mul, add_mul]; linarith
  have hplus := integral_cos_int_mul_of_ne_zero (n := (k : ℤ) + (m : ℤ)) (by omega)
  rw [hprod, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hplus, sub_zero]
  split_ifs with hkm
  · subst hkm; simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  · rw [integral_cos_int_mul_of_ne_zero (by omega), mul_zero]

private lemma integral_fourierPRC_mul_expand (M : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) {w : ℝ → ℝ}
    (hw : Continuous w) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), fourierPRC M a₀ a b θ * w θ) =
      a₀ * (∫ θ in (0 : ℝ)..(2 * Real.pi), w θ) + ∑ k ∈ Finset.Icc 1 M,
        (a k * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) * w θ) +
          b k * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * θ) * w θ)) := by
  have hexp : (fun θ ↦ fourierPRC M a₀ a b θ * w θ) = fun θ ↦ a₀ * w θ + ∑ k ∈ Finset.Icc 1 M,
      (a k * (Real.cos ((k : ℝ) * θ) * w θ) + b k * (Real.sin ((k : ℝ) * θ) * w θ)) := funext
    fun θ ↦ by simp only [fourierPRC_def, add_mul, Finset.sum_mul]
               exact congrArg (a₀ * w θ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hisum : ∀ k ∈ Finset.Icc 1 M, IntervalIntegrable
      (fun θ ↦ a k * (Real.cos ((k : ℝ) * θ) * w θ) + b k * (Real.sin ((k : ℝ) * θ) * w θ))
      volume 0 (2 * Real.pi) := fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hexp, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hisum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Any finite-harmonic Fourier phase response curve with at least one nonzero cosine or sine
coefficient in harmonics $1 \le k \le M$ is non-constant on $\mathbb{R}$. -/
theorem exists_ne_fourierPRC {M : ℕ} {a₀ : ℝ} {a b : ℕ → ℝ}
    (h : ∃ k ∈ Finset.Icc 1 M, a k ≠ 0 ∨ b k ≠ 0) :
    ∃ θ₁ θ₂, fourierPRC M a₀ a b θ₁ ≠ fourierPRC M a₀ a b θ₂ := by
  rcases h with ⟨m, hm, hab⟩
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_ne : (m : ℤ) ≠ 0 := by omega
  by_contra hall; push Not at hall
  let c : ℝ := fourierPRC M a₀ a b 0
  have hcos_zero :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), fourierPRC M a₀ a b θ * Real.cos ((m : ℝ) * θ)) = 0 := by
    rw [show (fun θ ↦ fourierPRC M a₀ a b θ * Real.cos ((m : ℝ) * θ)) =
      fun θ ↦ c * Real.cos (((m : ℤ) : ℝ) * θ) by funext θ; simp [c, hall θ 0],
      intervalIntegral.integral_const_mul, integral_cos_int_mul_of_ne_zero hm_ne, mul_zero]
  have hsin_zero :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), fourierPRC M a₀ a b θ * Real.sin ((m : ℝ) * θ)) = 0 := by
    rw [show (fun θ ↦ fourierPRC M a₀ a b θ * Real.sin ((m : ℝ) * θ)) =
      fun θ ↦ c * Real.sin (((m : ℤ) : ℝ) * θ) by funext θ; simp [c, hall θ 0],
      intervalIntegral.integral_const_mul, integral_sin_int_mul m, mul_zero]
  have hcos_eval :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), fourierPRC M a₀ a b θ * Real.cos ((m : ℝ) * θ)) =
        a m * Real.pi := by
    have hw0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ)) = 0 := by
      simpa only [Int.cast_natCast] using integral_cos_int_mul_of_ne_zero hm_ne
    rw [integral_fourierPRC_mul_expand M a₀ a b (by fun_prop), hw0, mul_zero, zero_add]
    have hterm : ∀ k ∈ Finset.Icc 1 M,
        a k * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) +
          b k * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) =
          if k = m then a k * Real.pi else 0 := fun k _ ↦ by
      rw [integral_cos_mul_cos hm1, integral_sin_mul_cos, mul_zero, add_zero]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ _]; simp only [hm, ↓reduceIte]
  have hsin_eval :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), fourierPRC M a₀ a b θ * Real.sin ((m : ℝ) * θ)) =
        b m * Real.pi := by
    have hw0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * θ)) = 0 := by
      simpa only [Int.cast_natCast] using integral_sin_int_mul m
    rw [integral_fourierPRC_mul_expand M a₀ a b (by fun_prop), hw0, mul_zero, zero_add]
    have hterm : ∀ k ∈ Finset.Icc 1 M,
        a k * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ)) +
          b k * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ)) =
          if k = m then b k * Real.pi else 0 := fun k _ ↦ by
      have hsc : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ)) = 0 := by
        simpa only [mul_comm] using integral_sin_mul_cos m k
      rw [hsc, integral_sin_mul_sin hm1, mul_zero, zero_add]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ _]; simp only [hm, ↓reduceIte]
  rcases hab with ha_ne | hb_ne
  · exact ha_ne ((mul_eq_zero.mp (hcos_eval.symm.trans hcos_zero)).resolve_right Real.pi_pos.ne')
  · exact hb_ne ((mul_eq_zero.mp (hsin_eval.symm.trans hsin_zero)).resolve_right Real.pi_pos.ne')

/-- Non-degenerate intended-domain benchmark witness verifying 2D directional isochron phase
reduction (`hasDerivAt_phase_of_directionalPerturbation`), strictly positive finite-time Lyapunov
exponent ($\Lambda = 1/4 > 0$), phase-trajectory existence on $[0, 2\pi]$, and global $O(\phi_0^2)$
variational error bounds for `sinPRC` and `sniperPRC` under non-zero cosine forcing. -/
theorem exists_phaseDynamics_benchmark :
    (∃ (x : ℝ → ℝ × ℝ) (F : ℝ × ℝ → ℝ × ℝ) (e_I : ℝ × ℝ) (Θ : ℝ × ℝ → ℝ),
      e_I ≠ 0 ∧ F (x 0) ≠ 0 ∧
        HasDerivAt x (F (x 0) + Real.cos 0 • e_I) 0 ∧
        DifferentiableAt ℝ Θ (x 0) ∧
        fderiv ℝ Θ (x 0) (F (x 0)) = 1 ∧
        fderiv ℝ Θ (x 0) e_I = sinPRC (Θ (x 0)) ∧
        HasDerivAt (fun s ↦ Θ (x s)) (phaseRHS 1 sinPRC Real.cos 0 (Θ (x 0))) 0) ∧
    finiteTimeLyapunovExp (2 * Real.pi) sinPRC (fun t ↦ t) Real.cos = 1 / 4 ∧
    0 < finiteTimeLyapunovExp (2 * Real.pi) sinPRC (fun t ↦ t) Real.cos ∧
    IsPhaseTrajectoryOn 1 sinPRC Real.cos
      (phaseTraj 1 sinPRC Real.cos (2 * Real.pi) 0) 0 (2 * Real.pi) ∧
    (∃ C ≥ 0, ∀ φ₀ : ℝ,
      |phaseTraj 1 sinPRC Real.cos (2 * Real.pi) φ₀ (2 * Real.pi) -
          phaseTraj 1 sinPRC Real.cos (2 * Real.pi) 0 (2 * Real.pi) -
          φ₀ * Real.exp (finiteTimeLyapunovExp (2 * Real.pi) sinPRC
            (phaseTraj 1 sinPRC Real.cos (2 * Real.pi) 0) Real.cos * (2 * Real.pi))| ≤
        C * φ₀ ^ 2) ∧
    (∃ C ≥ 0, ∀ φ₀ : ℝ,
      |phaseTraj 1 sniperPRC Real.cos (2 * Real.pi) φ₀ (2 * Real.pi) -
          phaseTraj 1 sniperPRC Real.cos (2 * Real.pi) 0 (2 * Real.pi) -
          φ₀ * Real.exp (finiteTimeLyapunovExp (2 * Real.pi) sniperPRC
            (phaseTraj 1 sniperPRC Real.cos (2 * Real.pi) 0) Real.cos * (2 * Real.pi))| ≤
        C * φ₀ ^ 2) := by
  have hred : ∃ (x : ℝ → ℝ × ℝ) (F : ℝ × ℝ → ℝ × ℝ) (e_I : ℝ × ℝ) (Θ : ℝ × ℝ → ℝ),
      e_I ≠ 0 ∧ F (x 0) ≠ 0 ∧
        HasDerivAt x (F (x 0) + Real.cos 0 • e_I) 0 ∧
        DifferentiableAt ℝ Θ (x 0) ∧
        fderiv ℝ Θ (x 0) (F (x 0)) = 1 ∧
        fderiv ℝ Θ (x 0) e_I = sinPRC (Θ (x 0)) ∧
        HasDerivAt (fun s ↦ Θ (x s)) (phaseRHS 1 sinPRC Real.cos 0 (Θ (x 0))) 0 := by
    let x : ℝ → ℝ × ℝ := fun s ↦ (Real.pi / 2 + s + (1 / 2) * Real.sin s, Real.exp (-s))
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (1, -p.2)
    let e_I : ℝ × ℝ := (sinPRC (Real.pi / 2), 0)
    let Θ : ℝ × ℝ → ℝ := Prod.fst
    have he_ne : e_I ≠ 0 := by
      intro h; have h1 := congrArg Prod.fst h
      simp [e_I, sinPRC_def] at h1
    have hF_ne : F (x 0) ≠ 0 := by
      intro h; have h1 := congrArg Prod.fst h
      simp [F] at h1
    have hx1 : HasDerivAt (fun s ↦ Real.pi / 2 + s + (1 / 2) * Real.sin s)
        (1 + (1 / 2) * Real.cos 0) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_add (Real.pi / 2)).fun_add
        ((Real.hasDerivAt_sin 0).const_mul (1 / 2 : ℝ))
    have hx2 : HasDerivAt (fun s ↦ Real.exp (-s)) (-1) 0 :=
      (hasDerivAt_neg (0 : ℝ)).exp.congr_deriv (by simp)
    have hx : HasDerivAt x (F (x 0) + Real.cos 0 • e_I) 0 :=
      (HasDerivAt.prodMk hx1 hx2).congr_deriv (by
        ext <;> simp [x, F, e_I, sinPRC_def])
    have hΘ_fd : HasFDerivAt Θ (ContinuousLinearMap.fst ℝ ℝ ℝ) (x 0) := hasFDerivAt_fst
    have hΘ : DifferentiableAt ℝ Θ (x 0) := hΘ_fd.differentiableAt
    have hω : fderiv ℝ Θ (x 0) (F (x 0)) = 1 := by rw [hΘ_fd.fderiv]; rfl
    have hZ : fderiv ℝ Θ (x 0) e_I = sinPRC (Θ (x 0)) := by
      rw [hΘ_fd.fderiv]; simp [Θ, x, e_I]
    exact ⟨x, F, e_I, Θ, he_ne, hF_ne, hx, hΘ, hω, hZ,
      hasDerivAt_phase_of_directionalPerturbation hx hΘ hω hZ⟩
  have hΛ : finiteTimeLyapunovExp (2 * Real.pi) sinPRC (fun t ↦ t) Real.cos = 1 / 4 := by
    rw [finiteTimeLyapunovExp_def, deriv_sinPRC]
    have hfun : (fun s ↦ (1 / 2 : ℝ) * Real.cos s * Real.cos s) =
        fun s ↦ (1 / 2 : ℝ) * (Real.cos (((1 : ℕ) : ℝ) * s) * Real.cos (((1 : ℕ) : ℝ) * s)) :=
      funext fun s ↦ by simp only [Nat.cast_one, one_mul]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos_mul_cos (k := 1) (m := 1) le_rfl]
    simp only [↓reduceIte]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp; ring
  have hΛ_pos : 0 < finiteTimeLyapunovExp (2 * Real.pi) sinPRC (fun t ↦ t) Real.cos := by
    rw [hΛ]; norm_num
  have htraj := isPhaseTrajectoryOn_phaseTraj (ω := 1) Real.two_pi_pos.le
    (contDiff_sinPRC.of_le le_top) periodic_sinPRC Real.continuous_cos.continuousOn 0
  have hsin_sq := exists_phaseTraj_sub_exp_lyapunov_le_sq (ω := 1) Real.two_pi_pos
    (contDiff_sinPRC.of_le le_top) periodic_sinPRC Real.continuous_cos.continuousOn 0
  have hsniper_sq := exists_phaseTraj_sub_exp_lyapunov_le_sq (ω := 1) Real.two_pi_pos
    (contDiff_sniperPRC.of_le le_top) periodic_sniperPRC Real.continuous_cos.continuousOn 0
  refine ⟨hred, hΛ, hΛ_pos, htraj, ?_, ?_⟩
  · simpa only [zero_add] using hsin_sq
  · simpa only [zero_add] using hsniper_sq

end Papers.arxiv_2509_19531
