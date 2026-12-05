module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisia Medvedeva, Alessio Franci, Fernando
   Castaños, "Formalizing Neuromorphic Control Systems: A General Proposal and A Rhythmic Case
   Study", arXiv:2506.10203 (v1), https://arxiv.org/abs/2506.10203. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10203.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Controlled Pendulum Fast Dynamics and Self-Sustained Oscillations

This module formalizes the controlled pendulum case study and its fast-timescale describing
function and harmonic balance analysis (Section 4.1) from Taisia Medvedeva, Alessio Franci, and
Fernando Castaños, *Formalizing Neuromorphic Control Systems: A General Proposal and A Rhythmic
Case Study* (`arXiv:2506.10203v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.10203».SatisfiesPendulumODE`: the nonlinear controlled pendulum differential
  equation $\ddot{y}(t) + 2\xi\omega_{\mathrm{n}}\dot{y}(t) + \omega_{\mathrm{n}}^2\sin(y(t)) =
  \lambda u(t)$.
* `Papers.«arxiv-2506.10203».pendulumTransferFunction` and
  `Papers.«arxiv-2506.10203».pendulumFreqResponse`: the linearized pendulum transfer function
  $P(s) = \lambda / (s^2 + 2\xi\omega_{\mathrm{n}}s + \omega_{\mathrm{n}}^2)$ and its frequency
  response $P(j\omega)$, together with `norm_pendulumFreqResponse` and
  `neg_arg_pendulumFreqResponse`.
* `Papers.«arxiv-2506.10203».pendulumTrigger`, `Papers.«arxiv-2506.10203».pendulumPolarity`, and
  `Papers.«arxiv-2506.10203».actuationEventSpec_pendulum`: the zero-crossing event trigger
  $g_{\mathrm{a}}(y, \dot{y}) = y$ and velocity-sign polarity law
  $\hat{\alpha}_{\mathrm{a}}(y, \dot{y}) = \mathrm{sgn}(\dot{y})$ satisfying the odd-symmetric
  actuation specification.
* `Papers.«arxiv-2506.10203».actuationEvents_pendulum_inter_period`,
  `Papers.«arxiv-2506.10203».actuationEvents_pendulum_inter_period_finite`,
  `Papers.«arxiv-2506.10203».actuationPolarity_pendulum_zero`, and
  `Papers.«arxiv-2506.10203».actuationPolarity_pendulum_half_period`: characterization of the two
  actuation events $\{0, \pi/\omega\}$ and their opposite polarities $+1, -1$ within one period
  $[0, 2\pi/\omega)$.
* `Papers.«arxiv-2506.10203».pendulumControl`,
  `Papers.«arxiv-2506.10203».pendulumPeriodControl`,
  `Papers.«arxiv-2506.10203».controlSignal_pendulum_eq_periodControl`,
  `Papers.«arxiv-2506.10203».fourierA1_pendulumControl`,
  `Papers.«arxiv-2506.10203».fourierB1_pendulumControl`, and
  `Papers.«arxiv-2506.10203».describingFunction_pendulumControl_eq`: bridge from the full
  actuation-event burst control signal `controlSignal` to the single-period waveform
  $u(t) = \Pi_{\beta,0}(t) - \Pi_{\beta,\pi/\omega}(t)$ on $[0, 2\pi/\omega)$ and exact evaluation
  of its first-harmonic Fourier coefficients $a_1 = \frac{2}{\pi}\sin(\omega\beta)$ and
  $b_1 = \frac{2}{\pi}(1 - \cos(\omega\beta))$.
* `Papers.«arxiv-2506.10203».pendulumDescribingAmp`,
  `Papers.«arxiv-2506.10203».pendulumDescribingPhase`,
  `Papers.«arxiv-2506.10203».norm_describingFunction_pendulumControl`, and
  `Papers.«arxiv-2506.10203».arg_describingFunction_pendulumControl`: closed-form describing
  function magnitude $|N_\beta(A, \omega)| = \frac{4}{A\pi}\sin(\omega\beta/2)$ and phase
  $\angle N_\beta(A, \omega) = (\pi - \omega\beta)/2$ directly linked to `Complex.norm` and
  `Complex.arg`.
* `Papers.«arxiv-2506.10203».SatisfiesPendulumHB`,
  `Papers.«arxiv-2506.10203».satisfiesHarmonicBalance_pendulum_iff`,
  `Papers.«arxiv-2506.10203».pendulum_harmonicBalance_existsUnique`, and
  `Papers.«arxiv-2506.10203».pendulum_harmonicBalance_complex_existsUnique`: equivalence between
  the complex harmonic balance equation for `pendulumControl` and `pendulumTransferFunction` and
  the magnitude-phase harmonic balance equations, together with existence and uniqueness of the
  predicted self-sustained oscillation pair $(A, \omega)$ for every $\xi > 0$ and $\beta > 0$.
* `Papers.«arxiv-2506.10203».hatOmega`, `Papers.«arxiv-2506.10203».hatA`, and
  `Papers.«arxiv-2506.10203».pendulum_benchmark_hatA_hatOmega`: the harmonic-balance frequency map
  $\hat{\omega}(\beta)$, amplitude map $\hat{A}(\beta)$, and benchmark instantiation.
* `Papers.«arxiv-2506.10203».pendulum_harmonicBalance_no_sol_of_damping_zero` and
  `Papers.«arxiv-2506.10203».pendulum_damping_zero_counterexample`: proof that at the undamped
  boundary $\xi = 0 \in [0, 1]$, no amplitude-frequency pair $(A, \omega)$ with $A > 0$ and
  $0 < \omega < \pi/\beta$ satisfies the harmonic balance equation.

## Source correspondence

* `eq:nonlinear` (`main.tex:436-440`):
  `SatisfiesPendulumODE`, `pendulumTransferFunction`, `pendulumFreqResponse`,
  `pendulumFreqResponse_eq`, `norm_pendulumFreqResponse`, `neg_arg_pendulumFreqResponse`
* Section 4.1 actuation events and Fourier coefficients
  (`main.tex:443-448`):
  `pendulumTrigger`, `pendulumPolarity`, `pendulumPolarity_mem_setSignum`,
  `actuationEventSpec_pendulum`, `actuationEvents_pendulum_inter_period`,
  `actuationEvents_pendulum_inter_period_finite`, `actuationPolarity_pendulum_zero`,
  `actuationPolarity_pendulum_half_period`, `pendulumPeriodControl`, `pendulumControl`,
  `controlSignal_pendulum_eq_periodControl`, `fourierA1_pendulumPeriodControl`,
  `fourierB1_pendulumPeriodControl`, `fourierA1_pendulumControl`, `fourierB1_pendulumControl`,
  `describingFunction_pendulumControl_eq`
* `eq:N`, `eq:N_amp`, `eq:N_ang` (`main.tex:449-457`):
  `pendulumA1`, `pendulumB1`, `pendulumDescribingAmp`, `pendulumDescribingPhase`,
  `pendulumDescribingAmp_eq_sqrt`, `norm_describingFunction_pendulumPeriodControl`,
  `norm_describingFunction_pendulumControl`, `pendulumDescribingPhase_eq_arctan`,
  `arg_describingFunction_pendulumControl`
* `prop:unique`, `eq:HB`, `eq:amp_of_beta` (`main.tex:459-478`):
  `pendulumPlantAmp`, `pendulumPlantPhaseLag`, `strictMonoOn_pendulumPlantPhaseLag`,
  `strictAnti_pendulumDescribingPhase`, `SatisfiesPendulumHB`,
  `satisfiesHarmonicBalance_pendulum_iff`, `pendulum_harmonicBalance_existsUnique`,
  `pendulum_harmonicBalance_complex_existsUnique`, `hatOmega`, `hatA`, `hatA_eq`,
  `satisfiesPendulumHB_hatA_hatOmega`, `eq_hatA_hatOmega_of_satisfiesPendulumHB`,
  `pendulum_benchmark_hatA_hatOmega`, `pendulum_harmonicBalance_no_sol_of_damping_zero`,
  `pendulum_damping_zero_counterexample`
-/

public section

namespace Papers.arxiv_2506_10203

open Set Filter Topology MeasureTheory

/-! ### Controlled pendulum ODE and linearized transfer function -/

/-- A trajectory $y : \mathbb{R} \to \mathbb{R}$ with first derivative $\dot{y}$ and second
derivative $\ddot{y}$ satisfies the nonlinear controlled pendulum differential equation
$\ddot{y}(t) + 2\xi\omega_{\mathrm{n}}\dot{y}(t) + \omega_{\mathrm{n}}^2\sin(y(t)) = \lambda u(t)$
driven by control input $u : \mathbb{R} \to \mathbb{R}$. -/
def SatisfiesPendulumODE (ξ ω_n lam : ℝ) (y dy ddy u : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt y (dy t) t) ∧
    (∀ t, HasDerivAt dy (ddy t) t) ∧
    (∀ t, ddy t + 2 * ξ * ω_n * dy t + ω_n ^ 2 * Real.sin (y t) = lam * u t)

@[simp]
lemma satisfiesPendulumODE_iff (ξ ω_n lam : ℝ) (y dy ddy u : ℝ → ℝ) :
    SatisfiesPendulumODE ξ ω_n lam y dy ddy u ↔
      (∀ t, HasDerivAt y (dy t) t) ∧
        (∀ t, HasDerivAt dy (ddy t) t) ∧
        (∀ t, ddy t + 2 * ξ * ω_n * dy t + ω_n ^ 2 * Real.sin (y t) = lam * u t) := by
  rfl

/-- The transfer function
$P(s) = \lambda / (s^2 + 2\xi\omega_{\mathrm{n}}s + \omega_{\mathrm{n}}^2)$
of the linearization of the controlled pendulum around $y = 0$. -/
noncomputable def pendulumTransferFunction (ξ ω_n lam : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) / (s ^ 2 + 2 * (ξ : ℂ) * (ω_n : ℂ) * s + (ω_n : ℂ) ^ 2)

@[simp]
lemma pendulumTransferFunction_apply (ξ ω_n lam : ℝ) (s : ℂ) :
    pendulumTransferFunction ξ ω_n lam s =
      (lam : ℂ) / (s ^ 2 + 2 * (ξ : ℂ) * (ω_n : ℂ) * s + (ω_n : ℂ) ^ 2) := by
  rfl

/-- The frequency response $P(j\omega)$ of the linearized pendulum evaluated at $s = j\omega$. -/
noncomputable def pendulumFreqResponse (ξ ω_n lam ω : ℝ) : ℂ :=
  pendulumTransferFunction ξ ω_n lam (Complex.I * (ω : ℂ))

@[simp]
lemma pendulumFreqResponse_apply (ξ ω_n lam ω : ℝ) :
    pendulumFreqResponse ξ ω_n lam ω =
      pendulumTransferFunction ξ ω_n lam (Complex.I * (ω : ℂ)) := by
  rfl

/-- Explicit real-imaginary denominator decomposition of the linearized pendulum frequency response:
$P(j\omega) = \lambda / ((\omega_{\mathrm{n}}^2 - \omega^2) + j(2\xi\omega_{\mathrm{n}}\omega))$. -/
theorem pendulumFreqResponse_eq (ξ ω_n lam ω : ℝ) :
    pendulumFreqResponse ξ ω_n lam ω =
      (lam : ℂ) /
        (((ω_n ^ 2 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * ξ * ω_n * ω : ℝ) : ℂ)) := by
  unfold pendulumFreqResponse pendulumTransferFunction
  congr 1
  push_cast
  have hI : (Complex.I * (ω : ℂ)) ^ 2 = -((ω : ℂ) ^ 2) := by
    rw [mul_pow, Complex.I_sq, neg_one_mul]
  rw [hI]
  ring

/-! ### Pendulum actuation trigger and polarity choice -/

/-- The zero-crossing actuation trigger function $g_{\mathrm{a}}(y, \dot{y}) = y$ for the controlled
pendulum. -/
def pendulumTrigger (y _dy : ℝ) : ℝ :=
  y

@[simp]
lemma pendulumTrigger_apply (y dy : ℝ) : pendulumTrigger y dy = y := by
  rfl

/-- The single-valued velocity-sign actuation polarity selection
$\hat{\alpha}_{\mathrm{a}}(y, \dot{y}) = \mathrm{sgn}(\dot{y}) \in \mathrm{Sgn}(\dot{y})$, taking
$+1$ for $\dot{y} > 0$, $-1$ for $\dot{y} < 0$, and $0$ for $\dot{y} = 0$. -/
noncomputable def pendulumPolarity (_y dy : ℝ) : ℝ :=
  if 0 < dy then 1 else if dy < 0 then -1 else 0

lemma pendulumPolarity_def (y dy : ℝ) :
    pendulumPolarity y dy = if 0 < dy then 1 else if dy < 0 then -1 else 0 := by
  rfl

@[simp]
lemma pendulumPolarity_of_pos (y : ℝ) {dy : ℝ} (h : 0 < dy) :
    pendulumPolarity y dy = 1 := by
  simp [pendulumPolarity, h]

@[simp]
lemma pendulumPolarity_of_neg (y : ℝ) {dy : ℝ} (h : dy < 0) :
    pendulumPolarity y dy = -1 := by
  have h1 : ¬(0 < dy) := not_lt.mpr (le_of_lt h)
  simp [pendulumPolarity, h1, h]

@[simp]
lemma pendulumPolarity_zero (y : ℝ) : pendulumPolarity y 0 = 0 := by
  simp [pendulumPolarity]

/-- For every state $(y, \dot{y})$, the pendulum actuation polarity selection
$\hat{\alpha}_{\mathrm{a}}(y, \dot{y})$ belongs to the multivalued signum set
$\mathrm{Sgn}(\dot{y})$. -/
theorem pendulumPolarity_mem_setSignum (y dy : ℝ) :
    pendulumPolarity y dy ∈ setSignum dy := by
  rcases lt_trichotomy dy 0 with h | rfl | h
  · rw [pendulumPolarity_of_neg y h, setSignum_of_lt_zero h]
    exact mem_singleton (-1)
  · rw [pendulumPolarity_zero y, setSignum_zero]
    exact ⟨by norm_num, by norm_num⟩
  · rw [pendulumPolarity_of_pos y h, setSignum_of_gt_zero h]
    exact mem_singleton 1

/-- The pendulum trigger $g_{\mathrm{a}}(y, \dot{y}) = y$ and polarity law
$\hat{\alpha}_{\mathrm{a}}(y, \dot{y}) = \mathrm{sgn}(\dot{y})$ satisfy the odd-symmetric actuation
event specification (Assumption 1). -/
theorem actuationEventSpec_pendulum :
    ActuationEventSpec pendulumTrigger pendulumPolarity := by
  refine ⟨?_, ?_, ?_⟩
  · intro y dy
    simp only [pendulumTrigger_apply, neg_eq_zero]
  · intro A ω hA hω
    have hω_ne : ω ≠ 0 := ne_of_gt hω
    have hA_ne : A ≠ 0 := ne_of_gt hA
    refine (Set.countable_range (fun k : ℤ ↦ (k : ℝ) * Real.pi / ω)).mono ?_
    intro τ hτ
    simp only [mem_ofPred_eq, pendulumTrigger_apply, sinusoid_apply, mul_eq_zero,
      hA_ne, false_or, Real.sin_eq_zero_iff] at hτ
    rcases hτ with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    dsimp
    rw [hk, mul_div_cancel_left₀ τ hω_ne]
  · intro y dy
    rcases lt_trichotomy dy 0 with h | rfl | h
    · rw [pendulumPolarity_of_pos (-y) (neg_pos.mpr h), pendulumPolarity_of_neg y h, neg_neg]
    · simp
    · rw [pendulumPolarity_of_neg (-y) (neg_lt_zero.mpr h), pendulumPolarity_of_pos y h]

/-- For a sinusoidal output $y(t) = A\sin(\omega t)$ with $A, \omega > 0$, the actuation events of
the pendulum trigger $g_{\mathrm{a}}(y, \dot{y}) = y$ in the fundamental period $[0, 2\pi/\omega)$
are exactly $\{0, \pi/\omega\}$. -/
theorem actuationEvents_pendulum_inter_period {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    actuationEvents pendulumTrigger (sinusoid A ω) (sinusoidDeriv A ω) ∩
        Set.Ico 0 (2 * Real.pi / ω) =
      {0, Real.pi / ω} := by
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hpi : 0 < Real.pi := Real.pi_pos
  ext τ
  simp only [mem_inter_iff, mem_actuationEvents_iff, pendulumTrigger_apply, sinusoid_apply,
    mul_eq_zero, hA_ne, false_or, mem_Ico, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hsin, h0, hlt⟩
    rw [Real.sin_eq_zero_iff] at hsin
    rcases hsin with ⟨k, hk⟩
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) :=
      nonneg_of_mul_nonneg_left (hk ▸ mul_nonneg (le_of_lt hω) h0) hpi
    have hk_lt_two : (k : ℝ) < 2 := by
      have hmul : (k : ℝ) * Real.pi < 2 * Real.pi := by
        rw [hk]
        calc
          ω * τ < ω * (2 * Real.pi / ω) := mul_lt_mul_of_pos_left hlt hω
          _ = 2 * Real.pi := mul_div_cancel₀ (2 * Real.pi) hω_ne
      exact lt_of_mul_lt_mul_right hmul (le_of_lt hpi)
    have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hk_nonneg
    have hk2 : k < (2 : ℤ) := by exact_mod_cast hk_lt_two
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · left
      simp only [Int.cast_zero, zero_mul] at hk
      exact (mul_eq_zero.mp hk.symm).resolve_left hω_ne
    · right
      simp only [Int.cast_one, one_mul] at hk
      rw [hk, mul_div_cancel_left₀ τ hω_ne]
  · rintro (rfl | rfl)
    · refine ⟨by simp, le_refl 0, by positivity⟩
    · refine ⟨?_, by positivity, div_lt_div_of_pos_right (by linarith) hω⟩
      rw [mul_div_cancel₀ Real.pi hω_ne, Real.sin_pi]

/-- For a sinusoidal output $y(t) = A\sin(\omega t)$ with $A, \omega > 0$, the actuation events of
the pendulum trigger in the fundamental period $[0, 2\pi/\omega)$ form a finite set. -/
theorem actuationEvents_pendulum_inter_period_finite {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    (actuationEvents pendulumTrigger (sinusoid A ω) (sinusoidDeriv A ω) ∩
      Set.Ico 0 (2 * Real.pi / ω)).Finite := by
  rw [actuationEvents_pendulum_inter_period hA hω]
  exact (Set.finite_singleton _).insert _

/-- At the actuation event $\tau = 0$, the sinusoidal velocity $\dot{y}(0) = A\omega > 0$ gives
positive actuation polarity $\alpha_{\mathrm{a}}(0) = +1$. -/
theorem actuationPolarity_pendulum_zero {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    actuationPolarity pendulumPolarity (sinusoid A ω) (sinusoidDeriv A ω) 0 = 1 := by
  simp only [actuationPolarity_apply, sinusoidDeriv_apply, mul_zero, Real.cos_zero, mul_one]
  exact pendulumPolarity_of_pos (sinusoid A ω 0) (mul_pos hA hω)

/-- At the half-period actuation event $\tau = \pi/\omega$, the sinusoidal velocity
$\dot{y}(\pi/\omega) = -A\omega < 0$ gives negative actuation polarity
$\alpha_{\mathrm{a}}(\pi/\omega) = -1$. -/
theorem actuationPolarity_pendulum_half_period {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    actuationPolarity pendulumPolarity (sinusoid A ω) (sinusoidDeriv A ω) (Real.pi / ω) = -1 := by
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  simp only [actuationPolarity_apply, sinusoidDeriv_apply, mul_div_cancel₀ Real.pi hω_ne,
    Real.cos_pi, mul_neg_one]
  exact pendulumPolarity_of_neg (sinusoid A ω (Real.pi / ω)) (neg_lt_zero.mpr (mul_pos hA hω))

/-! ### Full pendulum burst control signal and first-harmonic Fourier integrals -/

/-- The single-period neuromorphic control waveform
$u(t) = \Pi_{\beta,0}(t) - \Pi_{\beta,\pi/\omega}(t)$ generated during $[0, 2\pi/\omega)$ when
$\beta < \pi/\omega$. -/
noncomputable def pendulumPeriodControl (ω β t : ℝ) : ℝ :=
  burstPulse β 0 t - burstPulse β (Real.pi / ω) t

@[simp]
lemma pendulumPeriodControl_apply (ω β t : ℝ) :
    pendulumPeriodControl ω β t = burstPulse β 0 t - burstPulse β (Real.pi / ω) t := by
  rfl

/-- The full neuromorphic burst control signal $u(t) = \sum_{\tau \in \mathcal{A}}
\alpha_{\mathrm{a}}(\tau)\Pi_{\beta,\tau}(t)$ generated by the pendulum actuation events
$\mathcal{A}$ and constant burst width $\beta$ along the sinusoidal output $y(t) = A\sin(\omega t)$.
-/
noncomputable def pendulumControl (A ω β : ℝ) : ℝ → ℝ :=
  controlSignal
    (actuationEvents pendulumTrigger (sinusoid A ω) (sinusoidDeriv A ω))
    (actuationPolarity pendulumPolarity (sinusoid A ω) (sinusoidDeriv A ω))
    (fun _ ↦ β)

lemma pendulumControl_def (A ω β : ℝ) :
    pendulumControl A ω β =
      controlSignal
        (actuationEvents pendulumTrigger (sinusoid A ω) (sinusoidDeriv A ω))
        (actuationPolarity pendulumPolarity (sinusoid A ω) (sinusoidDeriv A ω))
        (fun _ ↦ β) := by
  rfl

/-- For $A > 0$, $\omega > 0$, and $\beta < \pi/\omega$, the full neuromorphic burst control signal
`pendulumControl A ω β` agrees pointwise with the single-period control waveform
$u(t) = \Pi_{\beta,0}(t) - \Pi_{\beta,\pi/\omega}(t)$ for every $t \in [0, 2\pi/\omega)$. -/
theorem controlSignal_pendulum_eq_periodControl {A ω β t : ℝ} (hA : 0 < A) (hω : 0 < ω)
    (hβ_lt : β < Real.pi / ω) (ht : t ∈ Set.Ico 0 (2 * Real.pi / ω)) :
    pendulumControl A ω β t = pendulumPeriodControl ω β t := by
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hpi_div_pos : 0 < Real.pi / ω := div_pos Real.pi_pos hω
  set S : Set ℝ := actuationEvents pendulumTrigger (sinusoid A ω) (sinusoidDeriv A ω)
  set α : ℝ → ℝ := actuationPolarity pendulumPolarity (sinusoid A ω) (sinusoidDeriv A ω)
  have h0S : (0 : ℝ) ∈ S := by simp [S, mem_actuationEvents_iff]
  have h1S : Real.pi / ω ∈ S := by
    simp [S, mem_actuationEvents_iff, mul_div_cancel₀ Real.pi hω_ne]
  let e₀ : S := ⟨0, h0S⟩
  let e₁ : S := ⟨Real.pi / ω, h1S⟩
  have he_ne : e₀ ≠ e₁ := fun h ↦ by
    have hval : (0 : ℝ) = Real.pi / ω := congrArg Subtype.val h
    linarith
  classical
  have hsupp : ∀ τ : S, τ ∉ ({e₀, e₁} : Finset S) → α τ * burstPulse β τ t = 0 := by
    intro τ hτ_not
    have hτ_ne0 : (τ : ℝ) ≠ 0 := fun h0 ↦
      hτ_not (Finset.mem_insert.mpr (Or.inl (Subtype.ext h0)))
    have hτ_ne1 : (τ : ℝ) ≠ Real.pi / ω := fun h1 ↦
      hτ_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h1))))
    have hmem : (τ : ℝ) ∈ S := τ.2
    simp only [S, mem_actuationEvents_iff, pendulumTrigger_apply, sinusoid_apply, mul_eq_zero,
      hA_ne, false_or, Real.sin_eq_zero_iff] at hmem
    rcases hmem with ⟨k, hk⟩
    have hτ_eq : (τ : ℝ) = (k : ℝ) * (Real.pi / ω) := by
      rw [← mul_div_assoc, hk, mul_div_cancel_left₀ (τ : ℝ) hω_ne]
    have hk_ne0 : k ≠ 0 := by rintro rfl; exact hτ_ne0 (by simp [hτ_eq])
    have hk_ne1 : k ≠ 1 := by rintro rfl; exact hτ_ne1 (by simp [hτ_eq])
    have hnot_mem : ¬((τ : ℝ) ≤ t ∧ t ≤ (τ : ℝ) + β) := by
      have hk_cases : k ≤ -1 ∨ 2 ≤ k := by omega
      rcases hk_cases with hle | hge
      · have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hle
        have hτ_le : (τ : ℝ) ≤ -(Real.pi / ω) := by rw [hτ_eq]; nlinarith
        rintro ⟨_, ht_le⟩
        linarith [ht.1]
      · have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
        have hτ_ge : 2 * Real.pi / ω ≤ (τ : ℝ) := by
          rw [hτ_eq, show 2 * Real.pi / ω = 2 * (Real.pi / ω) by ring]
          exact mul_le_mul_of_nonneg_right hkr (le_of_lt hpi_div_pos)
        rintro ⟨hτ_le, _⟩
        linarith [ht.2]
    rw [burstPulse_of_not_mem hnot_mem, mul_zero]
  rw [pendulumControl_def, controlSignal_def]
  change (∑' τ : S, α τ * burstPulse β τ t) = pendulumPeriodControl ω β t
  rw [tsum_eq_sum hsupp, Finset.sum_pair he_ne]
  dsimp only [e₀, e₁, α]
  rw [actuationPolarity_pendulum_zero hA hω, actuationPolarity_pendulum_half_period hA hω,
    pendulumPeriodControl_apply]
  ring

private lemma ae_uIoc_of_eqOn_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Ioo a b)) :
    (∀ᵐ x ∂volume, x ∈ Set.uIoc a b → f x = g x) ∧
      f =ᵐ[volume.restrict (Set.uIoc a b)] g := by
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → f x = g x := by
    rw [Set.uIoc_of_le hab]
    have hsub : {x : ℝ | ¬(x ∈ Set.Ioc a b → f x = g x)} ⊆ {b} := by
      intro x hx
      simp only [mem_ofPred_eq, not_imp] at hx
      rcases hx with ⟨⟨hax, hxb⟩, hne⟩
      rw [mem_singleton_iff]
      by_contra hxb_ne
      exact hne (hfg ⟨hax, lt_of_le_of_ne hxb hxb_ne⟩)
    exact measure_mono_null hsub (measure_singleton b)
  exact ⟨hae, (ae_restrict_iff' measurableSet_uIoc).mpr hae⟩

private lemma integral_burstPulse_mul_zero_of_lt {β τ a b : ℝ} (hab : a ≤ b)
    (hdisj : ∀ t ∈ Set.Ioo a b, ¬(τ ≤ t ∧ t ≤ τ + β)) (f : ℝ → ℝ) :
    IntervalIntegrable (fun t ↦ burstPulse β τ t * f t) volume a b ∧
      (∫ t in a..b, burstPulse β τ t * f t) = 0 := by
  have hae :=
    ae_uIoc_of_eqOn_Ioo (f := fun _ : ℝ ↦ (0 : ℝ))
      (g := fun t ↦ burstPulse β τ t * f t) hab
      (fun t ht ↦ by simp [burstPulse_of_not_mem (hdisj t ht)])
  refine ⟨IntervalIntegrable.congr_ae intervalIntegrable_const hae.2, ?_⟩
  rw [← intervalIntegral.integral_congr_ae hae.1, intervalIntegral.integral_zero]

private lemma integral_burstPulse_mul_on_pulse {β τ : ℝ} (hβ : 0 ≤ β) {f : ℝ → ℝ}
    (hf : Continuous f) :
    IntervalIntegrable (fun t ↦ burstPulse β τ t * f t) volume τ (τ + β) ∧
      (∫ t in τ..(τ + β), burstPulse β τ t * f t) = ∫ t in τ..(τ + β), f t := by
  have hae :=
    ae_uIoc_of_eqOn_Ioo (a := τ) (b := τ + β)
      (f := f) (g := fun t ↦ burstPulse β τ t * f t) (by linarith)
      (fun t ht ↦ by simp [burstPulse_of_mem ⟨le_of_lt ht.1, le_of_lt ht.2⟩])
  refine ⟨IntervalIntegrable.congr_ae (hf.intervalIntegrable τ (τ + β)) hae.2, ?_⟩
  exact (intervalIntegral.integral_congr_ae hae.1).symm

private lemma integral_burstPulse_mul {β τ T : ℝ} (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (hT : τ + β ≤ T)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun t ↦ burstPulse β τ t * f t) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, burstPulse β τ t * f t) = ∫ t in τ..(τ + β), f t := by
  have h1 := integral_burstPulse_mul_zero_of_lt (β := β) (τ := τ) hτ
    (fun t ht ⟨hτt, _⟩ ↦ not_lt_of_ge hτt ht.2) f
  have h2 := integral_burstPulse_mul_on_pulse (τ := τ) hβ hf
  have h3 := integral_burstPulse_mul_zero_of_lt (β := β) (τ := τ) hT
    (fun t ht ⟨_, htβ⟩ ↦ not_lt_of_ge htβ ht.1) f
  have hint12 : IntervalIntegrable (fun t ↦ burstPulse β τ t * f t) volume 0 (τ + β) :=
    h1.1.trans h2.1
  refine ⟨hint12.trans h3.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint12 h3.1,
    ← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1,
    h1.2, h2.2, h3.2, zero_add, add_zero]

private lemma integral_cos_mul_freq {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.cos (ω * t)) = (Real.sin (ω * b) - Real.sin (ω * a)) / ω := by
  have hderiv :
      ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s) / ω) (Real.cos (ω * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h2 := h1.sin.div_const ω
    rwa [mul_div_cancel_right₀ _ hω] at h2
  have hint : IntervalIntegrable (fun t ↦ Real.cos (ω * t)) volume a b :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma integral_sin_mul_freq {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.sin (ω * t)) = (Real.cos (ω * a) - Real.cos (ω * b)) / ω := by
  have hderiv :
      ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ ↦ -Real.cos (ω * s) / ω) (Real.sin (ω * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    convert h1.cos.neg.div_const ω using 1
    field_simp [hω]
  have hint : IntervalIntegrable (fun t ↦ Real.sin (ω * t)) volume a b :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- For $\omega > 0$ and $0 < \beta < \pi/\omega$, the first cosine Fourier coefficient of the
single-period pendulum control signal $u(t) = \Pi_{\beta,0}(t) - \Pi_{\beta,\pi/\omega}(t)$ is
$a_1 = \frac{2}{\pi}\sin(\omega\beta)$. -/
theorem fourierA1_pendulumPeriodControl {ω β : ℝ} (hω : 0 < ω) (hβ_pos : 0 < β)
    (hβ_lt : β < Real.pi / ω) :
    fourierA1 ω (pendulumPeriodControl ω β) = (2 / Real.pi) * Real.sin (ω * β) := by
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hpi_div_pos : 0 < Real.pi / ω := div_pos Real.pi_pos hω
  have h2pi : 2 * Real.pi / ω = Real.pi / ω + Real.pi / ω := by ring
  have hcont : Continuous (fun t : ℝ ↦ Real.cos (ω * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hI1 := integral_burstPulse_mul (T := 2 * Real.pi / ω)
    (le_refl 0) (le_of_lt hβ_pos) (by linarith) hcont
  have hI2 := integral_burstPulse_mul (T := 2 * Real.pi / ω)
    (le_of_lt hpi_div_pos) (le_of_lt hβ_pos) (by linarith) hcont
  rw [fourierA1_def]
  simp_rw [pendulumPeriodControl_apply, sub_mul]
  rw [intervalIntegral.integral_sub hI1.1 hI2.1, hI1.2, hI2.2, zero_add,
    integral_cos_mul_freq hω_ne 0 β, integral_cos_mul_freq hω_ne (Real.pi / ω) (Real.pi / ω + β)]
  have harg1 : ω * (Real.pi / ω) = Real.pi := mul_div_cancel₀ Real.pi hω_ne
  have harg2 : ω * (Real.pi / ω + β) = ω * β + Real.pi := by rw [mul_add, harg1, add_comm]
  rw [mul_zero, Real.sin_zero, harg1, Real.sin_pi, harg2, Real.sin_add_pi]
  field_simp [hω_ne, hpi_ne]
  ring

/-- For $\omega > 0$ and $0 < \beta < \pi/\omega$, the first sine Fourier coefficient of the
single-period pendulum control signal $u(t) = \Pi_{\beta,0}(t) - \Pi_{\beta,\pi/\omega}(t)$ is
$b_1 = \frac{2}{\pi}(1 - \cos(\omega\beta))$. -/
theorem fourierB1_pendulumPeriodControl {ω β : ℝ} (hω : 0 < ω) (hβ_pos : 0 < β)
    (hβ_lt : β < Real.pi / ω) :
    fourierB1 ω (pendulumPeriodControl ω β) = (2 / Real.pi) * (1 - Real.cos (ω * β)) := by
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hpi_div_pos : 0 < Real.pi / ω := div_pos Real.pi_pos hω
  have h2pi : 2 * Real.pi / ω = Real.pi / ω + Real.pi / ω := by ring
  have hcont : Continuous (fun t : ℝ ↦ Real.sin (ω * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hI1 := integral_burstPulse_mul (T := 2 * Real.pi / ω)
    (le_refl 0) (le_of_lt hβ_pos) (by linarith) hcont
  have hI2 := integral_burstPulse_mul (T := 2 * Real.pi / ω)
    (le_of_lt hpi_div_pos) (le_of_lt hβ_pos) (by linarith) hcont
  rw [fourierB1_def]
  simp_rw [pendulumPeriodControl_apply, sub_mul]
  rw [intervalIntegral.integral_sub hI1.1 hI2.1, hI1.2, hI2.2, zero_add,
    integral_sin_mul_freq hω_ne 0 β, integral_sin_mul_freq hω_ne (Real.pi / ω) (Real.pi / ω + β)]
  have harg1 : ω * (Real.pi / ω) = Real.pi := mul_div_cancel₀ Real.pi hω_ne
  have harg2 : ω * (Real.pi / ω + β) = ω * β + Real.pi := by rw [mul_add, harg1, add_comm]
  rw [mul_zero, Real.cos_zero, harg1, Real.cos_pi, harg2, Real.cos_add_pi]
  field_simp [hω_ne, hpi_ne]
  ring

private lemma fourierA1_pendulumControl_eq {A ω β : ℝ} (hA : 0 < A) (hω : 0 < ω)
    (hβ_lt : β < Real.pi / ω) :
    fourierA1 ω (pendulumControl A ω β) = fourierA1 ω (pendulumPeriodControl ω β) := by
  have hae := ae_uIoc_of_eqOn_Ioo (a := 0) (b := 2 * Real.pi / ω)
    (f := fun t ↦ pendulumControl A ω β t * Real.cos (ω * t))
    (g := fun t ↦ pendulumPeriodControl ω β t * Real.cos (ω * t)) (by positivity)
    (fun t ht ↦ by
      dsimp only
      rw [controlSignal_pendulum_eq_periodControl hA hω hβ_lt ⟨le_of_lt ht.1, ht.2⟩])
  rw [fourierA1_def, fourierA1_def, intervalIntegral.integral_congr_ae hae.1]

private lemma fourierB1_pendulumControl_eq {A ω β : ℝ} (hA : 0 < A) (hω : 0 < ω)
    (hβ_lt : β < Real.pi / ω) :
    fourierB1 ω (pendulumControl A ω β) = fourierB1 ω (pendulumPeriodControl ω β) := by
  have hae := ae_uIoc_of_eqOn_Ioo (a := 0) (b := 2 * Real.pi / ω)
    (f := fun t ↦ pendulumControl A ω β t * Real.sin (ω * t))
    (g := fun t ↦ pendulumPeriodControl ω β t * Real.sin (ω * t)) (by positivity)
    (fun t ht ↦ by
      dsimp only
      rw [controlSignal_pendulum_eq_periodControl hA hω hβ_lt ⟨le_of_lt ht.1, ht.2⟩])
  rw [fourierB1_def, fourierB1_def, intervalIntegral.integral_congr_ae hae.1]

/-- For $A > 0$, $\omega > 0$, and $0 < \beta < \pi/\omega$, the first cosine Fourier coefficient of
the full neuromorphic burst control signal `pendulumControl A ω β` is
$a_1 = \frac{2}{\pi}\sin(\omega\beta)$. -/
theorem fourierA1_pendulumControl {A ω β : ℝ} (hA : 0 < A) (hω : 0 < ω) (hβ_pos : 0 < β)
    (hβ_lt : β < Real.pi / ω) :
    fourierA1 ω (pendulumControl A ω β) = (2 / Real.pi) * Real.sin (ω * β) := by
  rw [fourierA1_pendulumControl_eq hA hω hβ_lt]
  exact fourierA1_pendulumPeriodControl hω hβ_pos hβ_lt

/-- For $A > 0$, $\omega > 0$, and $0 < \beta < \pi/\omega$, the first sine Fourier coefficient of
the full neuromorphic burst control signal `pendulumControl A ω β` is
$b_1 = \frac{2}{\pi}(1 - \cos(\omega\beta))$. -/
theorem fourierB1_pendulumControl {A ω β : ℝ} (hA : 0 < A) (hω : 0 < ω) (hβ_pos : 0 < β)
    (hβ_lt : β < Real.pi / ω) :
    fourierB1 ω (pendulumControl A ω β) = (2 / Real.pi) * (1 - Real.cos (ω * β)) := by
  rw [fourierB1_pendulumControl_eq hA hω hβ_lt]
  exact fourierB1_pendulumPeriodControl hω hβ_pos hβ_lt

/-- For $A > 0$, $\omega > 0$, and $\beta < \pi/\omega$, the describing function of the full
neuromorphic burst control signal `pendulumControl A ω β` coincides with the describing function
of the single-period waveform `pendulumPeriodControl ω β`. -/
theorem describingFunction_pendulumControl_eq {A ω β : ℝ} (hA : 0 < A) (hω : 0 < ω)
    (hβ_lt : β < Real.pi / ω) :
    describingFunction A ω (pendulumControl A ω β) =
      describingFunction A ω (pendulumPeriodControl ω β) := by
  rw [describingFunction_apply, describingFunction_apply,
    fourierA1_pendulumControl_eq hA hω hβ_lt, fourierB1_pendulumControl_eq hA hω hβ_lt]

/-! ### Closed-form describing function magnitude and phase -/

/-- Closed-form first cosine harmonic coefficient
$a_1(\omega, \beta) = \frac{2}{\pi}\sin(\omega\beta)$ of the pendulum burst controller. -/
noncomputable def pendulumA1 (ω β : ℝ) : ℝ :=
  (2 / Real.pi) * Real.sin (ω * β)

/-- Closed-form first sine harmonic coefficient
$b_1(\omega, \beta) = \frac{2}{\pi}(1 - \cos(\omega\beta))$ of the pendulum burst controller. -/
noncomputable def pendulumB1 (ω β : ℝ) : ℝ :=
  (2 / Real.pi) * (1 - Real.cos (ω * β))

/-- Closed-form describing function magnitude
$|N_\beta(A, \omega)| = \frac{4}{A\pi}\sin\left(\frac{\omega\beta}{2}\right)$ of the pendulum burst
controller. -/
noncomputable def pendulumDescribingAmp (β A ω : ℝ) : ℝ :=
  (4 / (A * Real.pi)) * Real.sin (ω * β / 2)

/-- Closed-form describing function phase
$\angle N_\beta(A, \omega) = \frac{\pi - \omega\beta}{2}$ of the pendulum burst controller. -/
noncomputable def pendulumDescribingPhase (β ω : ℝ) : ℝ :=
  (Real.pi - ω * β) / 2

@[simp]
lemma pendulumA1_apply (ω β : ℝ) : pendulumA1 ω β = (2 / Real.pi) * Real.sin (ω * β) := by
  rfl

@[simp]
lemma pendulumB1_apply (ω β : ℝ) : pendulumB1 ω β = (2 / Real.pi) * (1 - Real.cos (ω * β)) := by
  rfl

@[simp]
lemma pendulumDescribingAmp_apply (β A ω : ℝ) :
    pendulumDescribingAmp β A ω = (4 / (A * Real.pi)) * Real.sin (ω * β / 2) := by
  rfl

@[simp]
lemma pendulumDescribingPhase_apply (β ω : ℝ) :
    pendulumDescribingPhase β ω = (Real.pi - ω * β) / 2 := by
  rfl

private lemma pendulumA1_eq_half_angle (ω β : ℝ) :
    pendulumA1 ω β = (4 / Real.pi) * Real.sin (ω * β / 2) * Real.cos (ω * β / 2) := by
  unfold pendulumA1
  have hsin : Real.sin (ω * β) = 2 * Real.sin (ω * β / 2) * Real.cos (ω * β / 2) :=
    (congrArg Real.sin (by ring : ω * β = 2 * (ω * β / 2))).trans (Real.sin_two_mul (ω * β / 2))
  rw [hsin]
  ring

private lemma pendulumB1_eq_half_angle (ω β : ℝ) :
    pendulumB1 ω β = (4 / Real.pi) * Real.sin (ω * β / 2) ^ 2 := by
  unfold pendulumB1
  have hcos : 1 - Real.cos (ω * β) = 2 * Real.sin (ω * β / 2) ^ 2 := by
    rw [congrArg Real.cos (by ring : ω * β = 2 * (ω * β / 2)), Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (ω * β / 2)]
  rw [hcos]
  ring

private lemma describingFunction_pendulumControl_polar {β A ω : ℝ} (hA : 0 < A) (hω : 0 < ω)
    (hβ_pos : 0 < β) (hβ_lt : β < Real.pi / ω) :
    describingFunction A ω (pendulumControl A ω β) =
      (pendulumDescribingAmp β A ω : ℂ) *
        (Complex.cos (pendulumDescribingPhase β ω : ℂ) +
          Complex.sin (pendulumDescribingPhase β ω : ℂ) * Complex.I) := by
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  set ϕ := pendulumDescribingPhase β ω
  have hϕ_eq : ϕ = Real.pi / 2 - ω * β / 2 := by
    change (Real.pi - ω * β) / 2 = Real.pi / 2 - ω * β / 2; ring
  have hre : pendulumB1 ω β / A = pendulumDescribingAmp β A ω * Real.cos ϕ := by
    rw [pendulumB1_eq_half_angle, hϕ_eq, Real.cos_pi_div_two_sub, pendulumDescribingAmp_apply]
    field_simp [hA_ne, hpi_ne]
  have him : pendulumA1 ω β / A = pendulumDescribingAmp β A ω * Real.sin ϕ := by
    rw [pendulumA1_eq_half_angle, hϕ_eq, Real.sin_pi_div_two_sub, pendulumDescribingAmp_apply]
    field_simp [hA_ne, hpi_ne]
  rw [describingFunction_apply, fourierA1_pendulumControl hA hω hβ_pos hβ_lt,
    fourierB1_pendulumControl hA hω hβ_pos hβ_lt, ← pendulumA1_apply, ← pendulumB1_apply,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsplit :
      ((pendulumB1 ω β : ℂ) + Complex.I * (pendulumA1 ω β : ℂ)) / (A : ℂ) =
        ((pendulumB1 ω β / A : ℝ) : ℂ) + Complex.I * ((pendulumA1 ω β / A : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit, hre, him]
  push_cast; ring

/-- Trigonometric reduction of the describing function magnitude: for $A > 0$ and
$0 < \omega\beta < \pi$, $\frac{\sqrt{a_1^2 + b_1^2}}{A} = \frac{4}{A\pi}\sin(\omega\beta/2)$. -/
theorem pendulumDescribingAmp_eq_sqrt {β A ω : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hωβ : ω * β < Real.pi) :
    Real.sqrt (pendulumA1 ω β ^ 2 + pendulumB1 ω β ^ 2) / A =
      pendulumDescribingAmp β A ω := by
  rw [pendulumA1_eq_half_angle, pendulumB1_eq_half_angle, pendulumDescribingAmp]
  have hsq :
      ((4 / Real.pi) * Real.sin (ω * β / 2) * Real.cos (ω * β / 2)) ^ 2 +
          ((4 / Real.pi) * Real.sin (ω * β / 2) ^ 2) ^ 2 =
        ((4 / Real.pi) * Real.sin (ω * β / 2)) ^ 2 := by
    calc
      ((4 / Real.pi) * Real.sin (ω * β / 2) * Real.cos (ω * β / 2)) ^ 2 +
          ((4 / Real.pi) * Real.sin (ω * β / 2) ^ 2) ^ 2
        = ((4 / Real.pi) * Real.sin (ω * β / 2)) ^ 2 *
            (Real.sin (ω * β / 2) ^ 2 + Real.cos (ω * β / 2) ^ 2) := by ring
      _ = ((4 / Real.pi) * Real.sin (ω * β / 2)) ^ 2 := by
        rw [Real.sin_sq_add_cos_sq, mul_one]
  have hsin_pos : 0 < Real.sin (ω * β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hω hβ) zero_lt_two) (by linarith [Real.pi_pos])
  have hnonneg : 0 ≤ (4 / Real.pi) * Real.sin (ω * β / 2) :=
    mul_nonneg (le_of_lt (div_pos (by norm_num) Real.pi_pos)) (le_of_lt hsin_pos)
  rw [hsq, Real.sqrt_sq hnonneg]
  ring

/-- The complex norm of the describing function $N_\beta(A, \omega)$ of the single-period pendulum
control signal equals $\frac{4}{A\pi}\sin(\omega\beta/2)$ when $A > 0$, $\omega > 0$, and
$0 < \beta < \pi/\omega$. -/
theorem norm_describingFunction_pendulumPeriodControl {β A ω : ℝ} (hA : 0 < A) (hω : 0 < ω)
    (hβ_pos : 0 < β) (hβ_lt : β < Real.pi / ω) :
    ‖describingFunction A ω (pendulumPeriodControl ω β)‖ =
      pendulumDescribingAmp β A ω := by
  rw [describingFunction_apply, fourierA1_pendulumPeriodControl hω hβ_pos hβ_lt,
    fourierB1_pendulumPeriodControl hω hβ_pos hβ_lt, ← pendulumA1_apply, ← pendulumB1_apply,
    norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hA)]
  have hnorm :
      ‖(pendulumB1 ω β : ℂ) + Complex.I * (pendulumA1 ω β : ℂ)‖ =
        Real.sqrt (pendulumA1 ω β ^ 2 + pendulumB1 ω β ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]
    congr 1; ring
  have hωβ : ω * β < Real.pi := by
    calc ω * β < ω * (Real.pi / ω) := mul_lt_mul_of_pos_left hβ_lt hω
      _ = Real.pi := mul_div_cancel₀ Real.pi (ne_of_gt hω)
  rw [hnorm, pendulumDescribingAmp_eq_sqrt hω hβ_pos hωβ]

/-- The complex norm of the describing function $N_\beta(A, \omega)$ of the full neuromorphic burst
control signal `pendulumControl A ω β` equals $\frac{4}{A\pi}\sin(\omega\beta/2)$ when $A > 0$,
$\omega > 0$, and $0 < \beta < \pi/\omega$. -/
theorem norm_describingFunction_pendulumControl {β A ω : ℝ} (hA : 0 < A) (hω : 0 < ω)
    (hβ_pos : 0 < β) (hβ_lt : β < Real.pi / ω) :
    ‖describingFunction A ω (pendulumControl A ω β)‖ =
      pendulumDescribingAmp β A ω := by
  rw [describingFunction_pendulumControl_eq hA hω hβ_lt]
  exact norm_describingFunction_pendulumPeriodControl hA hω hβ_pos hβ_lt

/-- Trigonometric reduction of the describing function phase: for $\omega > 0$, $\beta > 0$, and
$\omega\beta < \pi$, $\arctan(a_1 / b_1) = \frac{\pi - \omega\beta}{2}$. -/
theorem pendulumDescribingPhase_eq_arctan {β ω : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hωβ : ω * β < Real.pi) :
    Real.arctan (pendulumA1 ω β / pendulumB1 ω β) = pendulumDescribingPhase β ω := by
  rw [pendulumA1_eq_half_angle, pendulumB1_eq_half_angle, pendulumDescribingPhase]
  set θ := ω * β / 2
  have hθ_pos : 0 < θ := div_pos (mul_pos hω hβ) zero_lt_two
  have hθ_lt : θ < Real.pi := by
    change ω * β / 2 < Real.pi
    linarith [Real.pi_pos]
  have hsin_ne : Real.sin θ ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hpi_ne : (4 / Real.pi : ℝ) ≠ 0 := ne_of_gt (div_pos (by norm_num) Real.pi_pos)
  have hquot :
      (4 / Real.pi) * Real.sin θ * Real.cos θ / ((4 / Real.pi) * Real.sin θ ^ 2) =
        Real.tan ((Real.pi - ω * β) / 2) := by
    have hphi : (Real.pi - ω * β) / 2 = Real.pi / 2 - θ := by
      change (Real.pi - ω * β) / 2 = Real.pi / 2 - ω * β / 2; ring
    rw [hphi, Real.tan_pi_div_two_sub, inv_eq_one_div, Real.tan_eq_sin_div_cos]
    field_simp [hpi_ne, hsin_ne]
  rw [hquot]
  exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [mul_pos hω hβ])

/-- The complex argument `Complex.arg` of the describing function $N_\beta(A, \omega)$ of the full
neuromorphic burst control signal `pendulumControl A ω β` equals $\frac{\pi - \omega\beta}{2}$ when
$A > 0$, $\omega > 0$, and $0 < \beta < \pi/\omega$. -/
theorem arg_describingFunction_pendulumControl {β A ω : ℝ} (hA : 0 < A) (hω : 0 < ω)
    (hβ_pos : 0 < β) (hβ_lt : β < Real.pi / ω) :
    Complex.arg (describingFunction A ω (pendulumControl A ω β)) =
      pendulumDescribingPhase β ω := by
  have hωβ : ω * β < Real.pi := by
    calc ω * β < ω * (Real.pi / ω) := mul_lt_mul_of_pos_left hβ_lt hω
      _ = Real.pi := mul_div_cancel₀ Real.pi (ne_of_gt hω)
  have hsin_pos : 0 < Real.sin (ω * β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hω hβ_pos) zero_lt_two)
      (by linarith [Real.pi_pos])
  have hD_pos : 0 < pendulumDescribingAmp β A ω := by
    rw [pendulumDescribingAmp_apply]
    exact mul_pos (div_pos (by norm_num) (mul_pos hA Real.pi_pos)) hsin_pos
  have hϕ_mem : pendulumDescribingPhase β ω ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [pendulumDescribingPhase_apply, mem_Ioc]
    constructor <;> linarith [mul_pos hω hβ_pos, Real.pi_pos]
  rw [describingFunction_pendulumControl_polar hA hω hβ_pos hβ_lt]
  exact Complex.arg_mul_cos_add_sin_mul_I hD_pos hϕ_mem

/-! ### Linearized pendulum plant magnitude and phase lag -/

/-- The frequency-response magnitude
$|P(j\omega)| = \lambda / \sqrt{(\omega_{\mathrm{n}}^2 - \omega^2)^2 +
(2\xi\omega_{\mathrm{n}}\omega)^2}$ of the linearized pendulum transfer function. -/
noncomputable def pendulumPlantAmp (ξ ω_n lam ω : ℝ) : ℝ :=
  lam / Real.sqrt ((ω_n ^ 2 - ω ^ 2) ^ 2 + (2 * ξ * ω_n * ω) ^ 2)

@[simp]
lemma pendulumPlantAmp_apply (ξ ω_n lam ω : ℝ) :
    pendulumPlantAmp ξ ω_n lam ω =
      lam / Real.sqrt ((ω_n ^ 2 - ω ^ 2) ^ 2 + (2 * ξ * ω_n * ω) ^ 2) := by
  rfl

/-- For $\lambda \ge 0$, the complex norm of the linearized pendulum frequency response $P(j\omega)$
equals `pendulumPlantAmp ξ ω_n lam ω`. -/
theorem norm_pendulumFreqResponse {ξ ω_n lam ω : ℝ} (hlam : 0 ≤ lam) :
    ‖pendulumFreqResponse ξ ω_n lam ω‖ = pendulumPlantAmp ξ ω_n lam ω := by
  rw [pendulumFreqResponse_eq, pendulumPlantAmp_apply, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hlam, Complex.norm_def, Complex.normSq_apply]
  congr 2
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, one_mul, zero_add]
  ring

/-- For $\xi > 0$, $\omega_{\mathrm{n}} > 0$, $\lambda > 0$, and $\omega > 0$, the plant frequency
response magnitude $|P(j\omega)|$ is strictly positive. -/
lemma pendulumPlantAmp_pos {ξ ω_n lam ω : ℝ} (hξ : 0 < ξ) (hωn : 0 < ω_n) (hlam : 0 < lam)
    (hω : 0 < ω) :
    0 < pendulumPlantAmp ξ ω_n lam ω := by
  unfold pendulumPlantAmp
  have hpos : 0 < (ω_n ^ 2 - ω ^ 2) ^ 2 + (2 * ξ * ω_n * ω) ^ 2 := by
    linarith [sq_nonneg (ω_n ^ 2 - ω ^ 2), sq_pos_of_pos (by positivity : 0 < 2 * ξ * ω_n * ω)]
  exact div_pos hlam (Real.sqrt_pos.mpr hpos)

/-- The phase lag $-\angle P(j\omega) \in [0, \pi)$ of the linearized pendulum transfer function for
$\omega \ge 0$, equal to $0$ at $\omega = 0$ and
$\frac{\pi}{2} - \arctan((\omega_{\mathrm{n}}^2 - \omega^2) / (2\xi\omega_{\mathrm{n}}\omega))$
for $\omega \ne 0$. -/
noncomputable def pendulumPlantPhaseLag (ξ ω_n ω : ℝ) : ℝ :=
  if ω = 0 then 0
  else Real.pi / 2 - Real.arctan ((ω_n ^ 2 - ω ^ 2) / (2 * ξ * ω_n * ω))

lemma pendulumPlantPhaseLag_def (ξ ω_n ω : ℝ) :
    pendulumPlantPhaseLag ξ ω_n ω =
      if ω = 0 then 0
      else Real.pi / 2 - Real.arctan ((ω_n ^ 2 - ω ^ 2) / (2 * ξ * ω_n * ω)) := by
  rfl

@[simp]
lemma pendulumPlantPhaseLag_zero (ξ ω_n : ℝ) :
    pendulumPlantPhaseLag ξ ω_n 0 = 0 := by
  simp [pendulumPlantPhaseLag]

@[simp]
lemma pendulumPlantPhaseLag_of_ne_zero (ξ ω_n : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    pendulumPlantPhaseLag ξ ω_n ω =
      Real.pi / 2 - Real.arctan ((ω_n ^ 2 - ω ^ 2) / (2 * ξ * ω_n * ω)) := by
  simp [pendulumPlantPhaseLag, hω]

/-- For every $\omega > 0$, the plant phase lag $-\angle P(j\omega)$ is strictly positive. -/
theorem pendulumPlantPhaseLag_pos {ξ ω_n ω : ℝ} (hω : 0 < ω) :
    0 < pendulumPlantPhaseLag ξ ω_n ω := by
  rw [pendulumPlantPhaseLag_of_ne_zero ξ ω_n (ne_of_gt hω)]
  linarith [Real.arctan_lt_pi_div_two ((ω_n ^ 2 - ω ^ 2) / (2 * ξ * ω_n * ω))]

/-- For every $\omega \ge 0$, the plant phase lag $-\angle P(j\omega)$ is strictly less than
$\pi$. -/
theorem pendulumPlantPhaseLag_lt_pi {ξ ω_n ω : ℝ} (hω : 0 ≤ ω) :
    pendulumPlantPhaseLag ξ ω_n ω < Real.pi := by
  rcases eq_or_lt_of_le hω with rfl | hpos
  · simp [Real.pi_pos]
  · rw [pendulumPlantPhaseLag_of_ne_zero ξ ω_n (ne_of_gt hpos)]
    linarith [Real.neg_pi_div_two_lt_arctan ((ω_n ^ 2 - ω ^ 2) / (2 * ξ * ω_n * ω))]

private lemma pendulumFreqResponse_polar {ξ ω_n lam ω : ℝ} (hξ : 0 < ξ) (hωn : 0 < ω_n)
    (hω : 0 < ω) :
    pendulumFreqResponse ξ ω_n lam ω =
      (pendulumPlantAmp ξ ω_n lam ω : ℂ) *
        (Complex.cos ((-pendulumPlantPhaseLag ξ ω_n ω : ℝ) : ℂ) +
          Complex.sin ((-pendulumPlantPhaseLag ξ ω_n ω : ℝ) : ℂ) * Complex.I) := by
  set X := ω_n ^ 2 - ω ^ 2
  set Y := 2 * ξ * ω_n * ω
  set R := Real.sqrt (X ^ 2 + Y ^ 2)
  set ψ := pendulumPlantPhaseLag ξ ω_n ω
  have hY_pos : 0 < Y := by positivity
  have hY_ne : Y ≠ 0 := ne_of_gt hY_pos
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [sq_nonneg X, sq_pos_of_pos hY_pos])
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hrad : 1 + (X / Y) ^ 2 = (R / Y) ^ 2 := by
    dsimp only [R]
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hY_ne]; ring
  have hψ_eq : ψ = Real.pi / 2 - Real.arctan (X / Y) :=
    pendulumPlantPhaseLag_of_ne_zero ξ ω_n (ne_of_gt hω)
  have hcos_neg : Real.cos (-ψ) = X / R := by
    rw [Real.cos_neg, hψ_eq, Real.cos_pi_div_two_sub, Real.sin_arctan, hrad,
      Real.sqrt_sq (div_nonneg (le_of_lt hR_pos) (le_of_lt hY_pos)),
      div_div_div_cancel_right₀ hY_ne]
  have hsin_neg : Real.sin (-ψ) = -(Y / R) := by
    rw [Real.sin_neg, hψ_eq, Real.sin_pi_div_two_sub, Real.cos_arctan, hrad,
      Real.sqrt_sq (div_nonneg (le_of_lt hR_pos) (le_of_lt hY_pos)), one_div_div]
  have hdenom_ne : ((X : ℂ) + Complex.I * (Y : ℂ)) ≠ 0 := by
    intro hzero
    have him0 := congrArg Complex.im hzero
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add, Complex.zero_im] at him0
    exact hY_ne him0
  have hRsq : ((R : ℂ) ^ 2) = (X : ℂ) ^ 2 + (Y : ℂ) ^ 2 := by
    have h : R ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
    exact_mod_cast h
  have hP_eq : pendulumPlantAmp ξ ω_n lam ω = lam / R := rfl
  have hF_eq : pendulumFreqResponse ξ ω_n lam ω = (lam : ℂ) / ((X : ℂ) + Complex.I * (Y : ℂ)) :=
    pendulumFreqResponse_eq ξ ω_n lam ω
  rw [hF_eq, hP_eq, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    hcos_neg, hsin_neg, div_eq_iff hdenom_ne]
  have hR_cne : (R : ℂ) ≠ 0 := by exact_mod_cast hR_ne
  push_cast
  field_simp [hR_cne]
  linear_combination (lam : ℂ) * hRsq + (lam : ℂ) * (Y : ℂ) ^ 2 * Complex.I_sq

/-- For $\xi > 0$, $\omega_{\mathrm{n}} > 0$, $\lambda > 0$, and $\omega \ge 0$, the negative
complex argument $-\mathrm{arg}\,P(j\omega)$ of the linearized pendulum frequency response equals
the closed-form phase lag `pendulumPlantPhaseLag ξ ω_n ω`. -/
theorem neg_arg_pendulumFreqResponse {ξ ω_n lam ω : ℝ} (hξ : 0 < ξ) (hωn : 0 < ω_n)
    (hlam : 0 < lam) (hω : 0 ≤ ω) :
    -Complex.arg (pendulumFreqResponse ξ ω_n lam ω) = pendulumPlantPhaseLag ξ ω_n ω := by
  rcases eq_or_lt_of_le hω with rfl | hω_pos
  · rw [pendulumFreqResponse_eq, pendulumPlantPhaseLag_zero]
    have hval :
        (lam : ℂ) /
            (((ω_n ^ 2 - 0 ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * ξ * ω_n * 0 : ℝ) : ℂ)) =
          ((lam / ω_n ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hval, Complex.arg_ofReal_of_nonneg (by positivity), neg_zero]
  · have harg_mem : -pendulumPlantPhaseLag ξ ω_n ω ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [mem_Ioc]
      constructor <;> linarith [pendulumPlantPhaseLag_pos (ξ := ξ) (ω_n := ω_n) hω_pos,
        pendulumPlantPhaseLag_lt_pi (ξ := ξ) (ω_n := ω_n) hω]
    rw [pendulumFreqResponse_polar hξ hωn hω_pos,
      Complex.arg_mul_cos_add_sin_mul_I (pendulumPlantAmp_pos hξ hωn hlam hω_pos) harg_mem,
      neg_neg]

/-- For $\xi > 0$ and $\omega_{\mathrm{n}} > 0$, the plant phase lag $-\angle P(j\omega)$ is
strictly monotonically increasing on $[0, \infty)$. -/
theorem strictMonoOn_pendulumPlantPhaseLag {ξ ω_n : ℝ} (hξ : 0 < ξ) (hωn : 0 < ω_n) :
    StrictMonoOn (pendulumPlantPhaseLag ξ ω_n) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [mem_Ici] at ha hb
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [pendulumPlantPhaseLag_zero]
    exact pendulumPlantPhaseLag_pos hab
  · have hb_pos : 0 < b := lt_trans ha_pos hab
    rw [pendulumPlantPhaseLag_of_ne_zero ξ ω_n (ne_of_gt ha_pos),
      pendulumPlantPhaseLag_of_ne_zero ξ ω_n (ne_of_gt hb_pos)]
    suffices hq :
        (ω_n ^ 2 - b ^ 2) / (2 * ξ * ω_n * b) < (ω_n ^ 2 - a ^ 2) / (2 * ξ * ω_n * a) by
      linarith [Real.arctan_strictMono hq]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff :
        (ω_n ^ 2 - a ^ 2) * (2 * ξ * ω_n * b) - (ω_n ^ 2 - b ^ 2) * (2 * ξ * ω_n * a) =
          2 * ξ * ω_n * (b - a) * (ω_n ^ 2 + a * b) := by
      ring
    have hpos : 0 < 2 * ξ * ω_n * (b - a) * (ω_n ^ 2 + a * b) := by
      have : 0 < b - a := sub_pos.mpr hab
      positivity
    linarith

/-- For $\beta > 0$, the controller describing function phase
$\angle N_\beta(A, \omega) = (\pi - \omega\beta)/2$ is strictly monotonically decreasing in
$\omega$. -/
theorem strictAnti_pendulumDescribingPhase {β : ℝ} (hβ : 0 < β) :
    StrictAnti (pendulumDescribingPhase β) := by
  intro a b hab
  unfold pendulumDescribingPhase
  linarith [mul_lt_mul_of_pos_right hab hβ]

/-- Lower boundary phase inequality at $\omega = 0$:
$-\angle P(0) = 0 < \pi/2 = \angle N_\beta(A, 0)$. -/
theorem pendulumPlantPhaseLag_zero_lt_describingPhase (ξ ω_n β : ℝ) :
    pendulumPlantPhaseLag ξ ω_n 0 < pendulumDescribingPhase β 0 := by
  simp [pendulumDescribingPhase, Real.pi_pos]

/-- Upper boundary phase inequality at $\omega = \pi/\beta$:
$\angle N_\beta(A, \pi/\beta) = 0 < -\angle P(j\pi/\beta)$. -/
theorem pendulumDescribingPhase_pi_div_lt_plantPhaseLag {ξ ω_n β : ℝ} (hβ : 0 < β) :
    pendulumDescribingPhase β (Real.pi / β) < pendulumPlantPhaseLag ξ ω_n (Real.pi / β) := by
  have hphase : pendulumDescribingPhase β (Real.pi / β) = 0 := by
    unfold pendulumDescribingPhase
    rw [div_mul_cancel₀ Real.pi (ne_of_gt hβ), sub_self, zero_div]
  rw [hphase]
  exact pendulumPlantPhaseLag_pos (div_pos Real.pi_pos hβ)

/-! ### Harmonic balance equivalence and existence/uniqueness (Proposition 3) -/

/-- The magnitude-phase harmonic balance conditions for the controlled pendulum:
$A > 0$, $0 < \omega < \pi/\beta$, $|N_\beta(A, \omega)| = 1 / |P(j\omega)|$, and
$\angle N_\beta(A, \omega) = -\angle P(j\omega)$. -/
def SatisfiesPendulumHB (ξ ω_n lam β A ω : ℝ) : Prop :=
  0 < A ∧
    0 < ω ∧
    ω < Real.pi / β ∧
    pendulumDescribingAmp β A ω = 1 / pendulumPlantAmp ξ ω_n lam ω ∧
    pendulumDescribingPhase β ω = pendulumPlantPhaseLag ξ ω_n ω

@[simp]
lemma satisfiesPendulumHB_iff (ξ ω_n lam β A ω : ℝ) :
    SatisfiesPendulumHB ξ ω_n lam β A ω ↔
      0 < A ∧
        0 < ω ∧
        ω < Real.pi / β ∧
        pendulumDescribingAmp β A ω = 1 / pendulumPlantAmp ξ ω_n lam ω ∧
        pendulumDescribingPhase β ω = pendulumPlantPhaseLag ξ ω_n ω := by
  rfl

/-- For $\xi, \omega_{\mathrm{n}}, \lambda, \beta, A > 0$ and $0 < \omega < \pi/\beta$, the complex
harmonic balance equation $N_\beta(A, \omega) P(j\omega) - 1 = 0$ for the full neuromorphic burst
control signal `pendulumControl` and linearized transfer function `pendulumTransferFunction` is
equivalent to the magnitude-phase harmonic balance equations `SatisfiesPendulumHB ξ ω_n lam β A ω`.
-/
theorem satisfiesHarmonicBalance_pendulum_iff {ξ ω_n lam β A ω : ℝ} (hξ : 0 < ξ) (hωn : 0 < ω_n)
    (hlam : 0 < lam) (hβ : 0 < β) (hA : 0 < A) (hω : 0 < ω) (hω_lt : ω < Real.pi / β) :
    SatisfiesHarmonicBalance
        (fun A' ω' ↦ describingFunction A' ω' (pendulumControl A' ω' β))
        (pendulumTransferFunction ξ ω_n lam) A ω ↔
      SatisfiesPendulumHB ξ ω_n lam β A ω := by
  have hωβ : ω * β < Real.pi := by
    calc ω * β < (Real.pi / β) * β := mul_lt_mul_of_pos_right hω_lt hβ
      _ = Real.pi := div_mul_cancel₀ Real.pi (ne_of_gt hβ)
  have hβ_lt : β < Real.pi / ω := (lt_div_iff₀ hω).mpr (by linarith)
  set D_amp := pendulumDescribingAmp β A ω
  set P_amp := pendulumPlantAmp ξ ω_n lam ω
  set ϕ := pendulumDescribingPhase β ω
  set ψ := pendulumPlantPhaseLag ξ ω_n ω
  have hD_pos : 0 < D_amp := by
    rw [show D_amp = (4 / (A * Real.pi)) * Real.sin (ω * β / 2) from rfl]
    exact mul_pos (div_pos (by norm_num) (mul_pos hA Real.pi_pos))
      (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hω hβ) zero_lt_two)
        (by linarith [Real.pi_pos]))
  have hP_pos : 0 < P_amp := pendulumPlantAmp_pos hξ hωn hlam hω
  have hprod :
      describingFunction A ω (pendulumControl A ω β) *
          pendulumTransferFunction ξ ω_n lam (Complex.I * (ω : ℂ)) =
        ((D_amp * P_amp : ℝ) : ℂ) *
          (Complex.cos ((ϕ - ψ : ℝ) : ℂ) + Complex.sin ((ϕ - ψ : ℝ) : ℂ) * Complex.I) := by
    have hD_pol :
        describingFunction A ω (pendulumControl A ω β) =
          (D_amp : ℂ) * (Complex.cos (ϕ : ℂ) + Complex.sin (ϕ : ℂ) * Complex.I) :=
      describingFunction_pendulumControl_polar hA hω hβ hβ_lt
    have hP_pol :
        pendulumFreqResponse ξ ω_n lam ω =
          (P_amp : ℂ) *
            (Complex.cos ((-ψ : ℝ) : ℂ) + Complex.sin ((-ψ : ℝ) : ℂ) * Complex.I) :=
      pendulumFreqResponse_polar hξ hωn hω
    change describingFunction A ω (pendulumControl A ω β) *
        pendulumFreqResponse ξ ω_n lam ω = _
    rw [hD_pol, hP_pol]
    simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_sub, Real.sin_sub]
    push_cast
    linear_combination
      -(D_amp : ℂ) * (P_amp : ℂ) * Complex.sin (ϕ : ℂ) * Complex.sin (ψ : ℂ) * Complex.I_sq
  have hsub_mem : ϕ - ψ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [mem_Ioc]
    have hϕ_pos : 0 < ϕ := by
      change 0 < (Real.pi - ω * β) / 2; linarith
    have hϕ_lt : ϕ < Real.pi / 2 := by
      change (Real.pi - ω * β) / 2 < Real.pi / 2; linarith [mul_pos hω hβ]
    have hψ_pos : 0 < ψ := pendulumPlantPhaseLag_pos hω
    have hψ_lt : ψ < Real.pi := pendulumPlantPhaseLag_lt_pi (le_of_lt hω)
    constructor <;> linarith
  rw [satisfiesHarmonicBalance_iff, sub_eq_zero, satisfiesPendulumHB_iff]
  constructor
  · intro hNP
    refine ⟨hA, hω, hω_lt, ?_, ?_⟩
    · have hnorm : D_amp * P_amp = 1 := by
        have h1 := congrArg norm hNP
        rw [norm_mul, norm_one] at h1
        change ‖describingFunction A ω (pendulumControl A ω β)‖ *
            ‖pendulumFreqResponse ξ ω_n lam ω‖ = 1 at h1
        rw [norm_describingFunction_pendulumControl hA hω hβ hβ_lt,
          norm_pendulumFreqResponse (le_of_lt hlam)] at h1
        exact h1
      exact eq_one_div_of_mul_eq_one_left hnorm
    · have harg : ϕ - ψ = 0 := by
        have h1 := congrArg Complex.arg hNP
        rw [hprod, Complex.arg_mul_cos_add_sin_mul_I (mul_pos hD_pos hP_pos) hsub_mem,
          Complex.arg_one] at h1
        exact h1
      linarith
  · rintro ⟨_, _, _, hamp, hphase⟩
    change D_amp = 1 / P_amp at hamp
    change ϕ = ψ at hphase
    have hmul : D_amp * P_amp = 1 := by
      rw [hamp, one_div_mul_cancel (ne_of_gt hP_pos)]
    rw [hprod, hmul, hphase, sub_self]
    simp

/-- Existence and uniqueness of the fast-timescale harmonic balance frequency
$\omega \in (0, \pi/\beta)$ for every $\xi > 0$, $\omega_{\mathrm{n}} > 0$, and $\beta > 0$. -/
theorem pendulum_phase_balance_existsUnique {ξ ω_n β : ℝ} (hξ : 0 < ξ) (hωn : 0 < ω_n)
    (hβ : 0 < β) :
    ∃! ω : ℝ,
      0 < ω ∧
        ω < Real.pi / β ∧
        pendulumDescribingPhase β ω = pendulumPlantPhaseLag ξ ω_n ω := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  set ω₁ := min (ω_n / 2) (Real.pi / (2 * β))
  have hω₁_pos : 0 < ω₁ := lt_min (by positivity) (by positivity)
  set ω₀ := min ω₁ (ω_n / (4 * ξ))
  have hω₀_pos : 0 < ω₀ := lt_min hω₁_pos (by positivity)
  have hω₀_le_half : ω₀ ≤ ω_n / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hω₀_le_pi : ω₀ ≤ Real.pi / (2 * β) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hω₀_le_ξ : ω₀ ≤ ω_n / (4 * ξ) := min_le_right _ _
  have hω₀_lt_pi_div_β : ω₀ < Real.pi / β := by
    calc ω₀ ≤ Real.pi / (2 * β) := hω₀_le_pi
      _ < Real.pi / β := by rw [div_lt_div_iff₀ (by positivity) hβ]; nlinarith
  have hlow : pendulumPlantPhaseLag ξ ω_n ω₀ ≤ pendulumDescribingPhase β ω₀ := by
    rw [pendulumPlantPhaseLag_of_ne_zero ξ ω_n (ne_of_gt hω₀_pos), pendulumDescribingPhase]
    have h1 : ω₀ * β ≤ Real.pi / 2 := by
      calc ω₀ * β ≤ (Real.pi / (2 * β)) * β := mul_le_mul_of_nonneg_right hω₀_le_pi (le_of_lt hβ)
        _ = Real.pi / 2 := by field_simp [hβ_ne]
    have h2 : (1 : ℝ) ≤ (ω_n ^ 2 - ω₀ ^ 2) / (2 * ξ * ω_n * ω₀) := by
      rw [le_div_iff₀ (by positivity)]
      have hξ_prod : ω₀ * (4 * ξ) ≤ ω_n := by
        calc ω₀ * (4 * ξ) ≤ (ω_n / (4 * ξ)) * (4 * ξ) :=
              mul_le_mul_of_nonneg_right hω₀_le_ξ (by positivity)
          _ = ω_n := div_mul_cancel₀ ω_n (by positivity)
      nlinarith [hω₀_le_half, hξ_prod, hω₀_pos, hωn]
    have h3 : Real.pi / 4 ≤ Real.arctan ((ω_n ^ 2 - ω₀ ^ 2) / (2 * ξ * ω_n * ω₀)) := by
      rw [← Real.arctan_one]; exact Real.arctan_mono h2
    linarith
  have hhigh :
      pendulumDescribingPhase β (Real.pi / β) < pendulumPlantPhaseLag ξ ω_n (Real.pi / β) :=
    pendulumDescribingPhase_pi_div_lt_plantPhaseLag hβ
  set g : ℝ → ℝ := fun ω ↦ pendulumPlantPhaseLag ξ ω_n ω - pendulumDescribingPhase β ω
  have hcont : ContinuousOn g (Set.Icc ω₀ (Real.pi / β)) := by
    have hcongr :
        Set.EqOn
          (fun ω ↦
            (Real.pi / 2 - Real.arctan ((ω_n ^ 2 - ω ^ 2) / (2 * ξ * ω_n * ω))) -
              (Real.pi - ω * β) / 2)
          g (Set.Icc ω₀ (Real.pi / β)) := by
      intro ω hω_mem
      have hω_ne : ω ≠ 0 := ne_of_gt (lt_of_lt_of_le hω₀_pos hω_mem.1)
      simp [g, pendulumPlantPhaseLag_of_ne_zero ξ ω_n hω_ne, pendulumDescribingPhase]
    refine ContinuousOn.congr ?_ hcongr.symm
    refine ContinuousOn.sub ?_
      ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).div_const 2)
    refine ContinuousOn.sub continuousOn_const (Real.continuous_arctan.comp_continuousOn ?_)
    refine ContinuousOn.div (continuousOn_const.sub (continuousOn_id.pow 2))
      (continuousOn_const.mul continuousOn_id) (fun ω hω_mem ↦ ?_)
    have : 0 < ω := lt_of_lt_of_le hω₀_pos hω_mem.1
    positivity
  have hmem : (0 : ℝ) ∈ Set.Icc (g ω₀) (g (Real.pi / β)) :=
    ⟨sub_nonpos.mpr hlow, le_of_lt (sub_pos.mpr hhigh)⟩
  rcases intermediate_value_Icc (le_of_lt hω₀_lt_pi_div_β) hcont hmem with ⟨ω, hω_Icc, hgω⟩
  have hω_pos : 0 < ω := lt_of_lt_of_le hω₀_pos hω_Icc.1
  have hω_eq : pendulumDescribingPhase β ω = pendulumPlantPhaseLag ξ ω_n ω :=
    (sub_eq_zero.mp hgω).symm
  have hω_lt : ω < Real.pi / β :=
    lt_of_le_of_ne hω_Icc.2 (fun h ↦ ne_of_lt hhigh (h ▸ hω_eq))
  refine ⟨ω, ⟨hω_pos, hω_lt, hω_eq⟩, ?_⟩
  rintro ω' ⟨hω'_pos, _, hω'_eq⟩
  rcases lt_trichotomy ω' ω with hlt | rfl | hgt
  · linarith [strictMonoOn_pendulumPlantPhaseLag hξ hωn (le_of_lt hω'_pos) (le_of_lt hω_pos) hlt,
      strictAnti_pendulumDescribingPhase hβ hlt]
  · rfl
  · linarith [strictMonoOn_pendulumPlantPhaseLag hξ hωn (le_of_lt hω_pos) (le_of_lt hω'_pos) hgt,
      strictAnti_pendulumDescribingPhase hβ hgt]

/-- The harmonic-balance oscillation frequency $\hat{\omega}(\beta)$ of the controlled pendulum for
burst width $\beta > 0$. -/
noncomputable def hatOmega (ξ ω_n β : ℝ) : ℝ :=
  if h : 0 < ξ ∧ 0 < ω_n ∧ 0 < β then
    (pendulum_phase_balance_existsUnique h.1 h.2.1 h.2.2).choose
  else 0

lemma hatOmega_def (ξ ω_n β : ℝ) :
    hatOmega ξ ω_n β =
      if h : 0 < ξ ∧ 0 < ω_n ∧ 0 < β then
        (pendulum_phase_balance_existsUnique h.1 h.2.1 h.2.2).choose
      else 0 := by
  rfl

/-- The harmonic-balance oscillation amplitude
$\hat{A}(\beta) = \frac{4}{\pi} |P(j\hat{\omega}(\beta))| \sin(\hat{\omega}(\beta)\beta/2)$ of the
controlled pendulum for burst width $\beta > 0$. -/
noncomputable def hatA (ξ ω_n lam β : ℝ) : ℝ :=
  (4 / Real.pi) * pendulumPlantAmp ξ ω_n lam (hatOmega ξ ω_n β) *
    Real.sin (hatOmega ξ ω_n β * β / 2)

/-- Explicit formula for the harmonic-balance oscillation amplitude $\hat{A}(\beta)$ in terms of
$\hat{\omega}(\beta)$. -/
theorem hatA_eq (ξ ω_n lam β : ℝ) :
    hatA ξ ω_n lam β =
      (4 / Real.pi) * pendulumPlantAmp ξ ω_n lam (hatOmega ξ ω_n β) *
        Real.sin (hatOmega ξ ω_n β * β / 2) := by
  rfl

/-- For $\xi, \omega_{\mathrm{n}}, \lambda, \beta > 0$, the pair
$(\hat{A}(\beta), \hat{\omega}(\beta))$ satisfies the pendulum harmonic balance conditions
`SatisfiesPendulumHB ξ ω_n lam β (hatA ξ ω_n lam β) (hatOmega ξ ω_n β)`. -/
theorem satisfiesPendulumHB_hatA_hatOmega {ξ ω_n lam β : ℝ} (hξ : 0 < ξ) (hωn : 0 < ω_n)
    (hlam : 0 < lam) (hβ : 0 < β) :
    SatisfiesPendulumHB ξ ω_n lam β (hatA ξ ω_n lam β) (hatOmega ξ ω_n β) := by
  have hcond : 0 < ξ ∧ 0 < ω_n ∧ 0 < β := ⟨hξ, hωn, hβ⟩
  have hω_spec :
      0 < hatOmega ξ ω_n β ∧
        hatOmega ξ ω_n β < Real.pi / β ∧
        pendulumDescribingPhase β (hatOmega ξ ω_n β) =
          pendulumPlantPhaseLag ξ ω_n (hatOmega ξ ω_n β) := by
    unfold hatOmega
    simp only [hcond]
    exact (pendulum_phase_balance_existsUnique hξ hωn hβ).choose_spec.1
  rcases hω_spec with ⟨hω_pos, hω_lt, hphase⟩
  set ω := hatOmega ξ ω_n β
  have hωβ : ω * β < Real.pi := by
    calc ω * β < (Real.pi / β) * β := mul_lt_mul_of_pos_right hω_lt hβ
      _ = Real.pi := div_mul_cancel₀ Real.pi (ne_of_gt hβ)
  have hsin_pos : 0 < Real.sin (ω * β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hω_pos hβ) zero_lt_two)
      (by linarith [Real.pi_pos])
  have hP_pos : 0 < pendulumPlantAmp ξ ω_n lam ω := pendulumPlantAmp_pos hξ hωn hlam hω_pos
  have hA_pos : 0 < hatA ξ ω_n lam β := by
    rw [hatA_eq]
    have : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
    positivity
  refine ⟨hA_pos, hω_pos, hω_lt, ?_, hphase⟩
  have hA_eq :
      hatA ξ ω_n lam β =
        (4 / Real.pi) * pendulumPlantAmp ξ ω_n lam ω * Real.sin (ω * β / 2) := rfl
  rw [pendulumDescribingAmp_apply, hA_eq]
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hP_ne : pendulumPlantAmp ξ ω_n lam ω ≠ 0 := ne_of_gt hP_pos
  have hsin_ne : Real.sin (ω * β / 2) ≠ 0 := ne_of_gt hsin_pos
  field_simp [hpi_ne, hP_ne, hsin_ne]

/-- Proposition 3: for every $\xi > 0$, $\omega_{\mathrm{n}} > 0$, $\lambda > 0$, and $\beta > 0$,
there exists a unique amplitude-frequency pair $(A, \omega) \in \mathbb{R} \times \mathbb{R}$
satisfying the pendulum harmonic balance equations `SatisfiesPendulumHB ξ ω_n lam β A ω`. -/
theorem pendulum_harmonicBalance_existsUnique {ξ ω_n lam β : ℝ} (hξ : 0 < ξ) (hωn : 0 < ω_n)
    (hlam : 0 < lam) (hβ : 0 < β) :
    ∃! p : ℝ × ℝ, SatisfiesPendulumHB ξ ω_n lam β p.1 p.2 := by
  have hHB := satisfiesPendulumHB_hatA_hatOmega hξ hωn hlam hβ
  refine ⟨(hatA ξ ω_n lam β, hatOmega ξ ω_n β), hHB, ?_⟩
  rintro ⟨A', ω'⟩ ⟨hA'_pos, hω'_pos, hω'_lt, hamp', hphase'⟩
  have hω_uniq := (pendulum_phase_balance_existsUnique hξ hωn hβ).choose_spec.2
  have hcond : 0 < ξ ∧ 0 < ω_n ∧ 0 < β := ⟨hξ, hωn, hβ⟩
  have hω'_eq : ω' = hatOmega ξ ω_n β := by
    simp only [hatOmega_def, hcond]
    exact hω_uniq ω' ⟨hω'_pos, hω'_lt, hphase'⟩
  refine Prod.ext ?_ hω'_eq
  dsimp only at hA'_pos hamp' ⊢
  rw [hω'_eq, pendulumDescribingAmp_apply] at hamp'
  rw [hatA_eq]
  set ω := hatOmega ξ ω_n β
  have hP_ne : pendulumPlantAmp ξ ω_n lam ω ≠ 0 :=
    ne_of_gt (pendulumPlantAmp_pos hξ hωn hlam hHB.2.1)
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hA'_ne : A' ≠ 0 := ne_of_gt hA'_pos
  have h2 :
      (4 / (A' * Real.pi)) * Real.sin (ω * β / 2) *
          (A' * Real.pi * pendulumPlantAmp ξ ω_n lam ω) =
        (1 / pendulumPlantAmp ξ ω_n lam ω) *
          (A' * Real.pi * pendulumPlantAmp ξ ω_n lam ω) := by
    rw [hamp']
  field_simp [hA'_ne, hpi_ne, hP_ne] at h2 ⊢
  linarith

/-- Proposition 3 (complex harmonic balance form): for every $\xi > 0$, $\omega_{\mathrm{n}} > 0$,
$\lambda > 0$, and $\beta > 0$, there exists a unique amplitude-frequency pair
$(A, \omega) \in (0, \infty) \times (0, \pi/\beta)$ satisfying the complex harmonic balance
equation $N_\beta(A, \omega) P(j\omega) - 1 = 0$ for the full neuromorphic burst control signal
`pendulumControl` and linearized pendulum transfer function `pendulumTransferFunction`. -/
theorem pendulum_harmonicBalance_complex_existsUnique {ξ ω_n lam β : ℝ} (hξ : 0 < ξ)
    (hωn : 0 < ω_n) (hlam : 0 < lam) (hβ : 0 < β) :
    ∃! p : ℝ × ℝ,
      0 < p.1 ∧ 0 < p.2 ∧ p.2 < Real.pi / β ∧
        SatisfiesHarmonicBalance
          (fun A' ω' ↦ describingFunction A' ω' (pendulumControl A' ω' β))
          (pendulumTransferFunction ξ ω_n lam) p.1 p.2 := by
  rcases pendulum_harmonicBalance_existsUnique hξ hωn hlam hβ with ⟨p, hp, hp_uniq⟩
  refine ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1,
    (satisfiesHarmonicBalance_pendulum_iff hξ hωn hlam hβ hp.1 hp.2.1 hp.2.2.1).mpr hp⟩, ?_⟩
  rintro q ⟨hqA, hqω, hqω_lt, hqHB⟩
  exact hp_uniq q
    ((satisfiesHarmonicBalance_pendulum_iff hξ hωn hlam hβ hqA hqω hqω_lt).mp hqHB)

/-- Uniqueness characterization of $(\hat{A}(\beta), \hat{\omega}(\beta))$: any pair $(A, \omega)$
satisfying `SatisfiesPendulumHB ξ ω_n lam β A ω` equals
$(\hat{A}(\beta), \hat{\omega}(\beta))$. -/
theorem eq_hatA_hatOmega_of_satisfiesPendulumHB {ξ ω_n lam β A ω : ℝ} (hξ : 0 < ξ)
    (hωn : 0 < ω_n) (hlam : 0 < lam) (hβ : 0 < β)
    (hHB : SatisfiesPendulumHB ξ ω_n lam β A ω) :
    A = hatA ξ ω_n lam β ∧ ω = hatOmega ξ ω_n β := by
  rcases pendulum_harmonicBalance_existsUnique hξ hωn hlam hβ with ⟨p, _, hp_uniq⟩
  have hpair : (A, ω) = (hatA ξ ω_n lam β, hatOmega ξ ω_n β) :=
    (hp_uniq (A, ω) hHB).trans
      (hp_uniq (hatA ξ ω_n lam β, hatOmega ξ ω_n β)
        (satisfiesPendulumHB_hatA_hatOmega hξ hωn hlam hβ)).symm
  exact Prod.ext_iff.mp hpair

/-- Concrete benchmark verification for the controlled pendulum parameters
($\xi = 0.1$, $\omega_{\mathrm{n}} = 8$, $\lambda = 15$, $\beta = 0.1$): the harmonic-balance
solution $(\hat{A}, \hat{\omega})$ satisfies $\hat{\omega} \in (0, 10\pi)$, $\hat{A} > 0$,
the magnitude-phase harmonic balance conditions `SatisfiesPendulumHB`, and the complex harmonic
balance equation `SatisfiesHarmonicBalance` for `pendulumControl` and
`pendulumTransferFunction`. -/
theorem pendulum_benchmark_hatA_hatOmega :
    0 < hatOmega 0.1 8 0.1 ∧
      hatOmega 0.1 8 0.1 < Real.pi / 0.1 ∧
      0 < hatA 0.1 8 15 0.1 ∧
      SatisfiesPendulumHB 0.1 8 15 0.1 (hatA 0.1 8 15 0.1) (hatOmega 0.1 8 0.1) ∧
      SatisfiesHarmonicBalance
        (fun A' ω' ↦ describingFunction A' ω' (pendulumControl A' ω' 0.1))
        (pendulumTransferFunction 0.1 8 15) (hatA 0.1 8 15 0.1) (hatOmega 0.1 8 0.1) := by
  have hHB :=
    satisfiesPendulumHB_hatA_hatOmega (ξ := 0.1) (ω_n := 8) (lam := 15) (β := 0.1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hC :=
    (satisfiesHarmonicBalance_pendulum_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hHB.1 hHB.2.1 hHB.2.2.1).mpr hHB
  exact ⟨hHB.2.1, hHB.2.2.1, hHB.1, hHB, hC⟩

/-! ### Undamped boundary behavior ($\xi = 0 \in [0, 1]$) -/

/-- Non-existence of harmonic balance solutions for Proposition 3 at the undamped boundary
$\xi = 0 \in [0, 1]$: for any $\omega_{\mathrm{n}} > 0$, $\lambda > 0$, $\beta > 0$, $A > 0$, and
$0 < \omega < \pi/\beta$, the complex harmonic balance equation
$N_\beta(A, \omega) P(j\omega) - 1 = 0$ has no solution. For $\omega \ne \omega_{\mathrm{n}}$,
$P(j\omega) = \lambda / (\omega_{\mathrm{n}}^2 - \omega^2)$ is a nonzero real number whereas
$\mathrm{Im}\,N_\beta(A, \omega) = \frac{2}{A\pi}\sin(\omega\beta) > 0$, giving a contradiction on
imaginary parts. At the undamped resonance frequency $\omega = \omega_{\mathrm{n}}$, the transfer
function $P(s) = \lambda / (s^2 + \omega_{\mathrm{n}}^2)$ has a pole at $s = j\omega_{\mathrm{n}}$,
so no harmonic balance solution exists mathematically; in Lean's totalized division (`div_zero`),
$P(j\omega_{\mathrm{n}}) = 0$ yields $N_\beta(A, \omega_{\mathrm{n}}) \cdot 0 - 1 = -1 \ne 0$. -/
theorem pendulum_harmonicBalance_no_sol_of_damping_zero {ω_n lam β A ω : ℝ} (hωn : 0 < ω_n)
    (hlam : 0 < lam) (hβ : 0 < β) (hA : 0 < A) (hω : 0 < ω) (hω_lt : ω < Real.pi / β) :
    ¬ SatisfiesHarmonicBalance
        (fun A' ω' ↦ describingFunction A' ω' (pendulumControl A' ω' β))
        (pendulumTransferFunction 0 ω_n lam) A ω := by
  intro hHB
  rw [satisfiesHarmonicBalance_iff, sub_eq_zero] at hHB
  have hP_eq :
      pendulumTransferFunction 0 ω_n lam (Complex.I * (ω : ℂ)) =
        ((lam / (ω_n ^ 2 - ω ^ 2) : ℝ) : ℂ) := by
    change pendulumFreqResponse 0 ω_n lam ω = _
    rw [pendulumFreqResponse_eq]
    push_cast; ring
  rw [hP_eq] at hHB
  by_cases hres : ω = ω_n
  · have hzero : (lam / (ω_n ^ 2 - ω ^ 2) : ℝ) = 0 := by rw [hres, sub_self, div_zero]
    rw [hzero, Complex.ofReal_zero, mul_zero] at hHB
    exact zero_ne_one hHB
  · have hdiff_ne : ω_n ^ 2 - ω ^ 2 ≠ 0 := by
      rw [show ω_n ^ 2 - ω ^ 2 = (ω_n - ω) * (ω_n + ω) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hres)) (ne_of_gt (add_pos hωn hω))
    have hr_ne : (lam / (ω_n ^ 2 - ω ^ 2) : ℝ) ≠ 0 := div_ne_zero (ne_of_gt hlam) hdiff_ne
    have hωβ_lt : ω * β < Real.pi := by
      calc ω * β < (Real.pi / β) * β := mul_lt_mul_of_pos_right hω_lt hβ
        _ = Real.pi := div_mul_cancel₀ Real.pi (ne_of_gt hβ)
    have hβ_lt : β < Real.pi / ω := (lt_div_iff₀ hω).mpr (by linarith)
    have hNim :
        (describingFunction A ω (pendulumControl A ω β)).im =
          (2 / Real.pi) * Real.sin (ω * β) / A := by
      rw [describingFunction_apply, fourierA1_pendulumControl hA hω hβ hβ_lt,
        fourierB1_pendulumControl hA hω hβ hβ_lt]
      have hsplit :
          (((2 / Real.pi * (1 - Real.cos (ω * β)) : ℝ) : ℂ) +
              Complex.I * ((2 / Real.pi * Real.sin (ω * β) : ℝ) : ℂ)) / (A : ℂ) =
            (((2 / Real.pi) * (1 - Real.cos (ω * β)) / A : ℝ) : ℂ) +
              Complex.I * (((2 / Real.pi) * Real.sin (ω * β) / A : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsplit]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
    have hNim_pos : 0 < (describingFunction A ω (pendulumControl A ω β)).im := by
      rw [hNim]
      exact div_pos (mul_pos (div_pos zero_lt_two Real.pi_pos)
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω hβ) hωβ_lt)) hA
    have him := congrArg Complex.im hHB
    simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add,
      Complex.one_im] at him
    exact mul_ne_zero (ne_of_gt hNim_pos) hr_ne him

/-- Concrete physical counterexample to Proposition 3 at the undamped boundary $\xi = 0 \in [0, 1]$
with benchmark parameters $\omega_{\mathrm{n}} = 8$, $\lambda = 15$, and $\beta = 0.1$: all
standing parameter constraints of Section 4.1 hold, yet no pair
$(A, \omega) \in (0, \infty) \times (0, \pi / 0.1)$ satisfies the harmonic balance equation. -/
theorem pendulum_damping_zero_counterexample :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (0 : ℝ) < 8 ∧ (0 : ℝ) < 15 ∧ (0 : ℝ) < (0.1 : ℝ) ∧
      ∀ A ω : ℝ, 0 < A → 0 < ω → ω < Real.pi / 0.1 →
        ¬ SatisfiesHarmonicBalance
            (fun A' ω' ↦ describingFunction A' ω' (pendulumControl A' ω' 0.1))
            (pendulumTransferFunction 0 8 15) A ω := by
  refine ⟨⟨le_refl 0, zero_le_one⟩, by norm_num, by norm_num, by norm_num, ?_⟩
  intro A ω hA hω hω_lt
  exact pendulum_harmonicBalance_no_sol_of_damping_zero
    (by norm_num) (by norm_num) (by norm_num) hA hω hω_lt

end Papers.arxiv_2506_10203
