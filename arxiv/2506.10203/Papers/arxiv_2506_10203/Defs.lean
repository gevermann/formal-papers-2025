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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# General Neuromorphic Control Architecture Definitions

This module formalizes the core definitions of Section 2 (General Architecture) and Section 3
(Rhythmic Neuromorphic Control Design) of Taisia Medvedeva, Alessio Franci, and Fernando Castaños,
*Formalizing Neuromorphic Control Systems: A General Proposal and A Rhythmic Case Study*
(`arXiv:2506.10203v1`).

## Main declarations

* `Papers.«arxiv-2506.10203».diracDelta`: Dirac delta event functional defined via the canonical
  Mathlib Dirac measure `MeasureTheory.Measure.dirac τ`.
* `Papers.«arxiv-2506.10203».IsOneBitPolarity`, `Papers.«arxiv-2506.10203».actuationSignal`, and
  `Papers.«arxiv-2506.10203».adaptationSignal`: 1-bit event polarities and distributional spike
  trains over event sets $\mathcal{A}, \mathcal{H} \subseteq \mathbb{R}$.
* `Papers.«arxiv-2506.10203».burstPulse` and `Papers.«arxiv-2506.10203».controlSignal`: finite
  rectangular burst pulses $\Pi_{\beta,\tau}$ and neuromorphic burst control signal $u(t)$.
* `Papers.«arxiv-2506.10203».IsCausalImpulseResponse`, `Papers.«arxiv-2506.10203».burstWidth`,
  `Papers.«arxiv-2506.10203».causalBurstWidth`, and
  `Papers.«arxiv-2506.10203».burstWidth_eq_causalBurstWidth`: adaptation burst width $\beta(t)$ and
  its causal reduction for general event sets $\mathcal{H} \subseteq \mathbb{R}$.
* `Papers.«arxiv-2506.10203».InExtendedLp`,
  `Papers.«arxiv-2506.10203».SatisfiesNeuromorphicObjective`,
  `Papers.«arxiv-2506.10203».periodicErrorOp`, `Papers.«arxiv-2506.10203».amplitudeErrorOp`, and
  `Papers.«arxiv-2506.10203».SatisfiesRhythmicObjective`: extended $\mathcal{L}_{qe}$ spaces and
  input-output neuromorphic/rhythmic control objectives using `EReal`-valued `limsup`.
* `Papers.«arxiv-2506.10203».ActuationEventSpec`, `Papers.«arxiv-2506.10203».describingFunction`,
  `Papers.«arxiv-2506.10203».SatisfiesHarmonicBalance`, `Papers.«arxiv-2506.10203».setSignum`,
  `Papers.«arxiv-2506.10203».AdaptationEventSpec`, `Papers.«arxiv-2506.10203».precedingEvent`,
  `Papers.«arxiv-2506.10203».adaptiveTransferFunction`, and
  `Papers.«arxiv-2506.10203».adaptiveImpulseResponse`: Section 3 specifications and operators.

## Source correspondence

* Section 2.1 (`main.tex:139-177`): `diracDelta`,
  `IsOneBitPolarity`, `actuationSignal`, `adaptationSignal`
* Section 2.2, `eq:u` (`main.tex:178-192`): `burstPulse`,
  `controlSignal`
* Section 2.3, `eq:beta`, `eq:beta_causal` (`main.tex:199-210`):
  `IsCausalImpulseResponse`, `burstWidth`, `causalBurstWidth`, `burstWidth_eq_causalBurstWidth`
* Section 2.4, `eq: general neuromorphic`, `eq:rhythm control problem`, `eq:periodic`
  (`main.tex:212-238`): `InExtendedLp`,
  `SatisfiesNeuromorphicObjective`, `periodicErrorOp`, `amplitudeErrorOp`, `rhythmicErrorOps`,
  `SatisfiesRhythmicObjective`
* Section 3.1, `ass:actuation_events`, `eq:symmetry`, `eq:harmonic`
  (`main.tex:288-340`): `sinusoid`, `sinusoidDeriv`,
  `ActuationEventSpec`, `actuationEvents`, `actuationPolarity`, `fourierA0`, `fourierA1`,
  `fourierB1`, `describingFunction`, `SatisfiesHarmonicBalance`
* Section 3.2, `ass:adaptation_events`, `eq:alpha_h`, `ass:adaptive`, `eq:low_pass`
  (`main.tex:341-398`): `setSignum`, `AdaptationEventSpec`,
  `precedingEvent`, `adaptiveTransferFunction`, `adaptiveImpulseResponse`
-/

public section

namespace Papers.arxiv_2506_10203

open Set Filter Topology MeasureTheory

/-! ### Section 2.1: Neuromorphic sensors -/

/-- The Dirac delta distribution centered at event instant $\tau \in \mathbb{R}$, defined via
integration against Mathlib's canonical Dirac measure $\delta_\tau = \mathrm{Measure.dirac}\,\tau$,
satisfying $\int_{-\infty}^{\infty} f(t)\,\mathrm{d}\delta_\tau(t) = f(\tau)$. -/
noncomputable def diracDelta (τ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t, f t ∂Measure.dirac τ

lemma diracDelta_def (τ : ℝ) (f : ℝ → ℝ) :
    diracDelta τ f = ∫ t, f t ∂Measure.dirac τ := by
  rfl

/-- Integration against the Dirac delta distribution evaluates any test function $f : \mathbb{R} \to
\mathbb{R}$ at the event instant $\tau$: $\int f(t)\,\mathrm{d}\delta_\tau(t) = f(\tau)$. -/
@[simp]
lemma diracDelta_apply (τ : ℝ) (f : ℝ → ℝ) : diracDelta τ f = f τ := by
  unfold diracDelta
  exact integral_dirac f τ

/-- A 1-bit event polarity function on an event set $S \subseteq \mathbb{R}$ assigns either $+1$ or
$-1$ to every event instant $\tau \in S$. -/
def IsOneBitPolarity (S : Set ℝ) (α : ℝ → ℝ) : Prop :=
  ∀ τ ∈ S, α τ = 1 ∨ α τ = -1

@[simp]
lemma isOneBitPolarity_iff (S : Set ℝ) (α : ℝ → ℝ) :
    IsOneBitPolarity S α ↔ ∀ τ ∈ S, α τ = 1 ∨ α τ = -1 := by
  rfl

/-- The distributional pairing of a train of signed actuation events
$y_{\mathrm{a}}(t) = \sum_{\tau \in \mathcal{A}} \alpha_{\mathrm{a}}(\tau) \delta_\tau(t)$ against
a test function $f : \mathbb{R} \to \mathbb{R}$ for an arbitrary event set
$\mathcal{A} \subseteq \mathbb{R}$. -/
noncomputable def actuationSignal (A : Set ℝ) (α_a : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' τ : A, α_a τ * diracDelta τ f

lemma actuationSignal_def (A : Set ℝ) (α_a : ℝ → ℝ) (f : ℝ → ℝ) :
    actuationSignal A α_a f = ∑' τ : A, α_a τ * diracDelta τ f := by
  rfl

@[simp]
lemma actuationSignal_apply (A : Set ℝ) (α_a : ℝ → ℝ) (f : ℝ → ℝ) :
    actuationSignal A α_a f = ∑' τ : A, α_a τ * f τ := by
  simp [actuationSignal]

/-- The distributional pairing of a train of signed adaptation events
$y_{\mathrm{h}}(t) = \sum_{\tau \in \mathcal{H}} \alpha_{\mathrm{h}}(\tau) \delta_\tau(t)$ against
a test function $f : \mathbb{R} \to \mathbb{R}$ for an arbitrary event set
$\mathcal{H} \subseteq \mathbb{R}$. -/
noncomputable def adaptationSignal (H : Set ℝ) (α_h : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' τ : H, α_h τ * diracDelta τ f

lemma adaptationSignal_def (H : Set ℝ) (α_h : ℝ → ℝ) (f : ℝ → ℝ) :
    adaptationSignal H α_h f = ∑' τ : H, α_h τ * diracDelta τ f := by
  rfl

@[simp]
lemma adaptationSignal_apply (H : Set ℝ) (α_h : ℝ → ℝ) (f : ℝ → ℝ) :
    adaptationSignal H α_h f = ∑' τ : H, α_h τ * f τ := by
  simp [adaptationSignal]

/-! ### Section 2.2: Neuromorphic actuation -/

/-- The finite rectangular burst pulse $\Pi_{\beta,\tau}(t)$, equal to $1$ on the interval
$[\tau, \tau + \beta]$ and $0$ otherwise. -/
noncomputable def burstPulse (β τ t : ℝ) : ℝ :=
  if τ ≤ t ∧ t ≤ τ + β then 1 else 0

lemma burstPulse_def (β τ t : ℝ) :
    burstPulse β τ t = if τ ≤ t ∧ t ≤ τ + β then 1 else 0 := by
  rfl

@[simp]
lemma burstPulse_of_mem {β τ t : ℝ} (h : τ ≤ t ∧ t ≤ τ + β) :
    burstPulse β τ t = 1 := by
  simp [burstPulse, h]

@[simp]
lemma burstPulse_of_not_mem {β τ t : ℝ} (h : ¬(τ ≤ t ∧ t ≤ τ + β)) :
    burstPulse β τ t = 0 := by
  simp [burstPulse, h]

lemma burstPulse_nonneg (β τ t : ℝ) : 0 ≤ burstPulse β τ t := by
  unfold burstPulse
  split_ifs <;> norm_num

lemma burstPulse_le_one (β τ t : ℝ) : burstPulse β τ t ≤ 1 := by
  unfold burstPulse
  split_ifs <;> norm_num

/-- Shift invariance of a rectangular burst pulse: shifting both the event time $\tau$ and the
evaluation time $t$ by $d$ leaves $\Pi_{\beta,\tau}(t)$ invariant. -/
@[simp]
lemma burstPulse_add_right (β τ t d : ℝ) :
    burstPulse β (τ + d) (t + d) = burstPulse β τ t := by
  unfold burstPulse
  have h : (τ + d ≤ t + d ∧ t + d ≤ τ + d + β) ↔ (τ ≤ t ∧ t ≤ τ + β) := by
    constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨by linarith, by linarith⟩
  exact ite_congr (propext h) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The neuromorphic burst control signal
$u(t) = \sum_{\tau \in \mathcal{A}} \alpha_{\mathrm{a}}(\tau) \Pi_{\beta(\tau),\tau}(t)$ generated
by a set of actuation events $\mathcal{A} \subseteq \mathbb{R}$. -/
noncomputable def controlSignal (A : Set ℝ) (α_a β : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' τ : A, α_a τ * burstPulse (β τ) τ t

lemma controlSignal_def (A : Set ℝ) (α_a β : ℝ → ℝ) (t : ℝ) :
    controlSignal A α_a β t = ∑' τ : A, α_a τ * burstPulse (β τ) τ t := by
  rfl

/-! ### Section 2.3: Neuromorphic adaptation -/

/-- An impulse response $h : \mathbb{R} \to \mathbb{R}$ is causal if $h(t) = 0$ for all
$t \le 0$. -/
def IsCausalImpulseResponse (h : ℝ → ℝ) : Prop :=
  ∀ t ≤ 0, h t = 0

@[simp]
lemma isCausalImpulseResponse_iff (h : ℝ → ℝ) :
    IsCausalImpulseResponse h ↔ ∀ t ≤ 0, h t = 0 := by
  rfl

/-- The adaptation burst width
$\beta(t) = \sum_{\tau \in \mathcal{H}} \alpha_{\mathrm{h}}(\tau) h(t - \tau)$ over an arbitrary
set of adaptation events $\mathcal{H} \subseteq \mathbb{R}$. -/
noncomputable def burstWidth (H : Set ℝ) (α_h h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' τ : H, α_h τ * h (t - τ)

lemma burstWidth_def (H : Set ℝ) (α_h h : ℝ → ℝ) (t : ℝ) :
    burstWidth H α_h h t = ∑' τ : H, α_h τ * h (t - τ) := by
  rfl

/-- The causal adaptation burst width
$\beta(t) = \sum_{\tau \in \mathcal{H},\, \tau < t} \alpha_{\mathrm{h}}(\tau) h(t - \tau)$
restricting the sum to adaptation events strictly preceding $t$. -/
noncomputable def causalBurstWidth (H : Set ℝ) (α_h h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' τ : (H ∩ Iio t : Set ℝ), α_h τ * h (t - τ)

lemma causalBurstWidth_def (H : Set ℝ) (α_h h : ℝ → ℝ) (t : ℝ) :
    causalBurstWidth H α_h h t = ∑' τ : (H ∩ Iio t : Set ℝ), α_h τ * h (t - τ) := by
  rfl

/-- When the impulse response $h$ of the adaptive unit is causal ($h(s) = 0$ for $s \le 0$), the
full burst-width sum $\sum_{\tau \in \mathcal{H}} \alpha_{\mathrm{h}}(\tau) h(t - \tau)$ over any
event set $\mathcal{H} \subseteq \mathbb{R}$ reduces identically to the strictly causal sum
$\sum_{\tau \in \mathcal{H},\, \tau < t} \alpha_{\mathrm{h}}(\tau) h(t - \tau)$. -/
theorem burstWidth_eq_causalBurstWidth (H : Set ℝ) (α_h : ℝ → ℝ) {h : ℝ → ℝ}
    (hcausal : IsCausalImpulseResponse h) (t : ℝ) :
    burstWidth H α_h h t = causalBurstWidth H α_h h t := by
  unfold burstWidth causalBurstWidth
  let f : ℝ → ℝ := fun τ ↦ α_h τ * h (t - τ)
  change (∑' τ : H, f τ) = ∑' τ : (H ∩ Iio t : Set ℝ), f τ
  rw [tsum_subtype H f, tsum_subtype (H ∩ Iio t) f]
  congr 1
  ext τ
  by_cases hH : τ ∈ H
  · by_cases hlt : τ < t
    · simp [hH, hlt]
    · have hle : t - τ ≤ 0 := by linarith
      simp [f, hH, hlt, hcausal (t - τ) hle]
  · simp [hH]

/-! ### Section 2.4: Neuromorphic control problem formulation -/

/-- Membership in the extended signal space $\mathcal{L}_{qe}(\mathbb{R}_{\ge t_0}, \mathbb{R})$:
a signal $y : \mathbb{R} \to \mathbb{R}$ belongs to $\mathcal{L}_{qe}(\mathbb{R}_{\ge t_0},
\mathbb{R})$ (for $q \in [1, \infty]$ represented as `q : ENNReal`) when its restriction to every
finite horizon $[t_0, T]$ ($T \ge t_0$) lies in $\mathcal{L}_q([t_0, T])$. -/
def InExtendedLp (q : ENNReal) (t₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, t₀ ≤ T → MemLp y q (volume.restrict (Icc t₀ T))

@[simp]
lemma inExtendedLp_iff (q : ENNReal) (t₀ : ℝ) (y : ℝ → ℝ) :
    InExtendedLp q t₀ y ↔ ∀ T : ℝ, t₀ ≤ T → MemLp y q (volume.restrict (Icc t₀ T)) := by
  rfl

/-- General input-output neuromorphic control objective (`eq: general neuromorphic`): for a family
of $m$ input-output operators $\mathcal{E}_i$ on extended spaces $\mathcal{L}_{q_i e}$ and error
tolerance $\varepsilon \ge 0$, the plant output $y : \mathbb{R} \to \mathbb{R}$ satisfies
$\limsup_{t \to \infty} |\mathcal{E}_i(y)(t)| \le \varepsilon$ in `EReal` for every $i$.
Using `EReal` ensures unbounded error trajectories have $\limsup = +\infty$ and never vacuously
satisfy the bound. -/
def SatisfiesNeuromorphicObjective {m : ℕ} (E : Fin m → (ℝ → ℝ) → (ℝ → ℝ)) (ε : ℝ)
    (y : ℝ → ℝ) : Prop :=
  ∀ i : Fin m, limsup (fun t : ℝ ↦ ((|E i y t| : ℝ) : EReal)) atTop ≤ (ε : EReal)

@[simp]
lemma satisfiesNeuromorphicObjective_iff {m : ℕ} (E : Fin m → (ℝ → ℝ) → (ℝ → ℝ)) (ε : ℝ)
    (y : ℝ → ℝ) :
    SatisfiesNeuromorphicObjective E ε y ↔
      ∀ i : Fin m, limsup (fun t : ℝ ↦ ((|E i y t| : ℝ) : EReal)) atTop ≤ (ε : EReal) := by
  rfl

/-- The first rhythmic control error operator
$\mathcal{E}_1(y)(t) = y(t + 2\pi/\omega) - y(t)$ measuring deviation from periodicity with angular
frequency $\omega > 0$. -/
noncomputable def periodicErrorOp (ω : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  y (t + 2 * Real.pi / ω) - y t

@[simp]
lemma periodicErrorOp_apply (ω : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    periodicErrorOp ω y t = y (t + 2 * Real.pi / ω) - y t := by
  rfl

/-- If $y$ is periodic with period $2\pi/\omega$, then $\mathcal{E}_1(y)(t) = 0$ for all $t$. -/
lemma periodicErrorOp_eq_zero_of_periodic {ω : ℝ} {y : ℝ → ℝ}
    (hper : Function.Periodic y (2 * Real.pi / ω)) (t : ℝ) :
    periodicErrorOp ω y t = 0 := by
  simp [periodicErrorOp, hper t]

/-- The second rhythmic control error operator
$\mathcal{E}_2(y)(t) = A^\star - \sup_{\tau \ge t} |y(\tau)|$ measuring deviation of the tail peak
amplitude from the desired amplitude $A^\star$. -/
noncomputable def amplitudeErrorOp (A_star : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  A_star - sSup ((fun τ ↦ |y τ|) '' Ici t)

@[simp]
lemma amplitudeErrorOp_apply (A_star : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    amplitudeErrorOp A_star y t = A_star - sSup ((fun τ ↦ |y τ|) '' Ici t) := by
  rfl

/-- The two-operator rhythmic neuromorphic control family $(\mathcal{E}_1, \mathcal{E}_2)$ indexed
by $\mathrm{Fin}\,2$. -/
noncomputable def rhythmicErrorOps (ω A_star : ℝ) : Fin 2 → (ℝ → ℝ) → (ℝ → ℝ) :=
  ![periodicErrorOp ω, amplitudeErrorOp A_star]

lemma rhythmicErrorOps_def (ω A_star : ℝ) :
    rhythmicErrorOps ω A_star = ![periodicErrorOp ω, amplitudeErrorOp A_star] := by
  rfl

/-- The rhythmic neuromorphic control problem (`eq:rhythm control problem`) is satisfied with
frequency parameter $\omega > 0$, desired amplitude $A^\star$, and tolerance $\varepsilon \ge 0$
when $y \in \mathcal{L}_{2e}(\mathbb{R}_{\ge 0}, \mathbb{R}) \cap
\mathcal{L}_{\infty e}(\mathbb{R}_{\ge 0}, \mathbb{R})$, $|y|$ is bounded above on
$[0, \infty)$ (so the tail supremum $\sup_{\tau \ge t} |y(\tau)|$ is genuinely finite), and
$y$ satisfies the general neuromorphic control objective for $(\mathcal{E}_1, \mathcal{E}_2)$. -/
def SatisfiesRhythmicObjective (ω A_star ε : ℝ) (y : ℝ → ℝ) : Prop :=
  InExtendedLp 2 0 y ∧
    InExtendedLp ⊤ 0 y ∧
    BddAbove ((fun τ : ℝ ↦ |y τ|) '' Ici 0) ∧
    SatisfiesNeuromorphicObjective (rhythmicErrorOps ω A_star) ε y

lemma satisfiesRhythmicObjective_iff (ω A_star ε : ℝ) (y : ℝ → ℝ) :
    SatisfiesRhythmicObjective ω A_star ε y ↔
      InExtendedLp 2 0 y ∧
        InExtendedLp ⊤ 0 y ∧
        BddAbove ((fun τ : ℝ ↦ |y τ|) '' Ici 0) ∧
        SatisfiesNeuromorphicObjective (rhythmicErrorOps ω A_star) ε y := by
  rfl

/-! ### Section 3.1: Fast dynamics and describing function definitions -/

/-- A sinusoidal plant output $y(t) = A \sin(\omega t)$ of amplitude $A$ and frequency $\omega$. -/
noncomputable def sinusoid (A ω t : ℝ) : ℝ :=
  A * Real.sin (ω * t)

/-- Time derivative $\dot{y}(t) = A \omega \cos(\omega t)$ of the sinusoidal output
$y(t) = A \sin(\omega t)$. -/
noncomputable def sinusoidDeriv (A ω t : ℝ) : ℝ :=
  A * ω * Real.cos (ω * t)

@[simp]
lemma sinusoid_apply (A ω t : ℝ) : sinusoid A ω t = A * Real.sin (ω * t) := by
  rfl

@[simp]
lemma sinusoidDeriv_apply (A ω t : ℝ) : sinusoidDeriv A ω t = A * ω * Real.cos (ω * t) := by
  rfl

/-- The derivative of `sinusoid A ω` at any $t \in \mathbb{R}$ is `sinusoidDeriv A ω t`. -/
lemma hasDerivAt_sinusoid (A ω t : ℝ) :
    HasDerivAt (sinusoid A ω) (sinusoidDeriv A ω t) t := by
  unfold sinusoid sinusoidDeriv
  have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    h1.sin
  have h3 : HasDerivAt (fun s : ℝ ↦ A * Real.sin (ω * s)) (A * (Real.cos (ω * t) * ω)) t :=
    h2.const_mul A
  convert h3 using 1
  ring

/-- Periodicity of the sinusoidal output $y(t) = A \sin(\omega t)$ over one period $2\pi/\omega$. -/
lemma sinusoid_add_period {A ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    sinusoid A ω (t + 2 * Real.pi / ω) = sinusoid A ω t := by
  unfold sinusoid
  have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
    field_simp [hω]
  rw [harg, Real.sin_add_two_pi]

/-- Periodicity of $\dot{y}(t) = A \omega \cos(\omega t)$ over one period $2\pi/\omega$. -/
lemma sinusoidDeriv_add_period {A ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    sinusoidDeriv A ω (t + 2 * Real.pi / ω) = sinusoidDeriv A ω t := by
  unfold sinusoidDeriv
  have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
    field_simp [hω]
  rw [harg, Real.cos_add_two_pi]

/-- Half-period anti-symmetry of $y(t) = A \sin(\omega t)$: shifting by $\pi/\omega$ negates $y$. -/
lemma sinusoid_add_half_period {A ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    sinusoid A ω (t + Real.pi / ω) = -sinusoid A ω t := by
  unfold sinusoid
  have harg : ω * (t + Real.pi / ω) = ω * t + Real.pi := by
    field_simp [hω]
  rw [harg, Real.sin_add_pi, mul_neg]

/-- Half-period anti-symmetry of $\dot{y}(t) = A \omega \cos(\omega t)$: shifting by $\pi/\omega$
negates $\dot{y}$. -/
lemma sinusoidDeriv_add_half_period {A ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    sinusoidDeriv A ω (t + Real.pi / ω) = -sinusoidDeriv A ω t := by
  unfold sinusoidDeriv
  have harg : ω * (t + Real.pi / ω) = ω * t + Real.pi := by
    field_simp [hω]
  rw [harg, Real.cos_add_pi, mul_neg]

/-- Non-vacuity witness for `SatisfiesRhythmicObjective`: a pure sinusoid $y(t) = A\sin(\omega t)$
with $A > 0$ and $\omega > 0$ satisfies the rhythmic control objective with desired amplitude $A$
and tolerance $\varepsilon = 0$. -/
theorem satisfiesRhythmicObjective_sinusoid {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    SatisfiesRhythmicObjective ω A 0 (sinusoid A ω) := by
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hcont : Continuous (sinusoid A ω) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hbound : ∀ t : ℝ, |sinusoid A ω t| ≤ A := fun t ↦ by
    rw [sinusoid_apply, abs_mul, abs_of_pos hA]
    exact mul_le_of_le_one_right (le_of_lt hA) (Real.abs_sin_le_one _)
  have hbdd : BddAbove ((fun τ : ℝ ↦ |sinusoid A ω τ|) '' Ici 0) := by
    refine ⟨A, ?_⟩
    rintro _ ⟨τ, _, rfl⟩
    exact hbound τ
  refine ⟨?_, ?_, hbdd, ?_⟩
  · intro T _
    exact MemLp.of_bound hcont.aestronglyMeasurable A (Eventually.of_forall (fun t ↦ hbound t))
  · intro T _
    exact MemLp.of_bound hcont.aestronglyMeasurable A (Eventually.of_forall (fun t ↦ hbound t))
  · intro i
    fin_cases i
    · have hzero : ∀ t : ℝ, ((|rhythmicErrorOps ω A 0 (sinusoid A ω) t| : ℝ) : EReal) = 0 :=
        fun t ↦ by
          simp only [rhythmicErrorOps, Matrix.cons_val_zero, periodicErrorOp_apply,
            sinusoid_add_period hω_ne t, sub_self, abs_zero, EReal.coe_zero]
      simp [hzero]
    · have hzero : ∀ t : ℝ, ((|rhythmicErrorOps ω A 1 (sinusoid A ω) t| : ℝ) : EReal) = 0 :=
        fun t ↦ by
          simp only [rhythmicErrorOps, Matrix.cons_val_one, Matrix.cons_val_zero, amplitudeErrorOp]
          have hsup : sSup ((fun τ : ℝ ↦ |sinusoid A ω τ|) '' Ici t) = A := by
            apply le_antisymm
            · apply csSup_le
              · exact ⟨|sinusoid A ω t|, t, le_refl t, rfl⟩
              · rintro _ ⟨τ, _, rfl⟩
                exact hbound τ
            · obtain ⟨n, hn⟩ := exists_nat_gt (ω * t / (2 * Real.pi))
              let τ₀ := (2 * (n : ℝ) * Real.pi + Real.pi / 2) / ω
              have hτ₀_ge : t ≤ τ₀ := by
                have h1 : ω * t < (n : ℝ) * (2 * Real.pi) :=
                  (div_lt_iff₀ (by positivity)).mp hn
                rw [le_div_iff₀ hω]
                linarith [Real.pi_pos]
              have hval : |sinusoid A ω τ₀| = A := by
                rw [sinusoid_apply]
                have harg : ω * τ₀ = (n : ℝ) * (2 * Real.pi) + Real.pi / 2 := by
                  dsimp [τ₀]; field_simp [hω_ne]
                rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_two_pi, mul_one, abs_of_pos hA]
              have hbdd_t : BddAbove ((fun τ : ℝ ↦ |sinusoid A ω τ|) '' Ici t) := by
                refine ⟨A, ?_⟩
                rintro _ ⟨τ, _, rfl⟩
                exact hbound τ
              exact le_trans (le_of_eq hval.symm) (le_csSup hbdd_t ⟨τ₀, hτ₀_ge, rfl⟩)
          rw [hsup, sub_self, abs_zero]
          rfl
      simp [hzero]

/-- Anti-totalization check for `SatisfiesNeuromorphicObjective`: an unboundedly diverging error
signal (such as $y(t) = t^2$ under the periodic error operator $\mathcal{E}_1$) does not satisfy
the neuromorphic objective for any finite tolerance $\varepsilon \in \mathbb{R}$. -/
theorem not_satisfiesNeuromorphicObjective_unbounded {ω : ℝ} (hω : 0 < ω) (ε : ℝ) :
    ¬ SatisfiesNeuromorphicObjective (fun _ : Fin 1 ↦ periodicErrorOp ω) ε (fun t ↦ t ^ 2) := by
  intro hsat
  have h0 := hsat 0
  have hT : 0 < 2 * Real.pi / ω := div_pos (by positivity) hω
  have hgt :
      (ε : EReal) <
        limsup (fun t : ℝ ↦ ((|periodicErrorOp ω (fun s ↦ s ^ 2) t| : ℝ) : EReal)) atTop := by
    have htop :
        limsup (fun t : ℝ ↦ ((|periodicErrorOp ω (fun s ↦ s ^ 2) t| : ℝ) : EReal)) atTop = ⊤ := by
      rw [eq_top_iff]
      apply le_sInf
      intro b hb
      by_contra hne
      have hlt_top : b < ⊤ := lt_top_iff_ne_top.mpr (fun h ↦ hne (by simp [h]))
      cases b with
      | bot =>
        rcases hb.exists with ⟨t, ht⟩
        exact absurd ht (not_le.mpr (EReal.bot_lt_coe _))
      | top => exact hlt_top.false
      | coe r =>
        rw [Set.mem_ofPred_eq, Filter.eventually_map, eventually_atTop] at hb
        rcases hb with ⟨M, hM⟩
        let t₀ := max (max M 0) (|r| / (2 * (2 * Real.pi / ω)) + 1)
        have ht₀_M : M ≤ t₀ := le_trans (le_max_left M 0) (le_max_left _ _)
        have ht₀_0 : 0 ≤ t₀ := le_trans (le_max_right M 0) (le_max_left _ _)
        have ht₀_r : |r| / (2 * (2 * Real.pi / ω)) + 1 ≤ t₀ := le_max_right _ _
        have hle := hM t₀ ht₀_M
        rw [EReal.coe_le_coe_iff] at hle
        have hval : periodicErrorOp ω (fun s ↦ s ^ 2) t₀ =
            2 * (2 * Real.pi / ω) * t₀ + (2 * Real.pi / ω) ^ 2 := by
          simp only [periodicErrorOp_apply]; ring
        have hpos : 0 ≤ periodicErrorOp ω (fun s ↦ s ^ 2) t₀ := by
          rw [hval]; positivity
        rw [abs_of_nonneg hpos, hval] at hle
        have hmul : |r| + 2 * (2 * Real.pi / ω) ≤ 2 * (2 * Real.pi / ω) * t₀ := by
          have h2T : 0 < 2 * (2 * Real.pi / ω) := by positivity
          have := mul_le_mul_of_nonneg_left ht₀_r (le_of_lt h2T)
          rw [mul_add, mul_div_cancel₀ _ (ne_of_gt h2T), mul_one] at this
          exact this
        linarith [le_abs_self r, sq_nonneg (2 * Real.pi / ω)]
    rw [htop]
    exact EReal.coe_lt_top ε
  exact not_le.mpr hgt h0

/-- Specification of odd-symmetric actuation events (Assumption 1):
the event trigger function $g_{\mathrm{a}} : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and
polarity law $\hat{\alpha}_{\mathrm{a}} : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ satisfy:
1. $g_{\mathrm{a}}(y, \dot{y}) = 0 \iff g_{\mathrm{a}}(-y, -\dot{y}) = 0$,
2. for every $A, \omega > 0$, the event set
   $\mathcal{A} = \{\tau \in \mathbb{R} \mid g_{\mathrm{a}}(y(\tau), \dot{y}(\tau)) = 0\}$
   for $y(\tau) = A \sin(\omega \tau)$ is at most countable, and
3. $\hat{\alpha}_{\mathrm{a}}(-y, -\dot{y}) = -\hat{\alpha}_{\mathrm{a}}(y, \dot{y})$. -/
structure ActuationEventSpec (g_a α_hat_a : ℝ → ℝ → ℝ) : Prop where
  /-- Zero-set symmetry of the trigger function $g_{\mathrm{a}}$. -/
  zero_symm : ∀ y dy : ℝ, g_a y dy = 0 ↔ g_a (-y) (-dy) = 0
  /-- Countability of the actuation event instants for sinusoidal inputs with $A, \omega > 0$. -/
  countable_events :
    ∀ A ω : ℝ, 0 < A → 0 < ω →
      Set.Countable {τ : ℝ | g_a (sinusoid A ω τ) (sinusoidDeriv A ω τ) = 0}
  /-- Odd symmetry of the polarity map $\hat{\alpha}_{\mathrm{a}}$. -/
  polarity_odd : ∀ y dy : ℝ, α_hat_a (-y) (-dy) = -α_hat_a y dy

/-- The actuation event set
$\mathcal{A} = \{\tau \in \mathbb{R} \mid g_{\mathrm{a}}(y(\tau), \dot{y}(\tau)) = 0\}$ generated by
a trigger function $g_{\mathrm{a}}$ along a trajectory $(y, \dot{y})$. -/
def actuationEvents (g_a : ℝ → ℝ → ℝ) (y dy : ℝ → ℝ) : Set ℝ :=
  {τ : ℝ | g_a (y τ) (dy τ) = 0}

@[simp]
lemma mem_actuationEvents_iff (g_a : ℝ → ℝ → ℝ) (y dy : ℝ → ℝ) (τ : ℝ) :
    τ ∈ actuationEvents g_a y dy ↔ g_a (y τ) (dy τ) = 0 := by
  rfl

/-- The actuation polarity function
$\alpha_{\mathrm{a}}(\tau) = \hat{\alpha}_{\mathrm{a}}(y(\tau), \dot{y}(\tau))$ along a trajectory
$(y, \dot{y})$. -/
def actuationPolarity (α_hat_a : ℝ → ℝ → ℝ) (y dy : ℝ → ℝ) (τ : ℝ) : ℝ :=
  α_hat_a (y τ) (dy τ)

@[simp]
lemma actuationPolarity_apply (α_hat_a : ℝ → ℝ → ℝ) (y dy : ℝ → ℝ) (τ : ℝ) :
    actuationPolarity α_hat_a y dy τ = α_hat_a (y τ) (dy τ) := by
  rfl

/-- The average (zeroth Fourier coefficient)
$a_0 = \frac{\omega}{2\pi} \int_0^{2\pi/\omega} u(t)\,\mathrm{d}t$ of a periodic signal $u$ over one
period $[0, 2\pi/\omega]$. -/
noncomputable def fourierA0 (ω : ℝ) (u : ℝ → ℝ) : ℝ :=
  (ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω), u t

lemma fourierA0_def (ω : ℝ) (u : ℝ → ℝ) :
    fourierA0 ω u = (ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω), u t := by
  rfl

/-- The first cosine Fourier coefficient
$a_1 = \frac{\omega}{\pi} \int_0^{2\pi/\omega} u(t) \cos(\omega t)\,\mathrm{d}t$. -/
noncomputable def fourierA1 (ω : ℝ) (u : ℝ → ℝ) : ℝ :=
  (ω / Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω), u t * Real.cos (ω * t)

lemma fourierA1_def (ω : ℝ) (u : ℝ → ℝ) :
    fourierA1 ω u = (ω / Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω), u t * Real.cos (ω * t) := by
  rfl

/-- The first sine Fourier coefficient
$b_1 = \frac{\omega}{\pi} \int_0^{2\pi/\omega} u(t) \sin(\omega t)\,\mathrm{d}t$. -/
noncomputable def fourierB1 (ω : ℝ) (u : ℝ → ℝ) : ℝ :=
  (ω / Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω), u t * Real.sin (ω * t)

lemma fourierB1_def (ω : ℝ) (u : ℝ → ℝ) :
    fourierB1 ω u = (ω / Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω), u t * Real.sin (ω * t) := by
  rfl

/-- The describing function $N_\beta(A, \omega) = (b_1 + j a_1) / A \in \mathbb{C}$ of a control
signal $u$ driven by a sinusoidal input of amplitude $A$ and frequency $\omega$. -/
noncomputable def describingFunction (A ω : ℝ) (u : ℝ → ℝ) : ℂ :=
  ((fourierB1 ω u : ℂ) + Complex.I * (fourierA1 ω u : ℂ)) / (A : ℂ)

@[simp]
lemma describingFunction_apply (A ω : ℝ) (u : ℝ → ℝ) :
    describingFunction A ω u =
      ((fourierB1 ω u : ℂ) + Complex.I * (fourierA1 ω u : ℂ)) / (A : ℂ) := by
  rfl

/-- The harmonic balance equation $N_\beta(A, \omega) P(j\omega) - 1 = 0$ coupling the controller
describing function $N_\beta(A, \omega)$ with the plant frequency response $P(j\omega)$. -/
def SatisfiesHarmonicBalance (N_β : ℝ → ℝ → ℂ) (P : ℂ → ℂ) (A ω : ℝ) : Prop :=
  N_β A ω * P (Complex.I * (ω : ℂ)) - 1 = 0

@[simp]
lemma satisfiesHarmonicBalance_iff (N_β : ℝ → ℝ → ℂ) (P : ℂ → ℂ) (A ω : ℝ) :
    SatisfiesHarmonicBalance N_β P A ω ↔ N_β A ω * P (Complex.I * (ω : ℂ)) - 1 = 0 := by
  rfl

/-! ### Section 3.2: Slow dynamics and adaptation definitions -/

/-- The multivalued signum operator
$\mathrm{Sgn} : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ defined by $\mathrm{Sgn}(x) = \{-1\}$ for
$x < 0$, $[-1, 1]$ for $x = 0$, and $\{1\}$ for $x > 0$. -/
noncomputable def setSignum (x : ℝ) : Set ℝ :=
  if x < 0 then {-1} else if x = 0 then Icc (-1) 1 else {1}

lemma setSignum_def (x : ℝ) :
    setSignum x = if x < 0 then {-1} else if x = 0 then Icc (-1) 1 else {1} := by
  rfl

@[simp]
lemma setSignum_of_lt_zero {x : ℝ} (hx : x < 0) : setSignum x = {-1} := by
  simp [setSignum, hx]

@[simp]
lemma setSignum_zero : setSignum 0 = Icc (-1) 1 := by
  simp [setSignum]

@[simp]
lemma setSignum_of_gt_zero {x : ℝ} (hx : 0 < x) : setSignum x = {1} := by
  have h1 : ¬(x < 0) := not_lt.mpr (le_of_lt hx)
  have h2 : x ≠ 0 := ne_of_gt hx
  simp [setSignum, h1, h2]

@[simp]
lemma mem_setSignum_iff {x s : ℝ} :
    s ∈ setSignum x ↔ (x < 0 ∧ s = -1) ∨ (x = 0 ∧ -1 ≤ s ∧ s ≤ 1) ∨ (0 < x ∧ s = 1) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : ¬(x = 0) := ne_of_lt hx
    have h2 : ¬(0 < x) := not_lt.mpr (le_of_lt hx)
    simp [hx, h1, h2]
  · simp
  · have h1 : ¬(x < 0) := not_lt.mpr (le_of_lt hx)
    have h2 : ¬(x = 0) := ne_of_gt hx
    simp [hx, h1, h2]

/-- Every element $s \in \mathrm{Sgn}(x)$ lies in $[-1, 1]$. -/
lemma abs_le_one_of_mem_setSignum {x s : ℝ} (hs : s ∈ setSignum x) : |s| ≤ 1 := by
  rw [mem_setSignum_iff] at hs
  rcases hs with ⟨_, rfl⟩ | ⟨_, h1, h2⟩ | ⟨_, rfl⟩
  · norm_num
  · exact abs_le.mpr ⟨h1, h2⟩
  · norm_num

/-- Odd symmetry of the multivalued signum operator:
$s \in \mathrm{Sgn}(-x) \iff -s \in \mathrm{Sgn}(x)$. -/
lemma mem_setSignum_neg_iff {x s : ℝ} :
    s ∈ setSignum (-x) ↔ -s ∈ setSignum x := by
  simp only [mem_setSignum_iff]
  constructor
  · rintro (⟨hx, rfl⟩ | ⟨hx, h1, h2⟩ | ⟨hx, rfl⟩)
    · right; right; exact ⟨neg_lt_zero.mp hx, by ring⟩
    · right; left; refine ⟨neg_eq_zero.mp hx, by linarith, by linarith⟩
    · left; exact ⟨neg_pos.mp hx, by ring⟩
  · rintro (⟨hx, hs⟩ | ⟨rfl, h1, h2⟩ | ⟨hx, hs⟩)
    · right; right; refine ⟨neg_pos.mpr hx, by linarith⟩
    · right; left; refine ⟨neg_zero, by linarith, by linarith⟩
    · left; refine ⟨neg_lt_zero.mpr hx, by linarith⟩

/-- Specification of adaptation events (Assumption 2):
$\mathcal{H} = \{\tau \in \mathbb{R} \mid \dot{y}(\tau) = 0\}$ and
$\alpha_{\mathrm{h}}(\tau) \in \mathrm{Sgn}(A^\star - y(\tau))$ for all $\tau \in \mathcal{H}$. -/
structure AdaptationEventSpec (H : Set ℝ) (y dy α_h : ℝ → ℝ) (A_star : ℝ) : Prop where
  /-- Adaptation events occur precisely at critical points $\dot{y}(\tau) = 0$. -/
  events_eq : H = {τ : ℝ | dy τ = 0}
  /-- Each adaptation event polarity lies in $\mathrm{Sgn}(A^\star - y(\tau))$. -/
  polarity_mem : ∀ τ ∈ H, α_h τ ∈ setSignum (A_star - y τ)

/-- The preceding actuation event time $\rho_\tau = \sup \{r \in \mathcal{A} \mid r \le \tau\}$
(matching $\rho_\tau = \max \{r \in \mathcal{A} \mid r \le \tau\}$ whenever the maximum exists). -/
noncomputable def precedingEvent (A : Set ℝ) (τ : ℝ) : ℝ :=
  sSup {r ∈ A | r ≤ τ}

lemma precedingEvent_def (A : Set ℝ) (τ : ℝ) :
    precedingEvent A τ = sSup {r ∈ A | r ≤ τ} := by
  rfl

/-- Whenever $r_0$ is the greatest actuation event time in $\mathcal{A}$ not exceeding $\tau$,
`precedingEvent A τ = r₀`. -/
lemma precedingEvent_eq_of_isGreatest {A : Set ℝ} {τ r₀ : ℝ}
    (h : IsGreatest {r ∈ A | r ≤ τ} r₀) :
    precedingEvent A τ = r₀ :=
  h.csSup_eq

/-- If $t_k \in \mathcal{A}$ and no actuation event lies in $(t_k, t_{k+1})$, then every time
$\tau \in [t_k, t_{k+1})$ satisfies $\rho_\tau = t_k$. -/
lemma precedingEvent_eq_of_between {A : Set ℝ} {t_k t_next τ : ℝ}
    (htk : t_k ∈ A) (hno : ∀ r ∈ A, t_k < r → t_next ≤ r)
    (hlo : t_k ≤ τ) (hhi : τ < t_next) :
    precedingEvent A τ = t_k := by
  apply precedingEvent_eq_of_isGreatest
  refine ⟨⟨htk, hlo⟩, ?_⟩
  rintro r ⟨hrA, hrτ⟩
  by_contra hlt
  have hgt : t_k < r := not_le.mp hlt
  linarith [hno r hrA hgt]

/-- The transfer function $H(s) = \gamma / (s + c)$ of the first-order low-pass adaptive unit
(Assumption 3). -/
noncomputable def adaptiveTransferFunction (γ c : ℝ) (s : ℂ) : ℂ :=
  (γ : ℂ) / (s + (c : ℂ))

@[simp]
lemma adaptiveTransferFunction_apply (γ c : ℝ) (s : ℂ) :
    adaptiveTransferFunction γ c s = (γ : ℂ) / (s + (c : ℂ)) := by
  rfl

/-- The causal impulse response $h(t) = \mathcal{L}^{-1}\{H(s)\}$ of the first-order low-pass
adaptive unit, equal to $0$ for $t \le 0$ and $\gamma e^{-c t}$ for $t > 0$. -/
noncomputable def adaptiveImpulseResponse (γ c t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else γ * Real.exp (-c * t)

lemma adaptiveImpulseResponse_def (γ c t : ℝ) :
    adaptiveImpulseResponse γ c t = if t ≤ 0 then 0 else γ * Real.exp (-c * t) := by
  rfl

@[simp]
lemma adaptiveImpulseResponse_of_nonpos (γ c : ℝ) {t : ℝ} (ht : t ≤ 0) :
    adaptiveImpulseResponse γ c t = 0 := by
  simp [adaptiveImpulseResponse, ht]

@[simp]
lemma adaptiveImpulseResponse_of_pos (γ c : ℝ) {t : ℝ} (ht : 0 < t) :
    adaptiveImpulseResponse γ c t = γ * Real.exp (-c * t) := by
  simp [adaptiveImpulseResponse, not_le.mpr ht]

/-- The first-order low-pass impulse response $h(t)$ is causal. -/
lemma isCausalImpulseResponse_adaptiveImpulseResponse (γ c : ℝ) :
    IsCausalImpulseResponse (adaptiveImpulseResponse γ c) := by
  intro t ht
  exact adaptiveImpulseResponse_of_nonpos γ c ht

end Papers.arxiv_2506_10203
