module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, Xiaolong Xu,
   "Network-Optimised Spiking Neural Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and
   Delay-Tail Control", arXiv:2510.11291 (v2), https://arxiv.org/abs/2510.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, State Projections, and Parameter Bundles for NOS Scheduling

Shared data structures, augmented-state projections, kernel/stability formulas, and parameter
bundles for Muhammad Bilal and Xiaolong Xu, *"Network-Optimised Spiking Neural Network (NOS)
Scheduling for 6G O-RAN: Spectral Margin and Delay-Tail Control"* (`arXiv:2510.11291v2`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_11291

/-! ## Section II–III: Rectified Backlog and NOS Kernel Formulas -/

/-- Rectified queue backlog $q = \varsigma [v]_+ = \varsigma \max(0, v)$. -/
@[expose] def rectifiedBacklog (ς v : ℝ) : ℝ := ς * max 0 v
lemma rectifiedBacklog_def (ς v : ℝ) : rectifiedBacklog ς v = ς * max 0 v := rfl
@[simp, grind =] lemma rectifiedBacklog_apply (ς v : ℝ) :
    rectifiedBacklog ς v = ς * max 0 v := rfl
lemma rectifiedBacklog_nonneg {ς : ℝ} (hς : 0 ≤ ς) (v : ℝ) : 0 ≤ rectifiedBacklog ς v :=
  mul_nonneg hς (le_max_left 0 v)
lemma rectifiedBacklog_le_mul_abs {ς : ℝ} (hς : 0 ≤ ς) (v : ℝ) :
    rectifiedBacklog ς v ≤ ς * |v| :=
  mul_le_mul_of_nonneg_left (max_le (abs_nonneg v) (le_abs_self v)) hς
lemma sq_rectifiedBacklog_le {ς : ℝ} (hς : 0 ≤ ς) (v : ℝ) :
    (rectifiedBacklog ς v) ^ 2 ≤ ς ^ 2 * v ^ 2 := by
  have h1 := rectifiedBacklog_nonneg hς v; have h2 := rectifiedBacklog_le_mul_abs hς v
  calc (rectifiedBacklog ς v) ^ 2 ≤ (ς * |v|) ^ 2 := pow_le_pow_left₀ h1 h2 2
    _ = ς ^ 2 * |v| ^ 2 := by ring
    _ = ς ^ 2 * v ^ 2 := by rw [sq_abs]
lemma le_rectifiedBacklog_iff {ς x v : ℝ} (hς : 0 < ς) (hx : 0 < x) :
    x ≤ rectifiedBacklog ς v ↔ x / ς ≤ v := by
  rw [rectifiedBacklog_apply, div_le_iff₀ hς]; constructor
  · intro h; rcases le_total v 0 with hv | hv
    · rw [max_eq_left hv, mul_zero] at h; linarith
    · rw [max_eq_right hv] at h; linarith
  · intro h; linarith [mul_le_mul_of_nonneg_left (le_max_right 0 v) hς.le]

/-- Saturating nonlinearity $f_{\mathrm{sat}}(v) = \frac{\alpha v^2}{1 + \kappa v^2}$. -/
@[expose] noncomputable def fSat (α κ v : ℝ) : ℝ := (α * v ^ 2) / (1 + κ * v ^ 2)
lemma fSat_def (α κ v : ℝ) : fSat α κ v = (α * v ^ 2) / (1 + κ * v ^ 2) := rfl
@[simp, grind =] lemma fSat_apply (α κ v : ℝ) : fSat α κ v = (α * v ^ 2) / (1 + κ * v ^ 2) := rfl
/-- Analytic derivative $f'_{\mathrm{sat}}(v) = \frac{2 \alpha v}{(1 + \kappa v^2)^2}$. -/
@[expose] noncomputable def fSatDeriv (α κ v : ℝ) : ℝ := (2 * α * v) / (1 + κ * v ^ 2) ^ 2
lemma fSatDeriv_def (α κ v : ℝ) : fSatDeriv α κ v = (2 * α * v) / (1 + κ * v ^ 2) ^ 2 := rfl
@[simp, grind =] lemma fSatDeriv_apply (α κ v : ℝ) :
    fSatDeriv α κ v = (2 * α * v) / (1 + κ * v ^ 2) ^ 2 := rfl
/-- Lipschitz constant $L_{\mathrm{sat}} = \frac{3\sqrt{3}}{8}\frac{\alpha}{\sqrt{\kappa}}$. -/
@[expose] noncomputable def lSat (α κ : ℝ) : ℝ := (3 * Real.sqrt 3 / 8) * (α / Real.sqrt κ)
lemma lSat_def (α κ : ℝ) : lSat α κ = (3 * Real.sqrt 3 / 8) * (α / Real.sqrt κ) := rfl
@[simp, grind =] lemma lSat_apply (α κ : ℝ) :
    lSat α κ = (3 * Real.sqrt 3 / 8) * (α / Real.sqrt κ) := rfl
/-- Effective local damping $\bar{d} = f'_{\mathrm{sat}}(v^*) + \beta - \chi$. -/
@[expose] noncomputable def effectiveDamping (α κ β χ vStar : ℝ) : ℝ :=
  fSatDeriv α κ vStar + β - χ
lemma effectiveDamping_def (α κ β χ vStar : ℝ) :
    effectiveDamping α κ β χ vStar = fSatDeriv α κ vStar + β - χ := rfl
@[simp, grind =] lemma effectiveDamping_apply (α κ β χ vStar : ℝ) :
    effectiveDamping α κ β χ vStar = fSatDeriv α κ vStar + β - χ := rfl
/-- Global Lipschitz bound $L = \max(L_{\mathrm{sat}} + |\beta - \chi| + 1, a b + a)$. -/
@[expose] noncomputable def driftLipConst (α κ β χ a b : ℝ) : ℝ :=
  max (lSat α κ + |β - χ| + 1) (a * b + a)
lemma driftLipConst_def (α κ β χ a b : ℝ) :
    driftLipConst α κ β χ a b = max (lSat α κ + |β - χ| + 1) (a * b + a) := rfl
@[simp, grind =] lemma driftLipConst_apply (α κ β χ a b : ℝ) :
    driftLipConst α κ β χ a b = max (lSat α κ + |β - χ| + 1) (a * b + a) := rfl

/-! ## Section IV: Stability Parameters and Scheduler Kind -/

/-- Zero-delay critical gain $k_\star(0) = \min(a - \bar{d}, b - \bar{d})$. -/
@[expose] def kStarZero (dBar a b : ℝ) : ℝ := min (a - dBar) (b - dBar)
lemma kStarZero_def (dBar a b : ℝ) : kStarZero dBar a b = min (a - dBar) (b - dBar) := rfl
lemma kStarZero_le_sub_left (dBar a b : ℝ) : kStarZero dBar a b ≤ a - dBar := min_le_left _ _
lemma kStarZero_le_sub_right (dBar a b : ℝ) : kStarZero dBar a b ≤ b - dBar := min_le_right _ _
@[simp, grind =] theorem lt_kStarZero_iff (dBar a b k : ℝ) :
    k < kStarZero dBar a b ↔ k < a - dBar ∧ k < b - dBar := lt_min_iff
theorem kStarZero_pos_iff (dBar a b : ℝ) : 0 < kStarZero dBar a b ↔ dBar < a ∧ dBar < b := by
  rw [lt_kStarZero_iff, sub_pos, sub_pos]
theorem kStarZero_eq_sub_left_of_le {a b : ℝ} (hab : a ≤ b) (dBar : ℝ) :
    kStarZero dBar a b = a - dBar := min_eq_left (sub_le_sub_right hab _)
theorem kStarZero_eq_sub_right_of_le {a b : ℝ} (hba : b ≤ a) (dBar : ℝ) :
    kStarZero dBar a b = b - dBar := min_eq_right (sub_le_sub_right hba _)
/-- Calibrated monotone exponential delay envelope $k_\star(\Delta) = k_0 e^{-\Delta / \tau}$. -/
@[expose] noncomputable def kStarEnvelope (k0 τCtrl Δ : ℝ) : ℝ := k0 * Real.exp (-Δ / τCtrl)
lemma kStarEnvelope_def (k0 τCtrl Δ : ℝ) :
    kStarEnvelope k0 τCtrl Δ = k0 * Real.exp (-Δ / τCtrl) := rfl
@[simp, grind =] theorem kStarEnvelope_zero (k0 τCtrl : ℝ) : kStarEnvelope k0 τCtrl 0 = k0 := by
  simp [kStarEnvelope_def]
theorem kStarEnvelope_pos {k0 : ℝ} (hk0 : 0 < k0) (τCtrl Δ : ℝ) :
    0 < kStarEnvelope k0 τCtrl Δ := mul_pos hk0 (Real.exp_pos _)
theorem kStarEnvelope_nonneg {k0 : ℝ} (hk0 : 0 ≤ k0) (τCtrl Δ : ℝ) :
    0 ≤ kStarEnvelope k0 τCtrl Δ := mul_nonneg hk0 (Real.exp_nonneg _)
/-- Perron-mode effective neighbour-spike feedback gain $k = g H \rho(W)$. -/
@[expose] noncomputable def perronFeedbackGain {N : ℕ} (g H : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    ℝ :=
  g * H * W.realSpectralRadius
lemma perronFeedbackGain_def {N : ℕ} (g H : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    perronFeedbackGain g H W = g * H * W.realSpectralRadius := rfl
/-- Global Perron-mode spectral stability margin $\delta = k_\star(\Delta) - g H \rho(W)$. -/
@[expose] noncomputable def spectralMargin {N : ℕ} (kStar g H : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    ℝ :=
  kStar - perronFeedbackGain g H W
lemma spectralMargin_def {N : ℕ} (kStar g H : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    spectralMargin kStar g H W = kStar - perronFeedbackGain g H W := rfl
@[simp, grind =] theorem spectralMargin_pos_iff {N : ℕ} (kStar g H : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    0 < spectralMargin kStar g H W ↔ perronFeedbackGain g H W < kStar := sub_pos
/-- Scheduler family $s \in \{\mathrm{NOS}, \mathrm{PF}, \mathrm{BP}\}$. -/
inductive SchedulerKind : Type | NOS | PF | BP deriving DecidableEq, Repr

/-! ## Section IV-D: Augmented State Space and Parameter Bundles -/

/-- Augmented state space $(v, u, \xi)$ for an $N$-bearer scheduler with $M$-slot delay line. -/
abbrev NOSAugmentedState (N M : ℕ) : Type :=
  (Fin N → ℝ) × (Fin N → ℝ) × (Fin M → Fin N → ℝ)
/-- Excitability vector projection $v \in \mathbb{R}^N$ from the augmented state. -/
@[expose] def stateV {N M : ℕ} (X : NOSAugmentedState N M) : Fin N → ℝ := X.1
lemma stateV_def {N M : ℕ} (X : NOSAugmentedState N M) : stateV X = X.1 := rfl
@[simp, grind =] lemma stateV_apply {N M : ℕ} (X : NOSAugmentedState N M) (i : Fin N) :
    stateV X i = X.1 i := rfl
/-- Recovery vector projection $u \in \mathbb{R}^N$ from the augmented state. -/
@[expose] def stateU {N M : ℕ} (X : NOSAugmentedState N M) : Fin N → ℝ := X.2.1
lemma stateU_def {N M : ℕ} (X : NOSAugmentedState N M) : stateU X = X.2.1 := rfl
@[simp, grind =] lemma stateU_apply {N M : ℕ} (X : NOSAugmentedState N M) (i : Fin N) :
    stateU X i = X.2.1 i := rfl
/-- Finite delay-line projection $\xi \in \mathbb{R}^{M \times N}$ from the augmented state. -/
@[expose] def stateDelayLine {N M : ℕ} (X : NOSAugmentedState N M) : Fin M → Fin N → ℝ := X.2.2
lemma stateDelayLine_def {N M : ℕ} (X : NOSAugmentedState N M) : stateDelayLine X = X.2.2 := rfl
@[simp, grind =] lemma stateDelayLine_apply {N M : ℕ} (X : NOSAugmentedState N M) (m : Fin M)
    (i : Fin N) : stateDelayLine X m i = X.2.2 m i := rfl
/-- Per-bearer rectified queue backlog $q_i = \varsigma \max(0, v_i)$ on the augmented state. -/
@[expose] def stateBacklog {N M : ℕ} (ς : ℝ) (X : NOSAugmentedState N M) (i : Fin N) : ℝ :=
  rectifiedBacklog ς (stateV X i)
lemma stateBacklog_def {N M : ℕ} (ς : ℝ) (X : NOSAugmentedState N M) (i : Fin N) :
    stateBacklog ς X i = rectifiedBacklog ς (stateV X i) := rfl
@[simp, grind =] lemma stateBacklog_apply {N M : ℕ} (ς : ℝ) (X : NOSAugmentedState N M)
    (i : Fin N) : stateBacklog ς X i = ς * max 0 (X.1 i) := rfl
lemma stateBacklog_nonneg {N M : ℕ} {ς : ℝ} (hς : 0 ≤ ς) (X : NOSAugmentedState N M)
    (i : Fin N) : 0 ≤ stateBacklog ς X i := rectifiedBacklog_nonneg hς (stateV X i)
lemma stateBacklog_le_mul_abs {N M : ℕ} {ς : ℝ} (hς : 0 ≤ ς) (X : NOSAugmentedState N M)
    (i : Fin N) : stateBacklog ς X i ≤ ς * |stateV X i| :=
  rectifiedBacklog_le_mul_abs hς (stateV X i)
lemma sq_stateBacklog_le {N M : ℕ} {ς : ℝ} (hς : 0 ≤ ς) (X : NOSAugmentedState N M)
    (i : Fin N) : (stateBacklog ς X i) ^ 2 ≤ ς ^ 2 * (stateV X i) ^ 2 :=
  sq_rectifiedBacklog_le hς (stateV X i)
/-- Per-bearer clearing-delay observable $D_i = q_i / (\mu_i^{\min} \bar{x}_i)$. -/
@[expose] noncomputable def stateDelay {N M : ℕ} (ς : ℝ) (μMin xBar : Fin N → ℝ)
    (X : NOSAugmentedState N M) (i : Fin N) : ℝ := stateBacklog ς X i / (μMin i * xBar i)
lemma stateDelay_def {N M : ℕ} (ς : ℝ) (μMin xBar : Fin N → ℝ)
    (X : NOSAugmentedState N M) (i : Fin N) :
    stateDelay ς μMin xBar X i = stateBacklog ς X i / (μMin i * xBar i) := rfl
@[simp, grind =] lemma stateDelay_apply {N M : ℕ} (ς : ℝ) (μMin xBar : Fin N → ℝ)
    (X : NOSAugmentedState N M) (i : Fin N) :
    stateDelay ς μMin xBar X i = (ς * max 0 (X.1 i)) / (μMin i * xBar i) := rfl
lemma stateDelay_nonneg {N M : ℕ} {ς : ℝ} (hς : 0 ≤ ς) {μMin xBar : Fin N → ℝ}
    {i : Fin N} (hμ : 0 ≤ μMin i) (hx : 0 ≤ xBar i) (X : NOSAugmentedState N M) :
    0 ≤ stateDelay ς μMin xBar X i :=
  div_nonneg (stateBacklog_nonneg hς X i) (mul_nonneg hμ hx)
lemma continuous_stateV_apply {N M : ℕ} (i : Fin N) :
    Continuous fun X : NOSAugmentedState N M ↦ stateV X i :=
  (continuous_apply i).comp continuous_fst
lemma measurable_stateV_apply {N M : ℕ} (i : Fin N) :
    Measurable fun X : NOSAugmentedState N M ↦ stateV X i := (continuous_stateV_apply i).measurable
lemma continuous_stateU_apply {N M : ℕ} (i : Fin N) :
    Continuous fun X : NOSAugmentedState N M ↦ stateU X i :=
  (continuous_apply i).comp (continuous_fst.comp continuous_snd)
lemma measurable_stateU_apply {N M : ℕ} (i : Fin N) :
    Measurable fun X : NOSAugmentedState N M ↦ stateU X i := (continuous_stateU_apply i).measurable
lemma continuous_stateDelayLine_apply {N M : ℕ} (m : Fin M) (i : Fin N) :
    Continuous fun X : NOSAugmentedState N M ↦ stateDelayLine X m i :=
  (continuous_apply i).comp ((continuous_apply m).comp (continuous_snd.comp continuous_snd))
lemma measurable_stateDelayLine_apply {N M : ℕ} (m : Fin M) (i : Fin N) :
    Measurable fun X : NOSAugmentedState N M ↦ stateDelayLine X m i :=
  (continuous_stateDelayLine_apply m i).measurable
lemma continuous_stateBacklog {N M : ℕ} (ς : ℝ) (i : Fin N) :
    Continuous fun X : NOSAugmentedState N M ↦ stateBacklog ς X i :=
  continuous_const.mul (continuous_const.max (continuous_stateV_apply i))
lemma measurable_stateBacklog {N M : ℕ} (ς : ℝ) (i : Fin N) :
    Measurable fun X : NOSAugmentedState N M ↦ stateBacklog ς X i :=
  (continuous_stateBacklog ς i).measurable
lemma measurable_stateDelay {N M : ℕ} (ς : ℝ) (μMin xBar : Fin N → ℝ) (i : Fin N) :
    Measurable fun X : NOSAugmentedState N M ↦ stateDelay ς μMin xBar X i :=
  (measurable_stateBacklog ς i).div_const (μMin i * xBar i)

/-- System parameter bundle for an $N$-bearer Network-Optimised Spiking (NOS) scheduler. -/
structure NOSParameters (N : ℕ) where
  /-- Queue-to-excitability scale factor $\varsigma$. -/ ς : ℝ
  /-- Saturating excitability gain $\alpha$. -/ α : ℝ
  /-- Saturation curvature $\kappa$. -/ κ : ℝ
  /-- Linear growth coefficient $\beta$. -/ β : ℝ
  /-- Centered service leak gain $\chi$. -/ χ : ℝ
  /-- Operating reference excitability $v_{\mathrm{ref}}$. -/ vRef : ℝ
  /-- Subthreshold equilibrium excitability $v^*$. -/ vStar : ℝ
  /-- Recovery credit decay rate $a$. -/ a : ℝ
  /-- Recovery sensitivity $b$. -/ b : ℝ
  /-- Post-spike excitability baseline $c$. -/ c : ℝ
  /-- Post-spike recovery increment $d$. -/ d : ℝ
  /-- Soft-reset contraction rate $\nu$. -/ ν : ℝ
  /-- Grant reset duration $\tau_{\mathrm{rst}}$. -/ τRst : ℝ
  /-- Control-loop feedback delay $\Delta$. -/ Δ : ℝ
  /-- Delay envelope time constant $\tau_{\mathrm{ctrl}}$. -/ τCtrl : ℝ
  /-- Neighbour-spike coupling gain $g$. -/ g : ℝ
  /-- Near-threshold local spike slope $H$. -/ H : ℝ
  /-- Arrival shot-noise fluctuation scale $\sigma_\eta$. -/ σEta : ℝ
  /-- Interference coupling matrix $W \in \mathbb{R}^{N \times N}$. -/ W : Matrix (Fin N) (Fin N) ℝ
  /-- Mean per-slot arrival rate vector $\lambda \in \mathbb{R}^N$. -/ lam : Fin N → ℝ
  /-- Minimum per-PRB service rate vector $\mu^{\min} \in \mathbb{R}^N$. -/ μMin : Fin N → ℝ
  /-- Mean PRB allocation vector $\bar{x} \in \mathbb{R}^N$. -/ xBar : Fin N → ℝ

/-- Effective local damping $\bar{d} = f'_{\mathrm{sat}}(v^*) + \beta - \chi$ of `P`. -/
@[expose] noncomputable def NOSParameters.dBar {N : ℕ} (P : NOSParameters N) : ℝ :=
  effectiveDamping P.α P.κ P.β P.χ P.vStar
lemma NOSParameters.dBar_def {N : ℕ} (P : NOSParameters N) :
    P.dBar = effectiveDamping P.α P.κ P.β P.χ P.vStar := rfl
/-- Global 2D local-drift Lipschitz constant $L$ of `P`. -/
@[expose] noncomputable def NOSParameters.lipConst {N : ℕ} (P : NOSParameters N) : ℝ :=
  driftLipConst P.α P.κ P.β P.χ P.a P.b
lemma NOSParameters.lipConst_def {N : ℕ} (P : NOSParameters N) :
    P.lipConst = driftLipConst P.α P.κ P.β P.χ P.a P.b := rfl
/-- Zero-delay Routh–Hurwitz critical feedback gain $k_\star(0)$ of `P`. -/
@[expose] noncomputable def NOSParameters.kStar0 {N : ℕ} (P : NOSParameters N) : ℝ :=
  kStarZero P.dBar P.a P.b
lemma NOSParameters.kStar0_def {N : ℕ} (P : NOSParameters N) :
    P.kStar0 = kStarZero P.dBar P.a P.b := rfl
/-- Delay-attenuated critical feedback gain envelope $k_\star(\Delta)$ of `P`. -/
@[expose] noncomputable def NOSParameters.kStar {N : ℕ} (P : NOSParameters N) : ℝ :=
  kStarEnvelope P.kStar0 P.τCtrl P.Δ
lemma NOSParameters.kStar_def {N : ℕ} (P : NOSParameters N) :
    P.kStar = kStarEnvelope P.kStar0 P.τCtrl P.Δ := rfl
/-- Perron-mode spectral stability margin $\delta = k_\star(\Delta) - g H \rho(W)$ of `P`. -/
@[expose] noncomputable def NOSParameters.margin {N : ℕ} (P : NOSParameters N) : ℝ :=
  spectralMargin P.kStar P.g P.H P.W
lemma NOSParameters.margin_def {N : ℕ} (P : NOSParameters N) :
    P.margin = spectralMargin P.kStar P.g P.H P.W := rfl

/-- Standing arrival, drift-regularity, and capacity assumptions for the NOS process. -/
structure NOSArrivalAndDriftAssumptions {N : ℕ} (P : NOSParameters N) : Prop where
  /-- Strictly positive arrival-moment scale $\sigma_\eta > 0$. -/ σEta_pos : 0 < P.σEta
  /-- Non-negative saturating gain $\alpha \ge 0$. -/ α_nonneg : 0 ≤ P.α
  /-- Strictly positive saturation curvature $\kappa > 0$. -/ κ_pos : 0 < P.κ
  /-- Strictly positive recovery decay rate $a > 0$. -/ a_pos : 0 < P.a
  /-- Strictly positive recovery sensitivity $b > 0$. -/ b_pos : 0 < P.b
  /-- Strictly positive soft-reset decay rate $\nu > 0$. -/ ν_pos : 0 < P.ν
  /-- Strictly positive grant reset duration $\tau_{\mathrm{rst}} > 0$. -/ τRst_pos : 0 < P.τRst
  /-- Strictly positive queue-scale conversion factor $\varsigma > 0$. -/ ς_pos : 0 < P.ς
  /-- Strictly positive local spike slope $H > 0$. -/ H_pos : 0 < P.H
  /-- Strictly positive delay-envelope time constant $\tau_{\mathrm{ctrl}} > 0$. -/
  τCtrl_pos : 0 < P.τCtrl
  /-- Non-negative coupling gain $g \ge 0$. -/ g_nonneg : 0 ≤ P.g
  /-- Non-negative control-loop delay $\Delta \ge 0$. -/ Δ_nonneg : 0 ≤ P.Δ
  /-- Non-negative interference matrix $W_{ij} \ge 0$. -/ W_nonneg : ∀ i j : Fin N, 0 ≤ P.W i j
  /-- Strictly positive service floor $\mu_i^{\min} > 0$. -/ μMin_pos : ∀ i : Fin N, 0 < P.μMin i
  /-- Strictly positive mean PRB allocation $\bar{x}_i > 0$. -/ xBar_pos : ∀ i : Fin N, 0 < P.xBar i
  /-- Mean PRB allocation bounded by $1$. -/ xBar_le_one : ∀ i : Fin N, P.xBar i ≤ 1
  /-- Non-negative mean arrival rates $\lambda_i \ge 0$. -/ lam_nonneg : ∀ i : Fin N, 0 ≤ P.lam i
  /-- Load strictly within capacity: $\lambda_i < \mu_i^{\min} \bar{x}_i$. -/
  load_lt_capacity : ∀ i : Fin N, P.lam i < P.μMin i * P.xBar i

theorem NOSArrivalAndDriftAssumptions.softResetV_contraction_factor {N : ℕ}
    {P : NOSParameters N} (hAs : NOSArrivalAndDriftAssumptions P) :
    Real.exp (-P.ν * P.τRst) < 1 := by
  rw [Real.exp_lt_one_iff]; nlinarith [hAs.ν_pos, hAs.τRst_pos]
theorem NOSArrivalAndDriftAssumptions.lipConst_pos {N : ℕ} {P : NOSParameters N}
    (hAs : NOSArrivalAndDriftAssumptions P) : 0 < P.lipConst := by
  rw [NOSParameters.lipConst_def, driftLipConst_apply, lSat_apply]
  have h1 : 0 ≤ (3 * Real.sqrt 3 / 8) * (P.α / Real.sqrt P.κ) := by
    have := hAs.α_nonneg; have := hAs.κ_pos; positivity
  have h2 : 0 ≤ |P.β - P.χ| := abs_nonneg _
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
theorem NOSArrivalAndDriftAssumptions.serviceCap_pos {N : ℕ} {P : NOSParameters N}
    (hAs : NOSArrivalAndDriftAssumptions P) (i : Fin N) : 0 < P.μMin i * P.xBar i :=
  mul_pos (hAs.μMin_pos i) (hAs.xBar_pos i)
end Papers.arxiv_2510_11291
