module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duttatreya, Ipsika Mohanty, Sanjib Dey,
   "Improved coherence time of a non-Hermitian qubit in a $\mathcal{PT}$-symmetric Environment",
   arXiv:2511.09990 (v1), https://arxiv.org/abs/2511.09990v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170298. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09990.QubitSimilarity
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower

/-!
# Section 5: Continuum Spectral-Density Decoherence and Asymptotics

Formalizes Section 5 of Duttatreya, Mohanty, and Dey (`arXiv:2511.09990v1`, `NH_open.tex`,
lines 202–265), under standard Lean axioms:

* Ohmic spectral density $\mathcal{J}(\omega) = \mathcal{A}\omega e^{-\omega/\Omega}$, continuum
  decoherence factor $\Lambda(t)$ (Eq. (21)), coherence decay $e^{-\Lambda(t)}$, and the
  Hermitian limit $\lambda(t)$ (Eq. (22)).
* Sum-of-squares factorization of the mode bracket, nonnegativity, integrability on $(0, \infty)$,
  and strict positivity for $E_1 \ne 0$, $t \ne 0$.
* Exact reduction to the Hermitian spin-boson factor at $\zeta = \delta = E_1 = 1$, vanishing of
  decoherence at the system exceptional points $|\alpha_S| = 1$, monotonicity in $|\alpha_S|$,
  and $\theta$-isotropy when $\zeta = \delta$ ($\tau = 0$).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09990

open MeasureTheory Filter Set Real
open scoped Topology

/-! ### 1. Ohmic Spectral Density and Eq. (21) / Eq. (22) Definitions -/

/-- Ohmic spectral density with exponential high-frequency cutoff:
$\mathcal{J}(\omega) = \mathcal{A} \omega e^{-\omega/\Omega}$. -/
def ohmicSpectralDensity (A Ω ω : ℝ) : ℝ :=
  A * ω * Real.exp (-ω / Ω)

/-- Unapplied definitional equality for `ohmicSpectralDensity`. -/
theorem ohmicSpectralDensity_def :
    ohmicSpectralDensity = fun A Ω ω ↦ A * ω * Real.exp (-ω / Ω) := by rfl

/-- Pointwise evaluation of `ohmicSpectralDensity`. -/
@[simp] theorem ohmicSpectralDensity_apply (A Ω ω : ℝ) :
    ohmicSpectralDensity A Ω ω = A * ω * Real.exp (-ω / Ω) := by rfl

/-- Nonnegativity of `ohmicSpectralDensity` for `0 ≤ A` and `0 ≤ ω`. -/
theorem ohmicSpectralDensity_nonneg {A Ω ω : ℝ} (hA : 0 ≤ A) (hω : 0 ≤ ω) :
    0 ≤ ohmicSpectralDensity A Ω ω := by
  rw [ohmicSpectralDensity_apply]
  exact mul_nonneg (mul_nonneg hA hω) (Real.exp_pos _).le

/-- Continuum decoherence integrand from Eq. (21) of `NH_open.tex:221–226` with
$\Gamma = \sqrt{\zeta\delta}\omega$. -/
def decoherenceIntegrand (E1 ζ δ θ A Ω K T t ω : ℝ) : ℝ :=
  (2 * E1 ^ 2 / (Real.sqrt (ζ * δ) * ω) ^ 4) * ohmicSpectralDensity A Ω ω *
    ((ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) *
        (4 * ω ^ 2 * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4) +
      (Real.sqrt (ζ * δ) * ω) ^ 2 * Real.sin (Real.sqrt (ζ * δ) * ω * t) ^ 2 +
      4 * (Real.sqrt (ζ * δ) * ω) * ω * (δ - ζ) * Real.cos θ * Real.sin θ *
        Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 * Real.sin (Real.sqrt (ζ * δ) * ω * t)) *
    Real.coth (ω / (2 * K * T))

/-- Unapplied definitional equality for `decoherenceIntegrand`. -/
theorem decoherenceIntegrand_def :
    decoherenceIntegrand = fun E1 ζ δ θ A Ω K T t ω ↦
      (2 * E1 ^ 2 / (Real.sqrt (ζ * δ) * ω) ^ 4) * ohmicSpectralDensity A Ω ω *
        ((ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) *
            (4 * ω ^ 2 * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4) +
          (Real.sqrt (ζ * δ) * ω) ^ 2 * Real.sin (Real.sqrt (ζ * δ) * ω * t) ^ 2 +
          4 * (Real.sqrt (ζ * δ) * ω) * ω * (δ - ζ) * Real.cos θ * Real.sin θ *
            Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 *
            Real.sin (Real.sqrt (ζ * δ) * ω * t)) *
        Real.coth (ω / (2 * K * T)) := by rfl

/-- Pointwise evaluation of `decoherenceIntegrand`. -/
theorem decoherenceIntegrand_apply (E1 ζ δ θ A Ω K T t ω : ℝ) :
    decoherenceIntegrand E1 ζ δ θ A Ω K T t ω =
      (2 * E1 ^ 2 / (Real.sqrt (ζ * δ) * ω) ^ 4) * ohmicSpectralDensity A Ω ω *
        ((ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) *
            (4 * ω ^ 2 * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4) +
          (Real.sqrt (ζ * δ) * ω) ^ 2 * Real.sin (Real.sqrt (ζ * δ) * ω * t) ^ 2 +
          4 * (Real.sqrt (ζ * δ) * ω) * ω * (δ - ζ) * Real.cos θ * Real.sin θ *
            Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 *
            Real.sin (Real.sqrt (ζ * δ) * ω * t)) *
        Real.coth (ω / (2 * K * T)) := by rfl

/-- Vanishing of `decoherenceIntegrand` at `t = 0`. -/
@[simp] theorem decoherenceIntegrand_zero_time (E1 ζ δ θ A Ω K T ω : ℝ) :
    decoherenceIntegrand E1 ζ δ θ A Ω K T 0 ω = 0 := by
  simp [decoherenceIntegrand_apply]

/-- Vanishing of `decoherenceIntegrand` at `E1 = 0`. -/
@[simp] theorem decoherenceIntegrand_zero_E1 (ζ δ θ A Ω K T t ω : ℝ) :
    decoherenceIntegrand 0 ζ δ θ A Ω K T t ω = 0 := by
  simp [decoherenceIntegrand_apply]

/-- Vanishing of `decoherenceIntegrand` at `A = 0`. -/
@[simp] theorem decoherenceIntegrand_zero_A (E1 ζ δ θ Ω K T t ω : ℝ) :
    decoherenceIntegrand E1 ζ δ θ 0 Ω K T t ω = 0 := by
  simp [decoherenceIntegrand_apply]

/-- Continuum decoherence factor $\Lambda(t)$ from Eq. (21) of `NH_open.tex:221–226`. -/
def decoherenceFactor (E1 ζ δ θ A Ω K T t : ℝ) : ℝ :=
  ∫ ω in Set.Ioi (0 : ℝ), decoherenceIntegrand E1 ζ δ θ A Ω K T t ω

/-- Unapplied definitional equality for `decoherenceFactor`. -/
theorem decoherenceFactor_def :
    decoherenceFactor = fun E1 ζ δ θ A Ω K T t ↦
      ∫ ω in Set.Ioi (0 : ℝ), decoherenceIntegrand E1 ζ δ θ A Ω K T t ω := by rfl

/-- Evaluation of `decoherenceFactor`. -/
theorem decoherenceFactor_apply (E1 ζ δ θ A Ω K T t : ℝ) :
    decoherenceFactor E1 ζ δ θ A Ω K T t =
      ∫ ω in Set.Ioi (0 : ℝ), decoherenceIntegrand E1 ζ δ θ A Ω K T t ω := by rfl

/-- Coherence decay profile $e^{-\Lambda(t)}$. -/
def coherenceDecay (E1 ζ δ θ A Ω K T t : ℝ) : ℝ :=
  Real.exp (-decoherenceFactor E1 ζ δ θ A Ω K T t)

/-- Unapplied definitional equality for `coherenceDecay`. -/
theorem coherenceDecay_def :
    coherenceDecay = fun E1 ζ δ θ A Ω K T t ↦
      Real.exp (-decoherenceFactor E1 ζ δ θ A Ω K T t) := by rfl

/-- Evaluation of `coherenceDecay`. -/
theorem coherenceDecay_apply (E1 ζ δ θ A Ω K T t : ℝ) :
    coherenceDecay E1 ζ δ θ A Ω K T t =
      Real.exp (-decoherenceFactor E1 ζ δ θ A Ω K T t) := by rfl

/-- Hermitian spin-boson integrand from Eq. (22) of `NH_open.tex:229`. -/
def hermitianIntegrand (A Ω K T t ω : ℝ) : ℝ :=
  (4 * A * Real.exp (-ω / Ω) / ω) * (1 - Real.cos (ω * t)) * Real.coth (ω / (2 * K * T))

/-- Unapplied definitional equality for `hermitianIntegrand`. -/
theorem hermitianIntegrand_def :
    hermitianIntegrand = fun A Ω K T t ω ↦
      (4 * A * Real.exp (-ω / Ω) / ω) * (1 - Real.cos (ω * t)) *
        Real.coth (ω / (2 * K * T)) := by rfl

/-- Pointwise evaluation of `hermitianIntegrand`. -/
@[simp] theorem hermitianIntegrand_apply (A Ω K T t ω : ℝ) :
    hermitianIntegrand A Ω K T t ω =
      (4 * A * Real.exp (-ω / Ω) / ω) * (1 - Real.cos (ω * t)) *
        Real.coth (ω / (2 * K * T)) := by rfl

/-- Hermitian spin-boson decoherence factor $\lambda(t)$ from Eq. (22) of `NH_open.tex:229`. -/
def hermitianDecoherenceFactor (A Ω K T t : ℝ) : ℝ :=
  ∫ ω in Set.Ioi (0 : ℝ), hermitianIntegrand A Ω K T t ω

/-- Unapplied definitional equality for `hermitianDecoherenceFactor`. -/
theorem hermitianDecoherenceFactor_def :
    hermitianDecoherenceFactor = fun A Ω K T t ↦
      ∫ ω in Set.Ioi (0 : ℝ), hermitianIntegrand A Ω K T t ω := by rfl

/-- Evaluation of `hermitianDecoherenceFactor`. -/
theorem hermitianDecoherenceFactor_apply (A Ω K T t : ℝ) :
    hermitianDecoherenceFactor A Ω K T t =
      ∫ ω in Set.Ioi (0 : ℝ), hermitianIntegrand A Ω K T t ω := by rfl

/-! ### 2. Hyperbolic Cotangent Bounds, Sum-of-Squares Factorization, and Integrability -/

/-- Upper bound `coth x ≤ 1 + 1 / x` for `0 < x`, proved from `1 + 2 * x ≤ exp (2 * x)`. -/
theorem coth_le_one_add_inv {x : ℝ} (hx : 0 < x) : Real.coth x ≤ 1 + 1 / x := by
  have hexp_ge : 2 * x + 1 ≤ Real.exp (2 * x) := Real.add_one_le_exp (2 * x)
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hden_pos : 0 < Real.exp (2 * x) - 1 := by linarith
  have hcoth : Real.coth x = 1 + 2 / (Real.exp (2 * x) - 1) := by
    calc Real.coth x = (Real.exp x + Real.exp (-x)) / (Real.exp x - Real.exp (-x)) := by
          rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, div_div_div_cancel_right₀ two_ne_zero]
      _ = ((Real.exp x + Real.exp (-x)) * Real.exp x) /
            ((Real.exp x - Real.exp (-x)) * Real.exp x) :=
          (mul_div_mul_right _ _ hexp_pos.ne').symm
      _ = (Real.exp (2 * x) + 1) / (Real.exp (2 * x) - 1) := by
          rw [add_mul, sub_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
            two_mul]
      _ = 1 + 2 / (Real.exp (2 * x) - 1) := by field_simp [hden_pos.ne']; ring
  rw [hcoth]
  have hdiv : 2 / (Real.exp (2 * x) - 1) ≤ 1 / x := by
    have h2 : 2 / (Real.exp (2 * x) - 1) ≤ 2 / (2 * x) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    calc 2 / (Real.exp (2 * x) - 1) ≤ 2 / (2 * x) := h2
      _ = 1 / x := by field_simp [hx.ne']
  linarith

/-- Strict lower bound `1 / x < coth x` for `0 < x`, via `1 < Real.mulCoth x`. -/
theorem inv_lt_coth {x : ℝ} (hx : 0 < x) : 1 / x < Real.coth x := by
  have h1 := Real.one_lt_mulCoth_of_ne_zero hx.ne'
  rw [Real.mulCoth_of_ne_zero hx.ne'] at h1
  exact (div_lt_iff₀' hx).mpr h1

/-- Nonnegativity of `Real.coth x` for `0 ≤ x`. -/
theorem coth_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.coth x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact (Real.coth_pos_of_pos hpos).le

/-- Linear upper bound `Real.mulCoth x ≤ x + 1` for `0 ≤ x`. -/
theorem mulCoth_le_add_one {x : ℝ} (hx : 0 ≤ x) : Real.mulCoth x ≤ x + 1 := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [Real.mulCoth_of_ne_zero hpos.ne']
    have h := mul_le_mul_of_nonneg_left (coth_le_one_add_inv hpos) hpos.le
    calc x * Real.coth x ≤ x * (1 + 1 / x) := h
      _ = x + 1 := by field_simp [hpos.ne']

/-- Sum-of-squares factorization of the trigonometric-parameter bracket in Eq. (21). -/
theorem decoherenceBracket_eq_sq_add_sq (ω Γ ζ δ θ t : ℝ) :
    (ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) *
        (4 * ω ^ 2 * Real.sin (Γ * t / 2) ^ 4) +
      Γ ^ 2 * Real.sin (Γ * t) ^ 2 +
      4 * Γ * ω * (δ - ζ) * Real.cos θ * Real.sin θ *
        Real.sin (Γ * t / 2) ^ 2 * Real.sin (Γ * t) =
      (2 * ω * ζ * Real.cos θ * Real.sin (Γ * t / 2) ^ 2 -
        Γ * Real.sin θ * Real.sin (Γ * t)) ^ 2 +
      (2 * ω * δ * Real.sin θ * Real.sin (Γ * t / 2) ^ 2 +
        Γ * Real.cos θ * Real.sin (Γ * t)) ^ 2 := by
  linear_combination -Γ ^ 2 * Real.sin (Γ * t) ^ 2 * Real.sin_sq_add_cos_sq θ

private theorem decoherenceBracket_lower_sq (ω Γ ζ δ θ t : ℝ) :
    (2 * ω * (ζ * Real.cos θ ^ 2 + δ * Real.sin θ ^ 2) * Real.sin (Γ * t / 2) ^ 2) ^ 2 ≤
      (ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) *
          (4 * ω ^ 2 * Real.sin (Γ * t / 2) ^ 4) +
        Γ ^ 2 * Real.sin (Γ * t) ^ 2 +
        4 * Γ * ω * (δ - ζ) * Real.cos θ * Real.sin θ *
          Real.sin (Γ * t / 2) ^ 2 * Real.sin (Γ * t) := by
  rw [decoherenceBracket_eq_sq_add_sq]
  set a : ℝ :=
    2 * ω * ζ * Real.cos θ * Real.sin (Γ * t / 2) ^ 2 - Γ * Real.sin θ * Real.sin (Γ * t)
  set b : ℝ :=
    2 * ω * δ * Real.sin θ * Real.sin (Γ * t / 2) ^ 2 + Γ * Real.cos θ * Real.sin (Γ * t)
  have hproj : a * Real.cos θ + b * Real.sin θ =
      2 * ω * (ζ * Real.cos θ ^ 2 + δ * Real.sin θ ^ 2) * Real.sin (Γ * t / 2) ^ 2 := by
    dsimp [a, b]; ring
  rw [← hproj]
  have hid : (a * Real.cos θ + b * Real.sin θ) ^ 2 + (a * Real.sin θ - b * Real.cos θ) ^ 2 =
      a ^ 2 + b ^ 2 := by
    calc (a * Real.cos θ + b * Real.sin θ) ^ 2 + (a * Real.sin θ - b * Real.cos θ) ^ 2
        = (a ^ 2 + b ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  linarith [sq_nonneg (a * Real.sin θ - b * Real.cos θ)]

/-- Sum-of-squares representation of `decoherenceIntegrand` for all parameters. -/
theorem decoherenceIntegrand_eq_sum_squares (E1 ζ δ θ A Ω K T t ω : ℝ) :
    decoherenceIntegrand E1 ζ δ θ A Ω K T t ω =
      (2 * E1 ^ 2 / (Real.sqrt (ζ * δ) * ω) ^ 4) * ohmicSpectralDensity A Ω ω *
        ((2 * ω * ζ * Real.cos θ * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 -
            Real.sqrt (ζ * δ) * ω * Real.sin θ * Real.sin (Real.sqrt (ζ * δ) * ω * t)) ^ 2 +
          (2 * ω * δ * Real.sin θ * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 +
            Real.sqrt (ζ * δ) * ω * Real.cos θ * Real.sin (Real.sqrt (ζ * δ) * ω * t)) ^ 2) *
        Real.coth (ω / (2 * K * T)) := by
  rw [decoherenceIntegrand_apply, decoherenceBracket_eq_sq_add_sq]

/-- Pointwise nonnegativity of `decoherenceIntegrand` on `0 ≤ ω`. -/
theorem decoherenceIntegrand_nonneg {E1 ζ δ θ A Ω K T t ω : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T) (hω : 0 ≤ ω) :
    0 ≤ decoherenceIntegrand E1 ζ δ θ A Ω K T t ω := by
  rw [decoherenceIntegrand_eq_sum_squares]
  have h1 : 0 ≤ 2 * E1 ^ 2 / (Real.sqrt (ζ * δ) * ω) ^ 4 := by positivity
  have h2 : 0 ≤ ohmicSpectralDensity A Ω ω := ohmicSpectralDensity_nonneg hA hω
  have h3 : 0 ≤ (2 * ω * ζ * Real.cos θ * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 -
      Real.sqrt (ζ * δ) * ω * Real.sin θ * Real.sin (Real.sqrt (ζ * δ) * ω * t)) ^ 2 +
      (2 * ω * δ * Real.sin θ * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 +
      Real.sqrt (ζ * δ) * ω * Real.cos θ * Real.sin (Real.sqrt (ζ * δ) * ω * t)) ^ 2 := by
    positivity
  have h4 : 0 ≤ Real.coth (ω / (2 * K * T)) :=
    coth_nonneg_of_nonneg (div_nonneg hω (mul_nonneg (mul_nonneg (by norm_num) hK) hT))
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4

/-- Pointwise nonnegativity of `hermitianIntegrand` on `0 ≤ ω`. -/
theorem hermitianIntegrand_nonneg {A Ω K T t ω : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T) (hω : 0 ≤ ω) :
    0 ≤ hermitianIntegrand A Ω K T t ω := by
  rw [hermitianIntegrand_apply]
  have h1 : 0 ≤ 4 * A * Real.exp (-ω / Ω) / ω :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) (Real.exp_pos _).le) hω
  have h2 : 0 ≤ 1 - Real.cos (ω * t) := sub_nonneg.mpr (Real.cos_le_one _)
  have h3 : 0 ≤ Real.coth (ω / (2 * K * T)) :=
    coth_nonneg_of_nonneg (div_nonneg hω (mul_nonneg (mul_nonneg (by norm_num) hK) hT))
  exact mul_nonneg (mul_nonneg h1 h2) h3

private theorem measurable_coth : Measurable Real.coth := by
  rw [funext Real.coth_def]
  exact Real.continuous_cosh.measurable.div Real.continuous_sinh.measurable

private theorem measurable_decoherenceIntegrand (E1 ζ δ θ A Ω K T t : ℝ) :
    Measurable (decoherenceIntegrand E1 ζ δ θ A Ω K T t) := by
  rw [funext (decoherenceIntegrand_apply E1 ζ δ θ A Ω K T t),
    funext (ohmicSpectralDensity_apply A Ω)]
  have hm1 : Measurable fun ω : ℝ ↦
      (2 * E1 ^ 2 / (Real.sqrt (ζ * δ) * ω) ^ 4) * (A * ω * Real.exp (-ω / Ω)) := by fun_prop
  have hm2 : Measurable fun ω : ℝ ↦
      (ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) *
          (4 * ω ^ 2 * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4) +
        (Real.sqrt (ζ * δ) * ω) ^ 2 * Real.sin (Real.sqrt (ζ * δ) * ω * t) ^ 2 +
        4 * (Real.sqrt (ζ * δ) * ω) * ω * (δ - ζ) * Real.cos θ * Real.sin θ *
          Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 *
          Real.sin (Real.sqrt (ζ * δ) * ω * t) := by fun_prop
  have hm3 : Measurable fun ω : ℝ ↦ Real.coth (ω / (2 * K * T)) :=
    measurable_coth.comp (measurable_id.div_const _)
  exact (hm1.mul hm2).mul hm3

private theorem measurable_hermitianIntegrand (A Ω K T t : ℝ) :
    Measurable (hermitianIntegrand A Ω K T t) := by
  rw [funext (hermitianIntegrand_apply A Ω K T t)]
  have hm1 : Measurable fun ω : ℝ ↦
      (4 * A * Real.exp (-ω / Ω) / ω) * (1 - Real.cos (ω * t)) := by fun_prop
  have hm2 : Measurable fun ω : ℝ ↦ Real.coth (ω / (2 * K * T)) :=
    measurable_coth.comp (measurable_id.div_const _)
  exact hm1.mul hm2

private theorem integrableOn_pow_mul_exp_neg_div (n : ℕ) {Ω : ℝ} (hΩ : 0 < Ω) :
    IntegrableOn (fun ω : ℝ ↦ ω ^ n * Real.exp (-ω / Ω)) (Set.Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := Ω⁻¹) (by positivity) (inv_pos.mpr hΩ)
  refine h.congr_fun (fun ω _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm Ω⁻¹, ← div_eq_mul_inv, neg_div]

private theorem integrableOn_ohmic_coth_bound {Ω : ℝ} (hΩ : 0 < Ω) (K T c0 c1 c2 : ℝ) :
    IntegrableOn (fun ω : ℝ ↦
      (c0 + c1 * ω + c2 * ω ^ 2) * (ω + 2 * K * T) * Real.exp (-ω / Ω)) (Set.Ioi 0) := by
  have h0 := integrableOn_pow_mul_exp_neg_div 0 hΩ
  have h1 := integrableOn_pow_mul_exp_neg_div 1 hΩ
  have h2 := integrableOn_pow_mul_exp_neg_div 2 hΩ
  have h3 := integrableOn_pow_mul_exp_neg_div 3 hΩ
  have hsum : IntegrableOn (fun ω : ℝ ↦
      (2 * K * T * c0) * (ω ^ 0 * Real.exp (-ω / Ω)) +
      (c0 + 2 * K * T * c1) * (ω ^ 1 * Real.exp (-ω / Ω)) +
      (c1 + 2 * K * T * c2) * (ω ^ 2 * Real.exp (-ω / Ω)) +
      c2 * (ω ^ 3 * Real.exp (-ω / Ω))) (Set.Ioi 0) :=
    (((h0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)).add (h3.const_mul _)
  refine hsum.congr_fun (fun ω _ ↦ ?_) measurableSet_Ioi
  ring

private theorem norm_decoherenceIntegrand_le {E1 ζ δ θ A Ω K T t ω : ℝ}
    (hζ : 0 < ζ) (hδ : 0 < δ) (hK : 0 < K) (hT : 0 < T) (hω : 0 < ω) :
    ‖decoherenceIntegrand E1 ζ δ θ A Ω K T t ω‖ ≤
      ((2 * E1 ^ 2 * |A|) * t ^ 2 +
        (2 * E1 ^ 2 * |A| * |δ - ζ|) * |t| ^ 3 * ω +
        (E1 ^ 2 * |A| * (ζ ^ 2 + δ ^ 2) / 2) * t ^ 4 * ω ^ 2) *
        (ω + 2 * K * T) * Real.exp (-ω / Ω) := by
  set Γ : ℝ := Real.sqrt (ζ * δ) * ω
  have hΓ_pos : 0 < Γ := mul_pos (Real.sqrt_pos.mpr (mul_pos hζ hδ)) hω
  have hΓ_ne : Γ ≠ 0 := hΓ_pos.ne'
  have hcoth_pos : 0 < Real.coth (ω / (2 * K * T)) :=
    Real.coth_pos_of_pos (div_pos hω (mul_pos (mul_pos two_pos hK) hT))
  have hcoth_le : Real.coth (ω / (2 * K * T)) ≤ (ω + 2 * K * T) / ω := by
    have h1 := coth_le_one_add_inv (div_pos hω (mul_pos (mul_pos two_pos hK) hT))
    calc Real.coth (ω / (2 * K * T))
        ≤ 1 + 1 / (ω / (2 * K * T)) := h1
      _ = (ω + 2 * K * T) / ω := by field_simp [hω.ne', hK.ne', hT.ne']
  have hsin_half_sq : Real.sin (Γ * t / 2) ^ 2 ≤ (Γ * t / 2) ^ 2 := Real.sin_sq_le_sq
  have hsin_half_four : Real.sin (Γ * t / 2) ^ 4 ≤ (Γ * t / 2) ^ 4 := by
    have hsq : Real.sin (Γ * t / 2) ^ 4 = (Real.sin (Γ * t / 2) ^ 2) ^ 2 := by ring
    have hsq' : (Γ * t / 2) ^ 4 = ((Γ * t / 2) ^ 2) ^ 2 := by ring
    rw [hsq, hsq']
    exact pow_le_pow_left₀ (sq_nonneg _) hsin_half_sq 2
  have hsin_sq : Real.sin (Γ * t) ^ 2 ≤ (Γ * t) ^ 2 := Real.sin_sq_le_sq
  have hsin_abs : |Real.sin (Γ * t)| ≤ |Γ * t| := Real.abs_sin_le_abs
  have hangle : ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2 ≤ ζ ^ 2 + δ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.cos_sq_le_one θ) (sq_nonneg ζ)
    have h2 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) (sq_nonneg δ)
    linarith
  have hcs : |Real.cos θ * Real.sin θ| ≤ 1 := by
    rw [abs_mul]
    calc |Real.cos θ| * |Real.sin θ| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hbr_abs :
      |(ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) *
          (4 * ω ^ 2 * Real.sin (Γ * t / 2) ^ 4) +
        Γ ^ 2 * Real.sin (Γ * t) ^ 2 +
        4 * Γ * ω * (δ - ζ) * Real.cos θ * Real.sin θ *
          Real.sin (Γ * t / 2) ^ 2 * Real.sin (Γ * t)| ≤
      (ζ ^ 2 + δ ^ 2) * (4 * ω ^ 2 * (Γ * t / 2) ^ 4) +
        Γ ^ 2 * (Γ * t) ^ 2 +
        4 * Γ * ω * |δ - ζ| * ((Γ * t / 2) ^ 2 * (Γ * |t|)) := by
    have ht1 : |(ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) *
        (4 * ω ^ 2 * Real.sin (Γ * t / 2) ^ 4)| ≤
        (ζ ^ 2 + δ ^ 2) * (4 * ω ^ 2 * (Γ * t / 2) ^ 4) := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul hangle
        (mul_le_mul_of_nonneg_left hsin_half_four (by positivity))
        (by positivity) (by positivity)
    have ht2 : |Γ ^ 2 * Real.sin (Γ * t) ^ 2| ≤ Γ ^ 2 * (Γ * t) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hsin_sq (sq_nonneg _)
    have ht3 : |4 * Γ * ω * (δ - ζ) * Real.cos θ * Real.sin θ *
        Real.sin (Γ * t / 2) ^ 2 * Real.sin (Γ * t)| ≤
        4 * Γ * ω * |δ - ζ| * ((Γ * t / 2) ^ 2 * (Γ * |t|)) := by
      have hrewrite : 4 * Γ * ω * (δ - ζ) * Real.cos θ * Real.sin θ *
          Real.sin (Γ * t / 2) ^ 2 * Real.sin (Γ * t) =
          (4 * Γ * ω) * (δ - ζ) * (Real.cos θ * Real.sin θ) *
            (Real.sin (Γ * t / 2) ^ 2 * Real.sin (Γ * t)) := by ring
      rw [hrewrite, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 4 * Γ * ω)]
      have hprod : |Real.sin (Γ * t / 2) ^ 2 * Real.sin (Γ * t)| ≤
          (Γ * t / 2) ^ 2 * (Γ * |t|) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hΓt : |Γ * t| = Γ * |t| := by rw [abs_mul, abs_of_pos hΓ_pos]
        exact mul_le_mul hsin_half_sq (hsin_abs.trans_eq hΓt) (abs_nonneg _) (by positivity)
      calc 4 * Γ * ω * |δ - ζ| * |Real.cos θ * Real.sin θ| *
            |Real.sin (Γ * t / 2) ^ 2 * Real.sin (Γ * t)|
          ≤ 4 * Γ * ω * |δ - ζ| * 1 * ((Γ * t / 2) ^ 2 * (Γ * |t|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcs (by positivity)) hprod
              (abs_nonneg _) (by positivity)
        _ = 4 * Γ * ω * |δ - ζ| * ((Γ * t / 2) ^ 2 * (Γ * |t|)) := by ring
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
  rw [Real.norm_eq_abs, decoherenceIntegrand_apply, ohmicSpectralDensity_apply]
  change |(2 * E1 ^ 2 / Γ ^ 4) * (A * ω * Real.exp (-ω / Ω)) *
      ((ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) *
          (4 * ω ^ 2 * Real.sin (Γ * t / 2) ^ 4) +
        Γ ^ 2 * Real.sin (Γ * t) ^ 2 +
        4 * Γ * ω * (δ - ζ) * Real.cos θ * Real.sin θ *
          Real.sin (Γ * t / 2) ^ 2 * Real.sin (Γ * t)) *
      Real.coth (ω / (2 * K * T))| ≤ _
  rw [abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * E1 ^ 2 / Γ ^ 4),
    abs_of_pos hcoth_pos]
  have hohmic : |A * ω * Real.exp (-ω / Ω)| = |A| * ω * Real.exp (-ω / Ω) := by
    rw [abs_mul, abs_mul, abs_of_pos hω, abs_of_pos (Real.exp_pos _)]
  rw [hohmic]
  calc (2 * E1 ^ 2 / Γ ^ 4) * (|A| * ω * Real.exp (-ω / Ω)) * _ * Real.coth (ω / (2 * K * T))
      ≤ (2 * E1 ^ 2 / Γ ^ 4) * (|A| * ω * Real.exp (-ω / Ω)) *
          ((ζ ^ 2 + δ ^ 2) * (4 * ω ^ 2 * (Γ * t / 2) ^ 4) +
            Γ ^ 2 * (Γ * t) ^ 2 +
            4 * Γ * ω * |δ - ζ| * ((Γ * t / 2) ^ 2 * (Γ * |t|))) *
          ((ω + 2 * K * T) / ω) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbr_abs (by positivity)) hcoth_le
          hcoth_pos.le (by positivity)
    _ = ((2 * E1 ^ 2 * |A|) * t ^ 2 +
          (2 * E1 ^ 2 * |A| * |δ - ζ|) * |t| ^ 3 * ω +
          (E1 ^ 2 * |A| * (ζ ^ 2 + δ ^ 2) / 2) * t ^ 4 * ω ^ 2) *
          (ω + 2 * K * T) * Real.exp (-ω / Ω) := by
        have ht_cub : |t| ^ 3 = t ^ 2 * |t| := by rw [← sq_abs t]; ring
        rw [ht_cub]
        field_simp [hΓ_ne, hω.ne']
        ring

/-- Integrability on `(0, ∞)` of the continuum decoherence integrand Eq. (21). -/
theorem decoherenceIntegrand_integrableOn {E1 ζ δ θ A Ω K T t : ℝ}
    (hζ : 0 < ζ) (hδ : 0 < δ) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    IntegrableOn (decoherenceIntegrand E1 ζ δ θ A Ω K T t) (Set.Ioi 0) := by
  refine (integrableOn_ohmic_coth_bound hΩ K T
    ((2 * E1 ^ 2 * |A|) * t ^ 2)
    ((2 * E1 ^ 2 * |A| * |δ - ζ|) * |t| ^ 3)
    ((E1 ^ 2 * |A| * (ζ ^ 2 + δ ^ 2) / 2) * t ^ 4)).mono'
    (measurable_decoherenceIntegrand E1 ζ δ θ A Ω K T t).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 0 < ω)
  exact norm_decoherenceIntegrand_le hζ hδ hK hT hω

/-- Integrability on `(0, ∞)` of `ohmicSpectralDensity A Ω ω * coth(ω / (2KT))`. -/
theorem ohmicSpectralDensity_mul_coth_integrableOn (A : ℝ) {Ω K T : ℝ}
    (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    IntegrableOn (fun ω : ℝ ↦ ohmicSpectralDensity A Ω ω * Real.coth (ω / (2 * K * T)))
      (Set.Ioi 0) := by
  have hmeas : Measurable fun ω : ℝ ↦
      ohmicSpectralDensity A Ω ω * Real.coth (ω / (2 * K * T)) := by
    rw [funext (ohmicSpectralDensity_apply A Ω)]
    exact (by fun_prop : Measurable fun ω : ℝ ↦ A * ω * Real.exp (-ω / Ω)).mul
      (measurable_coth.comp (measurable_id.div_const _))
  refine (integrableOn_ohmic_coth_bound hΩ K T |A| 0 0).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 0 < ω)
  have hcoth_pos : 0 < Real.coth (ω / (2 * K * T)) :=
    Real.coth_pos_of_pos (div_pos hω (mul_pos (mul_pos two_pos hK) hT))
  have hcoth_le : Real.coth (ω / (2 * K * T)) ≤ (ω + 2 * K * T) / ω := by
    have h1 := coth_le_one_add_inv (div_pos hω (mul_pos (mul_pos two_pos hK) hT))
    calc Real.coth (ω / (2 * K * T)) ≤ 1 + 1 / (ω / (2 * K * T)) := h1
      _ = (ω + 2 * K * T) / ω := by field_simp [hω.ne', hK.ne', hT.ne']
  rw [Real.norm_eq_abs, ohmicSpectralDensity_apply, abs_mul, abs_mul, abs_mul,
    abs_of_pos hω, abs_of_pos (Real.exp_pos _), abs_of_pos hcoth_pos]
  calc |A| * ω * Real.exp (-ω / Ω) * Real.coth (ω / (2 * K * T))
      ≤ |A| * ω * Real.exp (-ω / Ω) * ((ω + 2 * K * T) / ω) :=
        mul_le_mul_of_nonneg_left hcoth_le (by positivity)
    _ = (|A| + 0 * ω + 0 * ω ^ 2) * (ω + 2 * K * T) * Real.exp (-ω / Ω) := by
        field_simp [hω.ne']; ring

/-- Vanishing of `decoherenceFactor` at `t = 0`. -/
@[simp] theorem decoherenceFactor_zero_time (E1 ζ δ θ A Ω K T : ℝ) :
    decoherenceFactor E1 ζ δ θ A Ω K T 0 = 0 := by
  simp [decoherenceFactor_apply]

/-- Initial coherence `coherenceDecay` at `t = 0` equals `1`. -/
@[simp] theorem coherenceDecay_zero_time (E1 ζ δ θ A Ω K T : ℝ) :
    coherenceDecay E1 ζ δ θ A Ω K T 0 = 1 := by
  simp [coherenceDecay_apply]

/-- Vanishing of `decoherenceFactor` when `E1 = 0`. -/
@[simp] theorem decoherenceFactor_zero_E1 (ζ δ θ A Ω K T t : ℝ) :
    decoherenceFactor 0 ζ δ θ A Ω K T t = 0 := by
  simp [decoherenceFactor_apply]

/-- Constant unit coherence `coherenceDecay = 1` when `E1 = 0`. -/
@[simp] theorem coherenceDecay_zero_E1 (ζ δ θ A Ω K T t : ℝ) :
    coherenceDecay 0 ζ δ θ A Ω K T t = 1 := by
  simp [coherenceDecay_apply]

/-- Vanishing of `decoherenceFactor` when `A = 0`. -/
@[simp] theorem decoherenceFactor_zero_A (E1 ζ δ θ Ω K T t : ℝ) :
    decoherenceFactor E1 ζ δ θ 0 Ω K T t = 0 := by
  simp [decoherenceFactor_apply]

/-- Constant unit coherence `coherenceDecay = 1` when `A = 0`. -/
@[simp] theorem coherenceDecay_zero_A (E1 ζ δ θ Ω K T t : ℝ) :
    coherenceDecay E1 ζ δ θ 0 Ω K T t = 1 := by
  simp [coherenceDecay_apply]

/-- Nonnegativity of `decoherenceFactor` for `0 ≤ A`, `0 ≤ K`, `0 ≤ T`. -/
theorem decoherenceFactor_nonneg {E1 ζ δ θ A Ω K T t : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T) :
    0 ≤ decoherenceFactor E1 ζ δ θ A Ω K T t := by
  rw [decoherenceFactor_apply]
  refine setIntegral_nonneg measurableSet_Ioi fun ω (hω : 0 < ω) ↦ ?_
  exact decoherenceIntegrand_nonneg hA hK hT hω.le

/-- `coherenceDecay` is always strictly positive. -/
theorem coherenceDecay_pos (E1 ζ δ θ A Ω K T t : ℝ) :
    0 < coherenceDecay E1 ζ δ θ A Ω K T t := by
  rw [coherenceDecay_apply]
  exact Real.exp_pos _

/-- Upper bound `coherenceDecay ≤ 1` for `0 ≤ A`, `0 ≤ K`, `0 ≤ T`. -/
theorem coherenceDecay_le_one {E1 ζ δ θ A Ω K T t : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T) :
    coherenceDecay E1 ζ δ θ A Ω K T t ≤ 1 := by
  rw [coherenceDecay_apply, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (decoherenceFactor_nonneg hA hK hT)

/-- Nonnegativity of `hermitianDecoherenceFactor` for `0 ≤ A`, `0 ≤ K`, `0 ≤ T`. -/
theorem hermitianDecoherenceFactor_nonneg {A Ω K T t : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T) :
    0 ≤ hermitianDecoherenceFactor A Ω K T t := by
  rw [hermitianDecoherenceFactor_apply]
  refine setIntegral_nonneg measurableSet_Ioi fun ω (hω : 0 < ω) ↦ ?_
  exact hermitianIntegrand_nonneg hA hK hT hω.le

/-- Strict positivity `0 < decoherenceFactor` when `E1 ≠ 0`, `t ≠ 0`, and all physical scale
parameters are positive. -/
theorem decoherenceFactor_pos {E1 ζ δ θ A Ω K T t : ℝ}
    (hE1 : E1 ≠ 0) (ht : t ≠ 0) (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T)
    (hζ : 0 < ζ) (hδ : 0 < δ) :
    0 < decoherenceFactor E1 ζ δ θ A Ω K T t := by
  set L : ℝ := Real.sqrt (ζ * δ) * |t|
  have hL : 0 < L := mul_pos (Real.sqrt_pos.mpr (mul_pos hζ hδ)) (abs_pos.mpr ht)
  set a : ℝ := Real.pi / (2 * L)
  set b : ℝ := Real.pi / L
  have ha : 0 < a := div_pos Real.pi_pos (mul_pos two_pos hL)
  have hab : a < b := by dsimp [a, b]; gcongr; linarith
  set m : ℝ := min ζ δ
  have hm : 0 < m := lt_min hζ hδ
  have hang : ∀ φ : ℝ, m ≤ ζ * Real.cos φ ^ 2 + δ * Real.sin φ ^ 2 := fun φ ↦ by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left ζ δ) (sq_nonneg (Real.cos φ))
    have h2 := mul_le_mul_of_nonneg_right (min_le_right ζ δ) (sq_nonneg (Real.sin φ))
    calc m = min ζ δ * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
      _ ≤ δ * Real.sin φ ^ 2 + ζ * Real.cos φ ^ 2 := by linarith
      _ = ζ * Real.cos φ ^ 2 + δ * Real.sin φ ^ 2 := add_comm _ _
  set c : ℝ := (2 * E1 ^ 2 / (Real.sqrt (ζ * δ) * b) ^ 4) * (A * a * Real.exp (-b / Ω)) *
    (4 * a ^ 2 * m ^ 2 * (1 / 16))
  have hc : 0 < c := by positivity
  have hsub : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ) := fun ω hω ↦ ha.trans hω.1
  have hint_full : IntegrableOn (decoherenceIntegrand E1 ζ δ θ A Ω K T t) (Set.Ioi 0) :=
    decoherenceIntegrand_integrableOn hζ hδ hΩ hK hT
  have hint_sub : IntegrableOn (decoherenceIntegrand E1 ζ δ θ A Ω K T t) (Set.Ioo a b) :=
    hint_full.mono_set hsub
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioo a b) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hle_on : ∀ ω ∈ Set.Ioo a b, c ≤ decoherenceIntegrand E1 ζ δ θ A Ω K T t ω := by
    intro ω ⟨hωa, hωb⟩
    have hω : 0 < ω := ha.trans hωa
    have hsin_ge : 1 / 2 ≤ |Real.sin (Real.sqrt (ζ * δ) * ω * t / 2)| := by
      have harg_lo : Real.pi / 4 < L * ω / 2 := by
        have : L * a / 2 = Real.pi / 4 := by dsimp [a]; field_simp [hL.ne']; norm_num
        linarith [mul_lt_mul_of_pos_left hωa (by positivity : 0 < L / 2)]
      have harg_hi : L * ω / 2 < Real.pi / 2 := by
        have : L * b / 2 = Real.pi / 2 := by dsimp [b]; field_simp [hL.ne']
        linarith [mul_lt_mul_of_pos_left hωb (by positivity : 0 < L / 2)]
      have hjor := Real.mul_le_sin (by linarith [Real.pi_pos]) harg_hi.le
      have hhalf : 1 / 2 ≤ 2 / Real.pi * (L * ω / 2) := by
        calc (1 / 2 : ℝ) = 2 / Real.pi * (Real.pi / 4) := by field_simp [Real.pi_ne_zero]; norm_num
          _ ≤ 2 / Real.pi * (L * ω / 2) :=
            mul_le_mul_of_nonneg_left harg_lo.le (by positivity)
      have hsin_eq : |Real.sin (Real.sqrt (ζ * δ) * ω * t / 2)| = Real.sin (L * ω / 2) := by
        have hsin_nonneg : 0 ≤ Real.sin (L * ω / 2) := by linarith
        rcases le_or_gt 0 t with ht0 | ht0
        · have hL_eq : L * ω / 2 = Real.sqrt (ζ * δ) * ω * t / 2 := by
            dsimp [L]; rw [abs_of_nonneg ht0]; ring
          rw [← hL_eq, abs_of_nonneg hsin_nonneg]
        · have hL_eq : -(L * ω / 2) = Real.sqrt (ζ * δ) * ω * t / 2 := by
            dsimp [L]; rw [abs_of_neg ht0]; ring
          rw [← hL_eq, Real.sin_neg, abs_neg, abs_of_nonneg hsin_nonneg]
      rw [hsin_eq]; linarith
    have hbr := decoherenceBracket_lower_sq ω (Real.sqrt (ζ * δ) * ω) ζ δ θ t
    have hbr_ge : 4 * a ^ 2 * m ^ 2 * (1 / 16) ≤
        (ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) *
            (4 * ω ^ 2 * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4) +
          (Real.sqrt (ζ * δ) * ω) ^ 2 * Real.sin (Real.sqrt (ζ * δ) * ω * t) ^ 2 +
          4 * (Real.sqrt (ζ * δ) * ω) * ω * (δ - ζ) * Real.cos θ * Real.sin θ *
            Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 *
            Real.sin (Real.sqrt (ζ * δ) * ω * t) := by
      have h1 : 2 * a * m * (1 / 4) ≤ 2 * ω * (ζ * Real.cos θ ^ 2 + δ * Real.sin θ ^ 2) *
          Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 := by
        have hsin2 : 1 / 4 ≤ Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num) hsin_ge 2
          rw [sq_abs] at this; norm_num at this; exact this
        have hprod1 : a * m ≤ ω * (ζ * Real.cos θ ^ 2 + δ * Real.sin θ ^ 2) :=
          mul_le_mul hωa.le (hang θ) hm.le hω.le
        have hprod2 : (2 * a * m) * (1 / 4) ≤
            (2 * ω * (ζ * Real.cos θ ^ 2 + δ * Real.sin θ ^ 2)) *
              Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 :=
          mul_le_mul (by linarith) hsin2 (by norm_num) (by positivity)
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      have heq : (2 * a * m * (1 / 4)) ^ 2 = 4 * a ^ 2 * m ^ 2 * (1 / 16) := by ring
      rw [heq] at hsq
      exact hsq.trans hbr
    have hpre : 2 * E1 ^ 2 / (Real.sqrt (ζ * δ) * b) ^ 4 ≤
        2 * E1 ^ 2 / (Real.sqrt (ζ * δ) * ω) ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hωb.le (Real.sqrt_nonneg _)) 4)
    have hohmic : A * a * Real.exp (-b / Ω) ≤ ohmicSpectralDensity A Ω ω := by
      rw [ohmicSpectralDensity_apply]
      have hexp : Real.exp (-b / Ω) ≤ Real.exp (-ω / Ω) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hΩ.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hωa.le hA.le) hexp (Real.exp_pos _).le
        (by positivity)
    have hcoth : 1 ≤ Real.coth (ω / (2 * K * T)) :=
      (Real.one_lt_coth_of_pos (div_pos hω (mul_pos (mul_pos two_pos hK) hT))).le
    have hohmic_nn : 0 ≤ ohmicSpectralDensity A Ω ω := ohmicSpectralDensity_nonneg hA.le hω.le
    have hpre_nn : 0 ≤ (2 * E1 ^ 2 / (Real.sqrt (ζ * δ) * ω) ^ 4) * ohmicSpectralDensity A Ω ω :=
      mul_nonneg (by positivity) hohmic_nn
    rw [decoherenceIntegrand_apply]
    calc c = (2 * E1 ^ 2 / (Real.sqrt (ζ * δ) * b) ^ 4) * (A * a * Real.exp (-b / Ω)) *
            (4 * a ^ 2 * m ^ 2 * (1 / 16)) * 1 := by ring
      _ ≤ (2 * E1 ^ 2 / (Real.sqrt (ζ * δ) * ω) ^ 4) * ohmicSpectralDensity A Ω ω * _ *
            Real.coth (ω / (2 * K * T)) := by
          refine mul_le_mul ?_ hcoth zero_le_one
            (mul_nonneg hpre_nn ((by positivity : 0 ≤ 4 * a ^ 2 * m ^ 2 * (1 / 16)).trans hbr_ge))
          refine mul_le_mul ?_ hbr_ge (by positivity) hpre_nn
          exact mul_le_mul hpre hohmic (by positivity) (by positivity)
  have hint_pos : 0 < ∫ ω in Set.Ioo a b, decoherenceIntegrand E1 ζ δ θ A Ω K T t ω := by
    have hconst_val : ∫ _ in Set.Ioo a b, c = (b - a) * c := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le]
    have hmono := setIntegral_mono_on hconst_int hint_sub measurableSet_Ioo hle_on
    rw [hconst_val] at hmono
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) hc) hmono
  have hmono_set : ∫ ω in Set.Ioo a b, decoherenceIntegrand E1 ζ δ θ A Ω K T t ω ≤
      ∫ ω in Set.Ioi 0, decoherenceIntegrand E1 ζ δ θ A Ω K T t ω := by
    refine setIntegral_mono_set hint_full ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 0 < ω)
    exact decoherenceIntegrand_nonneg hA.le hK.le hT.le hω.le
  rw [decoherenceFactor_apply]
  exact lt_of_lt_of_le hint_pos hmono_set

/-! ### 3. Hermitian Limit (Eq. (22)), System Non-Hermiticity, Exceptional Point, and Isotropy -/

/-- Exact integrand reduction from Eq. (21) to Eq. (22) at `ζ = 1`, `δ = 1`, `E1 = 1`. -/
theorem decoherenceIntegrand_hermitian_limit (θ A Ω K T t : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    decoherenceIntegrand 1 1 1 θ A Ω K T t ω = hermitianIntegrand A Ω K T t ω := by
  rw [decoherenceIntegrand_apply, ohmicSpectralDensity_apply, hermitianIntegrand_apply]
  have hsq : Real.sqrt (1 * 1) = 1 := by simp
  rw [hsq]
  have hsin2 : Real.sin (1 * ω * t) =
      2 * Real.sin (1 * ω * t / 2) * Real.cos (1 * ω * t / 2) := by
    simpa [two_mul, add_div] using Real.sin_two_mul (1 * ω * t / 2)
  have hhalf : 2 * Real.sin (ω * t / 2) ^ 2 = 1 - Real.cos (ω * t) := by
    rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]; ring
  have hbr : (1 ^ 2 * Real.cos θ ^ 2 + 1 ^ 2 * Real.sin θ ^ 2) *
        (4 * ω ^ 2 * Real.sin (1 * ω * t / 2) ^ 4) +
      (1 * ω) ^ 2 * Real.sin (1 * ω * t) ^ 2 +
      4 * (1 * ω) * ω * (1 - 1) * Real.cos θ * Real.sin θ *
        Real.sin (1 * ω * t / 2) ^ 2 * Real.sin (1 * ω * t) =
      2 * ω ^ 2 * (1 - Real.cos (ω * t)) := by
    rw [hsin2, one_mul]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hsc : Real.sin (ω * t / 2) ^ 2 + Real.cos (ω * t / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (ω * t / 2)
    calc (1 ^ 2 * Real.cos θ ^ 2 + 1 ^ 2 * Real.sin θ ^ 2) *
          (4 * ω ^ 2 * Real.sin (ω * t / 2) ^ 4) +
        ω ^ 2 * (2 * Real.sin (ω * t / 2) * Real.cos (ω * t / 2)) ^ 2 +
        4 * ω * ω * (1 - 1) * Real.cos θ * Real.sin θ *
          Real.sin (ω * t / 2) ^ 2 *
          (2 * Real.sin (ω * t / 2) * Real.cos (ω * t / 2))
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (4 * ω ^ 2 * Real.sin (ω * t / 2) ^ 4) +
          4 * ω ^ 2 * Real.sin (ω * t / 2) ^ 2 * Real.cos (ω * t / 2) ^ 2 := by ring
      _ = 4 * ω ^ 2 * Real.sin (ω * t / 2) ^ 2 *
            (Real.sin (ω * t / 2) ^ 2 + Real.cos (ω * t / 2) ^ 2) := by rw [hcs]; ring
      _ = 2 * ω ^ 2 * (2 * Real.sin (ω * t / 2) ^ 2) := by rw [hsc]; ring
      _ = 2 * ω ^ 2 * (1 - Real.cos (ω * t)) := by rw [hhalf]
  rw [hbr]
  field_simp [hω]
  ring

/-- Hermitian spin-boson limit Eq. (22) (`NH_open.tex:227–230`): at `ζ = 1`, `δ = 1`, `E1 = 1`,
`decoherenceFactor` equals `hermitianDecoherenceFactor` for all `θ`. -/
theorem decoherenceFactor_hermitian_limit (θ A Ω K T t : ℝ) :
    decoherenceFactor 1 1 1 θ A Ω K T t = hermitianDecoherenceFactor A Ω K T t := by
  rw [decoherenceFactor_apply, hermitianDecoherenceFactor_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun ω (hω : 0 < ω) ↦
    decoherenceIntegrand_hermitian_limit θ A Ω K T t hω.ne'

/-- Integrability on `(0, ∞)` of the Hermitian integrand in Eq. (22). -/
theorem hermitianIntegrand_integrableOn (A : ℝ) {Ω K T : ℝ} (hΩ : 0 < Ω) (hK : 0 < K)
    (hT : 0 < T) (t : ℝ) :
    IntegrableOn (hermitianIntegrand A Ω K T t) (Set.Ioi 0) := by
  refine (decoherenceIntegrand_integrableOn (E1 := 1) (θ := 0) one_pos one_pos hΩ hK hT).congr_fun
    (fun ω (hω : 0 < ω) ↦ decoherenceIntegrand_hermitian_limit 0 A Ω K T t hω.ne')
    measurableSet_Ioi

/-- Strict positivity `0 < hermitianDecoherenceFactor` when `t ≠ 0` and `A, Ω, K, T > 0`. -/
theorem hermitianDecoherenceFactor_pos {A Ω K T t : ℝ}
    (ht : t ≠ 0) (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    0 < hermitianDecoherenceFactor A Ω K T t := by
  rw [← decoherenceFactor_hermitian_limit 0 A Ω K T t]
  exact decoherenceFactor_pos one_ne_zero ht hA hΩ hK hT one_pos one_pos

/-- Vanishing of `hermitianDecoherenceFactor` at `t = 0`. -/
@[simp] theorem hermitianDecoherenceFactor_zero_time (A Ω K T : ℝ) :
    hermitianDecoherenceFactor A Ω K T 0 = 0 := by
  rw [← decoherenceFactor_hermitian_limit 0 A Ω K T 0, decoherenceFactor_zero_time]

/-- Quadratic dependence of `decoherenceIntegrand` on the qubit eigenvalue scale `E1`. -/
theorem decoherenceIntegrand_eq_mul_sq (E1 ζ δ θ A Ω K T t ω : ℝ) :
    decoherenceIntegrand E1 ζ δ θ A Ω K T t ω =
      E1 ^ 2 * decoherenceIntegrand 1 ζ δ θ A Ω K T t ω := by
  simp only [decoherenceIntegrand_apply]
  ring

/-- Quadratic dependence `Λ(E1, ...) = E1^2 * Λ(1, ...)` of `decoherenceFactor`. -/
theorem decoherenceFactor_eq_mul_sq (E1 ζ δ θ A Ω K T t : ℝ) :
    decoherenceFactor E1 ζ δ θ A Ω K T t =
      E1 ^ 2 * decoherenceFactor 1 ζ δ θ A Ω K T t := by
  rw [decoherenceFactor_apply, decoherenceFactor_apply, ← integral_const_mul]
  congr 1; ext ω; exact decoherenceIntegrand_eq_mul_sq E1 ζ δ θ A Ω K T t ω

/-- Exceptional-point vanishing (`NH_open.tex:259`): at `|αS| = 1`, `decoherenceFactor` vanishes
identically for all environment parameters `(ζ, δ, θ)` and all times `t`. -/
theorem decoherenceFactor_exceptional {αS : ℝ} (hα : |αS| = 1)
    (ζ δ θ A Ω K T t : ℝ) :
    decoherenceFactor (qubitE1 αS) ζ δ θ A Ω K T t = 0 := by
  have hE1 : qubitE1 αS = 0 := by
    rw [qubitE1_apply, show αS ^ 2 = |αS| ^ 2 from (sq_abs αS).symm, hα]; norm_num
  rw [hE1, decoherenceFactor_zero_E1]

/-- Exceptional-point coherence preservation: at `|αS| = 1`, `coherenceDecay = 1`. -/
theorem coherenceDecay_exceptional {αS : ℝ} (hα : |αS| = 1)
    (ζ δ θ A Ω K T t : ℝ) :
    coherenceDecay (qubitE1 αS) ζ δ θ A Ω K T t = 1 := by
  rw [coherenceDecay_apply, decoherenceFactor_exceptional hα, neg_zero, Real.exp_zero]

/-- Monotonicity in system non-Hermiticity (`Fig. 2a`): for `|αS₁| ≤ |αS₂| ≤ 1`, larger system
non-Hermiticity yields a smaller decoherence factor. -/
theorem decoherenceFactor_mono_abs_alphaS {αS₁ αS₂ ζ δ θ A Ω K T t : ℝ}
    (h12 : |αS₁| ≤ |αS₂|) (h2 : |αS₂| ≤ 1) (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T) :
    decoherenceFactor (qubitE1 αS₂) ζ δ θ A Ω K T t ≤
      decoherenceFactor (qubitE1 αS₁) ζ δ θ A Ω K T t := by
  rw [decoherenceFactor_eq_mul_sq (qubitE1 αS₂), decoherenceFactor_eq_mul_sq (qubitE1 αS₁)]
  have hsq1 : qubitE1 αS₁ ^ 2 = 1 - αS₁ ^ 2 := by
    rw [qubitE1_apply, Real.sq_sqrt]
    have hle : αS₁ ^ 2 ≤ 1 := by
      rw [← sq_abs αS₁]; exact pow_le_one₀ (abs_nonneg _) (h12.trans h2)
    linarith
  have hsq2 : qubitE1 αS₂ ^ 2 = 1 - αS₂ ^ 2 := by
    rw [qubitE1_apply, Real.sq_sqrt]
    have hle : αS₂ ^ 2 ≤ 1 := by rw [← sq_abs αS₂]; exact pow_le_one₀ (abs_nonneg _) h2
    linarith
  have hE : qubitE1 αS₂ ^ 2 ≤ qubitE1 αS₁ ^ 2 := by
    rw [hsq1, hsq2]
    have hsq_le : αS₁ ^ 2 ≤ αS₂ ^ 2 := by
      rw [← sq_abs αS₁, ← sq_abs αS₂]
      exact pow_le_pow_left₀ (abs_nonneg _) h12 2
    linarith
  exact mul_le_mul_of_nonneg_right hE (decoherenceFactor_nonneg hA hK hT)

/-- Monotonicity of coherence decay in system non-Hermiticity (`Fig. 2a`): for `|αS₁| ≤ |αS₂| ≤ 1`,
`coherenceDecay` increases with `|αS|`. -/
theorem coherenceDecay_mono_abs_alphaS {αS₁ αS₂ ζ δ θ A Ω K T t : ℝ}
    (h12 : |αS₁| ≤ |αS₂|) (h2 : |αS₂| ≤ 1) (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T) :
    coherenceDecay (qubitE1 αS₁) ζ δ θ A Ω K T t ≤
      coherenceDecay (qubitE1 αS₂) ζ δ θ A Ω K T t := by
  rw [coherenceDecay_apply, coherenceDecay_apply, Real.exp_le_exp, neg_le_neg_iff]
  exact decoherenceFactor_mono_abs_alphaS h12 h2 hA hK hT

/-- Strict monotonicity of `decoherenceFactor` in system non-Hermiticity (`|αS₁| < |αS₂| ≤ 1`)
when `t ≠ 0` and all physical scale parameters are positive. -/
theorem decoherenceFactor_strictMono_abs_alphaS {αS₁ αS₂ ζ δ θ A Ω K T t : ℝ}
    (h12 : |αS₁| < |αS₂|) (h2 : |αS₂| ≤ 1) (ht : t ≠ 0)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) (hζ : 0 < ζ) (hδ : 0 < δ) :
    decoherenceFactor (qubitE1 αS₂) ζ δ θ A Ω K T t <
      decoherenceFactor (qubitE1 αS₁) ζ δ θ A Ω K T t := by
  rw [decoherenceFactor_eq_mul_sq (qubitE1 αS₂), decoherenceFactor_eq_mul_sq (qubitE1 αS₁)]
  have hsq1 : qubitE1 αS₁ ^ 2 = 1 - αS₁ ^ 2 := by
    rw [qubitE1_apply, Real.sq_sqrt]
    have hle : αS₁ ^ 2 ≤ 1 := by
      rw [← sq_abs αS₁]; exact pow_le_one₀ (abs_nonneg _) (h12.le.trans h2)
    linarith
  have hsq2 : qubitE1 αS₂ ^ 2 = 1 - αS₂ ^ 2 := by
    rw [qubitE1_apply, Real.sq_sqrt]
    have hle : αS₂ ^ 2 ≤ 1 := by rw [← sq_abs αS₂]; exact pow_le_one₀ (abs_nonneg _) h2
    linarith
  have hE : qubitE1 αS₂ ^ 2 < qubitE1 αS₁ ^ 2 := by
    rw [hsq1, hsq2]
    have hsq_lt : αS₁ ^ 2 < αS₂ ^ 2 := by
      rw [← sq_abs αS₁, ← sq_abs αS₂]
      exact pow_lt_pow_left₀ h12 (abs_nonneg _) two_ne_zero
    linarith
  exact mul_lt_mul_of_pos_right hE (decoherenceFactor_pos one_ne_zero ht hA hΩ hK hT hζ hδ)

/-- Strict monotonicity of `coherenceDecay` in system non-Hermiticity (`|αS₁| < |αS₂| ≤ 1`). -/
theorem coherenceDecay_strictMono_abs_alphaS {αS₁ αS₂ ζ δ θ A Ω K T t : ℝ}
    (h12 : |αS₁| < |αS₂|) (h2 : |αS₂| ≤ 1) (ht : t ≠ 0)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) (hζ : 0 < ζ) (hδ : 0 < δ) :
    coherenceDecay (qubitE1 αS₁) ζ δ θ A Ω K T t <
      coherenceDecay (qubitE1 αS₂) ζ δ θ A Ω K T t := by
  rw [coherenceDecay_apply, coherenceDecay_apply, Real.exp_lt_exp, neg_lt_neg_iff]
  exact decoherenceFactor_strictMono_abs_alphaS h12 h2 ht hA hΩ hK hT hζ hδ

/-- Isotropy in `θ` of `decoherenceIntegrand` whenever `ζ = δ` (in particular at `τ = 0`,
`NH_open.tex:259`). -/
theorem decoherenceIntegrand_eq_of_zeta_eq_delta (E1 ζ θ₁ θ₂ A Ω K T t ω : ℝ) :
    decoherenceIntegrand E1 ζ ζ θ₁ A Ω K T t ω =
      decoherenceIntegrand E1 ζ ζ θ₂ A Ω K T t ω := by
  simp only [decoherenceIntegrand_apply, sub_self, mul_zero, zero_mul, add_zero]
  have h1 : ζ ^ 2 * Real.cos θ₁ ^ 2 + ζ ^ 2 * Real.sin θ₁ ^ 2 = ζ ^ 2 := by
    linear_combination ζ ^ 2 * Real.cos_sq_add_sin_sq θ₁
  have h2 : ζ ^ 2 * Real.cos θ₂ ^ 2 + ζ ^ 2 * Real.sin θ₂ ^ 2 = ζ ^ 2 := by
    linear_combination ζ ^ 2 * Real.cos_sq_add_sin_sq θ₂
  rw [h1, h2]

/-- Isotropy in `θ` of `decoherenceFactor` whenever `ζ = δ` (`τ = 0`, `NH_open.tex:259`). -/
theorem decoherenceFactor_eq_of_zeta_eq_delta (E1 ζ θ₁ θ₂ A Ω K T t : ℝ) :
    decoherenceFactor E1 ζ ζ θ₁ A Ω K T t = decoherenceFactor E1 ζ ζ θ₂ A Ω K T t := by
  rw [decoherenceFactor_apply, decoherenceFactor_apply]
  congr 1; ext ω; exact decoherenceIntegrand_eq_of_zeta_eq_delta E1 ζ θ₁ θ₂ A Ω K T t ω

/-- Isotropy in `θ` of `coherenceDecay` whenever `ζ = δ` (`τ = 0`, `NH_open.tex:259`). -/
theorem coherenceDecay_eq_of_zeta_eq_delta (E1 ζ θ₁ θ₂ A Ω K T t : ℝ) :
    coherenceDecay E1 ζ ζ θ₁ A Ω K T t = coherenceDecay E1 ζ ζ θ₂ A Ω K T t := by
  rw [coherenceDecay_apply, coherenceDecay_apply, decoherenceFactor_eq_of_zeta_eq_delta]

/-- At `ζ = 1`, `δ = 1` (`τ = 0`), `decoherenceFactor` equals
`E1^2 * hermitianDecoherenceFactor`. -/
theorem decoherenceFactor_tau_zero (E1 θ A Ω K T t : ℝ) :
    decoherenceFactor E1 1 1 θ A Ω K T t = E1 ^ 2 * hermitianDecoherenceFactor A Ω K T t := by
  rw [decoherenceFactor_eq_mul_sq, decoherenceFactor_hermitian_limit]

/-! ### 4. Exact Angle Specializations and Optimality of $\theta = \pi/2$ -/

private theorem sqrt_mul_pow_four {ζ δ ω : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ) :
    (Real.sqrt (ζ * δ) * ω) ^ 4 = ζ ^ 2 * δ ^ 2 * ω ^ 4 ∧
      (Real.sqrt (ζ * δ) * ω) ^ 2 = ζ * δ * ω ^ 2 := by
  have hsq : Real.sqrt (ζ * δ) ^ 2 = ζ * δ := Real.sq_sqrt (mul_pos hζ hδ).le
  refine ⟨?_, by rw [mul_pow, hsq]⟩
  rw [mul_pow, show Real.sqrt (ζ * δ) ^ 4 = (Real.sqrt (ζ * δ) ^ 2) ^ 2 by ring, hsq]; ring

/-- Exact integrand specialization at $\theta = \pi/2$ for positive `ζ, δ, ω`. -/
theorem decoherenceIntegrand_pi_div_two {E1 ζ δ A Ω K T t ω : ℝ}
    (hζ : 0 < ζ) (hδ : 0 < δ) (hω : 0 < ω) :
    decoherenceIntegrand E1 ζ δ (Real.pi / 2) A Ω K T t ω =
      2 * E1 ^ 2 * ohmicSpectralDensity A Ω ω *
        (4 * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4 / (ζ ^ 2 * ω ^ 2) +
          Real.sin (Real.sqrt (ζ * δ) * ω * t) ^ 2 / (ζ * δ * ω ^ 2)) *
        Real.coth (ω / (2 * K * T)) := by
  obtain ⟨h4, h2⟩ := sqrt_mul_pow_four (ω := ω) hζ hδ
  rw [decoherenceIntegrand_apply, Real.cos_pi_div_two, Real.sin_pi_div_two, h4, h2]
  field_simp [hζ.ne', hδ.ne', hω.ne']; ring

/-- Exact integrand specialization at $\theta = 0$ for positive `ζ, δ, ω`. -/
theorem decoherenceIntegrand_zero_angle {E1 ζ δ A Ω K T t ω : ℝ}
    (hζ : 0 < ζ) (hδ : 0 < δ) (hω : 0 < ω) :
    decoherenceIntegrand E1 ζ δ 0 A Ω K T t ω =
      2 * E1 ^ 2 * ohmicSpectralDensity A Ω ω *
        (4 * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4 / (δ ^ 2 * ω ^ 2) +
          Real.sin (Real.sqrt (ζ * δ) * ω * t) ^ 2 / (ζ * δ * ω ^ 2)) *
        Real.coth (ω / (2 * K * T)) := by
  obtain ⟨h4, h2⟩ := sqrt_mul_pow_four (ω := ω) hζ hδ
  rw [decoherenceIntegrand_apply, Real.cos_zero, Real.sin_zero, h4, h2]
  field_simp [hζ.ne', hδ.ne', hω.ne']; ring

/-- The decoherence integrand at $\theta = \pi$ coincides pointwise with $\theta = 0$. -/
theorem decoherenceIntegrand_pi_eq_zero (E1 ζ δ A Ω K T t ω : ℝ) :
    decoherenceIntegrand E1 ζ δ Real.pi A Ω K T t ω =
      decoherenceIntegrand E1 ζ δ 0 A Ω K T t ω := by
  simp [decoherenceIntegrand_apply]

/-- The continuum decoherence factor at $\theta = \pi$ equals that at $\theta = 0$. -/
theorem decoherenceFactor_pi_eq_zero (E1 ζ δ A Ω K T t : ℝ) :
    decoherenceFactor E1 ζ δ Real.pi A Ω K T t = decoherenceFactor E1 ζ δ 0 A Ω K T t := by
  simp only [decoherenceFactor_apply, decoherenceIntegrand_pi_eq_zero]

/-- The coherence decay at $\theta = \pi$ equals that at $\theta = 0$. -/
theorem coherenceDecay_pi_eq_zero (E1 ζ δ A Ω K T t : ℝ) :
    coherenceDecay E1 ζ δ Real.pi A Ω K T t = coherenceDecay E1 ζ δ 0 A Ω K T t := by
  rw [coherenceDecay_apply, coherenceDecay_apply, decoherenceFactor_pi_eq_zero]

private theorem decoherenceIntegrand_zero_sub_pi_div_two {E1 ζ δ A Ω K T t ω : ℝ}
    (hζ : 0 < ζ) (hδ : 0 < δ) (hω : 0 < ω) :
    decoherenceIntegrand E1 ζ δ 0 A Ω K T t ω -
        decoherenceIntegrand E1 ζ δ (Real.pi / 2) A Ω K T t ω =
      (4 / δ ^ 2 - 4 / ζ ^ 2) * (2 * E1 ^ 2 * ohmicSpectralDensity A Ω ω *
        (Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4 / ω ^ 2) *
        Real.coth (ω / (2 * K * T))) := by
  rw [decoherenceIntegrand_zero_angle hζ hδ hω, decoherenceIntegrand_pi_div_two hζ hδ hω]
  field_simp [hζ.ne', hδ.ne', hω.ne']; ring

/-- Pointwise optimality of $\theta = \pi/2$ over $\theta = 0$ whenever `0 < δ ≤ ζ`. -/
theorem decoherenceIntegrand_pi_div_two_le_zero {E1 ζ δ A Ω K T t ω : ℝ}
    (hδ : 0 < δ) (hδζ : δ ≤ ζ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T) (hω : 0 < ω) :
    decoherenceIntegrand E1 ζ δ (Real.pi / 2) A Ω K T t ω ≤
      decoherenceIntegrand E1 ζ δ 0 A Ω K T t ω := by
  have hζ : 0 < ζ := hδ.trans_le hδζ
  rw [← sub_nonneg, decoherenceIntegrand_zero_sub_pi_div_two hζ hδ hω]
  have h1 : 0 ≤ 4 / δ ^ 2 - 4 / ζ ^ 2 := by rw [sub_nonneg]; gcongr
  have h2 := ohmicSpectralDensity_nonneg hA hω.le (Ω := Ω)
  have h3 := coth_nonneg_of_nonneg (div_nonneg hω.le (mul_nonneg (mul_nonneg two_pos.le hK) hT))
  positivity

/-- Optimality of $\theta = \pi/2$ over $\theta = 0$ for `decoherenceFactor` (`Fig. 5`). -/
theorem decoherenceFactor_pi_div_two_le_zero {E1 ζ δ A Ω K T t : ℝ}
    (hδ : 0 < δ) (hδζ : δ ≤ ζ) (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    decoherenceFactor E1 ζ δ (Real.pi / 2) A Ω K T t ≤
      decoherenceFactor E1 ζ δ 0 A Ω K T t := by
  have hζ : 0 < ζ := hδ.trans_le hδζ; rw [decoherenceFactor_apply, decoherenceFactor_apply]
  exact setIntegral_mono_on (decoherenceIntegrand_integrableOn hζ hδ hΩ hK hT)
    (decoherenceIntegrand_integrableOn hζ hδ hΩ hK hT) measurableSet_Ioi fun ω (hω : 0 < ω) ↦
    decoherenceIntegrand_pi_div_two_le_zero hδ hδζ hA hK.le hT.le hω

/-- Optimality of $\theta = \pi/2$ over $\theta = \pi$ for `decoherenceFactor` (`Fig. 5`). -/
theorem decoherenceFactor_pi_div_two_le_pi {E1 ζ δ A Ω K T t : ℝ}
    (hδ : 0 < δ) (hδζ : δ ≤ ζ) (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    decoherenceFactor E1 ζ δ (Real.pi / 2) A Ω K T t ≤
      decoherenceFactor E1 ζ δ Real.pi A Ω K T t :=
  (decoherenceFactor_pi_eq_zero ..).symm ▸ decoherenceFactor_pi_div_two_le_zero hδ hδζ hA hΩ hK hT

/-- Maximal coherence at $\theta = \pi/2$ compared to $\theta = 0$ (`Fig. 5`). -/
theorem coherenceDecay_zero_le_pi_div_two {E1 ζ δ A Ω K T t : ℝ}
    (hδ : 0 < δ) (hδζ : δ ≤ ζ) (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    coherenceDecay E1 ζ δ 0 A Ω K T t ≤ coherenceDecay E1 ζ δ (Real.pi / 2) A Ω K T t := by
  rw [coherenceDecay_apply, coherenceDecay_apply, Real.exp_le_exp, neg_le_neg_iff]
  exact decoherenceFactor_pi_div_two_le_zero hδ hδζ hA hΩ hK hT

/-- Maximal coherence at $\theta = \pi/2$ compared to $\theta = \pi$ (`Fig. 5`). -/
theorem coherenceDecay_pi_le_pi_div_two {E1 ζ δ A Ω K T t : ℝ}
    (hδ : 0 < δ) (hδζ : δ ≤ ζ) (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    coherenceDecay E1 ζ δ Real.pi A Ω K T t ≤ coherenceDecay E1 ζ δ (Real.pi / 2) A Ω K T t :=
  (coherenceDecay_pi_eq_zero ..).symm ▸ coherenceDecay_zero_le_pi_div_two hδ hδζ hA hΩ hK hT

private theorem sin_abs_mul_sq {c t ω : ℝ} :
    Real.sin (c * |t| * ω / 2) ^ 2 = Real.sin (c * ω * t / 2) ^ 2 := by
  rcases abs_choice t with h | h
  · rw [h, mul_right_comm c t ω]
  · rw [h, show c * -t * ω / 2 = -(c * ω * t / 2) by ring, Real.sin_neg, neg_sq]

/-- Strict optimality of $\theta = \pi/2$ over $\theta = 0$ for `decoherenceFactor` (`Fig. 5`)
whenever `0 < δ < ζ`, `E1 ≠ 0`, `t ≠ 0`, and `0 < A, Ω, K, T`. -/
theorem decoherenceFactor_pi_div_two_lt_zero {E1 ζ δ A Ω K T t : ℝ}
    (hδ : 0 < δ) (hδζ : δ < ζ) (hE1 : E1 ≠ 0) (ht : t ≠ 0)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    decoherenceFactor E1 ζ δ (Real.pi / 2) A Ω K T t <
      decoherenceFactor E1 ζ δ 0 A Ω K T t := by
  have hζ : 0 < ζ := hδ.trans hδζ
  set L := Real.sqrt (ζ * δ) * |t|; set a := Real.pi / (2 * L); set b := Real.pi / L
  have hL : 0 < L := mul_pos (Real.sqrt_pos.mpr (mul_pos hζ hδ)) (abs_pos.mpr ht)
  have ha : 0 < a := by positivity
  have hab : a < b := by dsimp [a, b]; gcongr; linarith
  have hcoeff : 0 < 4 / δ ^ 2 - 4 / ζ ^ 2 := by rw [sub_pos]; gcongr
  set c := (4 / δ ^ 2 - 4 / ζ ^ 2) *
    (2 * E1 ^ 2 * (A * a * Real.exp (-b / Ω)) * ((1 / 16 : ℝ) / b ^ 2))
  set f := decoherenceIntegrand E1 ζ δ (Real.pi / 2) A Ω K T t
  set g := decoherenceIntegrand E1 ζ δ 0 A Ω K T t
  have hi (θ : ℝ) :=
    decoherenceIntegrand_integrableOn (E1 := E1) (θ := θ) (A := A) (t := t) hζ hδ hΩ hK hT
  have hsub : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ) := fun _ hω ↦ ha.trans hω.1
  have hIoo : (b - a) * c ≤ ∫ ω in Set.Ioo a b, g ω - f ω := by
    refine (by simp [Real.volume_real_Ioo_of_le hab.le] :
      (b - a) * c = ∫ _ in Set.Ioo a b, c).trans_le
      (setIntegral_mono_on (integrableOn_const (C := c) (hs := measure_Ioo_lt_top.ne))
        (((hi 0).sub (hi _)).mono_set hsub) measurableSet_Ioo fun ω hω ↦ ?_)
    have hω0 : 0 < ω := ha.trans hω.1
    rw [show g ω - f ω = _ from decoherenceIntegrand_zero_sub_pi_div_two hζ hδ hω0]
    have hhalf : 1 / 2 ≤ Real.sin (L * ω / 2) := by
      have hlo : Real.pi / 4 ≤ L * ω / 2 := by
        dsimp [a] at hω; linarith [(div_lt_iff₀ (by positivity)).mp hω.1]
      have hhi : L * ω / 2 ≤ Real.pi / 2 := by
        dsimp [b] at hω; linarith [(lt_div_iff₀ hL).mp hω.2]
      calc (1 / 2 : ℝ) = 2 / Real.pi * (Real.pi / 4) := by field_simp [Real.pi_ne_zero]; norm_num
        _ ≤ 2 / Real.pi * (L * ω / 2) := by gcongr
        _ ≤ Real.sin (L * ω / 2) := Real.mul_le_sin (by positivity) hhi
    have hsin4 : (1 / 16 : ℝ) ≤ Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4 := by
      have h2 : (1 / 4 : ℝ) ≤ Real.sin (L * ω / 2) ^ 2 := by nlinarith
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
        ← (sin_abs_mul_sq : Real.sin (L * ω / 2) ^ 2 = _)]; nlinarith
    have hohmic : A * a * Real.exp (-b / Ω) ≤ ohmicSpectralDensity A Ω ω := by
      rw [ohmicSpectralDensity_apply]; gcongr; exacts [hω.1.le, hω.2.le]
    have hcoth := (Real.one_lt_coth_of_pos (div_pos hω0 (mul_pos (mul_pos two_pos hK) hT))).le
    have hohmic_nn := ohmicSpectralDensity_nonneg hA.le hω0.le (Ω := Ω)
    refine mul_le_mul_of_nonneg_left ((mul_one _).symm.trans_le ?_) hcoeff.le
    gcongr; exact hω.2.le
  rw [← sub_pos, decoherenceFactor_apply, decoherenceFactor_apply,
    ← integral_sub (hi 0) (hi (Real.pi / 2))]
  exact (mul_pos (sub_pos.mpr hab) (by positivity)).trans_le (hIoo.trans
    (setIntegral_mono_set ((hi 0).sub (hi _)) (ae_restrict_of_forall_mem measurableSet_Ioi
      fun ω (hω : 0 < ω) ↦ sub_nonneg.mpr (decoherenceIntegrand_pi_div_two_le_zero
        hδ hδζ.le hA.le hK.le hT.le hω)) hsub.eventuallySubset))

/-- Strict optimality of $\theta = \pi/2$ over $\theta = \pi$ (`Fig. 5`). -/
theorem decoherenceFactor_pi_div_two_lt_pi {E1 ζ δ A Ω K T t : ℝ}
    (hδ : 0 < δ) (hδζ : δ < ζ) (hE1 : E1 ≠ 0) (ht : t ≠ 0)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    decoherenceFactor E1 ζ δ (Real.pi / 2) A Ω K T t <
      decoherenceFactor E1 ζ δ Real.pi A Ω K T t :=
  (decoherenceFactor_pi_eq_zero ..).symm ▸
    decoherenceFactor_pi_div_two_lt_zero hδ hδζ hE1 ht hA hΩ hK hT

/-- Strictly greater coherence at $\theta = \pi/2$ than at $\theta = 0$ (`Fig. 5`). -/
theorem coherenceDecay_zero_lt_pi_div_two {E1 ζ δ A Ω K T t : ℝ}
    (hδ : 0 < δ) (hδζ : δ < ζ) (hE1 : E1 ≠ 0) (ht : t ≠ 0)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    coherenceDecay E1 ζ δ 0 A Ω K T t < coherenceDecay E1 ζ δ (Real.pi / 2) A Ω K T t := by
  rw [coherenceDecay_apply, coherenceDecay_apply, Real.exp_lt_exp, neg_lt_neg_iff]
  exact decoherenceFactor_pi_div_two_lt_zero hδ hδζ hE1 ht hA hΩ hK hT

/-- Strictly greater coherence at $\theta = \pi/2$ than at $\theta = \pi$ (`Fig. 5`). -/
theorem coherenceDecay_pi_lt_pi_div_two {E1 ζ δ A Ω K T t : ℝ}
    (hδ : 0 < δ) (hδζ : δ < ζ) (hE1 : E1 ≠ 0) (ht : t ≠ 0)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    coherenceDecay E1 ζ δ Real.pi A Ω K T t < coherenceDecay E1 ζ δ (Real.pi / 2) A Ω K T t :=
  (coherenceDecay_pi_eq_zero ..).symm ▸
    coherenceDecay_zero_lt_pi_div_two hδ hδζ hE1 ht hA hΩ hK hT

/-! ### 5. System Non-Hermiticity Advantage -/

/-- System non-Hermiticity (`|αS| ≤ 1`) reduces `decoherenceFactor` compared to `E1 = 1`. -/
theorem decoherenceFactor_systemNH_le_hermitian {αS ζ δ θ A Ω K T t : ℝ}
    (hα : |αS| ≤ 1) (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T) :
    decoherenceFactor (qubitE1 αS) ζ δ θ A Ω K T t ≤ decoherenceFactor 1 ζ δ θ A Ω K T t := by
  simpa [qubitE1_apply] using decoherenceFactor_mono_abs_alphaS
    (αS₁ := 0) (αS₂ := αS) (by simp) hα hA hK hT

/-- System non-Hermiticity (`|αS| ≤ 1`) increases `coherenceDecay` compared to `E1 = 1`. -/
theorem coherenceDecay_hermitian_le_systemNH {αS ζ δ θ A Ω K T t : ℝ}
    (hα : |αS| ≤ 1) (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T) :
    coherenceDecay 1 ζ δ θ A Ω K T t ≤ coherenceDecay (qubitE1 αS) ζ δ θ A Ω K T t := by
  rw [coherenceDecay_apply, coherenceDecay_apply, Real.exp_le_exp, neg_le_neg_iff]
  exact decoherenceFactor_systemNH_le_hermitian hα hA hK hT

/-- Strict reduction of `decoherenceFactor` under nonzero system non-Hermiticity. -/
theorem decoherenceFactor_systemNH_lt_hermitian {αS ζ δ θ A Ω K T t : ℝ}
    (hα0 : 0 < |αS|) (hα : |αS| ≤ 1) (ht : t ≠ 0)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) (hζ : 0 < ζ) (hδ : 0 < δ) :
    decoherenceFactor (qubitE1 αS) ζ δ θ A Ω K T t < decoherenceFactor 1 ζ δ θ A Ω K T t := by
  simpa [qubitE1_apply] using decoherenceFactor_strictMono_abs_alphaS
    (αS₁ := 0) (αS₂ := αS) (by simpa using hα0) hα ht hA hΩ hK hT hζ hδ

/-- Strict enhancement of `coherenceDecay` under nonzero system non-Hermiticity. -/
theorem coherenceDecay_hermitian_lt_systemNH {αS ζ δ θ A Ω K T t : ℝ}
    (hα0 : 0 < |αS|) (hα : |αS| ≤ 1) (ht : t ≠ 0)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) (hζ : 0 < ζ) (hδ : 0 < δ) :
    coherenceDecay 1 ζ δ θ A Ω K T t < coherenceDecay (qubitE1 αS) ζ δ θ A Ω K T t := by
  rw [coherenceDecay_apply, coherenceDecay_apply, Real.exp_lt_exp, neg_lt_neg_iff]
  exact decoherenceFactor_systemNH_lt_hermitian hα0 hα ht hA hΩ hK hT hζ hδ

/-! ### 6. Large Bath Non-Hermiticity Limit at $\theta = \pi/2$ -/

private theorem mul_coth_div_le {ω K T : ℝ} (hω : 0 < ω) (hK : 0 < K) (hT : 0 < T) :
    ω * Real.coth (ω / (2 * K * T)) ≤ ω + 2 * K * T := by
  have h1 := coth_le_one_add_inv (div_pos hω (mul_pos (mul_pos two_pos hK) hT))
  have h2 : Real.coth (ω / (2 * K * T)) ≤ (ω + 2 * K * T) / ω :=
    h1.trans_eq (by field_simp [hω.ne', hK.ne', hT.ne'])
  exact (mul_le_mul_of_nonneg_left h2 hω.le).trans_eq (by field_simp [hω.ne'])

private theorem decoherenceIntegrand_pi_div_two_le {E1 ζ δ A Ω K T t ω B C : ℝ}
    (hζ : 0 < ζ) (hδ : 0 < δ) (hω : 0 < ω) (hA : 0 ≤ A) (hK : 0 < K) (hT : 0 < T)
    (hB : 4 * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4 / (ζ ^ 2 * ω ^ 2) +
      Real.sin (Real.sqrt (ζ * δ) * ω * t) ^ 2 / (ζ * δ * ω ^ 2) ≤ B)
    (hC : 2 * E1 ^ 2 * A * B * (ω + 2 * K * T) * Real.exp (-ω / Ω) ≤ C) :
    decoherenceIntegrand E1 ζ δ (Real.pi / 2) A Ω K T t ω ≤ C := by
  have hcoth := mul_coth_div_le hω hK hT
  have hcoth_nn : 0 ≤ ω * Real.coth (ω / (2 * K * T)) :=
    mul_nonneg hω.le (coth_nonneg_of_nonneg (by positivity))
  set br := 4 * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4 / (ζ ^ 2 * ω ^ 2) +
    Real.sin (Real.sqrt (ζ * δ) * ω * t) ^ 2 / (ζ * δ * ω ^ 2)
  have hB_nn : 0 ≤ B := (by positivity : 0 ≤ br).trans hB
  rw [decoherenceIntegrand_pi_div_two hζ hδ hω, ohmicSpectralDensity_apply]
  calc 2 * E1 ^ 2 * (A * ω * Real.exp (-ω / Ω)) * br * Real.coth (ω / (2 * K * T))
      = 2 * E1 ^ 2 * A * br * (ω * Real.coth (ω / (2 * K * T))) * Real.exp (-ω / Ω) := by ring
    _ ≤ 2 * E1 ^ 2 * A * B * (ω + 2 * K * T) * Real.exp (-ω / Ω) := by gcongr
    _ ≤ C := hC

/-- Explicit `O(ζ^(-1/3))` upper bound on `decoherenceFactor` at $\theta = \pi/2$ (`ζ ≥ 1`). -/
theorem decoherenceFactor_pi_div_two_le_rpow {E1 δ A Ω K T t : ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ζ : ℝ}, 1 ≤ ζ →
      decoherenceFactor E1 ζ δ (Real.pi / 2) A Ω K T t ≤ C * ζ ^ (-(1 / 3 : ℝ)) := by
  set C₁ := 2 * E1 ^ 2 * A * (δ ^ 2 * t ^ 4 / 4 + t ^ 2) * (1 + 2 * K * T)
  set g : ℝ → ℝ := fun ω ↦ (ω + 2 * K * T) * Real.exp (-ω / Ω)
  have hg_int : IntegrableOn g (Ioi 0) := (integrableOn_ohmic_coth_bound hΩ K T 1 0 0).congr_fun
    (fun ω _ ↦ by dsimp [g]; ring) measurableSet_Ioi
  set M := ∫ ω in Set.Ioi (0 : ℝ), g ω
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun ω (h : 0 < ω) ↦ by positivity
  set C₂ := 2 * E1 ^ 2 * A * (4 + 1 / δ) * M
  refine ⟨C₁ + C₂, by positivity, fun {ζ} hζ1 ↦ ?_⟩
  have hζ : 0 < ζ := zero_lt_one.trans_le hζ1; set ε := ζ ^ (-(1 / 3 : ℝ))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hζ _
  have hε_le : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hζ1 (by norm_num)
  have hε_inv : 1 / (ζ * ε ^ 2) = ε := by
    dsimp [ε]; rw [one_div, mul_inv, sq, mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg hζ.le,
      ← Real.rpow_add hζ, ← Real.rpow_add hζ]; norm_num
  set f := decoherenceIntegrand E1 ζ δ (Real.pi / 2) A Ω K T t
  have hf := decoherenceIntegrand_integrableOn (E1 := E1) (θ := Real.pi / 2)
    (A := A) (t := t) hζ hδ hΩ hK hT
  have hsub1 : Set.Ioo (0 : ℝ) ε ⊆ Set.Ioi 0 := fun _ h ↦ h.1
  have hsub2 : Set.Ici ε ⊆ Set.Ioi (0 : ℝ) := fun _ h ↦ hε_pos.trans_le h
  have hsplit : ∫ ω in Ioi 0, f ω = (∫ ω in Ioo 0 ε, f ω) + ∫ ω in Ici ε, f ω := by
    rw [← Ioo_union_Ici_eq_Ioi hε_pos]; exact setIntegral_union
      (disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2) measurableSet_Ici
      (hf.mono_set hsub1) (hf.mono_set hsub2)
  have hpart1 : ∫ ω in Set.Ioo 0 ε, f ω ≤ C₁ * ε := by
    refine ((setIntegral_mono_on (hf.mono_set hsub1)
      (integrableOn_const (C := C₁) (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
      fun ω ⟨hω0, hωε⟩ ↦ ?_).trans_eq
      (by simp [Real.volume_real_Ioo_of_le hε_pos.le])).trans_eq (mul_comm ε C₁)
    set Γ := Real.sqrt (ζ * δ) * ω; obtain ⟨hΓ4, hΓ2⟩ := sqrt_mul_pow_four (ω := ω) hζ hδ
    have ht1 : 4 * Real.sin (Γ * t / 2) ^ 4 / (ζ ^ 2 * ω ^ 2) ≤ δ ^ 2 * t ^ 4 / 4 := by
      have h4 : Real.sin (Γ * t / 2) ^ 4 ≤ (Γ * t / 2) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) Real.sin_sq_le_sq 2
      calc _ ≤ 4 * (Γ * t / 2) ^ 4 / (ζ ^ 2 * ω ^ 2) := by gcongr
        _ = δ ^ 2 * t ^ 4 / 4 * ω ^ 2 := by
          rw [div_pow, mul_pow, hΓ4]; field_simp [hζ.ne', hω0.ne']; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hω0.le (hωε.le.trans hε_le))
    have ht2 : Real.sin (Γ * t) ^ 2 / (ζ * δ * ω ^ 2) ≤ t ^ 2 :=
      (div_le_div_of_nonneg_right Real.sin_sq_le_sq (by positivity)).trans_eq
        (by rw [mul_pow, hΓ2]; field_simp [hζ.ne', hδ.ne', hω0.ne'])
    refine decoherenceIntegrand_pi_div_two_le hζ hδ hω0 hA hK hT (add_le_add ht1 ht2) ?_
    rw [← mul_one C₁]; dsimp [C₁]; gcongr
    · linarith [hωε.le.trans hε_le]
    · rw [Real.exp_le_one_iff, neg_div, neg_nonpos]; positivity
  have hpart2 : ∫ ω in Set.Ici ε, f ω ≤ C₂ * ε := by
    set Kfac := 2 * E1 ^ 2 * A * (4 + 1 / δ) / (ζ * ε ^ 2)
    refine (((setIntegral_mono_on (hf.mono_set hsub2) ((hg_int.mono_set hsub2).const_mul Kfac)
        measurableSet_Ici fun ω hωε ↦ ?_).trans_eq (integral_const_mul Kfac _)).trans
      (mul_le_mul_of_nonneg_left (setIntegral_mono_set hg_int (ae_restrict_of_forall_mem
        measurableSet_Ioi fun ω (hω : 0 < ω) ↦ by dsimp [g]; positivity) hsub2.eventuallySubset)
        (by positivity))).trans_eq
      (by dsimp [Kfac, C₂]; rw [← mul_one_div, mul_assoc, hε_inv]; ring)
    have hω : 0 < ω := hε_pos.trans_le hωε; set x := Real.sqrt (ζ * δ) * ω * t
    have hε2 : ε ^ 2 ≤ ω ^ 2 := pow_le_pow_left₀ hε_pos.le hωε 2
    have ht1 : 4 * Real.sin (x / 2) ^ 4 / (ζ ^ 2 * ω ^ 2) ≤ 4 / (ζ * ε ^ 2) :=
      div_le_div₀ (by norm_num) (by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
        linarith [pow_le_one₀ (n := 2) (sq_nonneg _) (sin_sq_le_one (x / 2))]) (by positivity)
        (mul_le_mul (by nlinarith : ζ ≤ ζ ^ 2) hε2 (by positivity) (by positivity))
    have ht2 : Real.sin x ^ 2 / (ζ * δ * ω ^ 2) ≤ (1 / δ) / (ζ * ε ^ 2) :=
      (div_le_div₀ zero_le_one (Real.sin_sq_le_one _) (by positivity)
        (mul_le_mul_of_nonneg_left hε2 (by positivity))).trans_eq (by ring)
    exact decoherenceIntegrand_pi_div_two_le (B := (4 + 1 / δ) / (ζ * ε ^ 2)) hζ hδ hω hA hK hT
      ((add_le_add ht1 ht2).trans_eq (by ring)) (le_of_eq (by dsimp [Kfac, g]; ring))
  rw [decoherenceFactor_apply]; change ∫ ω in Set.Ioi 0, f ω ≤ (C₁ + C₂) * ε; linarith

private theorem tendsto_coherenceDecay_of_tendsto {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun x ↦ Real.exp (-f x)) l (𝓝 1) := by
  simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
    Real.continuous_exp.continuousAt.tendsto.comp hf.neg

/-- Vanishing of `decoherenceFactor` at $\theta = \pi/2$ as `ζ → ∞` (`Fig. 4`, `Fig. 5`). -/
theorem tendsto_decoherenceFactor_pi_div_two_atTop {E1 δ A Ω K T t : ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    Tendsto (fun ζ ↦ decoherenceFactor E1 ζ δ (Real.pi / 2) A Ω K T t) atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ :=
    decoherenceFactor_pi_div_two_le_rpow (E1 := E1) (t := t) hδ hA hΩ hK hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul C)
    (Eventually.of_forall fun _ ↦ decoherenceFactor_nonneg hA hK.le hT.le)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hζ ↦ hbound hζ)

/-- Asymptotic unit coherence at $\theta = \pi/2$ as `ζ → ∞` (`Fig. 4`, `Fig. 5`). -/
theorem tendsto_coherenceDecay_pi_div_two_atTop {E1 δ A Ω K T t : ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    Tendsto (fun ζ ↦ coherenceDecay E1 ζ δ (Real.pi / 2) A Ω K T t) atTop (𝓝 1) :=
  tendsto_coherenceDecay_of_tendsto (tendsto_decoherenceFactor_pi_div_two_atTop hδ hA hΩ hK hT)

/-- Quadratic bath profile $\zeta(\tau) = 1 + 4 \tau^2$, $\delta = 1$ limit (`Fig. 4`). -/
theorem tendsto_decoherenceFactor_quad_tau_atTop {E1 A Ω K T t : ℝ}
    (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    Tendsto (fun τ : ℝ ↦ decoherenceFactor E1 (1 + 4 * τ ^ 2) 1 (Real.pi / 2) A Ω K T t)
      atTop (𝓝 0) :=
  (tendsto_decoherenceFactor_pi_div_two_atTop one_pos hA hΩ hK hT).comp
    (tendsto_atTop_add_const_left atTop 1
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num)))

/-- Coherence limit for $\zeta(\tau) = 1 + 4 \tau^2$, $\delta = 1$ at $\theta = \pi/2$. -/
theorem tendsto_coherenceDecay_quad_tau_atTop {E1 A Ω K T t : ℝ}
    (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    Tendsto (fun τ : ℝ ↦ coherenceDecay E1 (1 + 4 * τ ^ 2) 1 (Real.pi / 2) A Ω K T t)
      atTop (𝓝 1) :=
  tendsto_coherenceDecay_of_tendsto (tendsto_decoherenceFactor_quad_tau_atTop hA hΩ hK hT)

/-- Higher-order bath profile limit (`Fig. 2`): `ζ_k(τ) = 1 + 4 τ^k` (`τ > 1`) as `k → ∞`. -/
theorem tendsto_decoherenceFactor_pow_tau_atTop {E1 τ A Ω K T t : ℝ}
    (hτ : 1 < τ) (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    Tendsto (fun k : ℕ ↦ decoherenceFactor E1 (1 + 4 * τ ^ k) 1 (Real.pi / 2) A Ω K T t)
      atTop (𝓝 0) :=
  (tendsto_decoherenceFactor_pi_div_two_atTop one_pos hA hΩ hK hT).comp
    (tendsto_atTop_add_const_left atTop 1
      ((tendsto_pow_atTop_atTop_of_one_lt hτ).const_mul_atTop (by norm_num)))

/-- Higher-order bath profile coherence limit (`Fig. 2`) as `k → ∞`. -/
theorem tendsto_coherenceDecay_pow_tau_atTop {E1 τ A Ω K T t : ℝ}
    (hτ : 1 < τ) (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    Tendsto (fun k : ℕ ↦ coherenceDecay E1 (1 + 4 * τ ^ k) 1 (Real.pi / 2) A Ω K T t)
      atTop (𝓝 1) :=
  tendsto_coherenceDecay_of_tendsto (tendsto_decoherenceFactor_pow_tau_atTop hτ hA hΩ hK hT)

/-! ### 7. Uniform Lower Bound at $\theta = 0, \pi$ and Joint Advantage vs. Hermitian -/

private theorem three_fourths_le_integral_four_sin_pow_four {L : ℝ} (hL : 3 ≤ L) :
    (3 / 4 : ℝ) ≤ ∫ ω in (1 : ℝ)..2, 4 * Real.sin (L * ω) ^ 4 := by
  have hL_pos : 0 < L := by linarith
  have hint_cos (k : ℝ) (hk : 0 < k) : |∫ ω in (1 : ℝ)..2, Real.cos (k * ω)| ≤ 2 / k := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos hk.ne', integral_cos, smul_eq_mul,
      abs_mul, abs_inv, abs_of_pos hk, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
      (by linarith [Real.abs_sin_le_one (k * 2), Real.abs_sin_le_one (k * 1)])) hk.le
  have hcongr : ∀ ω ∈ Set.uIcc (1 : ℝ) 2, 4 * Real.sin (L * ω) ^ 4 =
      3 / 2 - 2 * Real.cos (2 * L * ω) + 1 / 2 * Real.cos (4 * L * ω) := fun ω _ ↦ by
    have h1 := Real.sin_sq_eq_half_sub (L * ω)
    have h2 : Real.cos (2 * (2 * L * ω)) = 2 * Real.cos (2 * L * ω) ^ 2 - 1 := Real.cos_two_mul _
    rw [show 2 * (L * ω) = 2 * L * ω by ring] at h1
    rw [show 4 * L * ω = 2 * (2 * L * ω) by ring, h2,
      show 4 * Real.sin (L * ω) ^ 4 = 4 * (Real.sin (L * ω) ^ 2) ^ 2 by ring, h1]
    ring
  have hci (a k : ℝ) : IntervalIntegrable (fun ω ↦ a * Real.cos (k * ω)) volume 1 2 :=
    (by fun_prop : Continuous fun ω ↦ a * Real.cos (k * ω)).intervalIntegrable 1 2
  have hval : ∫ ω in (1 : ℝ)..2, 4 * Real.sin (L * ω) ^ 4 =
      3 / 2 - 2 * (∫ ω in (1 : ℝ)..2, Real.cos (2 * L * ω)) +
        1 / 2 * (∫ ω in (1 : ℝ)..2, Real.cos (4 * L * ω)) := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add
        ((continuous_const.intervalIntegrable 1 2).sub (hci 2 (2 * L))) (hci (1 / 2) (4 * L)),
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable 1 2) (hci 2 (2 * L)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]; norm_num
  have h9 : 2 * (2 / (2 * L)) + 1 / 2 * (2 / (4 * L)) ≤ 3 / 4 := by
    rw [show 2 * (2 / (2 * L)) + 1 / 2 * (2 / (4 * L)) = 9 / (4 * L) by field_simp; ring,
      div_le_iff₀ (by positivity)]; linarith
  linarith [(abs_le.mp (hint_cos (2 * L) (by positivity))).2,
    (abs_le.mp (hint_cos (4 * L) (by positivity))).1]

/-- Uniform positive lower bound on `decoherenceFactor` at $\theta = 0$ as `ζ → ∞`. -/
theorem exists_lower_bound_decoherenceFactor_zero_atTop {E1 δ A Ω K T t : ℝ}
    (ht : t ≠ 0) (hE1 : E1 ≠ 0) (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T)
    (hδ : 0 < δ) :
    ∃ c > 0, ∃ ζ₀ : ℝ, ∀ ζ ≥ ζ₀, c ≤ decoherenceFactor E1 ζ δ 0 A Ω K T t := by
  set m₀ := E1 ^ 2 * A * Real.exp (-2 / Ω) / δ ^ 2; have hm₀ : 0 < m₀ := by positivity
  refine ⟨(3 / 4 : ℝ) * m₀, by positivity, max 1 (36 / (δ * t ^ 2)), fun ζ hζ0 ↦ ?_⟩
  have hζ : 0 < ζ := zero_lt_one.trans_le ((le_max_left _ _).trans hζ0)
  set L := Real.sqrt (ζ * δ) * |t| / 2
  have hL3 : 3 ≤ L := by
    have h36 := (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hζ0)
    nlinarith [show 0 ≤ L by positivity, show 9 ≤ L ^ 2 by
      dsimp [L]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]; linarith]
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ h ↦ zero_lt_one.trans h.1
  have hint := decoherenceIntegrand_integrableOn (E1 := E1) (θ := 0) (A := A) (t := t)
    hζ hδ hΩ hK hT
  have hci : Continuous fun ω : ℝ ↦ m₀ * (4 * Real.sin (L * ω) ^ 4) := by fun_prop
  have hIoc : (3 / 4 : ℝ) * m₀ ≤ ∫ ω in Set.Ioc 1 2, m₀ * (4 * Real.sin (L * ω) ^ 4) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      intervalIntegral.integral_const_mul, mul_comm (3 / 4 : ℝ) m₀]
    exact mul_le_mul_of_nonneg_left (three_fourths_le_integral_four_sin_pow_four hL3) hm₀.le
  rw [decoherenceFactor_apply]
  refine (hIoc.trans (setIntegral_mono_on (hci.intervalIntegrable 1 2).1 (hint.mono_set hsub)
    measurableSet_Ioc fun ω ⟨hω1, hω2⟩ ↦ ?_)).trans (setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ω (hω : 0 < ω) ↦
        decoherenceIntegrand_nonneg hA.le hK.le hT.le hω.le) hsub.eventuallySubset)
  have hω : 0 < ω := zero_lt_one.trans hω1
  have hsin_eq : Real.sin (L * ω) ^ 4 = Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4 := by
    rw [show L * ω = Real.sqrt (ζ * δ) * |t| * ω / 2 by dsimp [L]; ring,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sin_abs_mul_sq]
  have hpre : m₀ ≤ 2 * E1 ^ 2 * ohmicSpectralDensity A Ω ω / (δ ^ 2 * ω ^ 2) := by
    rw [ohmicSpectralDensity_apply]
    calc m₀ = 2 * E1 ^ 2 * A * Real.exp (-2 / Ω) / (δ ^ 2 * 2) := by dsimp [m₀]; ring
      _ ≤ 2 * E1 ^ 2 * A * Real.exp (-ω / Ω) / (δ ^ 2 * ω) := by gcongr
      _ = _ := by field_simp [hδ.ne', hω.ne']
  have hcoth := (Real.one_lt_coth_of_pos (div_pos hω (mul_pos (mul_pos two_pos hK) hT))).le
  have hohmic_nn := ohmicSpectralDensity_nonneg hA.le hω.le (Ω := Ω)
  rw [decoherenceIntegrand_zero_angle hζ hδ hω, hsin_eq]
  have h1 : m₀ * (4 * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4) ≤
      2 * E1 ^ 2 * ohmicSpectralDensity A Ω ω *
        (4 * Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4 / (δ ^ 2 * ω ^ 2)) * 1 :=
    (mul_le_mul_of_nonneg_right hpre (by positivity)).trans_eq (by ring)
  refine h1.trans ?_; gcongr; exact le_add_of_nonneg_right (by positivity)

/-- Uniform positive lower bound on `decoherenceFactor` at $\theta = \pi$ as `ζ → ∞`. -/
theorem exists_lower_bound_decoherenceFactor_pi_atTop {E1 δ A Ω K T t : ℝ}
    (ht : t ≠ 0) (hE1 : E1 ≠ 0) (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T)
    (hδ : 0 < δ) :
    ∃ c > 0, ∃ ζ₀ : ℝ, ∀ ζ ≥ ζ₀, c ≤ decoherenceFactor E1 ζ δ Real.pi A Ω K T t := by
  obtain ⟨c, hc, ζ₀, h⟩ := exists_lower_bound_decoherenceFactor_zero_atTop ht hE1 hA hΩ hK hT hδ
  exact ⟨c, hc, ζ₀, fun ζ hζ ↦ by rw [decoherenceFactor_pi_eq_zero]; exact h ζ hζ⟩

/-- At $\theta = 0$, `coherenceDecay` does NOT tend to `1` as `ζ → ∞`. -/
theorem not_tendsto_coherenceDecay_zero_atTop_one {E1 δ A Ω K T t : ℝ}
    (ht : t ≠ 0) (hE1 : E1 ≠ 0) (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T)
    (hδ : 0 < δ) :
    ¬ Tendsto (fun ζ ↦ coherenceDecay E1 ζ δ 0 A Ω K T t) atTop (𝓝 1) := by
  intro hlim
  obtain ⟨c, hc, ζ₀, hlb⟩ :=
    exists_lower_bound_decoherenceFactor_zero_atTop ht hE1 hA hΩ hK hT hδ
  have h1 : 1 ≤ Real.exp (-c) := le_of_tendsto hlim ((eventually_ge_atTop ζ₀).mono fun ζ hζ ↦ by
    rw [coherenceDecay_apply, Real.exp_le_exp, neg_le_neg_iff]; exact hlb ζ hζ)
  rw [← Real.exp_zero, Real.exp_le_exp] at h1; linarith

/-- At $\theta = \pi$, `coherenceDecay` does NOT tend to `1` as `ζ → ∞`. -/
theorem not_tendsto_coherenceDecay_pi_atTop_one {E1 δ A Ω K T t : ℝ}
    (ht : t ≠ 0) (hE1 : E1 ≠ 0) (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T)
    (hδ : 0 < δ) :
    ¬ Tendsto (fun ζ ↦ coherenceDecay E1 ζ δ Real.pi A Ω K T t) atTop (𝓝 1) := by
  simpa [coherenceDecay_pi_eq_zero] using
    not_tendsto_coherenceDecay_zero_atTop_one ht hE1 hA hΩ hK hT hδ

/-- For `ζ → ∞` at $\theta = \pi/2$, `decoherenceFactor` beats the Hermitian factor Eq. (22). -/
theorem eventually_decoherenceFactor_pi_div_two_lt_hermitian {E1 δ A Ω K T t : ℝ}
    (hδ : 0 < δ) (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) (ht : t ≠ 0) :
    ∀ᶠ ζ in atTop, decoherenceFactor E1 ζ δ (Real.pi / 2) A Ω K T t <
      hermitianDecoherenceFactor A Ω K T t :=
  (tendsto_decoherenceFactor_pi_div_two_atTop hδ hA.le hΩ hK hT).eventually_lt
    tendsto_const_nhds (hermitianDecoherenceFactor_pos ht hA hΩ hK hT)

/-- For `ζ → ∞` at $\theta = \pi/2$, `decoherenceFactor` beats the both-Hermitian factor. -/
theorem eventually_decoherenceFactor_pi_div_two_lt_both_hermitian {E1 δ θ₀ A Ω K T t : ℝ}
    (hδ : 0 < δ) (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) (ht : t ≠ 0) :
    ∀ᶠ ζ in atTop, decoherenceFactor E1 ζ δ (Real.pi / 2) A Ω K T t <
      decoherenceFactor 1 1 1 θ₀ A Ω K T t := by
  simpa [decoherenceFactor_hermitian_limit] using
    eventually_decoherenceFactor_pi_div_two_lt_hermitian (E1 := E1) hδ hA hΩ hK hT ht

/-- For `|αS| < 1` and `ζ → ∞` at $\theta = \pi/2$, both-NH beats system-only NH. -/
theorem eventually_decoherenceFactor_pi_div_two_lt_systemNH {αS δ θ₀ A Ω K T t : ℝ}
    (hα : |αS| < 1) (hδ : 0 < δ) (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T)
    (ht : t ≠ 0) :
    ∀ᶠ ζ in atTop, decoherenceFactor (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t <
      decoherenceFactor (qubitE1 αS) 1 1 θ₀ A Ω K T t :=
  (tendsto_decoherenceFactor_pi_div_two_atTop hδ hA.le hΩ hK hT).eventually_lt
    tendsto_const_nhds (decoherenceFactor_pos
      (qubitE1_pos_of_abs_lt_one hα).ne' ht hA hΩ hK hT one_pos one_pos)

/-- For `0 < |αS| ≤ 1` and large `ζ`, both-NH beats environment-only NH. -/
theorem eventually_decoherenceFactor_bothNH_lt_envNH {αS δ A Ω K T t : ℝ}
    (hα0 : 0 < |αS|) (hα1 : |αS| ≤ 1) (hδ : 0 < δ) (hA : 0 < A) (hΩ : 0 < Ω)
    (hK : 0 < K) (hT : 0 < T) (ht : t ≠ 0) :
    ∀ᶠ ζ in atTop, decoherenceFactor (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t <
      decoherenceFactor 1 ζ δ (Real.pi / 2) A Ω K T t :=
  (eventually_gt_atTop (0 : ℝ)).mono fun _ hζ ↦
    decoherenceFactor_systemNH_lt_hermitian hα0 hα1 ht hA hΩ hK hT hζ hδ

/-- For `E1 ≠ 0` and large `ζ`, $\theta = \pi/2$ beats $\theta = 0$. -/
theorem eventually_decoherenceFactor_pi_div_two_lt_zero {E1 δ A Ω K T t : ℝ}
    (hE1 : E1 ≠ 0) (hδ : 0 < δ) (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T)
    (ht : t ≠ 0) :
    ∀ᶠ ζ in atTop, decoherenceFactor E1 ζ δ (Real.pi / 2) A Ω K T t <
      decoherenceFactor E1 ζ δ 0 A Ω K T t :=
  (eventually_gt_atTop δ).mono fun _ hζ ↦
    decoherenceFactor_pi_div_two_lt_zero hδ hζ hE1 ht hA hΩ hK hT

/-- For `E1 ≠ 0` and large `ζ`, $\theta = \pi/2$ beats $\theta = \pi$. -/
theorem eventually_decoherenceFactor_pi_div_two_lt_pi {E1 δ A Ω K T t : ℝ}
    (hE1 : E1 ≠ 0) (hδ : 0 < δ) (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T)
    (ht : t ≠ 0) :
    ∀ᶠ ζ in atTop, decoherenceFactor E1 ζ δ (Real.pi / 2) A Ω K T t <
      decoherenceFactor E1 ζ δ Real.pi A Ω K T t :=
  (eventually_gt_atTop δ).mono fun _ hζ ↦
    decoherenceFactor_pi_div_two_lt_pi hδ hζ hE1 ht hA hΩ hK hT

/-- Joint asymptotic advantage (`Fig. 1a`, `Fig. 5`, `NH_open.tex:231, 239, 259`): for
`0 < |αS| < 1`, as `ζ → ∞` the both-non-Hermitian `decoherenceFactor` at $\theta = \pi/2$
simultaneously beats Hermitian, both-Hermitian, system-only NH, env-only NH, and `0, π`. -/
theorem eventually_decoherenceFactor_joint_advantage {αS δ θ₀ A Ω K T t : ℝ}
    (hα0 : 0 < |αS|) (hα1 : |αS| < 1) (hδ : 0 < δ)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) (ht : t ≠ 0) :
    ∀ᶠ ζ in atTop,
      decoherenceFactor (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t <
        hermitianDecoherenceFactor A Ω K T t ∧
      decoherenceFactor (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t <
        decoherenceFactor 1 1 1 θ₀ A Ω K T t ∧
      decoherenceFactor (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t <
        decoherenceFactor (qubitE1 αS) 1 1 θ₀ A Ω K T t ∧
      decoherenceFactor (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t <
        decoherenceFactor 1 ζ δ (Real.pi / 2) A Ω K T t ∧
      decoherenceFactor (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t <
        decoherenceFactor (qubitE1 αS) ζ δ 0 A Ω K T t ∧
      decoherenceFactor (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t <
        decoherenceFactor (qubitE1 αS) ζ δ Real.pi A Ω K T t := by
  have hE1 : qubitE1 αS ≠ 0 := (qubitE1_pos_of_abs_lt_one hα1).ne'
  filter_upwards [
    eventually_decoherenceFactor_pi_div_two_lt_hermitian (E1 := qubitE1 αS) hδ hA hΩ hK hT ht,
    eventually_decoherenceFactor_pi_div_two_lt_both_hermitian
      (E1 := qubitE1 αS) (θ₀ := θ₀) hδ hA hΩ hK hT ht,
    eventually_decoherenceFactor_pi_div_two_lt_systemNH hα1 hδ hA hΩ hK hT ht,
    eventually_decoherenceFactor_bothNH_lt_envNH hα0 hα1.le hδ hA hΩ hK hT ht,
    eventually_decoherenceFactor_pi_div_two_lt_zero hE1 hδ hA hΩ hK hT ht,
    eventually_decoherenceFactor_pi_div_two_lt_pi hE1 hδ hA hΩ hK hT ht] with
      ζ h1 h2 h3 h4 h5 h6; exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Joint asymptotic coherence advantage (`Fig. 1a`, `Fig. 5`): for `0 < |αS| < 1`, as
`ζ → ∞` the both-non-Hermitian `coherenceDecay` at $\theta = \pi/2$ strictly exceeds all
comparison configurations. -/
theorem eventually_coherenceDecay_joint_advantage {αS δ θ₀ A Ω K T t : ℝ}
    (hα0 : 0 < |αS|) (hα1 : |αS| < 1) (hδ : 0 < δ)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) (ht : t ≠ 0) :
    ∀ᶠ ζ in atTop,
      Real.exp (-hermitianDecoherenceFactor A Ω K T t) <
        coherenceDecay (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t ∧
      coherenceDecay 1 1 1 θ₀ A Ω K T t <
        coherenceDecay (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t ∧
      coherenceDecay (qubitE1 αS) 1 1 θ₀ A Ω K T t <
        coherenceDecay (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t ∧
      coherenceDecay 1 ζ δ (Real.pi / 2) A Ω K T t <
        coherenceDecay (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t ∧
      coherenceDecay (qubitE1 αS) ζ δ 0 A Ω K T t <
        coherenceDecay (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t ∧
      coherenceDecay (qubitE1 αS) ζ δ Real.pi A Ω K T t <
        coherenceDecay (qubitE1 αS) ζ δ (Real.pi / 2) A Ω K T t := by
  refine (eventually_decoherenceFactor_joint_advantage
    hα0 hα1 hδ hA hΩ hK hT ht (θ₀ := θ₀)).mono fun ζ h ↦ ?_
  simpa only [coherenceDecay_apply, Real.exp_lt_exp, neg_lt_neg_iff] using h

end Papers.arxiv_2511_09990

end

end
