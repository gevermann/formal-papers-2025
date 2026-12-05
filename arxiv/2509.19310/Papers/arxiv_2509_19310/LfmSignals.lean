module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukul Chauhan, Waseem Z. Lone, Amit K.
   Verma, "A Novel Two-Dimensional Wigner Distribution Framework via the Quadratic Phase Fourier
   Transform with a Non-Separable Kernel", arXiv:2509.19310 (v1),
   https://arxiv.org/abs/2509.19310. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19310.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring

/-!
# Analytical 2D-NSQPWD Formulas for Single-, Bi-, and Tri-Component 2D-LFM Signals

This module formalizes Section 4 of `arXiv:2509.19310v1`, deriving exact chirp-product
identities and closed-form $\mathrm{sinc}$ expressions for single-component, bi-component, and
tri-component two-dimensional linear frequency modulated (2D-LFM) signals under the 2D-NSQPWD.

## Main declarations

- `Papers.arxiv_2509_19310.lfmSignal`: Single-component 2D-LFM signal
  $\mathcal{S}(\mathbf{x}) = \kappa \exp(i((\alpha x_1 + \beta x_1^2) + (\mu x_2 +
  \lambda x_2^2)))$.
- `Papers.arxiv_2509_19310.boxWindow2D`, `Papers.arxiv_2509_19310.windowedCrossNsqpwd`,
  `Papers.arxiv_2509_19310.windowedNsqpwd`: Rectangular time-lag integration window
  $[-T/2, T/2]^2$ and windowed 2D-NSQPWD.
- `Papers.arxiv_2509_19310.lfm_cross_chirp_product_eq`,
  `Papers.arxiv_2509_19310.lfm_chirp_product_eq`: Exact phase factorization of modulated
  2D-LFM lag products.
- `Papers.arxiv_2509_19310.windowedNsqpwd_lfm_single`: Closed-form
  $\mathrm{sinc} \times \mathrm{sinc}$ formula for a single-component 2D-LFM signal.
- `Papers.arxiv_2509_19310.windowedNsqpwd_add`,
  `Papers.arxiv_2509_19310.windowedCrossNsqpwd_lfm_cross`,
  `Papers.arxiv_2509_19310.windowedNsqpwd_lfm_bicomponent`: Auto-term and cross-term
  decomposition and closed-form expression for bi-component 2D-LFM signals.
- `Papers.arxiv_2509_19310.windowedNsqpwd_sum_three`,
  `Papers.arxiv_2509_19310.windowedNsqpwd_lfm_tricomponent`: Auto-term and cross-term
  decomposition and closed-form expression for tri-component 2D-LFM signals.

## Source correspondence

- `arXiv:2509.19310v1`, Section 4, Subsections 4.1–4.3 (`\label{S4E1}` through
  `\label{S4E13}`).
-/

@[expose] public section

namespace Papers.arxiv_2509_19310

open MeasureTheory Complex Set

/-- Single-component two-dimensional linear frequency modulated (2D-LFM) signal
$\mathcal{S}(\mathbf{x}) = \kappa \exp(i((\alpha x_1 + \beta x_1^2) + (\mu x_2 +
\lambda x_2^2)))$. -/
noncomputable def lfmSignal (κ : ℂ) (α β μ lam : ℝ) (x : Vec2) : ℂ :=
  κ * Complex.exp (Complex.I * (((α * x 0 + β * (x 0) ^ 2) + (μ * x 1 + lam * (x 1) ^ 2) : ℝ) : ℂ))

theorem lfmSignal_def (κ : ℂ) (α β μ lam : ℝ) (x : Vec2) :
    lfmSignal κ α β μ lam x =
      κ * Complex.exp
        (Complex.I * (((α * x 0 + β * (x 0) ^ 2) + (μ * x 1 + lam * (x 1) ^ 2) : ℝ) : ℂ)) :=
  rfl

/-- Quarter-angle quadratic chirp $\mathcal{C}_{\mathbf{p}}^{1/4}(\boldsymbol{\xi}) =
\exp(\frac{i}{4}\mathrm{quadPhase}(\mathbf{p}, \boldsymbol{\xi}))$. -/
noncomputable def quarterChirpC (p : Fin 5 → ℝ) (ξ : Vec2) : ℂ :=
  Complex.exp (Complex.I * (((1 / 4 : ℝ) * quadPhase p ξ : ℝ) : ℂ))

theorem quarterChirpC_def (p : Fin 5 → ℝ) (ξ : Vec2) :
    quarterChirpC p ξ = Complex.exp (Complex.I * (((1 / 4 : ℝ) * quadPhase p ξ : ℝ) : ℂ)) :=
  rfl

/-- Rectangular lag window $[-T/2, T/2]^2 \subset \mathbb{R}^2$. -/
def boxWindow2D (T : ℝ) : Set Vec2 :=
  {ξ : Vec2 | ξ 0 ∈ Icc (-(T / 2)) (T / 2) ∧ ξ 1 ∈ Icc (-(T / 2)) (T / 2)}

/-- Rectangularly windowed cross 2D-NSQPWD over the lag box $[-T/2, T/2]^2$. -/
noncomputable def windowedCrossNsqpwd (Ω : KernelMatrices) (T : ℝ) (f g : Vec2 → ℂ)
    (x ω : Vec2) : ℂ :=
  (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2)) *
    ∫ ξ in boxWindow2D T, chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
      star (chirpModK Ω g (x - (1 / 2 : ℝ) • ξ)) *
      Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))

/-- Rectangularly windowed auto 2D-NSQPWD over the lag box $[-T/2, T/2]^2$. -/
noncomputable def windowedNsqpwd (Ω : KernelMatrices) (T : ℝ) (f : Vec2 → ℂ) (x ω : Vec2) : ℂ :=
  windowedCrossNsqpwd Ω T f f x ω

theorem windowedNsqpwd_def (Ω : KernelMatrices) (T : ℝ) (f : Vec2 → ℂ) (x ω : Vec2) :
    windowedNsqpwd Ω T f x ω = windowedCrossNsqpwd Ω T f f x ω :=
  rfl

/-- Exact phase expansion of the cross-modulated lag product
$\mathcal{U}_{1,\mathbf{m}}(\mathbf{x} + \tfrac{1}{2}\boldsymbol{\xi})
\overline{\mathcal{U}_{2,\mathbf{k}}(\mathbf{x} - \tfrac{1}{2}\boldsymbol{\xi})}$
for two 2D-LFM components. -/
theorem lfm_cross_chirp_product_eq (Ω : KernelMatrices) (κ₁ κ₂ : ℂ)
    (α₁ β₁ μ₁ lam₁ α₂ β₂ μ₂ lam₂ : ℝ) (x ξ : Vec2) :
    chirpModM Ω (lfmSignal κ₁ α₁ β₁ μ₁ lam₁) (x + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω (lfmSignal κ₂ α₂ β₂ μ₂ lam₂) (x - (1 / 2 : ℝ) • ξ)) =
      κ₁ * star κ₂ * chirpC (Ω.chirpM - Ω.chirpK) x *
        quarterChirpC (Ω.chirpM - Ω.chirpK) ξ *
        Complex.exp (Complex.I * (((β₁ - β₂) * (x 0) ^ 2 + (lam₁ - lam₂) * (x 1) ^ 2 +
          (α₁ - α₂) * x 0 + (μ₁ - μ₂) * x 1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((β₁ - β₂) / 4 * (ξ 0) ^ 2 +
          (lam₁ - lam₂) / 4 * (ξ 1) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((((Ω.chirpM 0 + Ω.chirpK 0) * x 0 +
          (Ω.chirpM 3 + 3 * Ω.chirpK 3) / 4 + (Ω.chirpM 1 + Ω.chirpK 1) / 2 * x 1 +
          (α₁ + α₂) / 2 + (β₁ + β₂) * x 0) * ξ 0) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((((Ω.chirpM 1 + Ω.chirpK 1) / 2 * x 0 +
          (Ω.chirpM 2 + Ω.chirpK 2) * x 1 + (Ω.chirpM 4 + 3 * Ω.chirpK 4) / 4 +
          (μ₁ + μ₂) / 2 + (lam₁ + lam₂) * x 1) * ξ 1) : ℝ) : ℂ)) := by
  simp only [chirpModM_apply, chirpModK_apply, lfmSignal_def, chirpC_apply, quarterChirpC_def,
    quadPhase_def, star_mul', RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hphase :
      (((α₁ * (x 0 + 1 / 2 * ξ 0) + β₁ * (x 0 + 1 / 2 * ξ 0) ^ 2) +
          (μ₁ * (x 1 + 1 / 2 * ξ 1) + lam₁ * (x 1 + 1 / 2 * ξ 1) ^ 2)) +
        (Ω.chirpM 0 * (x 0 + 1 / 2 * ξ 0) ^ 2 +
          Ω.chirpM 1 * (x 0 + 1 / 2 * ξ 0) * (x 1 + 1 / 2 * ξ 1) +
          Ω.chirpM 2 * (x 1 + 1 / 2 * ξ 1) ^ 2 +
          Ω.chirpM 3 * (x 0 + 1 / 2 * ξ 0) + Ω.chirpM 4 * (x 1 + 1 / 2 * ξ 1))) -
      (((α₂ * (x 0 - 1 / 2 * ξ 0) + β₂ * (x 0 - 1 / 2 * ξ 0) ^ 2) +
          (μ₂ * (x 1 - 1 / 2 * ξ 1) + lam₂ * (x 1 - 1 / 2 * ξ 1) ^ 2)) +
        (Ω.chirpK 0 * (x 0 - 1 / 2 * ξ 0) ^ 2 +
          Ω.chirpK 1 * (x 0 - 1 / 2 * ξ 0) * (x 1 - 1 / 2 * ξ 1) +
          Ω.chirpK 2 * (x 1 - 1 / 2 * ξ 1) ^ 2 +
          Ω.chirpK 3 * (x 0 - 1 / 2 * ξ 0) + Ω.chirpK 4 * (x 1 - 1 / 2 * ξ 1))) =
      ((Ω.chirpM 0 - Ω.chirpK 0) * (x 0) ^ 2 + (Ω.chirpM 1 - Ω.chirpK 1) * x 0 * x 1 +
        (Ω.chirpM 2 - Ω.chirpK 2) * (x 1) ^ 2 +
        (Ω.chirpM 3 - Ω.chirpK 3) * x 0 + (Ω.chirpM 4 - Ω.chirpK 4) * x 1) +
      (1 / 4 * ((Ω.chirpM 0 - Ω.chirpK 0) * (ξ 0) ^ 2 + (Ω.chirpM 1 - Ω.chirpK 1) * ξ 0 * ξ 1 +
        (Ω.chirpM 2 - Ω.chirpK 2) * (ξ 1) ^ 2 +
        (Ω.chirpM 3 - Ω.chirpK 3) * ξ 0 + (Ω.chirpM 4 - Ω.chirpK 4) * ξ 1)) +
      ((β₁ - β₂) * (x 0) ^ 2 + (lam₁ - lam₂) * (x 1) ^ 2 +
        (α₁ - α₂) * x 0 + (μ₁ - μ₂) * x 1) +
      ((β₁ - β₂) / 4 * (ξ 0) ^ 2 + (lam₁ - lam₂) / 4 * (ξ 1) ^ 2) +
      (((Ω.chirpM 0 + Ω.chirpK 0) * x 0 + (Ω.chirpM 3 + 3 * Ω.chirpK 3) / 4 +
        (Ω.chirpM 1 + Ω.chirpK 1) / 2 * x 1 + (α₁ + α₂) / 2 + (β₁ + β₂) * x 0) * ξ 0) +
      (((Ω.chirpM 1 + Ω.chirpK 1) / 2 * x 0 + (Ω.chirpM 2 + Ω.chirpK 2) * x 1 +
        (Ω.chirpM 4 + 3 * Ω.chirpK 4) / 4 + (μ₁ + μ₂) / 2 + (lam₁ + lam₂) * x 1) * ξ 1) := by
    ring
  set e₁ := Complex.exp (Complex.I * (((α₁ * (x 0 + 1 / 2 * ξ 0) +
    β₁ * (x 0 + 1 / 2 * ξ 0) ^ 2) +
    (μ₁ * (x 1 + 1 / 2 * ξ 1) + lam₁ * (x 1 + 1 / 2 * ξ 1) ^ 2) : ℝ) : ℂ))
  set e₂ := Complex.exp (Complex.I * ((Ω.chirpM 0 * (x 0 + 1 / 2 * ξ 0) ^ 2 +
    Ω.chirpM 1 * (x 0 + 1 / 2 * ξ 0) * (x 1 + 1 / 2 * ξ 1) +
    Ω.chirpM 2 * (x 1 + 1 / 2 * ξ 1) ^ 2 +
    Ω.chirpM 3 * (x 0 + 1 / 2 * ξ 0) + Ω.chirpM 4 * (x 1 + 1 / 2 * ξ 1) : ℝ) : ℂ))
  set e₃ := Complex.exp (-Complex.I * (((α₂ * (x 0 - 1 / 2 * ξ 0) +
    β₂ * (x 0 - 1 / 2 * ξ 0) ^ 2) +
    (μ₂ * (x 1 - 1 / 2 * ξ 1) + lam₂ * (x 1 - 1 / 2 * ξ 1) ^ 2) : ℝ) : ℂ))
  set e₄ := Complex.exp (-Complex.I * ((Ω.chirpK 0 * (x 0 - 1 / 2 * ξ 0) ^ 2 +
    Ω.chirpK 1 * (x 0 - 1 / 2 * ξ 0) * (x 1 - 1 / 2 * ξ 1) +
    Ω.chirpK 2 * (x 1 - 1 / 2 * ξ 1) ^ 2 +
    Ω.chirpK 3 * (x 0 - 1 / 2 * ξ 0) + Ω.chirpK 4 * (x 1 - 1 / 2 * ξ 1) : ℝ) : ℂ))
  have hgroup : κ₁ * e₁ * e₂ * ((starRingEnd ℂ) κ₂ * e₃ * e₄) =
      κ₁ * (starRingEnd ℂ) κ₂ * ((e₁ * e₂) * (e₃ * e₄)) := by
    ring
  rw [hgroup]
  have hexp : (e₁ * e₂) * (e₃ * e₄) =
      Complex.exp (Complex.I * (((((Ω.chirpM 0 - Ω.chirpK 0) * (x 0) ^ 2 +
        (Ω.chirpM 1 - Ω.chirpK 1) * x 0 * x 1 + (Ω.chirpM 2 - Ω.chirpK 2) * (x 1) ^ 2 +
        (Ω.chirpM 3 - Ω.chirpK 3) * x 0 + (Ω.chirpM 4 - Ω.chirpK 4) * x 1) +
        (1 / 4 * ((Ω.chirpM 0 - Ω.chirpK 0) * (ξ 0) ^ 2 +
          (Ω.chirpM 1 - Ω.chirpK 1) * ξ 0 * ξ 1 + (Ω.chirpM 2 - Ω.chirpK 2) * (ξ 1) ^ 2 +
          (Ω.chirpM 3 - Ω.chirpK 3) * ξ 0 + (Ω.chirpM 4 - Ω.chirpK 4) * ξ 1)) +
        ((β₁ - β₂) * (x 0) ^ 2 + (lam₁ - lam₂) * (x 1) ^ 2 +
          (α₁ - α₂) * x 0 + (μ₁ - μ₂) * x 1) +
        ((β₁ - β₂) / 4 * (ξ 0) ^ 2 + (lam₁ - lam₂) / 4 * (ξ 1) ^ 2) +
        (((Ω.chirpM 0 + Ω.chirpK 0) * x 0 + (Ω.chirpM 3 + 3 * Ω.chirpK 3) / 4 +
          (Ω.chirpM 1 + Ω.chirpK 1) / 2 * x 1 + (α₁ + α₂) / 2 + (β₁ + β₂) * x 0) * ξ 0) +
        (((Ω.chirpM 1 + Ω.chirpK 1) / 2 * x 0 + (Ω.chirpM 2 + Ω.chirpK 2) * x 1 +
          (Ω.chirpM 4 + 3 * Ω.chirpK 4) / 4 +
          (μ₁ + μ₂) / 2 + (lam₁ + lam₂) * x 1) * ξ 1)) : ℝ) : ℂ)) := by
    simp only [e₁, e₂, e₃, e₄, ← Complex.exp_add]
    congr 1
    rw [← hphase]
    push_cast
    ring
  rw [hexp]
  push_cast
  simp only [mul_add, Complex.exp_add]
  ring

/-- Exact phase expansion of the self-modulated lag product
$\mathcal{S}_{\mathbf{m}}(\mathbf{x} + \tfrac{1}{2}\boldsymbol{\xi})
\overline{\mathcal{S}_{\mathbf{k}}(\mathbf{x} - \tfrac{1}{2}\boldsymbol{\xi})}$
for a single-component 2D-LFM signal. -/
theorem lfm_chirp_product_eq (Ω : KernelMatrices) (κ₀ : ℂ) (α₀ β₀ μ₀ lam₀ : ℝ) (x ξ : Vec2) :
    chirpModM Ω (lfmSignal κ₀ α₀ β₀ μ₀ lam₀) (x + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω (lfmSignal κ₀ α₀ β₀ μ₀ lam₀) (x - (1 / 2 : ℝ) • ξ)) =
      ((‖κ₀‖ ^ 2 : ℝ) : ℂ) * chirpC (Ω.chirpM - Ω.chirpK) x *
        quarterChirpC (Ω.chirpM - Ω.chirpK) ξ *
        Complex.exp (Complex.I * (((α₀ * ξ 0 + μ₀ * ξ 1) +
          2 * (β₀ * x 0 * ξ 0 + lam₀ * x 1 * ξ 1) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((Ω.chirpM 0 + Ω.chirpK 0) * x 0 * ξ 0 +
          (Ω.chirpM 1 + Ω.chirpK 1) * ((x 0 * ξ 1 + x 1 * ξ 0) / 2) +
          (Ω.chirpM 2 + Ω.chirpK 2) * x 1 * ξ 1 +
          (Ω.chirpM 3 + 3 * Ω.chirpK 3) * (ξ 0 / 4) +
          (Ω.chirpM 4 + 3 * Ω.chirpK 4) * (ξ 1 / 4) : ℝ) : ℂ)) := by
  rw [lfm_cross_chirp_product_eq]
  have hnorm : κ₀ * star κ₀ = ((‖κ₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hzero1 :
      Complex.exp (Complex.I * (((β₀ - β₀) * (x 0) ^ 2 + (lam₀ - lam₀) * (x 1) ^ 2 +
        (α₀ - α₀) * x 0 + (μ₀ - μ₀) * x 1 : ℝ) : ℂ)) = 1 := by
    simp
  have hzero2 :
      Complex.exp (Complex.I * (((β₀ - β₀) / 4 * (ξ 0) ^ 2 +
        (lam₀ - lam₀) / 4 * (ξ 1) ^ 2 : ℝ) : ℂ)) = 1 := by
    simp
  rw [hnorm, hzero1, hzero2, mul_one, mul_one]
  set p := ((‖κ₀‖ ^ 2 : ℝ) : ℂ) * chirpC (Ω.chirpM - Ω.chirpK) x *
    quarterChirpC (Ω.chirpM - Ω.chirpK) ξ
  rw [mul_assoc p, mul_assoc p]
  congr 1
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma measurableSet_boxWindow2D (T : ℝ) : MeasurableSet (boxWindow2D T) :=
  (measurableSet_Icc.preimage
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
    (measurableSet_Icc.preimage
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1).measurable)

private lemma integral_Icc_cexp_mul {T a : ℝ} (hT : 0 ≤ T) :
    (∫ t in Icc (-(T / 2)) (T / 2), Complex.exp (Complex.I * ((a * t : ℝ) : ℂ))) =
      (T * Real.sinc (T / 2 * a) : ℂ) := by
  have hle : -(T / 2) ≤ T / 2 := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  by_cases ha : a = 0
  · subst ha
    simp [Real.sinc_zero]
  · have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    let F : ℝ → ℂ := fun t ↦
      Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) / (Complex.I * (a : ℂ))
    have hderiv : ∀ t ∈ uIcc (-(T / 2)) (T / 2),
        HasDerivAt F (Complex.exp (Complex.I * ((a * t : ℝ) : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((a * s : ℝ) : ℂ))
          (Complex.I * (a : ℂ)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ (a * s : ℝ)) a t := by
          simpa using (hasDerivAt_id t).const_mul a
        simpa using (hlin.ofReal_comp).const_mul Complex.I
      have hd := (Complex.hasDerivAt_exp _ |>.comp t h1).div_const (Complex.I * (a : ℂ))
      have hmul : Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) * (Complex.I * (a : ℂ)) /
          (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) := by
        field_simp [Complex.I_ne_zero, haC]
      rwa [hmul] at hd
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * ((a * t : ℝ) : ℂ))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    dsimp [F]
    have hsin :
        Complex.exp (Complex.I * ((a * (T / 2) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((a * -(T / 2) : ℝ) : ℂ)) =
        2 * Complex.I * (Real.sin (T / 2 * a) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have harg1 : Complex.I * ((a * (T / 2) : ℝ) : ℂ) = ((T / 2 * a : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have harg2 : Complex.I * ((a * -(T / 2) : ℝ) : ℂ) =
          -(((T / 2 * a : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg1, harg2]
      set z : ℂ := ((T / 2 * a : ℝ) : ℂ) * Complex.I
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        Complex.exp z - Complex.exp (-z)
          = (Complex.exp (-z) - Complex.exp z) * (Complex.I * Complex.I) := by
            rw [hI2]; ring
        _ = 2 * Complex.I * ((Complex.exp (-z) - Complex.exp z) * Complex.I / 2) := by
            ring
        _ = 2 * Complex.I *
              ((Complex.exp (-((T / 2 * a : ℝ) : ℂ) * Complex.I) -
                Complex.exp (((T / 2 * a : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) := by
            dsimp [z]; simp only [neg_mul]
    rw [← sub_div, hsin]
    by_cases hT0 : T = 0
    · subst hT0; simp
    · have hhalf : T / 2 ≠ 0 := div_ne_zero hT0 two_ne_zero
      have harg : T / 2 * a ≠ 0 := mul_ne_zero hhalf ha
      rw [Real.sinc_of_ne_zero harg]
      push_cast
      field_simp [Complex.I_ne_zero, haC, hT0]

private lemma integral_boxWindow2D_cexp_sep {T a b : ℝ} (hT : 0 ≤ T) :
    (∫ ξ in boxWindow2D T,
      Complex.exp (Complex.I * ((a * ξ 0 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((b * ξ 1 : ℝ) : ℂ))) =
      ((T ^ 2 * Real.sinc (T / 2 * a) * Real.sinc (T / 2 * b) : ℝ) : ℂ) := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let eLp : Vec2 ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hmp1 : MeasurePreserving eLp volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hmp2 : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  let φ : Vec2 ≃ᵐ ℝ × ℝ := eLp.trans e
  have hmp : MeasurePreserving φ volume volume := hmp2.comp hmp1
  have hpre :
      φ ⁻¹' (Icc (-(T / 2)) (T / 2) ×ˢ Icc (-(T / 2)) (T / 2)) = boxWindow2D T := by
    ext ξ
    have h0 : (φ ξ).1 = ξ 0 := rfl
    have h1 : (φ ξ).2 = ξ 1 := rfl
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, boxWindow2D, Set.mem_ofPred_eq,
      h0, h1]
  rw [← hpre]
  have hinv := hmp.setIntegral_preimage_emb φ.measurableEmbedding
    (fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * ((a * p.1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((b * p.2 : ℝ) : ℂ)))
    (Icc (-(T / 2)) (T / 2) ×ˢ Icc (-(T / 2)) (T / 2))
  have hfun :
      (fun ξ : Vec2 ↦
        Complex.exp (Complex.I * ((a * (φ ξ).1 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((b * (φ ξ).2 : ℝ) : ℂ))) =
      fun ξ : Vec2 ↦
        Complex.exp (Complex.I * ((a * ξ 0 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((b * ξ 1 : ℝ) : ℂ)) := by
    ext ξ
    rfl
  rw [hfun] at hinv
  have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ ↦ Complex.exp (Complex.I * ((a * x : ℝ) : ℂ)))
    (fun y : ℝ ↦ Complex.exp (Complex.I * ((b * y : ℝ) : ℂ)))
    (Icc (-(T / 2)) (T / 2)) (Icc (-(T / 2)) (T / 2))
  rw [← Measure.volume_eq_prod ℝ ℝ] at hprod
  rw [hinv, hprod, integral_Icc_cexp_mul hT, integral_Icc_cexp_mul hT]
  push_cast
  ring

/-- Closed-form $\mathrm{sinc} \times \mathrm{sinc}$ formula for the rectangularly windowed
2D-NSQPWD of a single-component 2D-LFM signal when $\mathbf{m} = \mathbf{k}$. -/
theorem windowedNsqpwd_lfm_single (Ω : KernelMatrices) (hkm : Ω.chirpK = Ω.chirpM)
    {T : ℝ} (hT : 0 ≤ T) (κ₀ : ℂ) (α₀ β₀ μ₀ lam₀ : ℝ) (x ω : Vec2) :
    windowedNsqpwd Ω T (lfmSignal κ₀ α₀ β₀ μ₀ lam₀) x ω =
      (((‖κ₀‖ ^ 2 * T ^ 2 * |Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        (Real.sinc ((T / 2) * (Ω.chirpM 3 + Ω.chirpM 1 * x 1 + α₀ +
          2 * x 0 * (Ω.chirpM 0 + β₀) + Ω.B 0 0 * ω 0 + Ω.B 0 1 * ω 1)) : ℂ) *
        (Real.sinc ((T / 2) * (Ω.chirpM 4 + Ω.chirpM 1 * x 0 + μ₀ +
          2 * x 1 * (Ω.chirpM 2 + lam₀) + Ω.B 0 1 * ω 0 + Ω.B 1 1 * ω 1)) : ℂ) := by
  have h10 : Ω.B 1 0 = Ω.B 0 1 := by
    have := congr_fun (congr_fun Ω.B_symm 0) 1
    simpa using this
  rw [windowedNsqpwd_def, windowedCrossNsqpwd, hkm, sub_self, chirpC_zero_param, mul_one]
  set A₁ : ℝ := Ω.chirpM 3 + Ω.chirpM 1 * x 1 + α₀ +
    2 * x 0 * (Ω.chirpM 0 + β₀) + Ω.B 0 0 * ω 0 + Ω.B 0 1 * ω 1
  set A₂ : ℝ := Ω.chirpM 4 + Ω.chirpM 1 * x 0 + μ₀ +
    2 * x 1 * (Ω.chirpM 2 + lam₀) + Ω.B 0 1 * ω 0 + Ω.B 1 1 * ω 1
  have hint :
      (∫ ξ in boxWindow2D T,
        chirpModM Ω (lfmSignal κ₀ α₀ β₀ μ₀ lam₀) (x + (1 / 2 : ℝ) • ξ) *
          star (chirpModK Ω (lfmSignal κ₀ α₀ β₀ μ₀ lam₀) (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) =
      ((‖κ₀‖ ^ 2 : ℝ) : ℂ) *
        ∫ ξ in boxWindow2D T,
          Complex.exp (Complex.I * ((A₁ * ξ 0 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((A₂ * ξ 1 : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxWindow2D T) fun ξ _ ↦ ?_
    rw [lfm_chirp_product_eq, hkm, sub_self, chirpC_zero_param]
    simp only [quarterChirpC, quadPhase_zero_param, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      mul_one, bilinForm_def, h10, mul_assoc]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [← mul_add, ← Complex.ofReal_add]
    congr 2
    dsimp [A₁, A₂]
    ring
  rw [hint, integral_boxWindow2D_cexp_sep hT]
  push_cast
  ring

private lemma setIntegral_sum_four {s : Set Vec2} (F11 F12 F21 F22 : Vec2 → ℂ)
    (h11 : IntegrableOn F11 s) (h12 : IntegrableOn F12 s)
    (h21 : IntegrableOn F21 s) (h22 : IntegrableOn F22 s) :
    (∫ ξ in s, (F11 ξ + F22 ξ) + (F12 ξ + F21 ξ)) =
      (∫ ξ in s, F11 ξ) + (∫ ξ in s, F22 ξ) + (∫ ξ in s, F12 ξ) + (∫ ξ in s, F21 ξ) := by
  have hint1 : IntegrableOn (fun ξ ↦ F11 ξ + F22 ξ) s := h11.add h22
  have hint2 : IntegrableOn (fun ξ ↦ F12 ξ + F21 ξ) s := h12.add h21
  rw [integral_add hint1 hint2, integral_add h11 h22, integral_add h12 h21]
  ring

/-- Additive decomposition of the windowed 2D-NSQPWD of a sum $f_1 + f_2$ into two auto-terms
and two cross-terms. -/
theorem windowedNsqpwd_add (Ω : KernelMatrices) (T : ℝ) (f₁ f₂ : Vec2 → ℂ) (x ω : Vec2)
    (h11 : IntegrableOn (fun ξ ↦ chirpModM Ω f₁ (x + (1 / 2 : ℝ) • ξ) *
      star (chirpModK Ω f₁ (x - (1 / 2 : ℝ) • ξ)) *
      Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) (boxWindow2D T))
    (h12 : IntegrableOn (fun ξ ↦ chirpModM Ω f₁ (x + (1 / 2 : ℝ) • ξ) *
      star (chirpModK Ω f₂ (x - (1 / 2 : ℝ) • ξ)) *
      Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) (boxWindow2D T))
    (h21 : IntegrableOn (fun ξ ↦ chirpModM Ω f₂ (x + (1 / 2 : ℝ) • ξ) *
      star (chirpModK Ω f₁ (x - (1 / 2 : ℝ) • ξ)) *
      Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) (boxWindow2D T))
    (h22 : IntegrableOn (fun ξ ↦ chirpModM Ω f₂ (x + (1 / 2 : ℝ) • ξ) *
      star (chirpModK Ω f₂ (x - (1 / 2 : ℝ) • ξ)) *
      Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) (boxWindow2D T)) :
    windowedNsqpwd Ω T (f₁ + f₂) x ω =
      windowedNsqpwd Ω T f₁ x ω + windowedNsqpwd Ω T f₂ x ω +
        windowedCrossNsqpwd Ω T f₁ f₂ x ω + windowedCrossNsqpwd Ω T f₂ f₁ x ω := by
  simp only [windowedNsqpwd, windowedCrossNsqpwd]
  have hfun :
      (fun ξ : Vec2 ↦ chirpModM Ω (f₁ + f₂) (x + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω (f₁ + f₂) (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) =
      fun ξ : Vec2 ↦
        (chirpModM Ω f₁ (x + (1 / 2 : ℝ) • ξ) * star (chirpModK Ω f₁ (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ)) +
         chirpModM Ω f₂ (x + (1 / 2 : ℝ) • ξ) * star (chirpModK Ω f₂ (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) +
        (chirpModM Ω f₁ (x + (1 / 2 : ℝ) • ξ) * star (chirpModK Ω f₂ (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ)) +
         chirpModM Ω f₂ (x + (1 / 2 : ℝ) • ξ) * star (chirpModK Ω f₁ (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) := by
    ext ξ
    simp only [chirpModM_apply, chirpModK_apply, Pi.add_apply, add_mul, star_add]
    ring
  rw [hfun, setIntegral_sum_four _ _ _ _ h11 h12 h21 h22]
  ring

/-- Closed-form $\mathrm{sinc} \times \mathrm{sinc}$ expression for the cross-term
$\mathcal{W}_{\mathcal{U}_1, \mathcal{U}_2}^\Omega$ of two 2D-LFM components with matching
chirp rates $\beta_1 = \beta_2$, $\lambda_1 = \lambda_2$ when $\mathbf{m} = \mathbf{k}$. -/
theorem windowedCrossNsqpwd_lfm_cross (Ω : KernelMatrices) (hkm : Ω.chirpK = Ω.chirpM)
    {T : ℝ} (hT : 0 ≤ T) (κ₁ κ₂ : ℂ) (α₁ α₂ β μ₁ μ₂ lam : ℝ) (x ω : Vec2) :
    windowedCrossNsqpwd Ω T (lfmSignal κ₁ α₁ β μ₁ lam) (lfmSignal κ₂ α₂ β μ₂ lam) x ω =
      (κ₁ * star κ₂ * ((T ^ 2 * |Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        Complex.exp (Complex.I * (((α₁ - α₂) * x 0 + (μ₁ - μ₂) * x 1 : ℝ) : ℂ)) *
        (Real.sinc ((T / 2) * (Ω.chirpM 3 + Ω.chirpM 1 * x 1 + (α₁ + α₂) / 2 +
          2 * x 0 * (Ω.chirpM 0 + β) + Ω.B 0 0 * ω 0 + Ω.B 0 1 * ω 1)) : ℂ) *
        (Real.sinc ((T / 2) * (Ω.chirpM 4 + Ω.chirpM 1 * x 0 + (μ₁ + μ₂) / 2 +
          2 * x 1 * (Ω.chirpM 2 + lam) + Ω.B 0 1 * ω 0 + Ω.B 1 1 * ω 1)) : ℂ) := by
  have h10 : Ω.B 1 0 = Ω.B 0 1 := by
    have := congr_fun (congr_fun Ω.B_symm 0) 1
    simpa using this
  rw [windowedCrossNsqpwd, hkm, sub_self, chirpC_zero_param, mul_one]
  set A₁ : ℝ := Ω.chirpM 3 + Ω.chirpM 1 * x 1 + (α₁ + α₂) / 2 +
    2 * x 0 * (Ω.chirpM 0 + β) + Ω.B 0 0 * ω 0 + Ω.B 0 1 * ω 1
  set A₂ : ℝ := Ω.chirpM 4 + Ω.chirpM 1 * x 0 + (μ₁ + μ₂) / 2 +
    2 * x 1 * (Ω.chirpM 2 + lam) + Ω.B 0 1 * ω 0 + Ω.B 1 1 * ω 1
  have hint :
      (∫ ξ in boxWindow2D T,
        chirpModM Ω (lfmSignal κ₁ α₁ β μ₁ lam) (x + (1 / 2 : ℝ) • ξ) *
          star (chirpModK Ω (lfmSignal κ₂ α₂ β μ₂ lam) (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) =
      (κ₁ * star κ₂ *
        Complex.exp (Complex.I * (((α₁ - α₂) * x 0 + (μ₁ - μ₂) * x 1 : ℝ) : ℂ))) *
        ∫ ξ in boxWindow2D T,
          Complex.exp (Complex.I * ((A₁ * ξ 0 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((A₂ * ξ 1 : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxWindow2D T) fun ξ _ ↦ ?_
    rw [lfm_cross_chirp_product_eq, hkm, sub_self, chirpC_zero_param]
    simp only [quarterChirpC, quadPhase_zero_param, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      mul_one, sub_self, zero_div, zero_mul, add_zero, zero_add, bilinForm_def, h10, mul_assoc]
    congr 1; congr 1; congr 1
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hlin :
        ((Ω.chirpM 0 + Ω.chirpM 0) * x 0 + (Ω.chirpM 3 + 3 * Ω.chirpM 3) / 4 +
          (Ω.chirpM 1 + Ω.chirpM 1) / 2 * x 1 + (α₁ + α₂) / 2 + (β + β) * x 0) * ξ 0 +
          (((Ω.chirpM 1 + Ω.chirpM 1) / 2 * x 0 + (Ω.chirpM 2 + Ω.chirpM 2) * x 1 +
            (Ω.chirpM 4 + 3 * Ω.chirpM 4) / 4 + (μ₁ + μ₂) / 2 + (lam + lam) * x 1) * ξ 1 +
          (ω 0 * (Ω.B 0 0 * ξ 0 + Ω.B 0 1 * ξ 1) +
            ω 1 * (Ω.B 0 1 * ξ 0 + Ω.B 1 1 * ξ 1))) =
        A₁ * ξ 0 + A₂ * ξ 1 := by
      dsimp [A₁, A₂]
      ring
    simp only [← mul_add, ← Complex.ofReal_add]
    rw [hlin]
  rw [hint, integral_boxWindow2D_cexp_sep hT]
  push_cast
  ring

private lemma isCompact_boxWindow2D (T : ℝ) : IsCompact (boxWindow2D T) := by
  let e : Vec2 ≃ₜ (Fin 2 → ℝ) := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  have hpre :
      e ⁻¹' Set.pi Set.univ (fun _ : Fin 2 ↦ Icc (-(T / 2)) (T / 2)) = boxWindow2D T := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two, boxWindow2D,
      Set.mem_ofPred_eq, e]
    rfl
  rw [← hpre]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma continuous_lfmSignal (κ : ℂ) (α β μ lam : ℝ) :
    Continuous (lfmSignal κ α β μ lam) := by
  unfold lfmSignal
  fun_prop

private lemma integrableOn_chirpMod_boxWindow2D (Ω : KernelMatrices) (T : ℝ)
    {f g : Vec2 → ℂ} (hf : Continuous f) (hg : Continuous g) (x ω : Vec2) :
    IntegrableOn (fun ξ ↦ chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
      star (chirpModK Ω g (x - (1 / 2 : ℝ) • ξ)) *
      Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) (boxWindow2D T) := by
  have hcont :
      Continuous (fun ξ : Vec2 ↦ chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω g (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) := by
    have h1 : Continuous (fun ξ : Vec2 ↦ chirpModM Ω f (x + (1 / 2 : ℝ) • ξ)) := by
      simp only [chirpModM_apply]
      exact (hf.comp (by fun_prop)).mul ((continuous_chirpC Ω.chirpM).comp (by fun_prop))
    have h2 : Continuous (fun ξ : Vec2 ↦ star (chirpModK Ω g (x - (1 / 2 : ℝ) • ξ))) := by
      simp only [chirpModK_apply]
      exact ((hg.comp (by fun_prop)).mul ((continuous_chirpC Ω.chirpK).comp (by fun_prop))).star
    have h3 : Continuous (fun ξ : Vec2 ↦ Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) := by
      simp_rw [bilinForm_def]
      fun_prop
    exact (h1.mul h2).mul h3
  exact hcont.continuousOn.integrableOn_compact (isCompact_boxWindow2D T)

/-- Closed-form $\mathrm{sinc} \times \mathrm{sinc}$ expansion of the windowed 2D-NSQPWD for a
bi-component 2D-LFM signal with shared chirp rates $\beta, \lambda$ when $\mathbf{m} =
\mathbf{k}$. -/
theorem windowedNsqpwd_lfm_bicomponent (Ω : KernelMatrices) (hkm : Ω.chirpK = Ω.chirpM)
    {T : ℝ} (hT : 0 ≤ T) (κ₁ κ₂ : ℂ) (α₁ α₂ β μ₁ μ₂ lam : ℝ) (x ω : Vec2) :
    windowedNsqpwd Ω T (lfmSignal κ₁ α₁ β μ₁ lam + lfmSignal κ₂ α₂ β μ₂ lam) x ω =
      (((‖κ₁‖ ^ 2 * T ^ 2 * |Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        (Real.sinc ((T / 2) * (Ω.chirpM 3 + Ω.chirpM 1 * x 1 + α₁ +
          2 * x 0 * (Ω.chirpM 0 + β) + Ω.B 0 0 * ω 0 + Ω.B 0 1 * ω 1)) : ℂ) *
        (Real.sinc ((T / 2) * (Ω.chirpM 4 + Ω.chirpM 1 * x 0 + μ₁ +
          2 * x 1 * (Ω.chirpM 2 + lam) + Ω.B 0 1 * ω 0 + Ω.B 1 1 * ω 1)) : ℂ) +
      (((‖κ₂‖ ^ 2 * T ^ 2 * |Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        (Real.sinc ((T / 2) * (Ω.chirpM 3 + Ω.chirpM 1 * x 1 + α₂ +
          2 * x 0 * (Ω.chirpM 0 + β) + Ω.B 0 0 * ω 0 + Ω.B 0 1 * ω 1)) : ℂ) *
        (Real.sinc ((T / 2) * (Ω.chirpM 4 + Ω.chirpM 1 * x 0 + μ₂ +
          2 * x 1 * (Ω.chirpM 2 + lam) + Ω.B 0 1 * ω 0 + Ω.B 1 1 * ω 1)) : ℂ) +
      (κ₁ * star κ₂ * ((T ^ 2 * |Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        Complex.exp (Complex.I * (((α₁ - α₂) * x 0 + (μ₁ - μ₂) * x 1 : ℝ) : ℂ)) *
        (Real.sinc ((T / 2) * (Ω.chirpM 3 + Ω.chirpM 1 * x 1 + (α₁ + α₂) / 2 +
          2 * x 0 * (Ω.chirpM 0 + β) + Ω.B 0 0 * ω 0 + Ω.B 0 1 * ω 1)) : ℂ) *
        (Real.sinc ((T / 2) * (Ω.chirpM 4 + Ω.chirpM 1 * x 0 + (μ₁ + μ₂) / 2 +
          2 * x 1 * (Ω.chirpM 2 + lam) + Ω.B 0 1 * ω 0 + Ω.B 1 1 * ω 1)) : ℂ) +
      (κ₂ * star κ₁ * ((T ^ 2 * |Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        Complex.exp (Complex.I * (((α₂ - α₁) * x 0 + (μ₂ - μ₁) * x 1 : ℝ) : ℂ)) *
        (Real.sinc ((T / 2) * (Ω.chirpM 3 + Ω.chirpM 1 * x 1 + (α₂ + α₁) / 2 +
          2 * x 0 * (Ω.chirpM 0 + β) + Ω.B 0 0 * ω 0 + Ω.B 0 1 * ω 1)) : ℂ) *
        (Real.sinc ((T / 2) * (Ω.chirpM 4 + Ω.chirpM 1 * x 0 + (μ₂ + μ₁) / 2 +
          2 * x 1 * (Ω.chirpM 2 + lam) + Ω.B 0 1 * ω 0 + Ω.B 1 1 * ω 1)) : ℂ) := by
  have h11 := integrableOn_chirpMod_boxWindow2D Ω T
    (continuous_lfmSignal κ₁ α₁ β μ₁ lam) (continuous_lfmSignal κ₁ α₁ β μ₁ lam) x ω
  have h12 := integrableOn_chirpMod_boxWindow2D Ω T
    (continuous_lfmSignal κ₁ α₁ β μ₁ lam) (continuous_lfmSignal κ₂ α₂ β μ₂ lam) x ω
  have h21 := integrableOn_chirpMod_boxWindow2D Ω T
    (continuous_lfmSignal κ₂ α₂ β μ₂ lam) (continuous_lfmSignal κ₁ α₁ β μ₁ lam) x ω
  have h22 := integrableOn_chirpMod_boxWindow2D Ω T
    (continuous_lfmSignal κ₂ α₂ β μ₂ lam) (continuous_lfmSignal κ₂ α₂ β μ₂ lam) x ω
  rw [windowedNsqpwd_add Ω T _ _ x ω h11 h12 h21 h22,
    windowedNsqpwd_lfm_single Ω hkm hT κ₁ α₁ β μ₁ lam x ω,
    windowedNsqpwd_lfm_single Ω hkm hT κ₂ α₂ β μ₂ lam x ω,
    windowedCrossNsqpwd_lfm_cross Ω hkm hT κ₁ κ₂ α₁ α₂ β μ₁ μ₂ lam x ω,
    windowedCrossNsqpwd_lfm_cross Ω hkm hT κ₂ κ₁ α₂ α₁ β μ₂ μ₁ lam x ω]

private lemma setIntegral_sum_nine {s : Set Vec2} (F : Fin 3 → Fin 3 → Vec2 → ℂ)
    (hint : ∀ i j : Fin 3, IntegrableOn (F i j) s) :
    (∫ ξ in s, ((F 0 0 ξ + F 1 1 ξ) + F 2 2 ξ) +
      (((F 0 1 ξ + F 0 2 ξ) + (F 1 0 ξ + F 1 2 ξ)) + (F 2 0 ξ + F 2 1 ξ))) =
      ((∫ ξ in s, F 0 0 ξ) + (∫ ξ in s, F 1 1 ξ) + (∫ ξ in s, F 2 2 ξ)) +
        (((∫ ξ in s, F 0 1 ξ) + (∫ ξ in s, F 0 2 ξ)) +
         ((∫ ξ in s, F 1 0 ξ) + (∫ ξ in s, F 1 2 ξ)) +
         ((∫ ξ in s, F 2 0 ξ) + (∫ ξ in s, F 2 1 ξ))) := by
  have ha012 : IntegrableOn (fun ξ ↦ (F 0 0 ξ + F 1 1 ξ) + F 2 2 ξ) s :=
    ((hint 0 0).add (hint 1 1)).add (hint 2 2)
  have hc012 : IntegrableOn (fun ξ ↦
      ((F 0 1 ξ + F 0 2 ξ) + (F 1 0 ξ + F 1 2 ξ)) + (F 2 0 ξ + F 2 1 ξ)) s :=
    (((hint 0 1).add (hint 0 2)).add ((hint 1 0).add (hint 1 2))).add ((hint 2 0).add (hint 2 1))
  have hsplit := integral_add ha012 hc012
  have ha := integral_add ((hint 0 0).add (hint 1 1)) (hint 2 2)
  have ha01 := integral_add (hint 0 0) (hint 1 1)
  have hc := integral_add (((hint 0 1).add (hint 0 2)).add ((hint 1 0).add (hint 1 2)))
    ((hint 2 0).add (hint 2 1))
  have hc01 := integral_add ((hint 0 1).add (hint 0 2)) ((hint 1 0).add (hint 1 2))
  have hc0 := integral_add (hint 0 1) (hint 0 2)
  have hc1 := integral_add (hint 1 0) (hint 1 2)
  have hc2 := integral_add (hint 2 0) (hint 2 1)
  dsimp only [Pi.add_apply] at hsplit ha ha01 hc hc01 hc0 hc1 hc2
  rw [hsplit, ha, ha01, hc, hc01, hc0, hc1, hc2]

/-- Auto-term and cross-term decomposition of the windowed 2D-NSQPWD for a tri-component signal
$\mathcal{U} = \sum_{n=1}^3 \mathcal{U}_n$. -/
theorem windowedNsqpwd_sum_three (Ω : KernelMatrices) (T : ℝ) (f : Fin 3 → Vec2 → ℂ) (x ω : Vec2)
    (hint : ∀ i j : Fin 3, IntegrableOn (fun ξ ↦ chirpModM Ω (f i) (x + (1 / 2 : ℝ) • ξ) *
      star (chirpModK Ω (f j) (x - (1 / 2 : ℝ) • ξ)) *
      Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) (boxWindow2D T)) :
    windowedNsqpwd Ω T (∑ i : Fin 3, f i) x ω =
      (∑ i : Fin 3, windowedNsqpwd Ω T (f i) x ω) +
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, windowedCrossNsqpwd Ω T (f i) (f j) x ω := by
  simp only [windowedNsqpwd, windowedCrossNsqpwd, Fin.sum_univ_three]
  let F : Fin 3 → Fin 3 → Vec2 → ℂ := fun i j ξ ↦
    chirpModM Ω (f i) (x + (1 / 2 : ℝ) • ξ) * star (chirpModK Ω (f j) (x - (1 / 2 : ℝ) • ξ)) *
      Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))
  have hfun :
      (fun ξ : Vec2 ↦ chirpModM Ω (f 0 + f 1 + f 2) (x + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω (f 0 + f 1 + f 2) (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) =
      fun ξ : Vec2 ↦ ((F 0 0 ξ + F 1 1 ξ) + F 2 2 ξ) +
        (((F 0 1 ξ + F 0 2 ξ) + (F 1 0 ξ + F 1 2 ξ)) + (F 2 0 ξ + F 2 1 ξ)) := by
    ext ξ
    simp only [F, chirpModM_apply, chirpModK_apply, Pi.add_apply, add_mul, star_add]
    ring
  rw [hfun, setIntegral_sum_nine F hint]
  have he0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have he2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rw [he0, he1, he2]
  simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  dsimp only [F]
  ring

/-- Closed-form $\mathrm{sinc} \times \mathrm{sinc}$ expansion for a tri-component 2D-LFM signal
with shared chirp rates $\beta, \lambda$ when $\mathbf{m} = \mathbf{k}$. -/
theorem windowedNsqpwd_lfm_tricomponent (Ω : KernelMatrices) (hkm : Ω.chirpK = Ω.chirpM)
    {T : ℝ} (hT : 0 ≤ T) (κ : Fin 3 → ℂ) (α μ : Fin 3 → ℝ) (β lam : ℝ) (x ω : Vec2) :
    windowedNsqpwd Ω T (∑ i : Fin 3, fun t ↦ lfmSignal (κ i) (α i) β (μ i) lam t) x ω =
      (∑ i : Fin 3,
        (((‖κ i‖ ^ 2 * T ^ 2 * |Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
          (Real.sinc ((T / 2) * (Ω.chirpM 3 + Ω.chirpM 1 * x 1 + α i +
            2 * x 0 * (Ω.chirpM 0 + β) + Ω.B 0 0 * ω 0 + Ω.B 0 1 * ω 1)) : ℂ) *
          (Real.sinc ((T / 2) * (Ω.chirpM 4 + Ω.chirpM 1 * x 0 + μ i +
            2 * x 1 * (Ω.chirpM 2 + lam) + Ω.B 0 1 * ω 0 + Ω.B 1 1 * ω 1)) : ℂ)) +
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        (κ i * star (κ j) * ((T ^ 2 * |Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (((α i - α j) * x 0 + (μ i - μ j) * x 1 : ℝ) : ℂ)) *
          (Real.sinc ((T / 2) * (Ω.chirpM 3 + Ω.chirpM 1 * x 1 + (α i + α j) / 2 +
            2 * x 0 * (Ω.chirpM 0 + β) + Ω.B 0 0 * ω 0 + Ω.B 0 1 * ω 1)) : ℂ) *
          (Real.sinc ((T / 2) * (Ω.chirpM 4 + Ω.chirpM 1 * x 0 + (μ i + μ j) / 2 +
            2 * x 1 * (Ω.chirpM 2 + lam) + Ω.B 0 1 * ω 0 + Ω.B 1 1 * ω 1)) : ℂ) := by
  have hint : ∀ i j : Fin 3, IntegrableOn (fun ξ ↦
      chirpModM Ω (lfmSignal (κ i) (α i) β (μ i) lam) (x + (1 / 2 : ℝ) • ξ) *
      star (chirpModK Ω (lfmSignal (κ j) (α j) β (μ j) lam) (x - (1 / 2 : ℝ) • ξ)) *
      Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) (boxWindow2D T) :=
    fun i j ↦ integrableOn_chirpMod_boxWindow2D Ω T
      (continuous_lfmSignal (κ i) (α i) β (μ i) lam)
      (continuous_lfmSignal (κ j) (α j) β (μ j) lam) x ω
  rw [windowedNsqpwd_sum_three Ω T (fun i t ↦ lfmSignal (κ i) (α i) β (μ i) lam t) x ω hint]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact windowedNsqpwd_lfm_single Ω hkm hT (κ i) (α i) β (μ i) lam x ω
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact windowedCrossNsqpwd_lfm_cross Ω hkm hT (κ i) (κ j) (α i) (α j) β (μ i) (μ j) lam x ω

/-- The concrete matrix parameter tuple $\Omega_0$ satisfies $\mathbf{k} = \mathbf{m}$. -/
theorem concreteOmega0_chirpK_eq_chirpM :
    concreteOmega0.chirpK = concreteOmega0.chirpM := by
  ext i
  fin_cases i <;>
    simp [KernelMatrices.chirpK_def, KernelMatrices.chirpM_def,
      concreteOmega0_A, concreteOmega0_C, concreteOmega0_D, concreteOmega0_E] <;>
    norm_num

/-- The concrete matrix parameter tuple $\Omega_1$ satisfies $\mathbf{k} = \mathbf{m}$. -/
theorem concreteOmega1_chirpK_eq_chirpM :
    concreteOmega1.chirpK = concreteOmega1.chirpM := by
  ext i
  fin_cases i <;>
    simp [KernelMatrices.chirpK_def, KernelMatrices.chirpM_def,
      concreteOmega1_A, concreteOmega1_C, concreteOmega1_D, concreteOmega1_E] <;>
    norm_num

private lemma concreteOmega0_chirpM_coords :
    concreteOmega0.chirpM 0 = 1 ∧ concreteOmega0.chirpM 1 = 0 ∧
      concreteOmega0.chirpM 2 = 1 ∧ concreteOmega0.chirpM 3 = 4 ∧
      concreteOmega0.chirpM 4 = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [KernelMatrices.chirpM_def, concreteOmega0_C, concreteOmega0_E] <;>
    norm_num

private lemma concreteOmega0_B_coords :
    concreteOmega0.B 0 0 = 2 ∧ concreteOmega0.B 0 1 = 1 ∧
      concreteOmega0.B 1 1 = 4 ∧ |concreteOmega0.B.det| = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [concreteOmega0_B]
  · simp [concreteOmega0_B]
  · simp [concreteOmega0_B]
  · norm_num [Matrix.det_fin_two, concreteOmega0_B]

private lemma concreteOmega1_chirpM_coords :
    concreteOmega1.chirpM 0 = 1 ∧ concreteOmega1.chirpM 1 = 0 ∧
      concreteOmega1.chirpM 2 = 1 ∧ concreteOmega1.chirpM 3 = 4 ∧
      concreteOmega1.chirpM 4 = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [KernelMatrices.chirpM_def, concreteOmega1_C, concreteOmega1_E] <;>
    norm_num

private lemma concreteOmega1_B_coords :
    concreteOmega1.B 0 0 = 2 ∧ concreteOmega1.B 0 1 = 1 ∧
      concreteOmega1.B 1 1 = 4 ∧ |concreteOmega1.B.det| = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [concreteOmega1_B]
  · simp [concreteOmega1_B]
  · simp [concreteOmega1_B]
  · norm_num [Matrix.det_fin_two, concreteOmega1_B]

private lemma lfm_auto_term_eq {κ : ℂ} {c m3 m4 α μ β lam a₀ a₁ b₀ b₁ : ℝ}
    (hc : ‖κ‖ ^ 2 * 40 ^ 2 * 7 = c) (ha₀ : m3 + α = a₀) (ha₁ : 2 * (1 + β) = a₁)
    (hb₀ : m4 + μ = b₀) (hb₁ : 2 * (1 + lam) = b₁) (x₀ x₁ ω₀ ω₁ : ℝ) :
    (((‖κ‖ ^ 2 * 40 ^ 2 * 7 : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        (Real.sinc (40 / 2 * (m3 + 0 * x₁ + α + 2 * x₀ * (1 + β) +
          2 * ω₀ + 1 * ω₁)) : ℂ) *
        (Real.sinc (40 / 2 * (m4 + 0 * x₀ + μ + 2 * x₁ * (1 + lam) +
          1 * ω₀ + 4 * ω₁)) : ℂ) =
      ((c : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        (Real.sinc (20 * (a₀ + a₁ * x₀ + 2 * ω₀ + ω₁)) : ℂ) *
        (Real.sinc (20 * (b₀ + b₁ * x₁ + ω₀ + 4 * ω₁)) : ℂ) := by
  have hs1 : Real.sinc (40 / 2 * (m3 + 0 * x₁ + α + 2 * x₀ * (1 + β) + 2 * ω₀ + 1 * ω₁)) =
      Real.sinc (20 * (a₀ + a₁ * x₀ + 2 * ω₀ + ω₁)) := by
    refine congrArg Real.sinc ?_
    rw [← ha₀, ← ha₁]
    ring
  have hs2 : Real.sinc (40 / 2 * (m4 + 0 * x₀ + μ + 2 * x₁ * (1 + lam) + 1 * ω₀ + 4 * ω₁)) =
      Real.sinc (20 * (b₀ + b₁ * x₁ + ω₀ + 4 * ω₁)) := by
    refine congrArg Real.sinc ?_
    rw [← hb₀, ← hb₁]
    ring
  rw [hc, hs1, hs2]

private lemma lfm_cross_term_eq {κᵢ κⱼ : ℂ} {c m3 m4 αᵢ αⱼ μᵢ μⱼ β lam dα dμ a₀ a₁ b₀ b₁ : ℝ}
    (hc : κᵢ * star κⱼ * ((40 ^ 2 * 7 : ℝ) : ℂ) = (c : ℂ))
    (hdα : αᵢ - αⱼ = dα) (hdμ : μᵢ - μⱼ = dμ)
    (ha₀ : m3 + (αᵢ + αⱼ) / 2 = a₀) (ha₁ : 2 * (1 + β) = a₁)
    (hb₀ : m4 + (μᵢ + μⱼ) / 2 = b₀) (hb₁ : 2 * (1 + lam) = b₁) (x₀ x₁ ω₀ ω₁ : ℝ) :
    (κᵢ * star κⱼ * ((40 ^ 2 * 7 : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        Complex.exp (Complex.I * (((αᵢ - αⱼ) * x₀ + (μᵢ - μⱼ) * x₁ : ℝ) : ℂ)) *
        (Real.sinc (40 / 2 * (m3 + 0 * x₁ + (αᵢ + αⱼ) / 2 + 2 * x₀ * (1 + β) +
          2 * ω₀ + 1 * ω₁)) : ℂ) *
        (Real.sinc (40 / 2 * (m4 + 0 * x₀ + (μᵢ + μⱼ) / 2 + 2 * x₁ * (1 + lam) +
          1 * ω₀ + 4 * ω₁)) : ℂ) =
      ((c : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        Complex.exp (Complex.I * ((dα * x₀ + dμ * x₁ : ℝ) : ℂ)) *
        (Real.sinc (20 * (a₀ + a₁ * x₀ + 2 * ω₀ + ω₁)) : ℂ) *
        (Real.sinc (20 * (b₀ + b₁ * x₁ + ω₀ + 4 * ω₁)) : ℂ) := by
  have hs1 :
      Real.sinc (40 / 2 * (m3 + 0 * x₁ + (αᵢ + αⱼ) / 2 + 2 * x₀ * (1 + β) +
        2 * ω₀ + 1 * ω₁)) =
      Real.sinc (20 * (a₀ + a₁ * x₀ + 2 * ω₀ + ω₁)) := by
    refine congrArg Real.sinc ?_
    rw [← ha₀, ← ha₁]
    ring
  have hs2 :
      Real.sinc (40 / 2 * (m4 + 0 * x₀ + (μᵢ + μⱼ) / 2 + 2 * x₁ * (1 + lam) +
        1 * ω₀ + 4 * ω₁)) =
      Real.sinc (20 * (b₀ + b₁ * x₁ + ω₀ + 4 * ω₁)) := by
    refine congrArg Real.sinc ?_
    rw [← hb₀, ← hb₁]
    ring
  rw [hc, hdα, hdμ, hs1, hs2]

/-- Closed-form windowed 2D-NSQPWD specialization for the single-component 2D-LFM signal
with $\Omega_0$, $T = 40$, $\kappa_0 = 1$, $\alpha_0 = 0.3$, $\beta_0 = 0.2$, $\mu_0 = 0.1$,
and $\lambda_0 = 0.5$. -/
theorem windowedNsqpwd_lfm_single_concreteOmega0 (x ω : Vec2) :
    windowedNsqpwd concreteOmega0 40 (lfmSignal 1 0.3 0.2 0.1 0.5) x ω =
      ((11200 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        (Real.sinc (20 * (4.3 + 2.4 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
        (Real.sinc (20 * (6.1 + 3 * x 1 + ω 0 + 4 * ω 1)) : ℂ) := by
  rcases concreteOmega0_chirpM_coords with ⟨hm0, hm1, hm2, hm3, hm4⟩
  rcases concreteOmega0_B_coords with ⟨hb00, hb01, hb11, hdet⟩
  rw [windowedNsqpwd_lfm_single concreteOmega0 concreteOmega0_chirpK_eq_chirpM
    (by norm_num : (0 : ℝ) ≤ 40), hm0, hm1, hm2, hm3, hm4, hb00, hb01, hb11, hdet]
  exact lfm_auto_term_eq (c := 11200) (m3 := 4) (m4 := 6) (a₀ := 4.3) (a₁ := 2.4)
    (b₀ := 6.1) (b₁ := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (x 0) (x 1) (ω 0) (ω 1)

/-- Closed-form windowed 2D-NSQPWD specialization for the bi-component 2D-LFM signal
with $\Omega_0$, $T = 40$, $\kappa_1 = 4$, $\alpha_1 = 0.2$, $\mu_1 = 0.15$, $\kappa_2 = 1$,
$\alpha_2 = 0.4$, $\mu_2 = 0.2$, $\beta = 0.05$, and $\lambda = 0.04$. -/
theorem windowedNsqpwd_lfm_bicomponent_concreteOmega0 (x ω : Vec2) :
    windowedNsqpwd concreteOmega0 40
        (lfmSignal 4 0.2 0.05 0.15 0.04 + lfmSignal 1 0.4 0.05 0.2 0.04) x ω =
      ((179200 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
          (Real.sinc (20 * (4.2 + 2.1 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
          (Real.sinc (20 * (6.15 + 2.08 * x 1 + ω 0 + 4 * ω 1)) : ℂ) +
        ((11200 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
          (Real.sinc (20 * (4.4 + 2.1 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
          (Real.sinc (20 * (6.2 + 2.08 * x 1 + ω 0 + 4 * ω 1)) : ℂ) +
        ((44800 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (((-0.2) * x 0 + (-0.05) * x 1 : ℝ) : ℂ)) *
          (Real.sinc (20 * (4.3 + 2.1 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
          (Real.sinc (20 * (6.175 + 2.08 * x 1 + ω 0 + 4 * ω 1)) : ℂ) +
        ((44800 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
          Complex.exp (Complex.I * ((0.2 * x 0 + 0.05 * x 1 : ℝ) : ℂ)) *
          (Real.sinc (20 * (4.3 + 2.1 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
          (Real.sinc (20 * (6.175 + 2.08 * x 1 + ω 0 + 4 * ω 1)) : ℂ) := by
  rcases concreteOmega0_chirpM_coords with ⟨hm0, hm1, hm2, hm3, hm4⟩
  rcases concreteOmega0_B_coords with ⟨hb00, hb01, hb11, hdet⟩
  rw [windowedNsqpwd_lfm_bicomponent concreteOmega0 concreteOmega0_chirpK_eq_chirpM
    (by norm_num : (0 : ℝ) ≤ 40) 4 1 0.2 0.4 0.05 0.15 0.2 0.04 x ω,
    hm0, hm1, hm2, hm3, hm4, hb00, hb01, hb11, hdet]
  rw [lfm_auto_term_eq (κ := (4 : ℂ)) (c := 179200) (m3 := 4) (m4 := 6) (a₀ := 4.2)
      (a₁ := 2.1) (b₀ := 6.15) (b₁ := 2.08) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    lfm_auto_term_eq (κ := (1 : ℂ)) (c := 11200) (m3 := 4) (m4 := 6) (a₀ := 4.4)
      (a₁ := 2.1) (b₀ := 6.2) (b₁ := 2.08) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    lfm_cross_term_eq (κᵢ := (4 : ℂ)) (κⱼ := (1 : ℂ)) (c := 44800) (m3 := 4) (m4 := 6)
      (dα := -0.2) (dμ := -0.05) (a₀ := 4.3) (a₁ := 2.1) (b₀ := 6.175) (b₁ := 2.08)
      (by simp only [star_one, mul_one]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    lfm_cross_term_eq (κᵢ := (1 : ℂ)) (κⱼ := (4 : ℂ)) (c := 44800) (m3 := 4) (m4 := 6)
      (dα := 0.2) (dμ := 0.05) (a₀ := 4.3) (a₁ := 2.1) (b₀ := 6.175) (b₁ := 2.08)
      (by simp only [star_ofNat]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
  simp only [Complex.ofReal_ofNat]

/-- Closed-form windowed 2D-NSQPWD specialization for the tri-component 2D-LFM signal
with $\Omega_1$, $T = 40$, $\kappa = (5, 1, 11)$, $\alpha = (2, 4, 6)$,
$\mu = (0.15, 6, 0.25)$, $\beta = 0.05$, and $\lambda = 0.04$. -/
theorem windowedNsqpwd_lfm_tricomponent_concreteOmega1 (x ω : Vec2) :
    windowedNsqpwd concreteOmega1 40
        (lfmSignal 5 2 0.05 0.15 0.04 + lfmSignal 1 4 0.05 6 0.04 +
          lfmSignal 11 6 0.05 0.25 0.04) x ω =
      (((280000 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
          (Real.sinc (20 * (6 + 2.1 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
          (Real.sinc (20 * (12.15 + 2.08 * x 1 + ω 0 + 4 * ω 1)) : ℂ) +
        ((11200 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
          (Real.sinc (20 * (8 + 2.1 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
          (Real.sinc (20 * (18 + 2.08 * x 1 + ω 0 + 4 * ω 1)) : ℂ) +
        ((1355200 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
          (Real.sinc (20 * (10 + 2.1 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
          (Real.sinc (20 * (12.25 + 2.08 * x 1 + ω 0 + 4 * ω 1)) : ℂ)) +
      (((56000 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (((-2) * x 0 + (-5.85) * x 1 : ℝ) : ℂ)) *
          (Real.sinc (20 * (7 + 2.1 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
          (Real.sinc (20 * (15.075 + 2.08 * x 1 + ω 0 + 4 * ω 1)) : ℂ) +
        ((616000 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (((-4) * x 0 + (-0.1) * x 1 : ℝ) : ℂ)) *
          (Real.sinc (20 * (8 + 2.1 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
          (Real.sinc (20 * (12.2 + 2.08 * x 1 + ω 0 + 4 * ω 1)) : ℂ) +
        (((56000 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
            Complex.exp (Complex.I * ((2 * x 0 + 5.85 * x 1 : ℝ) : ℂ)) *
            (Real.sinc (20 * (7 + 2.1 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
            (Real.sinc (20 * (15.075 + 2.08 * x 1 + ω 0 + 4 * ω 1)) : ℂ) +
          ((123200 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
            Complex.exp (Complex.I * (((-2) * x 0 + 5.75 * x 1 : ℝ) : ℂ)) *
            (Real.sinc (20 * (9 + 2.1 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
            (Real.sinc (20 * (15.125 + 2.08 * x 1 + ω 0 + 4 * ω 1)) : ℂ)) +
        (((616000 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
            Complex.exp (Complex.I * ((4 * x 0 + 0.1 * x 1 : ℝ) : ℂ)) *
            (Real.sinc (20 * (8 + 2.1 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
            (Real.sinc (20 * (12.2 + 2.08 * x 1 + ω 0 + 4 * ω 1)) : ℂ) +
          ((123200 : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
            Complex.exp (Complex.I * ((2 * x 0 + (-5.75) * x 1 : ℝ) : ℂ)) *
            (Real.sinc (20 * (9 + 2.1 * x 0 + 2 * ω 0 + ω 1)) : ℂ) *
            (Real.sinc (20 * (15.125 + 2.08 * x 1 + ω 0 + 4 * ω 1)) : ℂ))) := by
  let κ : Fin 3 → ℂ := ![5, 1, 11]
  let α : Fin 3 → ℝ := ![2, 4, 6]
  let μ : Fin 3 → ℝ := ![0.15, 6, 0.25]
  have hmain := windowedNsqpwd_lfm_tricomponent concreteOmega1 concreteOmega1_chirpK_eq_chirpM
    (by norm_num : (0 : ℝ) ≤ 40) κ α μ 0.05 0.04 x ω
  have he0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have he2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  simp only [Fin.sum_univ_three, he0, he1, he2,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at hmain
  rcases concreteOmega1_chirpM_coords with ⟨hm0, hm1, hm2, hm3, hm4⟩
  rcases concreteOmega1_B_coords with ⟨hb00, hb01, hb11, hdet⟩
  simp only [κ, α, μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hm0, hm1, hm2, hm3, hm4, hb00, hb01, hb11, hdet] at hmain
  rw [lfm_auto_term_eq (c := 280000) (m3 := 4) (m4 := 12) (a₀ := 6) (a₁ := 2.1)
      (b₀ := 12.15) (b₁ := 2.08) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    lfm_auto_term_eq (c := 11200) (m3 := 4) (m4 := 12) (a₀ := 8) (a₁ := 2.1)
      (b₀ := 18) (b₁ := 2.08) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    lfm_auto_term_eq (c := 1355200) (m3 := 4) (m4 := 12) (a₀ := 10) (a₁ := 2.1)
      (b₀ := 12.25) (b₁ := 2.08) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    lfm_cross_term_eq (c := 56000) (m3 := 4) (m4 := 12) (dα := -2) (dμ := -5.85)
      (a₀ := 7) (a₁ := 2.1) (b₀ := 15.075) (b₁ := 2.08)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    lfm_cross_term_eq (c := 616000) (m3 := 4) (m4 := 12) (dα := -4) (dμ := -0.1)
      (a₀ := 8) (a₁ := 2.1) (b₀ := 12.2) (b₁ := 2.08)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    lfm_cross_term_eq (c := 56000) (m3 := 4) (m4 := 12) (dα := 2) (dμ := 5.85)
      (a₀ := 7) (a₁ := 2.1) (b₀ := 15.075) (b₁ := 2.08)
      (by simp only [star_ofNat]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    lfm_cross_term_eq (c := 123200) (m3 := 4) (m4 := 12) (dα := -2) (dμ := 5.75)
      (a₀ := 9) (a₁ := 2.1) (b₀ := 15.125) (b₁ := 2.08)
      (by simp only [star_ofNat]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    lfm_cross_term_eq (c := 616000) (m3 := 4) (m4 := 12) (dα := 4) (dμ := 0.1)
      (a₀ := 8) (a₁ := 2.1) (b₀ := 12.2) (b₁ := 2.08)
      (by simp only [star_ofNat]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    lfm_cross_term_eq (c := 123200) (m3 := 4) (m4 := 12) (dα := 2) (dμ := -5.75)
      (a₀ := 9) (a₁ := 2.1) (b₀ := 15.125) (b₁ := 2.08)
      (by simp only [star_one]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)] at hmain
  simp only [Complex.ofReal_ofNat] at hmain
  exact hmain

end Papers.arxiv_2509_19310
