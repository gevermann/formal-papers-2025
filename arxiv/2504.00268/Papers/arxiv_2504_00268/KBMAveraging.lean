module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Ernesto Alvarez, Mariano Rodriguez
   Ricard, "The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical
   systems", arXiv:2504.00268, https://arxiv.org/abs/2504.00268. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_00268.MonomialOperators

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.IntermediateValue

/-!
# KBM Averaging Integrals and Polar Perturbation Field

Formalizes the Krylov–Bogoliubov–Mitropolsky (KBM) averaging integrals, closed-form trigonometric
evaluations, Bautin quadratic-interaction effective coefficients, and the clamped polar ODE vector
field Lipschitz estimate for perturbed planar oscillators in `arXiv:2504.00268`.

All proofs use standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2504_00268.kbmAmpAvg`, `Papers.arxiv_2504_00268.kbmPhaseAvg`: first-order KBM
  amplitude and phase averaging integrals $A_1(r), B_1(r)$.
* `Papers.arxiv_2504_00268.p3Integral`, `Papers.arxiv_2504_00268.q3Integral`,
  `Papers.arxiv_2504_00268.p3EffIntegral`: cubic and second-order effective Bautin KBM
  coefficients with closed forms `p3Integral_eq` and `q3Integral_eq`.
* `Papers.arxiv_2504_00268.integral_monomialVec_two_sin_eq_zero`,
  `Papers.arxiv_2504_00268.integral_monomialVec_two_cos_eq_zero`: vanishing of the first-order
  KBM averages of quadratic homogeneous perturbations $\mathcal{G}_2 \cdot \Lambda_2$.
* `Papers.arxiv_2504_00268.oscillatorPert`, `Papers.arxiv_2504_00268.polarClampedField`,
  `Papers.arxiv_2504_00268.lipschitzWith_polarClampedField`: rescaled oscillator perturbation,
  clamped polar ODE field, rational decompositions, and uniform spatial Lipschitz estimate.

## Source correspondence

- `Template.tex` (`arXiv:2504.00268`):
  - Section 2 (`\label{KBMM}`, `\label{eqrKBM}`, `\label{eqphiKBM}`): `kbmAmpAvg`,
    `kbmPhaseAvg`, `integral_monomialVec_two_sin_eq_zero`, `integral_monomialVec_two_cos_eq_zero`.
  - Section 2 (`\label{varsigma2}`, `\label{3rdLC}`): `p3Integral`, `q3Integral`,
    `p3EffIntegral`, `kbmAmpAvg_cubic_damped`, `kbmPhaseAvg_cubic_damped`, `kbmSteadyRadius`,
    `kbmPhaseFreq`, `oscillatorPert`, `polarClampedField`, `lipschitzWith_polarClampedField`.
-/

public section

open Asymptotics Filter Function intervalIntegral Matrix Metric Real Set Topology
open scoped NNReal

namespace Papers.arxiv_2504_00268

/-! ### 1. KBM Averaging Definitions and Trigonometric Moments -/

/-- First-order KBM amplitude averaging integral
$A_1(r) = -\frac{1}{2\pi} \int_0^{2\pi} f_1(r\cos\phi, -r\sin\phi)\sin\phi \, d\phi$. -/
noncomputable def kbmAmpAvg (f₁ : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / (2 * π)) * ∫ φ in (0 : ℝ)..(2 * π), f₁ (r * cos φ) (-r * sin φ) * sin φ

theorem kbmAmpAvg_def (f₁ : ℝ → ℝ → ℝ) :
    kbmAmpAvg f₁ = fun r ↦
      -(1 / (2 * π)) * ∫ φ in (0 : ℝ)..(2 * π), f₁ (r * cos φ) (-r * sin φ) * sin φ := by
  rfl

@[simp] theorem kbmAmpAvg_apply (f₁ : ℝ → ℝ → ℝ) (r : ℝ) :
    kbmAmpAvg f₁ r =
      -(1 / (2 * π)) * ∫ φ in (0 : ℝ)..(2 * π), f₁ (r * cos φ) (-r * sin φ) * sin φ := by
  rfl

/-- First-order KBM phase averaging integral
$B_1(r) = -\frac{1}{2\pi r} \int_0^{2\pi} f_1(r\cos\phi, -r\sin\phi)\cos\phi \, d\phi$. -/
noncomputable def kbmPhaseAvg (f₁ : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / (2 * π * r)) * ∫ φ in (0 : ℝ)..(2 * π), f₁ (r * cos φ) (-r * sin φ) * cos φ

theorem kbmPhaseAvg_def (f₁ : ℝ → ℝ → ℝ) :
    kbmPhaseAvg f₁ = fun r ↦
      -(1 / (2 * π * r)) * ∫ φ in (0 : ℝ)..(2 * π), f₁ (r * cos φ) (-r * sin φ) * cos φ := by
  rfl

@[simp] theorem kbmPhaseAvg_apply (f₁ : ℝ → ℝ → ℝ) (r : ℝ) :
    kbmPhaseAvg f₁ r =
      -(1 / (2 * π * r)) * ∫ φ in (0 : ℝ)..(2 * π), f₁ (r * cos φ) (-r * sin φ) * cos φ := by
  rfl

/-- Cubic KBM amplitude coefficient
$p_3 = \frac{1}{2\pi} \int_0^{2\pi} \mathcal{G}_3 \cdot \Lambda_3(\cos\phi, -\sqrt{\delta}\sin\phi)
\sin\phi \, d\phi$ (`\label{3rdLC}`). -/
noncomputable def p3Integral (G₃ : Fin 4 → ℝ) (δ : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ φ in (0 : ℝ)..(2 * π),
    (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) * sin φ

theorem p3Integral_def (G₃ : Fin 4 → ℝ) :
    p3Integral G₃ = fun δ ↦ (1 / (2 * π)) * ∫ φ in (0 : ℝ)..(2 * π),
      (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) * sin φ := by
  rfl

@[simp] theorem p3Integral_apply (G₃ : Fin 4 → ℝ) (δ : ℝ) :
    p3Integral G₃ δ = (1 / (2 * π)) * ∫ φ in (0 : ℝ)..(2 * π),
      (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) * sin φ := by
  rfl

/-- Cubic KBM phase coefficient
$q_3 = \frac{1}{2\pi} \int_0^{2\pi} \mathcal{G}_3 \cdot \Lambda_3(\cos\phi, -\sqrt{\delta}\sin\phi)
\cos\phi \, d\phi$ (`\label{3rdLC}`). -/
noncomputable def q3Integral (G₃ : Fin 4 → ℝ) (δ : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ φ in (0 : ℝ)..(2 * π),
    (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) * cos φ

theorem q3Integral_def (G₃ : Fin 4 → ℝ) :
    q3Integral G₃ = fun δ ↦ (1 / (2 * π)) * ∫ φ in (0 : ℝ)..(2 * π),
      (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) * cos φ := by
  rfl

@[simp] theorem q3Integral_apply (G₃ : Fin 4 → ℝ) (δ : ℝ) :
    q3Integral G₃ δ = (1 / (2 * π)) * ∫ φ in (0 : ℝ)..(2 * π),
      (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) * cos φ := by
  rfl

/-- Effective cubic KBM / Bautin amplitude coefficient incorporating the second-order quadratic
interaction $-\frac{\mathcal{G}_{2,1}}{8\sqrt{\delta}}(\mathcal{G}_{2,0} + \delta\mathcal{G}_{2,2})$
alongside `p3Integral G₃ δ`. -/
noncomputable def p3EffIntegral (G₂ : Fin 3 → ℝ) (G₃ : Fin 4 → ℝ) (δ : ℝ) : ℝ :=
  p3Integral G₃ δ - (G₂ 1 / (8 * Real.sqrt δ)) * (G₂ 0 + δ * G₂ 2)

theorem p3EffIntegral_def (G₂ : Fin 3 → ℝ) (G₃ : Fin 4 → ℝ) :
    p3EffIntegral G₂ G₃ = fun δ ↦
      p3Integral G₃ δ - (G₂ 1 / (8 * Real.sqrt δ)) * (G₂ 0 + δ * G₂ 2) := by
  rfl

@[simp] theorem p3EffIntegral_apply (G₂ : Fin 3 → ℝ) (G₃ : Fin 4 → ℝ) (δ : ℝ) :
    p3EffIntegral G₂ G₃ δ =
      p3Integral G₃ δ - (G₂ 1 / (8 * Real.sqrt δ)) * (G₂ 0 + δ * G₂ 2) := by
  rfl

/-- When the quadratic term vanishes, the effective Bautin coefficient reduces to `p3Integral`. -/
theorem p3EffIntegral_zero_quad (G₃ : Fin 4 → ℝ) (δ : ℝ) :
    p3EffIntegral 0 G₃ δ = p3Integral G₃ δ := by
  simp [p3EffIntegral_apply]

/-- Repaired leading KBM limit-cycle amplitude
$r_0 = \sqrt{\frac{\sqrt{\delta}}{2 |p_{3,\mathrm{eff}}|}}$. -/
noncomputable def kbmSteadyRadius (δ p3 : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt δ / (2 * |p3|))

theorem kbmSteadyRadius_def :
    kbmSteadyRadius = fun δ p3 ↦ Real.sqrt (Real.sqrt δ / (2 * |p3|)) := by
  rfl

@[simp] theorem kbmSteadyRadius_apply (δ p3 : ℝ) :
    kbmSteadyRadius δ p3 = Real.sqrt (Real.sqrt δ / (2 * |p3|)) := by
  rfl

/-- Repaired KBM phase frequency
$\omega_\tau = 1 - \frac{\tau}{2\sqrt{\delta}} \frac{q_3}{p_3}$. -/
noncomputable def kbmPhaseFreq (τ δ p3 q3 : ℝ) : ℝ :=
  1 - (τ / (2 * Real.sqrt δ)) * (q3 / p3)

theorem kbmPhaseFreq_def :
    kbmPhaseFreq = fun τ δ p3 q3 ↦ 1 - (τ / (2 * Real.sqrt δ)) * (q3 / p3) := by
  rfl

@[simp] theorem kbmPhaseFreq_apply (τ δ p3 q3 : ℝ) :
    kbmPhaseFreq τ δ p3 q3 = 1 - (τ / (2 * Real.sqrt δ)) * (q3 / p3) := by
  rfl

private lemma ii_of_cont {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  hf.intervalIntegrable a b

private lemma integral_eq_sub_of_antideriv {f F : ℝ → ℝ}
    (hderiv : ∀ φ, HasDerivAt F (f φ) φ) (hf_cont : Continuous f) (a b : ℝ) :
    ∫ φ in a..b, f φ = F b - F a :=
  integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hderiv φ) (hf_cont.intervalIntegrable a b)

private lemma integral_periodic_eq_zero_of_antideriv {f F : ℝ → ℝ}
    (hderiv : ∀ φ, HasDerivAt F (f φ) φ) (hf_cont : Continuous f)
    (hper : F (2 * π) = F 0) :
    ∫ φ in (0 : ℝ)..(2 * π), f φ = 0 := by
  rw [integral_eq_sub_of_antideriv hderiv hf_cont, hper, sub_self]

private lemma integral_cos_pow_sin_eq_zero (m : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * π), cos φ ^ m * sin φ = 0 := by
  refine integral_periodic_eq_zero_of_antideriv
    (F := fun φ ↦ -(cos φ ^ (m + 1) / ((m + 1 : ℕ) : ℝ))) ?_ (by fun_prop) ?_
  · intro φ
    have h1 : HasDerivAt (fun ψ ↦ cos ψ ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * cos φ ^ m * (-sin φ)) φ := (hasDerivAt_cos φ).pow (m + 1)
    have h2 := (h1.div_const ((m + 1 : ℕ) : ℝ)).neg
    refine h2.congr_deriv ?_
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm]
  · simp [cos_two_pi]

private lemma integral_sin_pow_cos_eq_zero (m : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * π), sin φ ^ m * cos φ = 0 := by
  refine integral_periodic_eq_zero_of_antideriv
    (F := fun φ ↦ sin φ ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) ?_ (by fun_prop) ?_
  · intro φ
    have h1 : HasDerivAt (fun ψ ↦ sin ψ ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * sin φ ^ m * cos φ) φ := (hasDerivAt_sin φ).pow (m + 1)
    refine (h1.div_const ((m + 1 : ℕ) : ℝ)).congr_deriv ?_
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm]
  · simp [sin_two_pi]

private lemma integral_sin_cubed_eq_zero :
    ∫ φ in (0 : ℝ)..(2 * π), sin φ ^ 3 = 0 := by
  have heq : (fun φ ↦ sin φ ^ 3) = fun φ ↦ sin φ - cos φ ^ 2 * sin φ := by
    ext φ; linear_combination sin φ * sin_sq_add_cos_sq φ
  rw [heq, integral_sub (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_cos_pow_sin_eq_zero 2]
  have hs := integral_cos_pow_sin_eq_zero 0
  simp only [pow_zero, one_mul] at hs
  linarith

private lemma integral_cos_cubed_eq_zero :
    ∫ φ in (0 : ℝ)..(2 * π), cos φ ^ 3 = 0 := by
  have heq : (fun φ ↦ cos φ ^ 3) = fun φ ↦ cos φ - sin φ ^ 2 * cos φ := by
    ext φ; linear_combination cos φ * sin_sq_add_cos_sq φ
  rw [heq, integral_sub (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_sin_pow_cos_eq_zero 2]
  have hc := integral_sin_pow_cos_eq_zero 0
  simp only [pow_zero, one_mul] at hc
  linarith

private lemma integral_sin_sq_two_pi :
    ∫ φ in (0 : ℝ)..(2 * π), sin φ ^ 2 = π := by
  let F : ℝ → ℝ := fun φ ↦ φ / 2 - sin φ * cos φ / 2
  have hderiv : ∀ φ, HasDerivAt F (sin φ ^ 2) φ := fun φ ↦ by
    have hp := ((hasDerivAt_sin φ).mul (hasDerivAt_cos φ)).div_const 2
    refine (((hasDerivAt_id φ).div_const 2).sub hp).congr_deriv ?_
    linear_combination -(sin_sq_add_cos_sq φ) / 2
  rw [integral_eq_sub_of_antideriv hderiv (by fun_prop)]
  dsimp [F]; simp [sin_two_pi]

private lemma integral_cos_sq_sin_sq_two_pi :
    ∫ φ in (0 : ℝ)..(2 * π), cos φ ^ 2 * sin φ ^ 2 = π / 4 := by
  let F : ℝ → ℝ := fun φ ↦ φ / 8 - sin φ * cos φ ^ 3 / 4 + sin φ * cos φ / 8
  have hderiv : ∀ φ, HasDerivAt F (cos φ ^ 2 * sin φ ^ 2) φ := fun φ ↦ by
    have h1 := ((hasDerivAt_sin φ).mul ((hasDerivAt_cos φ).pow 3)).div_const 4
    have h2 := ((hasDerivAt_sin φ).mul (hasDerivAt_cos φ)).div_const 8
    refine ((((hasDerivAt_id φ).div_const 8).sub h1).add h2).congr_deriv ?_
    have hc : cos φ ^ 2 = 1 - sin φ ^ 2 := by linear_combination sin_sq_add_cos_sq φ
    simp only [Pi.pow_apply]; push_cast
    calc 1 / 8 - (cos φ * cos φ ^ 3 + sin φ * (3 * cos φ ^ (3 - 1) * -sin φ)) / 4 +
          (cos φ * cos φ + sin φ * -sin φ) / 8
        = 1 / 8 - ((cos φ ^ 2) ^ 2 - 3 * cos φ ^ 2 * sin φ ^ 2) / 4 +
            (cos φ ^ 2 - sin φ ^ 2) / 8 := by ring
      _ = (1 - sin φ ^ 2) * sin φ ^ 2 := by rw [hc]; ring
      _ = cos φ ^ 2 * sin φ ^ 2 := by rw [hc]
  rw [integral_eq_sub_of_antideriv hderiv (by fun_prop)]
  dsimp [F]; simp [sin_two_pi]; ring

private lemma integral_sin_pow_four_two_pi :
    ∫ φ in (0 : ℝ)..(2 * π), sin φ ^ 4 = 3 * π / 4 := by
  have heq : (fun φ ↦ sin φ ^ 4) = fun φ ↦ sin φ ^ 2 - cos φ ^ 2 * sin φ ^ 2 := by
    ext φ; linear_combination sin φ ^ 2 * sin_sq_add_cos_sq φ
  rw [heq, integral_sub (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_sin_sq_two_pi, integral_cos_sq_sin_sq_two_pi]
  ring

private lemma integral_cos_pow_four_two_pi :
    ∫ φ in (0 : ℝ)..(2 * π), cos φ ^ 4 = 3 * π / 4 := by
  have heq : (fun φ ↦ cos φ ^ 4) =
      fun φ ↦ 1 - 2 * sin φ ^ 2 + sin φ ^ 4 := by
    ext φ
    have h : cos φ ^ 2 = 1 - sin φ ^ 2 := by linear_combination sin_sq_add_cos_sq φ
    calc cos φ ^ 4 = (cos φ ^ 2) ^ 2 := by ring
      _ = (1 - sin φ ^ 2) ^ 2 := by rw [h]
      _ = 1 - 2 * sin φ ^ 2 + sin φ ^ 4 := by ring
  rw [heq, integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_sub (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_const, integral_const_mul, integral_sin_sq_two_pi, integral_sin_pow_four_two_pi]
  simp only [sub_zero, smul_eq_mul, mul_one]; ring

private lemma integral_cos_pow_four_sin_sq_two_pi :
    ∫ φ in (0 : ℝ)..(2 * π), cos φ ^ 4 * sin φ ^ 2 = π / 8 := by
  let F : ℝ → ℝ := fun φ ↦
    φ / 16 - sin φ * cos φ ^ 5 / 6 + sin φ * cos φ ^ 3 / 24 + sin φ * cos φ / 16
  have hderiv : ∀ φ, HasDerivAt F (cos φ ^ 4 * sin φ ^ 2) φ := fun φ ↦ by
    have h1 := ((hasDerivAt_sin φ).mul ((hasDerivAt_cos φ).pow 5)).div_const 6
    have h2 := ((hasDerivAt_sin φ).mul ((hasDerivAt_cos φ).pow 3)).div_const 24
    have h3 := ((hasDerivAt_sin φ).mul (hasDerivAt_cos φ)).div_const 16
    refine (((((hasDerivAt_id φ).div_const 16).sub h1).add h2).add h3).congr_deriv ?_
    have hc : cos φ ^ 2 = 1 - sin φ ^ 2 := by linear_combination sin_sq_add_cos_sq φ
    simp only [Pi.pow_apply]; push_cast
    calc 1 / 16 - (cos φ * cos φ ^ 5 + sin φ * (5 * cos φ ^ (5 - 1) * -sin φ)) / 6 +
          (cos φ * cos φ ^ 3 + sin φ * (3 * cos φ ^ (3 - 1) * -sin φ)) / 24 +
          (cos φ * cos φ + sin φ * -sin φ) / 16
        = 1 / 16 - ((cos φ ^ 2) ^ 3 - 5 * (cos φ ^ 2) ^ 2 * sin φ ^ 2) / 6 +
            ((cos φ ^ 2) ^ 2 - 3 * cos φ ^ 2 * sin φ ^ 2) / 24 +
            (cos φ ^ 2 - sin φ ^ 2) / 16 := by ring
      _ = (1 - sin φ ^ 2) ^ 2 * sin φ ^ 2 := by rw [hc]; ring
      _ = (cos φ ^ 2) ^ 2 * sin φ ^ 2 := by rw [hc]
      _ = cos φ ^ 4 * sin φ ^ 2 := by ring
  rw [integral_eq_sub_of_antideriv hderiv (by fun_prop)]
  dsimp [F]; simp [sin_two_pi]; ring

private lemma integral_cos_sq_sin_pow_four_two_pi :
    ∫ φ in (0 : ℝ)..(2 * π), cos φ ^ 2 * sin φ ^ 4 = π / 8 := by
  have heq : (fun φ ↦ cos φ ^ 2 * sin φ ^ 4) =
      fun φ ↦ cos φ ^ 2 * sin φ ^ 2 - cos φ ^ 4 * sin φ ^ 2 := by
    ext φ; linear_combination cos φ ^ 2 * sin φ ^ 2 * sin_sq_add_cos_sq φ
  rw [heq, integral_sub (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_cos_sq_sin_sq_two_pi, integral_cos_pow_four_sin_sq_two_pi]
  ring

@[fun_prop]
private lemma continuous_dotProduct_monomialVec (k : ℕ) (G : Fin (k + 1) → ℝ)
    {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun φ ↦ G ⬝ᵥ monomialVec k (u φ) (v φ)) := by
  simp only [dotProduct, monomialVec_apply]
  fun_prop

/-- Vanishing of the first-order KBM sine integral for any quadratic homogeneous vector
$\mathcal{G}_2 \cdot \Lambda_2(a \cos\phi, b \sin\phi)$. -/
theorem integral_monomialVec_two_sin_eq_zero (G₂ : Fin 3 → ℝ) (a b : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π), (G₂ ⬝ᵥ monomialVec 2 (a * cos φ) (b * sin φ)) * sin φ = 0 := by
  have heq : (fun φ ↦ (G₂ ⬝ᵥ monomialVec 2 (a * cos φ) (b * sin φ)) * sin φ) =
      fun φ ↦ (G₂ 0 * a ^ 2) * (cos φ ^ 2 * sin φ) +
        (G₂ 1 * a * b) * (sin φ ^ 2 * cos φ) +
        (G₂ 2 * b ^ 2) * sin φ ^ 3 := by
    ext φ; simp [dotProduct, Fin.sum_univ_three, monomialVec_apply]; ring
  rw [heq, integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_cos_pow_sin_eq_zero 2, integral_sin_pow_cos_eq_zero 2, integral_sin_cubed_eq_zero]
  ring

/-- Vanishing of the first-order KBM cosine integral for any quadratic homogeneous vector
$\mathcal{G}_2 \cdot \Lambda_2(a \cos\phi, b \sin\phi)$. -/
theorem integral_monomialVec_two_cos_eq_zero (G₂ : Fin 3 → ℝ) (a b : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π), (G₂ ⬝ᵥ monomialVec 2 (a * cos φ) (b * sin φ)) * cos φ = 0 := by
  have heq : (fun φ ↦ (G₂ ⬝ᵥ monomialVec 2 (a * cos φ) (b * sin φ)) * cos φ) =
      fun φ ↦ (G₂ 0 * a ^ 2) * cos φ ^ 3 +
        (G₂ 1 * a * b) * (cos φ ^ 2 * sin φ) +
        (G₂ 2 * b ^ 2) * (sin φ ^ 2 * cos φ) := by
    ext φ; simp [dotProduct, Fin.sum_univ_three, monomialVec_apply]; ring
  rw [heq, integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_cos_cubed_eq_zero, integral_cos_pow_sin_eq_zero 2, integral_sin_pow_cos_eq_zero 2]
  ring

/-- Closed-form algebraic evaluation of `p3Integral`:
$p_3 = -\frac{\sqrt{\delta}}{8}(\mathcal{G}_{3,1} + 3\delta\mathcal{G}_{3,3})$ for
$\delta \ge 0$. -/
theorem p3Integral_eq (G₃ : Fin 4 → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    p3Integral G₃ δ = -(Real.sqrt δ / 8) * (G₃ 1 + 3 * δ * G₃ 3) := by
  rw [p3Integral_apply]
  have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ
  have heq : (fun φ ↦ (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) * sin φ) =
      fun φ ↦ G₃ 0 * (cos φ ^ 3 * sin φ) +
        (-G₃ 1 * Real.sqrt δ) * (cos φ ^ 2 * sin φ ^ 2) +
        (G₃ 2 * δ) * (sin φ ^ 3 * cos φ) +
        (-G₃ 3 * δ * Real.sqrt δ) * sin φ ^ 4 := by
    ext φ
    simp [dotProduct, Fin.sum_univ_four, monomialVec_apply]
    linear_combination (G₃ 2 * sin φ ^ 3 * cos φ - G₃ 3 * Real.sqrt δ * sin φ ^ 4) * hsq
  rw [heq, integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_cos_pow_sin_eq_zero 3, integral_cos_sq_sin_sq_two_pi, integral_sin_pow_cos_eq_zero 3,
    integral_sin_pow_four_two_pi]
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp [hpi]; ring

/-- Closed-form algebraic evaluation of `q3Integral`:
$q_3 = \frac{1}{8}(3\mathcal{G}_{3,0} + \delta\mathcal{G}_{3,2})$ for $\delta \ge 0$. -/
theorem q3Integral_eq (G₃ : Fin 4 → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    q3Integral G₃ δ = (1 / 8) * (3 * G₃ 0 + δ * G₃ 2) := by
  rw [q3Integral_apply]
  have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ
  have heq : (fun φ ↦ (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) * cos φ) =
      fun φ ↦ G₃ 0 * cos φ ^ 4 +
        (-G₃ 1 * Real.sqrt δ) * (cos φ ^ 3 * sin φ) +
        (G₃ 2 * δ) * (cos φ ^ 2 * sin φ ^ 2) +
        (-G₃ 3 * δ * Real.sqrt δ) * (sin φ ^ 3 * cos φ) := by
    ext φ
    simp [dotProduct, Fin.sum_univ_four, monomialVec_apply]
    linear_combination (G₃ 2 * cos φ ^ 2 * sin φ ^ 2 -
      G₃ 3 * Real.sqrt δ * sin φ ^ 3 * cos φ) * hsq
  rw [heq, integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_cos_pow_four_two_pi, integral_cos_pow_sin_eq_zero 3, integral_cos_sq_sin_sq_two_pi,
    integral_sin_pow_cos_eq_zero 3]
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp [hpi]; ring

/-- First-order KBM amplitude average of the rescaled linear-damping plus cubic RHS,
retaining the exact $\sqrt{\delta}$ factor from `\eqref{varsigma2}`. -/
theorem kbmAmpAvg_cubic_damped (G₂ : Fin 3 → ℝ) (G₃ : Fin 4 → ℝ) {τ δ ε : ℝ}
    (hδ : 0 < δ) (r : ℝ) :
    kbmAmpAvg
      (fun u v ↦ (ε / δ) * (G₂ ⬝ᵥ monomialVec 2 u (Real.sqrt δ * v)) +
        ε ^ 2 * ((Real.sign τ / Real.sqrt δ) * v +
          (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 u (Real.sqrt δ * v)))) r =
      ε ^ 2 * ((Real.sign τ / (2 * Real.sqrt δ)) * r - (p3Integral G₃ δ / δ) * r ^ 3) := by
  rw [kbmAmpAvg_apply]
  have heq : (fun φ ↦ ((ε / δ) * (G₂ ⬝ᵥ monomialVec 2 (r * cos φ)
        (Real.sqrt δ * (-r * sin φ))) +
      ε ^ 2 * ((Real.sign τ / Real.sqrt δ) * (-r * sin φ) +
        (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (r * cos φ) (Real.sqrt δ * (-r * sin φ))))) * sin φ) =
      fun φ ↦ (ε / δ) * ((G₂ ⬝ᵥ monomialVec 2 (r * cos φ) ((-r * Real.sqrt δ) * sin φ)) * sin φ) +
        (-ε ^ 2 * Real.sign τ * r / Real.sqrt δ) * sin φ ^ 2 +
        (ε ^ 2 * r ^ 3 / δ) *
          ((G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) * sin φ) := by
    ext φ
    have hm2 : Real.sqrt δ * (-r * sin φ) = (-r * Real.sqrt δ) * sin φ := by ring
    have hm3 : monomialVec 3 (r * cos φ) (Real.sqrt δ * (-r * sin φ)) =
        r ^ 3 • monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ) := by
      rw [show Real.sqrt δ * (-r * sin φ) = r * (-Real.sqrt δ * sin φ) by ring]
      exact monomialVec_smul 3 r (cos φ) (-Real.sqrt δ * sin φ)
    rw [hm3, dotProduct_smul, smul_eq_mul, hm2]
    ring
  rw [heq, integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_monomialVec_two_sin_eq_zero, integral_sin_sq_two_pi, p3Integral_apply]
  have hpi : π ≠ 0 := pi_ne_zero
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hsδ : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  field_simp [hpi, hδ0, hsδ]; ring

/-- First-order KBM phase average of the rescaled linear-damping plus cubic RHS. -/
theorem kbmPhaseAvg_cubic_damped (G₂ : Fin 3 → ℝ) (G₃ : Fin 4 → ℝ) {τ δ ε r : ℝ}
    (hδ : 0 < δ) (hr : r ≠ 0) :
    kbmPhaseAvg
      (fun u v ↦ (ε / δ) * (G₂ ⬝ᵥ monomialVec 2 u (Real.sqrt δ * v)) +
        ε ^ 2 * ((Real.sign τ / Real.sqrt δ) * v +
          (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 u (Real.sqrt δ * v)))) r =
      -ε ^ 2 * (q3Integral G₃ δ / δ) * r ^ 2 := by
  rw [kbmPhaseAvg_apply]
  have heq : (fun φ ↦ ((ε / δ) * (G₂ ⬝ᵥ monomialVec 2 (r * cos φ)
        (Real.sqrt δ * (-r * sin φ))) +
      ε ^ 2 * ((Real.sign τ / Real.sqrt δ) * (-r * sin φ) +
        (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (r * cos φ) (Real.sqrt δ * (-r * sin φ))))) * cos φ) =
      fun φ ↦ (ε / δ) * ((G₂ ⬝ᵥ monomialVec 2 (r * cos φ) ((-r * Real.sqrt δ) * sin φ)) * cos φ) +
        (-ε ^ 2 * Real.sign τ * r / Real.sqrt δ) * (sin φ * cos φ) +
        (ε ^ 2 * r ^ 3 / δ) *
          ((G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) * cos φ) := by
    ext φ
    have hm2 : Real.sqrt δ * (-r * sin φ) = (-r * Real.sqrt δ) * sin φ := by ring
    have hm3 : monomialVec 3 (r * cos φ) (Real.sqrt δ * (-r * sin φ)) =
        r ^ 3 • monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ) := by
      rw [show Real.sqrt δ * (-r * sin φ) = r * (-Real.sqrt δ * sin φ) by ring]
      exact monomialVec_smul 3 r (cos φ) (-Real.sqrt δ * sin φ)
    rw [hm3, dotProduct_smul, smul_eq_mul, hm2]
    ring
  have hsc : ∫ φ in (0 : ℝ)..(2 * π), sin φ * cos φ = 0 := by
    have h := integral_sin_pow_cos_eq_zero 1
    simpa only [pow_one] using h
  rw [heq, integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_monomialVec_two_cos_eq_zero, hsc, q3Integral_apply]
  have hpi : π ≠ 0 := pi_ne_zero
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hsδ : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  field_simp [hpi, hδ0, hsδ, hr]; ring

/-- Quadratic Bautin integral identity driving the $O(\varepsilon^2)$ Poincaré return map shift. -/
theorem integral_quad_bautin_interaction (g₂₀ g₁₁ g₀₂ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π),
      -(g₂₀ * cos φ ^ 2 - g₁₁ * cos φ * sin φ + g₀₂ * sin φ ^ 2) ^ 2 * sin φ * cos φ =
      2 * π * (g₁₁ * (g₂₀ + g₀₂) / 8) := by
  have heq : (fun φ ↦
      -(g₂₀ * cos φ ^ 2 - g₁₁ * cos φ * sin φ + g₀₂ * sin φ ^ 2) ^ 2 * sin φ * cos φ) =
      fun φ ↦ (-g₂₀ ^ 2) * (cos φ ^ 5 * sin φ) +
        (-(2 * g₂₀ * g₀₂ + g₁₁ ^ 2)) * (cos φ ^ 3 * sin φ ^ 3) +
        (-g₀₂ ^ 2) * (sin φ ^ 5 * cos φ) +
        (2 * g₁₁ * g₂₀) * (cos φ ^ 4 * sin φ ^ 2) +
        (2 * g₁₁ * g₀₂) * (cos φ ^ 2 * sin φ ^ 4) := by
    ext φ; ring
  have hc3s3 : ∫ φ in (0 : ℝ)..(2 * π), cos φ ^ 3 * sin φ ^ 3 = 0 := by
    have h1 : (fun φ ↦ cos φ ^ 3 * sin φ ^ 3) =
        fun φ ↦ cos φ ^ 3 * sin φ - cos φ ^ 5 * sin φ := by
      ext φ; linear_combination cos φ ^ 3 * sin φ * sin_sq_add_cos_sq φ
    rw [h1, integral_sub (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
      integral_cos_pow_sin_eq_zero 3, integral_cos_pow_sin_eq_zero 5, sub_self]
  rw [heq, integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_add (ii_of_cont (by fun_prop) _ _) (ii_of_cont (by fun_prop) _ _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_cos_pow_sin_eq_zero 5, hc3s3, integral_sin_pow_cos_eq_zero 5,
    integral_cos_pow_four_sin_sq_two_pi, integral_cos_sq_sin_pow_four_two_pi]
  ring

/-! ### 2. Polar Poincaré Return Map and Limit Cycle Existence -/

/-- Perturbation right-hand side of the rescaled planar oscillator `\eqref{varsigma2}`:
$\Delta_\tau(u, v) = \frac{\varepsilon}{\delta}\mathcal{G}_2 \cdot \Lambda_2(u, \sqrt{\delta} v)
+ \varepsilon^2 \left(\frac{\mathrm{sign}(\tau)}{\sqrt{\delta}} v
+ \frac{1}{\delta}\mathcal{G}_3 \cdot \Lambda_3(u, \sqrt{\delta} v)\right) + E(u, v)$
with $\varepsilon = \sqrt{|\tau|}$. -/
noncomputable def oscillatorPert (G₂ : Fin 3 → ℝ) (G₃ : Fin 4 → ℝ) (E : ℝ → ℝ → ℝ)
    (τ δ u v : ℝ) : ℝ :=
  let ε := Real.sqrt |τ|
  (ε / δ) * (G₂ ⬝ᵥ monomialVec 2 u (Real.sqrt δ * v)) +
    ε ^ 2 * ((Real.sign τ / Real.sqrt δ) * v +
      (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 u (Real.sqrt δ * v))) + E u v

theorem oscillatorPert_def (G₂ : Fin 3 → ℝ) (G₃ : Fin 4 → ℝ) (E : ℝ → ℝ → ℝ) :
    oscillatorPert G₂ G₃ E = fun τ δ u v ↦
      let ε := Real.sqrt |τ|
      (ε / δ) * (G₂ ⬝ᵥ monomialVec 2 u (Real.sqrt δ * v)) +
        ε ^ 2 * ((Real.sign τ / Real.sqrt δ) * v +
          (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 u (Real.sqrt δ * v))) + E u v := by
  rfl

@[simp] theorem oscillatorPert_apply (G₂ : Fin 3 → ℝ) (G₃ : Fin 4 → ℝ) (E : ℝ → ℝ → ℝ)
    (τ δ u v : ℝ) :
    oscillatorPert G₂ G₃ E τ δ u v =
      (Real.sqrt |τ| / δ) * (G₂ ⬝ᵥ monomialVec 2 u (Real.sqrt δ * v)) +
        Real.sqrt |τ| ^ 2 * ((Real.sign τ / Real.sqrt δ) * v +
          (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 u (Real.sqrt δ * v))) + E u v := by
  rfl

/-- Clamped scalar polar ODE right-hand side on $[l, u] \times \mathbb{R}$ (`l ≤ u`) for a general
planar perturbation $\Delta(u, v)$:
$g(\phi, r) = \frac{-\Delta(\tilde{r}\cos\phi, -\tilde{r}\sin\phi)\sin\phi}
{1 - \tilde{r}^{-1}\Delta(\tilde{r}\cos\phi, -\tilde{r}\sin\phi)\cos\phi}$
where $\tilde{r} = \max(l, \min(u, r))$. -/
noncomputable def polarClampedField (Δ : ℝ → ℝ → ℝ) (l u φ r : ℝ) : ℝ :=
  let rc := max l (min u r)
  let d := Δ (rc * cos φ) (-rc * sin φ)
  (-d * sin φ) / (1 - d * cos φ / rc)

theorem polarClampedField_def (Δ : ℝ → ℝ → ℝ) (l u : ℝ) :
    polarClampedField Δ l u = fun φ r ↦
      let rc := max l (min u r)
      let d := Δ (rc * cos φ) (-rc * sin φ)
      (-d * sin φ) / (1 - d * cos φ / rc) := by
  rfl

@[simp] theorem polarClampedField_apply (Δ : ℝ → ℝ → ℝ) (l u φ r : ℝ) :
    polarClampedField Δ l u φ r =
      (-Δ (max l (min u r) * cos φ) (-max l (min u r) * sin φ) * sin φ) /
        (1 - Δ (max l (min u r) * cos φ) (-max l (min u r) * sin φ) * cos φ /
          max l (min u r)) := by
  rfl

theorem polarClampedField_periodic (Δ : ℝ → ℝ → ℝ) (l u φ r : ℝ) :
    polarClampedField Δ l u (φ + 2 * π) r = polarClampedField Δ l u φ r := by
  simp [polarClampedField_apply, cos_add_two_pi, sin_add_two_pi]

theorem polarClampedField_of_mem (Δ : ℝ → ℝ → ℝ) {l u r : ℝ} (hr : r ∈ Icc l u) (φ : ℝ) :
    polarClampedField Δ l u φ r =
      (-Δ (r * cos φ) (-r * sin φ) * sin φ) /
        (1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r) := by
  have hrc : max l (min u r) = r := by
    rw [min_eq_right hr.2, max_eq_right hr.1]
  simp [polarClampedField_apply, hrc]

/-- Clamping any real number to `[l, u]` (`l ≤ u`) lands in `Icc l u`. -/
theorem clamp_mem_Icc {l u : ℝ} (hlu : l ≤ u) (r : ℝ) :
    max l (min u r) ∈ Icc l u :=
  ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩

/-- The clamping projection onto `[l, u]` is `1`-Lipschitz. -/
theorem abs_clamp_sub_le {l u : ℝ} (hlu : l ≤ u) (r₁ r₂ : ℝ) :
    |max l (min u r₁) - max l (min u r₂)| ≤ |r₁ - r₂| := by
  have hproj (r : ℝ) : (Set.projIcc l u hlu r : ℝ) = max l (min u r) := rfl
  rw [← hproj r₁, ← hproj r₂]
  have h1 : dist (Set.projIcc l u hlu r₁) (Set.projIcc l u hlu r₂) ≤ dist r₁ r₂ := by
    simpa only [NNReal.coe_one, one_mul] using (LipschitzWith.projIcc hlu).dist_le_mul r₁ r₂
  simpa only [Subtype.dist_eq, Real.dist_eq] using h1

/-- Second-order rational decomposition of the polar radial vector field
`(-d * s) / (1 - d * c / r)`. -/
theorem polar_fraction_decomp {d s c r : ℝ} (hr : r ≠ 0) (hd : 1 - d * c / r ≠ 0) :
    (-d * s) / (1 - d * c / r) =
      -d * s - (d ^ 2 * s * c) / r - (d ^ 3 * s * c ^ 2) / (r ^ 2 * (1 - d * c / r)) := by
  have hrdc : r - d * c ≠ 0 := by
    intro h0
    apply hd
    have : d * c = r := by linarith
    rw [this, div_self hr, sub_self]
  have hrdc' : -(d * c) + r ≠ 0 := fun h0 ↦ hrdc (by linarith)
  rw [← sub_eq_zero]
  field_simp [hr, hd, hrdc, hrdc']
  ring

/-- Second-order rational decomposition of the polar angular denominator reciprocal
`(1 - d * c / r)⁻¹`. -/
theorem polar_recip_decomp {d c r : ℝ} (hr : r ≠ 0) (hd : 1 - d * c / r ≠ 0) :
    (1 - d * c / r)⁻¹ = 1 + (d * c) / r + (d ^ 2 * c ^ 2) / (r ^ 2 * (1 - d * c / r)) := by
  have hrdc : r - d * c ≠ 0 := by
    intro h0
    apply hd
    have : d * c = r := by linarith
    rw [this, div_self hr, sub_self]
  rw [← sub_eq_zero]
  field_simp [hr, hd, hrdc]
  ring

private lemma hasDerivAt_polar_unclamped {Δ : ℝ → ℝ → ℝ} {dΔ : ℝ → ℝ} {φ r : ℝ}
    (hr : r ≠ 0) (hΔ : HasDerivAt (fun ρ ↦ Δ (ρ * cos φ) (-ρ * sin φ)) (dΔ r) r)
    (hden : 1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r ≠ 0) :
    HasDerivAt (fun ρ ↦ (-Δ (ρ * cos φ) (-ρ * sin φ) * sin φ) /
        (1 - Δ (ρ * cos φ) (-ρ * sin φ) * cos φ / ρ))
      ((-dΔ r * sin φ * (1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r) +
        (-Δ (r * cos φ) (-r * sin φ) * sin φ) *
          (dΔ r * cos φ / r - Δ (r * cos φ) (-r * sin φ) * cos φ / r ^ 2)) /
        (1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r) ^ 2) r := by
  have hnum : HasDerivAt (fun ρ ↦ -Δ (ρ * cos φ) (-ρ * sin φ) * sin φ) (-dΔ r * sin φ) r :=
    (hΔ.neg).mul_const (sin φ)
  have hquot : HasDerivAt (fun ρ ↦ Δ (ρ * cos φ) (-ρ * sin φ) * cos φ / ρ)
      ((dΔ r * cos φ * r - Δ (r * cos φ) (-r * sin φ) * cos φ * 1) / r ^ 2) r :=
    (hΔ.mul_const (cos φ)).div (hasDerivAt_id r) hr
  have hden_d : HasDerivAt (fun ρ ↦ 1 - Δ (ρ * cos φ) (-ρ * sin φ) * cos φ / ρ)
      (-(dΔ r * cos φ / r - Δ (r * cos φ) (-r * sin φ) * cos φ / r ^ 2)) r := by
    refine ((hasDerivAt_const r (1 : ℝ)).sub hquot).congr_deriv ?_
    field_simp [hr]; ring
  refine (hnum.div hden_d hden).congr_deriv ?_
  ring

/-- Uniform spatial Lipschitz constant for `polarClampedField Δ l u φ` given uniform amplitude
and radial-derivative bounds on the annulus `[l, u]`. -/
theorem lipschitzWith_polarClampedField {Δ : ℝ → ℝ → ℝ} {dΔ : ℝ → ℝ → ℝ}
    {l u B₀ B₁ : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hbound₀ : ∀ φ, ∀ r ∈ Icc l u, |Δ (r * cos φ) (-r * sin φ)| ≤ B₀)
    (hsmall : B₀ ≤ l / 2)
    (hderiv : ∀ φ, ∀ r ∈ Icc l u,
      HasDerivAt (fun ρ ↦ Δ (ρ * cos φ) (-ρ * sin φ)) (dΔ φ r) r)
    (hbound₁ : ∀ φ, ∀ r ∈ Icc l u, |dΔ φ r| ≤ B₁) (φ : ℝ) :
    LipschitzWith (8 * B₁ + 12 * (B₀ / l)).toNNReal (polarClampedField Δ l u φ) := by
  set L : ℝ := 8 * B₁ + 12 * (B₀ / l)
  have hL0 : 0 ≤ L := by positivity
  let f : ℝ → ℝ := fun r ↦
    (-Δ (r * cos φ) (-r * sin φ) * sin φ) / (1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r)
  have hf_lip : ∀ r₁ ∈ Icc l u, ∀ r₂ ∈ Icc l u, |f r₁ - f r₂| ≤ L * |r₁ - r₂| := by
    have hfd : ∀ r : ℝ, ∃ f' : ℝ,
        (r ∈ Icc l u → HasDerivWithinAt f f' (Icc l u) r) ∧ |f'| ≤ L := by
      intro r
      by_cases hr : r ∈ Icc l u
      · have hr_pos : 0 < r := hl.trans_le hr.1
        have hd_le : |Δ (r * cos φ) (-r * sin φ) * cos φ / r| ≤ 1 / 2 := by
          rw [abs_div, abs_mul, abs_of_pos hr_pos]
          have hc : |cos φ| ≤ 1 := abs_cos_le_one φ
          have h1 : |Δ (r * cos φ) (-r * sin φ)| * |cos φ| ≤ B₀ :=
            (mul_le_mul (hbound₀ φ r hr) hc (abs_nonneg _) hB₀).trans (by linarith)
          rw [div_le_div_iff₀ hr_pos two_pos]
          linarith [hr.1]
        have hden_ge : 1 / 2 ≤ 1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r := by
          linarith [(abs_le.mp hd_le).2]
        have hden_le : 1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r ≤ 3 / 2 := by
          linarith [(abs_le.mp hd_le).1]
        have hden_pos : 0 < 1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r := by linarith
        have hd : HasDerivWithinAt f _ (Icc l u) r :=
          (hasDerivAt_polar_unclamped hr_pos.ne' (hderiv φ r hr) hden_pos.ne').hasDerivWithinAt
        refine ⟨_, fun _ ↦ hd, ?_⟩
        rw [abs_div, abs_sq]
        have hsq_ge : (1 / 4 : ℝ) ≤ (1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r) ^ 2 := by
          nlinarith
        rw [div_le_iff₀ (by linarith)]
        have hs : |sin φ| ≤ 1 := abs_sin_le_one φ
        have hc : |cos φ| ≤ 1 := abs_cos_le_one φ
        have hA : |-dΔ φ r * sin φ * (1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r)| ≤
            (3 / 2) * B₁ := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hden_pos]
          calc |dΔ φ r| * |sin φ| * (1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r)
              ≤ B₁ * 1 * (3 / 2) :=
                mul_le_mul (mul_le_mul (hbound₁ φ r hr) hs (abs_nonneg _) hB₁) hden_le
                  (by positivity) (by positivity)
            _ = (3 / 2) * B₁ := by ring
        have hB : |(-Δ (r * cos φ) (-r * sin φ) * sin φ) *
            (dΔ φ r * cos φ / r - Δ (r * cos φ) (-r * sin φ) * cos φ / r ^ 2)| ≤
            (B₀ / l) * (B₁ + B₀ / l) := by
          rw [abs_mul, abs_mul, abs_neg]
          have h1 : |Δ (r * cos φ) (-r * sin φ)| * |sin φ| ≤ B₀ :=
            (mul_le_mul (hbound₀ φ r hr) hs (abs_nonneg _) hB₀).trans (by linarith)
          have h2a : |dΔ φ r * cos φ / r| ≤ B₁ / l := by
            rw [abs_div, abs_mul, abs_of_pos hr_pos]
            have hn : |dΔ φ r| * |cos φ| ≤ B₁ :=
              (mul_le_mul (hbound₁ φ r hr) hc (abs_nonneg _) hB₁).trans (by linarith)
            exact (div_le_div_of_nonneg_left (by positivity) hl hr.1).trans'
              (div_le_div_of_nonneg_right hn hr_pos.le)
          have h2b : |Δ (r * cos φ) (-r * sin φ) * cos φ / r ^ 2| ≤ B₀ / l ^ 2 := by
            rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hr_pos)]
            have hn : |Δ (r * cos φ) (-r * sin φ)| * |cos φ| ≤ B₀ :=
              (mul_le_mul (hbound₀ φ r hr) hc (abs_nonneg _) hB₀).trans (by linarith)
            have hsq_l : l ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hl.le hr_pos.le).mpr hr.1
            exact (div_le_div_of_nonneg_left hB₀ (sq_pos_of_pos hl) hsq_l).trans'
              (div_le_div_of_nonneg_right hn (sq_nonneg r))
          have h2 : |dΔ φ r * cos φ / r - Δ (r * cos φ) (-r * sin φ) * cos φ / r ^ 2| ≤
              B₁ / l + B₀ / l ^ 2 :=
            (abs_sub _ _).trans (add_le_add h2a h2b)
          calc |Δ (r * cos φ) (-r * sin φ)| * |sin φ| *
                |dΔ φ r * cos φ / r - Δ (r * cos φ) (-r * sin φ) * cos φ / r ^ 2|
              ≤ B₀ * (B₁ / l + B₀ / l ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) hB₀
            _ = (B₀ / l) * (B₁ + B₀ / l) := by field_simp [hl.ne']
        have hB0l : B₀ / l ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hl two_pos]; linarith
        have hsum : |-dΔ φ r * sin φ * (1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r) +
            (-Δ (r * cos φ) (-r * sin φ) * sin φ) *
              (dΔ φ r * cos φ / r - Δ (r * cos φ) (-r * sin φ) * cos φ / r ^ 2)| ≤
            2 * B₁ + (B₀ / l) := by
          have htri := (abs_add_le _ _).trans (add_le_add hA hB)
          have hprod : (B₀ / l) * (B₁ + (B₀ / l)) ≤ (1 / 2) * (B₁ + (B₀ / l)) :=
            mul_le_mul_of_nonneg_right hB0l (by positivity)
          have hB0l_nn : 0 ≤ B₀ / l := by positivity
          linarith
        calc |-dΔ φ r * sin φ * (1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r) +
              (-Δ (r * cos φ) (-r * sin φ) * sin φ) *
                (dΔ φ r * cos φ / r - Δ (r * cos φ) (-r * sin φ) * cos φ / r ^ 2)|
            ≤ 2 * B₁ + (B₀ / l) := hsum
          _ = (8 * B₁ + 4 * (B₀ / l)) * (1 / 4) := by ring
          _ ≤ L * (1 - Δ (r * cos φ) (-r * sin φ) * cos φ / r) ^ 2 := by
              refine mul_le_mul ?_ hsq_ge (by norm_num) hL0
              dsimp [L]
              have hB0l_nn : 0 ≤ B₀ / l := by positivity
              linarith
      · exact ⟨0, fun h ↦ (hr h).elim, by simp [hL0]⟩
    choose f' hf' hf'_le using hfd
    intro r₁ hr₁ r₂ hr₂
    simpa only [Real.norm_eq_abs] using
      (convex_Icc l u).norm_image_sub_le_of_norm_hasDerivWithin_le
        hf' (fun r _ ↦ by simpa only [Real.norm_eq_abs] using hf'_le r) hr₂ hr₁
  refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
  rw [Real.coe_toNNReal _ hL0, Real.dist_eq, Real.dist_eq]
  have hc1 := clamp_mem_Icc hlu r₁
  have hc2 := clamp_mem_Icc hlu r₂
  have heq1 : polarClampedField Δ l u φ r₁ = f (max l (min u r₁)) := by
    dsimp [polarClampedField, f]
  have heq2 : polarClampedField Δ l u φ r₂ = f (max l (min u r₂)) := by
    dsimp [polarClampedField, f]
  rw [heq1, heq2]
  exact (hf_lip _ hc1 _ hc2).trans (mul_le_mul_of_nonneg_left (abs_clamp_sub_le hlu r₁ r₂) hL0)

end Papers.arxiv_2504_00268
