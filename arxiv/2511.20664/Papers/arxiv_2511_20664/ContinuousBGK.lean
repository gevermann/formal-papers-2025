module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vienna B. Rossmanith, "A Modified BGK
   Collision Operator for Exact Conservation in Numerical Solutions of Boltzmann-BGK",
   arXiv:2511.20664, https://arxiv.org/abs/2511.20664v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Continuous 1D1V Boltzmann–BGK Equations and Collision Invariants

This module formalizes the continuous 1D1V kinetic framework of Section 2
of Rossmanith, *A Modified BGK Collision Operator for Exact Conservation in Numerical Solutions of
Boltzmann-BGK* (`arXiv:2511.20664`):

1. **Macroscopic fluid moments**: mass density $\rho$, momentum $m$, total energy $\mathcal{E}$,
   fluid velocity $u = m / \rho$, and temperature $T = \frac{1}{\rho} \int (v - u)^2 f(v)\,dv$,
   together with the algebraic moment relations $m = \rho u$ and $\mathcal{E} = \rho(u^2 + T)$.
2. **1D Maxwell–Boltzmann equilibrium distribution**:
   $$\mathcal{M}(\rho, u, T)(v) = \frac{\rho}{\sqrt{2\pi T}}
     \exp\left[-\frac{(v - u)^2}{2 T}\right],$$
   defined on top of `ProbabilityTheory.gaussianPDFReal` for $T > 0$ (and $0$ for $T \le 0$),
   together with exact Gaussian moment identities showing that $\mathcal{M}(\rho, u, T)$ has
   mass density $\rho$, momentum $\rho u$, temperature $T$, and energy $\rho(u^2 + T)$.
3. **Continuous BGK collision operator**: $C(f) = \mathcal{M}[f] - f$ and exact conservation of
   mass, momentum, energy, fluid velocity, and temperature.

## Main declarations

* `Papers.arxiv_2511_20664.contMassDensity`, `Papers.arxiv_2511_20664.contMomentum`,
  `Papers.arxiv_2511_20664.contEnergy`, `Papers.arxiv_2511_20664.contFluidVelocity`,
  `Papers.arxiv_2511_20664.contTemperature`: velocity-space macroscopic moments of a particle
  distribution function $f : \mathbb{R} \to \mathbb{R}$.
* `Papers.arxiv_2511_20664.contMomentum_eq_mul`,
  `Papers.arxiv_2511_20664.contTemperature_eq_div_sub_sq`,
  `Papers.arxiv_2511_20664.contEnergy_eq_mul`: algebraic moment relations $m = \rho u$,
  $T = \mathcal{E}/\rho - u^2$, and $\mathcal{E} = \rho(u^2 + T)$.
* `Papers.arxiv_2511_20664.maxwellian`, `Papers.arxiv_2511_20664.maxwellian_eq_of_pos`,
  `Papers.arxiv_2511_20664.maxwellian_eq_standard`: the 1D Maxwell–Boltzmann distribution and
  its standardization via `TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one`.
* `Papers.arxiv_2511_20664.integral_maxwellian`,
  `Papers.arxiv_2511_20664.integral_mul_maxwellian`,
  `Papers.arxiv_2511_20664.integral_sub_sq_mul_maxwellian`,
  `Papers.arxiv_2511_20664.integral_sq_mul_maxwellian`: exact continuous Gaussian moments of
  $\mathcal{M}(\rho, u, T)$.
* `Papers.arxiv_2511_20664.bgkEquilibrium`, `Papers.arxiv_2511_20664.bgkCollisionOperator`,
  `Papers.arxiv_2511_20664.bgk_conserves_mass`,
  `Papers.arxiv_2511_20664.bgk_conserves_momentum`,
  `Papers.arxiv_2511_20664.bgk_conserves_energy`,
  `Papers.arxiv_2511_20664.isContinuousBGKSolution`,
  `Papers.arxiv_2511_20664.isContinuousBGKSolution_maxwellian`: exact collision invariants and
  classical 1D1V PDE solutions of the continuous BGK operator.

## Source correspondence

* `sec2_equations.tex`:
  * `\label{eqn:Maxwellian}`, `\label{eqn:energy}`:
    `contMassDensity`, `contFluidVelocity`, `contTemperature`, `contMomentum`, `contEnergy`,
    `maxwellian`, and their exact Gaussian moment theorems.
  * `\label{eqn:Boltzmann-generic}`, `\label{eqn:cons-energy}`: `bgkCollisionOperator`,
    `isContinuousBGKSolution`, `isContinuousBGKSolution_maxwellian`, `bgk_conserves_mass`,
    `bgk_conserves_momentum`, `bgk_conserves_energy`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_20664

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-! ### Continuous Macroscopic Fluid Moments -/

section ContinuousMoments

/-- Continuous mass density $\rho = \int_{-\infty}^{\infty} f(v)\,dv$. -/
noncomputable def contMassDensity (f : ℝ → ℝ) : ℝ :=
  ∫ v : ℝ, f v

/-- Definitional unfolding of `contMassDensity`. -/
lemma contMassDensity_def (f : ℝ → ℝ) :
    contMassDensity f = ∫ v : ℝ, f v := rfl

/-- Continuous momentum $m = \int_{-\infty}^{\infty} v f(v)\,dv$. -/
noncomputable def contMomentum (f : ℝ → ℝ) : ℝ :=
  ∫ v : ℝ, v * f v

/-- Definitional unfolding of `contMomentum`. -/
lemma contMomentum_def (f : ℝ → ℝ) :
    contMomentum f = ∫ v : ℝ, v * f v := rfl

/-- Continuous kinetic energy $\mathcal{E} = \int_{-\infty}^{\infty} v^2 f(v)\,dv$. -/
noncomputable def contEnergy (f : ℝ → ℝ) : ℝ :=
  ∫ v : ℝ, v ^ 2 * f v

/-- Definitional unfolding of `contEnergy`. -/
lemma contEnergy_def (f : ℝ → ℝ) :
    contEnergy f = ∫ v : ℝ, v ^ 2 * f v := rfl

/-- Continuous fluid velocity $u = \frac{1}{\rho} \int_{-\infty}^{\infty} v f(v)\,dv$. -/
noncomputable def contFluidVelocity (f : ℝ → ℝ) : ℝ :=
  contMomentum f / contMassDensity f

/-- Definitional unfolding of `contFluidVelocity`. -/
lemma contFluidVelocity_def (f : ℝ → ℝ) :
    contFluidVelocity f = contMomentum f / contMassDensity f := rfl

/-- Continuous temperature
$T = \frac{1}{\rho} \int_{-\infty}^{\infty} (v - u)^2 f(v)\,dv$. -/
noncomputable def contTemperature (f : ℝ → ℝ) : ℝ :=
  (∫ v : ℝ, (v - contFluidVelocity f) ^ 2 * f v) / contMassDensity f

/-- Definitional unfolding of `contTemperature`. -/
lemma contTemperature_def (f : ℝ → ℝ) :
    contTemperature f =
      (∫ v : ℝ, (v - contFluidVelocity f) ^ 2 * f v) / contMassDensity f := rfl

/-- Relation $m = \rho u$ whenever $\rho \ne 0$. -/
theorem contMomentum_eq_mul {f : ℝ → ℝ} (hρ : contMassDensity f ≠ 0) :
    contMomentum f = contMassDensity f * contFluidVelocity f := by
  rw [contFluidVelocity_def, mul_div_cancel₀ _ hρ]

/-- Relation $T = \frac{\mathcal{E}}{\rho} - u^2$ for integrable moments up to order $2$ and
$\rho \ne 0$. -/
theorem contTemperature_eq_div_sub_sq {f : ℝ → ℝ}
    (hf0 : Integrable f) (hf1 : Integrable (fun v ↦ v * f v))
    (hf2 : Integrable (fun v ↦ v ^ 2 * f v))
    (hρ : contMassDensity f ≠ 0) :
    contTemperature f =
      contEnergy f / contMassDensity f - contFluidVelocity f ^ 2 := by
  set u := contFluidVelocity f
  have hint1 : Integrable (fun v : ℝ ↦ (-2 * u) * (v * f v)) :=
    hf1.const_mul (-2 * u)
  have hint2 : Integrable (fun v : ℝ ↦ u ^ 2 * f v) :=
    hf0.const_mul (u ^ 2)
  have h12 :
      (∫ v : ℝ, (-2 * u) * (v * f v) + u ^ 2 * f v) =
        (∫ v : ℝ, (-2 * u) * (v * f v)) + (∫ v : ℝ, u ^ 2 * f v) :=
    integral_add hint1 hint2
  have h012 :
      (∫ v : ℝ, v ^ 2 * f v + ((-2 * u) * (v * f v) + u ^ 2 * f v)) =
        (∫ v : ℝ, v ^ 2 * f v) + (∫ v : ℝ, (-2 * u) * (v * f v) + u ^ 2 * f v) :=
    integral_add hf2 (hint1.add hint2)
  have hcongr :
      (∫ v : ℝ, (v - u) ^ 2 * f v) =
        ∫ v : ℝ, v ^ 2 * f v + ((-2 * u) * (v * f v) + u ^ 2 * f v) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    ring
  rw [contTemperature_def, hcongr, h012, h12, integral_const_mul, integral_const_mul,
    ← contEnergy_def, ← contMomentum_def, ← contMassDensity_def]
  have hm : contMomentum f = contMassDensity f * u := contMomentum_eq_mul hρ
  rw [hm]
  field_simp
  ring

/-- Relation $\mathcal{E} = \rho (u^2 + T)$ for integrable moments up to order $2$ and
$\rho \ne 0$. -/
theorem contEnergy_eq_mul {f : ℝ → ℝ}
    (hf0 : Integrable f) (hf1 : Integrable (fun v ↦ v * f v))
    (hf2 : Integrable (fun v ↦ v ^ 2 * f v))
    (hρ : contMassDensity f ≠ 0) :
    contEnergy f =
      contMassDensity f * (contFluidVelocity f ^ 2 + contTemperature f) := by
  rw [contTemperature_eq_div_sub_sq hf0 hf1 hf2 hρ, add_sub_cancel, mul_div_cancel₀ _ hρ]

end ContinuousMoments

/-! ### 1D Maxwell–Boltzmann Distribution and Gaussian Moments -/

section Maxwellian

/-- The 1D Maxwell–Boltzmann equilibrium distribution
$$\mathcal{M}(\rho, u, T)(v) = \frac{\rho}{\sqrt{2\pi T}}
  \exp\left[-\frac{(v - u)^2}{2 T}\right]$$
for $T > 0$, defined via `ProbabilityTheory.gaussianPDFReal` (and $0$ when $T \le 0$). -/
noncomputable def maxwellian (ρ u T v : ℝ) : ℝ :=
  if 0 < T then ρ * gaussianPDFReal u T.toNNReal v else 0

/-- Definitional unfolding of `maxwellian`. -/
lemma maxwellian_def (ρ u T v : ℝ) :
    maxwellian ρ u T v =
      if 0 < T then ρ * gaussianPDFReal u T.toNNReal v else 0 := rfl

/-- Closed-form exponential expression for `maxwellian` when $0 < T$. -/
theorem maxwellian_eq_of_pos {ρ u T : ℝ} (hT : 0 < T) (v : ℝ) :
    maxwellian ρ u T v =
      ρ / Real.sqrt (2 * π * T) * Real.exp (-((v - u) ^ 2 / (2 * T))) := by
  simp only [maxwellian_def, hT, ↓reduceIte, gaussianPDFReal_def, Real.coe_toNNReal T hT.le]
  ring_nf

/-- Standardization of `maxwellian` in terms of the standard Gaussian density
`gaussianPDFReal 0 1` at $\mu = (v - u) / \sqrt{T}$. -/
theorem maxwellian_eq_standard {ρ u T : ℝ} (hT : 0 < T) (v : ℝ) :
    maxwellian ρ u T v =
      ρ / Real.sqrt T * gaussianPDFReal 0 1 ((v - u) / Real.sqrt T) := by
  simp only [maxwellian_def, hT, ↓reduceIte,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one u T.toNNReal v,
    Real.coe_toNNReal T hT.le]
  ring

/-- Nonnegativity of `maxwellian` when $0 \le \rho$. -/
theorem maxwellian_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (u T v : ℝ) :
    0 ≤ maxwellian ρ u T v := by
  by_cases hT : 0 < T
  · simp only [maxwellian_def, hT, ↓reduceIte]
    exact mul_nonneg hρ (gaussianPDFReal_nonneg u T.toNNReal v)
  · simp only [maxwellian_def, hT, ↓reduceIte, le_refl]

/-- Strict positivity of `maxwellian` when $0 < \rho$ and $0 < T$. -/
theorem maxwellian_pos {ρ u T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (v : ℝ) :
    0 < maxwellian ρ u T v := by
  simp only [maxwellian_def, hT, ↓reduceIte]
  have hvT : T.toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr hT
  exact mul_pos hρ (gaussianPDFReal_pos u T.toNNReal v hvT)

/-- Integrability of `v ↦ maxwellian ρ u T v` over `ℝ`. -/
@[fun_prop]
theorem integrable_maxwellian (ρ u T : ℝ) :
    Integrable (maxwellian ρ u T) := by
  by_cases hT : 0 < T
  · have hfn : maxwellian ρ u T = fun v ↦ ρ * gaussianPDFReal u T.toNNReal v := by
      ext v
      simp only [maxwellian_def, hT, ↓reduceIte]
    rw [hfn]
    exact (integrable_gaussianPDFReal u T.toNNReal).const_mul ρ
  · have hfn : maxwellian ρ u T = fun _ ↦ 0 := by
      ext v
      simp only [maxwellian_def, hT, ↓reduceIte]
    rw [hfn]
    exact integrable_zero ℝ ℝ volume

private lemma integrable_id_mul_gaussianPDFReal (u : ℝ) {vT : ℝ≥0} (hvT : vT ≠ 0) :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal u vT x) := by
  have hmem : Integrable (fun x : ℝ ↦ x) (gaussianReal u vT) :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hvT] at hmem
  refine hmem.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [smul_eq_mul, mul_comm]

private lemma integrable_sub_sq_mul_gaussianPDFReal (u : ℝ) {vT : ℝ≥0} (hvT : vT ≠ 0) :
    Integrable (fun x : ℝ ↦ (x - u) ^ 2 * gaussianPDFReal u vT x) := by
  have hmem2 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal u vT) := memLp_id_gaussianReal 2
  have hmem_sub : MemLp (fun x : ℝ ↦ x - u) 2 (gaussianReal u vT) :=
    hmem2.sub (memLp_const u)
  have hint_sq : Integrable (fun x : ℝ ↦ (x - u) ^ 2) (gaussianReal u vT) := by
    have hmul := hmem_sub.integrable_mul hmem_sub
    refine hmul.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply]
    ring
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hvT]
    at hint_sq
  refine hint_sq.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [smul_eq_mul, mul_comm]

/-- Integrability of `v ↦ v * maxwellian ρ u T v` over `ℝ`. -/
theorem integrable_mul_maxwellian (ρ u T : ℝ) :
    Integrable (fun v ↦ v * maxwellian ρ u T v) := by
  by_cases hT : 0 < T
  · have hvT : T.toNNReal ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero]
      exact not_le.mpr hT
    have h := (integrable_id_mul_gaussianPDFReal u hvT).const_mul ρ
    refine h.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [maxwellian_def, hT, ↓reduceIte]
    ring
  · have hfn : (fun v : ℝ ↦ v * maxwellian ρ u T v) = fun _ ↦ 0 := by
      ext v
      simp only [maxwellian_def, hT, ↓reduceIte, mul_zero]
    rw [hfn]
    exact integrable_zero ℝ ℝ volume

/-- Integrability of `v ↦ v ^ 2 * maxwellian ρ u T v` over `ℝ`. -/
theorem integrable_sq_mul_maxwellian (ρ u T : ℝ) :
    Integrable (fun v ↦ v ^ 2 * maxwellian ρ u T v) := by
  by_cases hT : 0 < T
  · have hvT : T.toNNReal ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero]
      exact not_le.mpr hT
    have h0 := integrable_gaussianPDFReal u T.toNNReal
    have h1 := integrable_id_mul_gaussianPDFReal u hvT
    have h2 := integrable_sub_sq_mul_gaussianPDFReal u hvT
    have hsum : Integrable (fun v : ℝ ↦
        ρ * ((v - u) ^ 2 * gaussianPDFReal u T.toNNReal v +
          ((2 * u) * (v * gaussianPDFReal u T.toNNReal v) -
            u ^ 2 * gaussianPDFReal u T.toNNReal v))) :=
      (h2.add ((h1.const_mul (2 * u)).sub (h0.const_mul (u ^ 2)))).const_mul ρ
    refine hsum.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [maxwellian_def, hT, ↓reduceIte]
    ring
  · have hfn : (fun v : ℝ ↦ v ^ 2 * maxwellian ρ u T v) = fun _ ↦ 0 := by
      ext v
      simp only [maxwellian_def, hT, ↓reduceIte, mul_zero]
    rw [hfn]
    exact integrable_zero ℝ ℝ volume

/-- Zeroth moment of the 1D Maxwellian (`\eqref{eqn:density}`):
$\int_{-\infty}^{\infty} \mathcal{M}(\rho, u, T)(v)\,dv = \rho$ for $T > 0$. -/
@[simp]
theorem integral_maxwellian {ρ u T : ℝ} (hT : 0 < T) :
    ∫ v : ℝ, maxwellian ρ u T v = ρ := by
  have hvT : T.toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr hT
  have hfn : maxwellian ρ u T = fun v ↦ ρ * gaussianPDFReal u T.toNNReal v := by
    ext v
    simp only [maxwellian_def, hT, ↓reduceIte]
  rw [hfn, integral_const_mul, integral_gaussianPDFReal_eq_one u hvT, mul_one]

/-- First moment (momentum) of the 1D Maxwellian (`\eqref{eqn:momentum}`):
$\int_{-\infty}^{\infty} v \mathcal{M}(\rho, u, T)(v)\,dv = \rho u$ for $T > 0$. -/
@[simp]
theorem integral_mul_maxwellian {ρ u T : ℝ} (hT : 0 < T) :
    ∫ v : ℝ, v * maxwellian ρ u T v = ρ * u := by
  have hvT : T.toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr hT
  have h1 : (∫ v : ℝ, v * maxwellian ρ u T v) =
      ρ * ∫ v : ℝ, gaussianPDFReal u T.toNNReal v • v := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [maxwellian_def, hT, ↓reduceIte, smul_eq_mul]
    ring
  rw [h1, ← integral_gaussianReal_eq_integral_smul hvT, integral_id_gaussianReal]

/-- Central second moment of the 1D Maxwellian (`\eqref{eqn:temperature}`):
$\int_{-\infty}^{\infty} (v - u)^2 \mathcal{M}(\rho, u, T)(v)\,dv = \rho T$ for $T > 0$. -/
@[simp]
theorem integral_sub_sq_mul_maxwellian {ρ u T : ℝ} (hT : 0 < T) :
    ∫ v : ℝ, (v - u) ^ 2 * maxwellian ρ u T v = ρ * T := by
  have hvT : T.toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr hT
  have h1 : (∫ v : ℝ, (v - u) ^ 2 * maxwellian ρ u T v) =
      ρ * ∫ v : ℝ, gaussianPDFReal u T.toNNReal v • (v - u) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [maxwellian_def, hT, ↓reduceIte, smul_eq_mul]
    ring
  have hvar : Var[fun x : ℝ ↦ x; gaussianReal u T.toNNReal] =
      ∫ x : ℝ, (x - u) ^ 2 ∂gaussianReal u T.toNNReal := by
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal]
  rw [h1, ← integral_gaussianReal_eq_integral_smul hvT, ← hvar, variance_fun_id_gaussianReal,
    Real.coe_toNNReal T hT.le]

/-- Second moment (energy) of the 1D Maxwellian (`\eqref{eqn:energy}`):
$\int_{-\infty}^{\infty} v^2 \mathcal{M}(\rho, u, T)(v)\,dv = \rho (u^2 + T)$ for $T > 0$. -/
@[simp]
theorem integral_sq_mul_maxwellian {ρ u T : ℝ} (hT : 0 < T) :
    ∫ v : ℝ, v ^ 2 * maxwellian ρ u T v = ρ * (u ^ 2 + T) := by
  have h0 := integrable_maxwellian ρ u T
  have h1 := integrable_mul_maxwellian ρ u T
  have hvT : T.toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr hT
  have h2 : Integrable (fun v : ℝ ↦ (v - u) ^ 2 * maxwellian ρ u T v) := by
    have hsub := (integrable_sub_sq_mul_gaussianPDFReal u hvT).const_mul ρ
    refine hsub.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [maxwellian_def, hT, ↓reduceIte]
    ring
  have h10 :
      (∫ v : ℝ, (2 * u) * (v * maxwellian ρ u T v) - u ^ 2 * maxwellian ρ u T v) =
        (∫ v : ℝ, (2 * u) * (v * maxwellian ρ u T v)) -
          (∫ v : ℝ, u ^ 2 * maxwellian ρ u T v) :=
    integral_sub (h1.const_mul (2 * u)) (h0.const_mul (u ^ 2))
  have h210 :
      (∫ v : ℝ, (v - u) ^ 2 * maxwellian ρ u T v +
          ((2 * u) * (v * maxwellian ρ u T v) - u ^ 2 * maxwellian ρ u T v)) =
        (∫ v : ℝ, (v - u) ^ 2 * maxwellian ρ u T v) +
          (∫ v : ℝ, (2 * u) * (v * maxwellian ρ u T v) - u ^ 2 * maxwellian ρ u T v) :=
    integral_add h2 ((h1.const_mul (2 * u)).sub (h0.const_mul (u ^ 2)))
  have hcongr :
      (∫ v : ℝ, v ^ 2 * maxwellian ρ u T v) =
        ∫ v : ℝ, (v - u) ^ 2 * maxwellian ρ u T v +
          ((2 * u) * (v * maxwellian ρ u T v) - u ^ 2 * maxwellian ρ u T v) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    ring
  rw [hcongr, h210, h10, integral_const_mul, integral_const_mul,
    integral_sub_sq_mul_maxwellian hT, integral_mul_maxwellian hT, integral_maxwellian hT]
  ring

/-- The macroscopic mass density of `maxwellian ρ u T` is `ρ` whenever $0 < T$. -/
theorem contMassDensity_maxwellian {ρ u T : ℝ} (hT : 0 < T) :
    contMassDensity (maxwellian ρ u T) = ρ :=
  integral_maxwellian hT

/-- The macroscopic momentum of `maxwellian ρ u T` is `ρ * u` whenever $0 < T$. -/
theorem contMomentum_maxwellian {ρ u T : ℝ} (hT : 0 < T) :
    contMomentum (maxwellian ρ u T) = ρ * u :=
  integral_mul_maxwellian hT

/-- The macroscopic energy of `maxwellian ρ u T` is `ρ * (u^2 + T)` whenever $0 < T$. -/
theorem contEnergy_maxwellian {ρ u T : ℝ} (hT : 0 < T) :
    contEnergy (maxwellian ρ u T) = ρ * (u ^ 2 + T) :=
  integral_sq_mul_maxwellian hT

/-- The macroscopic fluid velocity of `maxwellian ρ u T` is `u` whenever $\rho \ne 0$ and
$0 < T$. -/
theorem contFluidVelocity_maxwellian {ρ u T : ℝ} (hρ : ρ ≠ 0) (hT : 0 < T) :
    contFluidVelocity (maxwellian ρ u T) = u := by
  rw [contFluidVelocity_def, contMomentum_maxwellian hT, contMassDensity_maxwellian hT,
    mul_div_cancel_left₀ u hρ]

/-- The macroscopic temperature of `maxwellian ρ u T` is `T` whenever $\rho \ne 0$ and $0 < T$. -/
theorem contTemperature_maxwellian {ρ u T : ℝ} (hρ : ρ ≠ 0) (hT : 0 < T) :
    contTemperature (maxwellian ρ u T) = T := by
  rw [contTemperature_def, contFluidVelocity_maxwellian hρ hT, contMassDensity_maxwellian hT,
    integral_sub_sq_mul_maxwellian hT, mul_div_cancel_left₀ T hρ]

end Maxwellian

/-! ### Continuous BGK Collision Operator and Conservation Laws -/

section BGKOperator

/-- The local Maxwell–Boltzmann equilibrium $\mathcal{M}[f]$ associated with a velocity
distribution $f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def bgkEquilibrium (f : ℝ → ℝ) : ℝ → ℝ :=
  maxwellian (contMassDensity f) (contFluidVelocity f) (contTemperature f)

/-- Definitional unfolding of `bgkEquilibrium`. -/
lemma bgkEquilibrium_def (f : ℝ → ℝ) :
    bgkEquilibrium f =
      maxwellian (contMassDensity f) (contFluidVelocity f) (contTemperature f) := rfl

/-- The continuous 1D1V BGK collision operator $C(f)(v) = \mathcal{M}[f](v) - f(v)$
(`\eqref{eqn:Boltzmann-BGK}`). -/
noncomputable def bgkCollisionOperator (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  bgkEquilibrium f v - f v

/-- Definitional unfolding of `bgkCollisionOperator`. -/
lemma bgkCollisionOperator_def (f : ℝ → ℝ) (v : ℝ) :
    bgkCollisionOperator f v = bgkEquilibrium f v - f v := rfl

/-- **Exact mass conservation of the continuous BGK collision operator** (`\eqref{eqn:cons-mass}`):
$\frac{1}{\varepsilon} \int_{-\infty}^{\infty} C(f)(v)\,dv = 0$. -/
theorem bgk_conserves_mass {f : ℝ → ℝ} (ε : ℝ)
    (hf0 : Integrable f) (hT : 0 < contTemperature f) :
    (1 / ε) * ∫ v : ℝ, bgkCollisionOperator f v = 0 := by
  have hM0 : Integrable (bgkEquilibrium f) :=
    integrable_maxwellian (contMassDensity f) (contFluidVelocity f) (contTemperature f)
  simp only [bgkCollisionOperator_def]
  rw [integral_sub hM0 hf0, bgkEquilibrium_def, integral_maxwellian hT, ← contMassDensity_def,
    sub_self, mul_zero]

/-- **Exact momentum conservation of the continuous BGK collision operator**
(`\eqref{eqn:cons-mom}`): $\frac{1}{\varepsilon} \int_{-\infty}^{\infty} v C(f)(v)\,dv = 0$. -/
theorem bgk_conserves_momentum {f : ℝ → ℝ} (ε : ℝ)
    (hf1 : Integrable (fun v ↦ v * f v))
    (hρ : contMassDensity f ≠ 0) (hT : 0 < contTemperature f) :
    (1 / ε) * ∫ v : ℝ, v * bgkCollisionOperator f v = 0 := by
  have hM1 : Integrable (fun v ↦ v * bgkEquilibrium f v) :=
    integrable_mul_maxwellian (contMassDensity f) (contFluidVelocity f) (contTemperature f)
  have hint_eq :
      (∫ v : ℝ, v * bgkCollisionOperator f v) =
        (∫ v : ℝ, v * bgkEquilibrium f v) - (∫ v : ℝ, v * f v) := by
    rw [← integral_sub hM1 hf1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [bgkCollisionOperator_def, mul_sub]
  rw [hint_eq, bgkEquilibrium_def, integral_mul_maxwellian hT, ← contMomentum_eq_mul hρ,
    ← contMomentum_def, sub_self, mul_zero]

/-- **Exact energy conservation of the continuous BGK collision operator**
(`\eqref{eqn:cons-energy}`): $\frac{1}{\varepsilon} \int_{-\infty}^{\infty} v^2 C(f)(v)\,dv = 0$. -/
theorem bgk_conserves_energy {f : ℝ → ℝ} (ε : ℝ)
    (hf0 : Integrable f) (hf1 : Integrable (fun v ↦ v * f v))
    (hf2 : Integrable (fun v ↦ v ^ 2 * f v))
    (hρ : contMassDensity f ≠ 0) (hT : 0 < contTemperature f) :
    (1 / ε) * ∫ v : ℝ, v ^ 2 * bgkCollisionOperator f v = 0 := by
  have hM2 : Integrable (fun v ↦ v ^ 2 * bgkEquilibrium f v) :=
    integrable_sq_mul_maxwellian (contMassDensity f) (contFluidVelocity f) (contTemperature f)
  have hint_eq :
      (∫ v : ℝ, v ^ 2 * bgkCollisionOperator f v) =
        (∫ v : ℝ, v ^ 2 * bgkEquilibrium f v) - (∫ v : ℝ, v ^ 2 * f v) := by
    rw [← integral_sub hM2 hf2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [bgkCollisionOperator_def, mul_sub]
  rw [hint_eq, bgkEquilibrium_def, integral_sq_mul_maxwellian hT,
    ← contEnergy_eq_mul hf0 hf1 hf2 hρ, ← contEnergy_def, sub_self, mul_zero]

/-- Fluid velocity and temperature are collision invariants of the continuous BGK operator:
`bgkEquilibrium f` has the exact same fluid velocity and temperature as `f`. -/
theorem bgk_velocity_temperature_invariance {f : ℝ → ℝ}
    (hρ : contMassDensity f ≠ 0) (hT : 0 < contTemperature f) :
    contFluidVelocity (bgkEquilibrium f) = contFluidVelocity f ∧
      contTemperature (bgkEquilibrium f) = contTemperature f :=
  ⟨contFluidVelocity_maxwellian hρ hT, contTemperature_maxwellian hρ hT⟩

/-- Exact moment matching of the local BGK equilibrium $\mathcal{M}[f]$: $\mathcal{M}[f]$ has
the exact same mass density, momentum, and energy as $f$. -/
theorem bgkEquilibrium_moments {f : ℝ → ℝ}
    (hf0 : Integrable f) (hf1 : Integrable (fun v ↦ v * f v))
    (hf2 : Integrable (fun v ↦ v ^ 2 * f v))
    (hρ : contMassDensity f ≠ 0) (hT : 0 < contTemperature f) :
    contMassDensity (bgkEquilibrium f) = contMassDensity f ∧
      contMomentum (bgkEquilibrium f) = contMomentum f ∧
      contEnergy (bgkEquilibrium f) = contEnergy f := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bgkEquilibrium_def, contMassDensity_maxwellian hT]
  · rw [bgkEquilibrium_def, contMomentum_maxwellian hT, ← contMomentum_eq_mul hρ]
  · rw [bgkEquilibrium_def, contEnergy_maxwellian hT, ← contEnergy_eq_mul hf0 hf1 hf2 hρ]

/-- Classical solution predicate for the continuous 1D1V Boltzmann–BGK equation
(`\eqref{eqn:Boltzmann-generic}`, `\eqref{eqn:Boltzmann-BGK}`):
$$\frac{\partial f}{\partial t}(t, x, v) + v \frac{\partial f}{\partial x}(t, x, v) =
  \frac{1}{\varepsilon} C(f(t, x, \cdot))(v).$$ -/
noncomputable def isContinuousBGKSolution (ε : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t x v : ℝ,
    DifferentiableAt ℝ (fun s ↦ f s x v) t ∧
    DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
    deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x =
      (1 / ε) * bgkCollisionOperator (f t x) v

/-- Definitional unfolding of `isContinuousBGKSolution`. -/
lemma isContinuousBGKSolution_def (ε : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    isContinuousBGKSolution ε f ↔
      ∀ t x v : ℝ,
        DifferentiableAt ℝ (fun s ↦ f s x v) t ∧
        DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
        deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x =
          (1 / ε) * bgkCollisionOperator (f t x) v := Iff.rfl

/-- Any spatially and temporally uniform Maxwellian $f(t, x, v) = \mathcal{M}(\rho, u, T)(v)$
with $\rho \ne 0$ and $T > 0$ is a stationary solution of the continuous 1D1V Boltzmann–BGK
equation (`\eqref{eqn:Boltzmann-BGK}`). -/
theorem isContinuousBGKSolution_maxwellian {ε ρ u T : ℝ} (hρ : ρ ≠ 0) (hT : 0 < T) :
    isContinuousBGKSolution ε (fun _ _ v ↦ maxwellian ρ u T v) := by
  intro t x v
  refine ⟨differentiableAt_const _, differentiableAt_const _, ?_⟩
  simp only [deriv_const', zero_add, mul_zero, bgkCollisionOperator_def, bgkEquilibrium_def,
    contMassDensity_maxwellian hT, contFluidVelocity_maxwellian hρ hT,
    contTemperature_maxwellian hρ hT, sub_self]

end BGKOperator

end Papers.arxiv_2511_20664
