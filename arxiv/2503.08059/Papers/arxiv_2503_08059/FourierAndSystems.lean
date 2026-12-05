module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Li, Chengli Zhao, Xue Zhang, Xiaojun
   Duan, "Symbolic Neural Ordinary Differential Equations", arXiv:2503.08059 (v1),
   https://arxiv.org/abs/2503.08059. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08059.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fourier Spatial Differentiation and Benchmark Dynamical Systems

Formalizes the periodic Fourier transform differentiation property in Section 3.1 (Equation
`(E_fourier)`), discrete Fourier spectral derivative multipliers, and the concrete parametric
ODE and PDE dynamical systems studied in Section 4 of `arXiv:2503.08059v1`.

## Main declarations

* `fourierMode1D`, `fourierTransform2D`: Periodic Fourier mode on $[0, 1]$ and 2D Fourier
  transform on $[0, 1]^2$ (Equation `(E_fourier)`).
* `fourierMode1D_deriv`: Differential property of the periodic Fourier transform
  $\mathscr{F}(\partial_x f)(k) = (2\pi i k) \mathscr{F}(f)(k)$ proved via integration by parts.
* `discreteFourierDerivMultiplier`: Discrete Fourier spectral differentiation multiplier
  $i \frac{2\pi}{N} j$.
* `riccatiRhs`, `riccati_zeroParam_exact`: 1D parametric ODE $\partial_t s = -s^2 + u(t)$
  (Equation `(ode)`) and exact analytical trajectory for $u \equiv 0$.
* `saddleNodeRhs`, `pitchforkRhs`, `hopfRhs`: Parametric bifurcation systems in Section 4.2,
  with squared-radius evolution `hopf_radius_sq_deriv` and limit-cycle invariance
  `hopf_limitCycle_radial_zero`.
* `diffusionReactionRhs`, `kuramotoSivashinskyRhs`, `navierStokesVorticityRhs`,
  `navierStokesStreamMultiplier`: Parametric PDE right-hand sides (Equations `(dr_equation)`,
  `(ks_equation)`, `(ns_equation)`) and spectral Poisson inversion
  $\tilde{\gamma} = -\tilde{s}/(k^2 + l^2)$.

## Source correspondence

* Section 3.1, Equation `(E_fourier)` and discrete Fourier derivative formulas, and Section 4,
  Equations `(ode)`, `(dr_equation)`, `(ks_equation)`, `(ns_equation)`, and bifurcation ODEs,
  in `Formatting-Instructions-LaTeX-2025.tex` (`arXiv:2503.08059v1`).
-/

public section

namespace Papers.arxiv_2503_08059

open Complex MeasureTheory intervalIntegral

/-- Periodic Fourier mode `k ∈ ℤ` on `[0, 1]`:
`\mathscr{F}[f](k) = ∫_0^1 f(x) e^{-2π i k x} dx`. -/
noncomputable def fourierMode1D (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, f x * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑k)

/-- Two-dimensional Fourier transform on `[0, 1]^2` (Equation `(E_fourier)`):
`\mathscr{F}[s](\tilde{x}, \tilde{y}) = ∫_0^1 ∫_0^1 s(x, y) e^{-2π i (x \tilde{x} + y \tilde{y})}`.
-/
noncomputable def fourierTransform2D (s : ℝ → ℝ → ℂ) (kx ky : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    s x y * Complex.exp (-2 * ↑Real.pi * Complex.I * (↑x * ↑kx + ↑y * ↑ky))

/-- Derivative of the periodic Fourier character `x ↦ exp(-2π i x k)`. -/
private lemma hasDerivAt_neg_fourierChar (k : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (-2 * ↑Real.pi * Complex.I * ↑y * ↑k))
      ((-2 * ↑Real.pi * Complex.I * ↑k) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑k)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (-2 * ↑Real.pi * Complex.I * ↑k) * (y : ℂ))
      (-2 * ↑Real.pi * Complex.I * ↑k) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-2 * ↑Real.pi * Complex.I * ↑k)
  have h2 := (Complex.hasDerivAt_exp ((-2 * ↑Real.pi * Complex.I * ↑k) * (x : ℂ))).comp x h1
  convert h2 using 1
  · ext y
    dsimp [Function.comp]
    ring_nf
  · ring_nf

/-- Periodicity of `x ↦ exp(-2π i x k)` at `x = 1`. -/
private lemma neg_fourierChar_one (k : ℤ) :
    Complex.exp (-2 * ↑Real.pi * Complex.I * (1 : ℂ) * ↑k) = 1 := by
  have h : -2 * ↑Real.pi * Complex.I * (1 : ℂ) * ↑k = ↑(-k) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I (-k)

/-- Differential property of the periodic Fourier transform (Section 3.1):
for any `C^1` `1`-periodic function `f : ℝ → ℂ` (`f 1 = f 0`),
`\mathscr{F}[f'](k) = (2π i k) \mathscr{F}[f](k)`. -/
theorem fourierMode1D_deriv {f f' : ℝ → ℂ} (hper : f 1 = f 0)
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hcont : ContinuousOn f' (Set.Icc (0 : ℝ) 1)) (k : ℤ) :
    fourierMode1D f' k = (2 * ↑Real.pi * Complex.I * ↑k) * fourierMode1D f k := by
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' x) x := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hderiv
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ Complex.exp (-2 * ↑Real.pi * Complex.I * ↑y * ↑k))
        ((-2 * ↑Real.pi * Complex.I * ↑k) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑k)) x :=
    fun x _ ↦ hasDerivAt_neg_fourierChar k x
  have hu_int : IntervalIntegrable f' volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hv_cont : Continuous fun x : ℝ ↦
      (-2 * ↑Real.pi * Complex.I * ↑k) * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑k) := by
    fun_prop
  have hv_int : IntervalIntegrable (fun x : ℝ ↦
      (-2 * ↑Real.pi * Complex.I * ↑k) * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑k))
      volume 0 1 := hv_cont.intervalIntegrable 0 1
  have hibp := integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int
  have hexp1 : Complex.exp (-2 * ↑Real.pi * Complex.I * ↑k) = 1 := by
    simpa using neg_fourierChar_one k
  simp only [ofReal_one, mul_one, hexp1, ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, hper, sub_self] at hibp
  have h1 : (∫ x in (0 : ℝ)..1,
      f x * ((-2 * ↑Real.pi * Complex.I * ↑k) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑k))) =
      (-2 * ↑Real.pi * Complex.I * ↑k) * fourierMode1D f k := by
    unfold fourierMode1D
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun x _ ↦ ?_
    ring
  rw [h1] at hibp
  unfold fourierMode1D at hibp ⊢
  linear_combination hibp

/-- Discrete Fourier spectral derivative multiplier `i * (2π / N) * j` (Section 3.1). -/
noncomputable def discreteFourierDerivMultiplier (N : ℕ) (j : ℕ) : ℂ :=
  Complex.I * ((2 * ↑Real.pi / (N : ℂ)) * (j : ℂ))

/-- Right-hand side of the 1D parametric Riccati ODE `\partial_t s = -s^2 + u(t)`
(Equation `(ode)`). -/
def riccatiRhs (s u _t : ℝ) : ℝ :=
  -s ^ 2 + u

@[simp, grind =]
lemma riccatiRhs_apply (s u t : ℝ) : riccatiRhs s u t = -s ^ 2 + u := by
  rfl

/-- Exact analytical trajectory `s(t) = s₀ / (1 + s₀ t)` for the 1D Riccati ODE with zero
parameter input `u ≡ 0` whenever `1 + s₀ t ≠ 0` on `[0, T]`. -/
theorem riccati_zeroParam_exact {s₀ T : ℝ}
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) T, 1 + s₀ * t ≠ 0) :
    IsSnodeSolution riccatiRhs (fun _ ↦ (0 : ℝ)) 0 T s₀ (fun t ↦ s₀ / (1 + s₀ * t)) := by
  rw [isSnodeSolution_iff]
  refine ⟨by simp, fun t ht ↦ ?_⟩
  have hden : HasDerivAt (fun τ : ℝ ↦ 1 + s₀ * τ) s₀ t := by
    simpa using ((hasDerivAt_id t).const_mul s₀).const_add (1 : ℝ)
  have hquot := (hasDerivAt_const t s₀).div hden (hne t ht)
  convert hquot using 1
  have h0 := hne t ht
  simp only [riccatiRhs, add_zero]
  field_simp [h0]
  ring

/-- Right-hand side of the 1D saddle-node bifurcation system
`\partial_t s = u + \theta_1 s + \theta_2 s^3` with `\theta_1 = 2.5, \theta_2 = -1`
(Section 4.2). -/
noncomputable def saddleNodeRhs (s u _t : ℝ) : ℝ :=
  u + (5 / 2 : ℝ) * s - s ^ 3

/-- Right-hand side of the 1D pitchfork bifurcation system
`\partial_t s = \theta_1 + u s + \theta_2 s^3` with `\theta_1 = 0.5, \theta_2 = -1`
(Section 4.2). -/
noncomputable def pitchforkRhs (s u _t : ℝ) : ℝ :=
  (1 / 2 : ℝ) + u * s - s ^ 3

/-- Right-hand side of the 2D Hopf bifurcation system (Section 4.2):
`\partial_t s_1 = u s_1 - s_2 - s_1 (s_1^2 + s_2^2)`,
`\partial_t s_2 = s_1 + u s_2 - s_2 (s_1^2 + s_2^2)`. -/
def hopfRhs (s : Fin 2 → ℝ) (u _t : ℝ) : Fin 2 → ℝ
  | 0 => u * s 0 - s 1 - s 0 * (s 0 ^ 2 + s 1 ^ 2)
  | 1 => s 0 + u * s 1 - s 1 * (s 0 ^ 2 + s 1 ^ 2)

/-- Squared-radius ODE along any trajectory of the Hopf bifurcation system:
`\frac{d}{dt}(s_1(t)^2 + s_2(t)^2) = 2 (s_1(t)^2 + s_2(t)^2)(u(t) - (s_1(t)^2 + s_2(t)^2))`. -/
theorem hopf_radius_sq_deriv {s : ℝ → Fin 2 → ℝ} {u : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (hs : IsSnodeSolution hopfRhs u t₀ t₁ (s t₀) s) (ht : t ∈ Set.Icc t₀ t₁) :
    HasDerivAt (fun τ ↦ s τ 0 ^ 2 + s τ 1 ^ 2)
      (2 * (s t 0 ^ 2 + s t 1 ^ 2) * (u t - (s t 0 ^ 2 + s t 1 ^ 2))) t := by
  have hderiv := (isSnodeSolution_iff.mp hs).2 t ht
  have h0 : HasDerivAt (fun τ ↦ s τ 0) (hopfRhs (s t) (u t) t 0) t :=
    ((hasDerivAt_pi).mp hderiv) 0
  have h1 : HasDerivAt (fun τ ↦ s τ 1) (hopfRhs (s t) (u t) t 1) t :=
    ((hasDerivAt_pi).mp hderiv) 1
  have hsq := (h0.pow 2).add (h1.pow 2)
  convert hsq using 1
  simp only [hopfRhs, Nat.cast_ofNat]
  ring

/-- On the invariant circle `s_1(t)^2 + s_2(t)^2 = u(t)`, the Hopf radial derivative vanishes. -/
theorem hopf_limitCycle_radial_zero {s : ℝ → Fin 2 → ℝ} {u : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (hs : IsSnodeSolution hopfRhs u t₀ t₁ (s t₀) s) (ht : t ∈ Set.Icc t₀ t₁)
    (hcycle : s t 0 ^ 2 + s t 1 ^ 2 = u t) :
    HasDerivAt (fun τ ↦ s τ 0 ^ 2 + s τ 1 ^ 2) 0 t := by
  have h := hopf_radius_sq_deriv hs ht
  rw [hcycle, sub_self, mul_zero] at h
  exact h

/-- Right-hand side of the 1D Diffusion-Reaction PDE `s_t = D s_{xx} + K s^2 + u`
(Equation `(dr_equation)`) evaluated on jet components `(s, s_{xx}, u)`. -/
def diffusionReactionRhs (D K s sxx u : ℝ) : ℝ :=
  D * sxx + K * s ^ 2 + u

/-- Right-hand side of the 1D Kuramoto-Sivashinsky PDE `s_t = -s s_x - s_{xx} - u s_{xxxx}`
(Equation `(ks_equation)`) evaluated on jet components `(s, s_x, s_{xx}, s_{xxxx}, u)`. -/
def kuramotoSivashinskyRhs (s sx sxx sxxxx u : ℝ) : ℝ :=
  -s * sx - sxx - u * sxxxx

/-- Right-hand side of the 2D Navier-Stokes vorticity equation
`s_t = \gamma_x s_y - \gamma_y s_x + \nu (s_{xx} + s_{yy}) + u` (Equation `(ns_equation)`). -/
def navierStokesVorticityRhs (nu sx sy sxx syy gammax gammay u : ℝ) : ℝ :=
  gammax * sy - gammay * sx + nu * (sxx + syy) + u

/-- Spectral Poisson inversion multiplier `\tilde{\gamma} = -\tilde{s} / (k^2 + l^2)` in
Fourier space for `\Delta \gamma = -s` (Section 4.3). -/
noncomputable def navierStokesStreamMultiplier (k l : ℝ) (sHat : ℂ) : ℂ :=
  -sHat / ((k : ℂ) ^ 2 + (l : ℂ) ^ 2)

end Papers.arxiv_2503_08059
