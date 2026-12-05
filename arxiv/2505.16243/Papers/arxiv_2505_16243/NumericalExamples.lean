module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Rossmanith, Christine Vaughan, "A
   novel splitting method for Vlasov-Ampere", arXiv:2505.16243v1,
   https://arxiv.org/abs/2505.16243v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16243.VlasovAmpere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical Verification of the Benchmark Initial and Manufactured Solutions

Formalizes the exact analytical properties of the three benchmark test problems in Section 4:
1. **Manufactured Vlasov–Poisson solution** (`sub:conv_test`): strict positivity of the PDF,
   $2\pi$-periodicity in $x$, exact Gaussian mass density integral
   $\int_{-\infty}^\infty f(t,x,v)\,dv = \sqrt{\pi} - \frac{\sqrt{\pi}}{2}\cos(2x - 2\pi t)$,
   exact Gauss's law $E_{,x} = \sqrt{\pi} - \rho(t,x)$, exact forced Vlasov equation
   $f_{,t} + v f_{,x} - E f_{,v} = \psi(t,x,v)$, and a counterexample witnessing the $+$/$-$
   sign typo on $E f_{,v}$ in `examples.tex:33`.
2. **Weak and strong Landau damping** (`sub:weak_landau`): strict positivity of the perturbed
   Maxwellian initial distribution for $|\alpha| < 1$ (covering $\alpha = 0.01$ and $\alpha = 0.5$
   with $k = 0.5$), exact initial electron mass density $\rho(0, x) = 1 + \alpha \cos(kx)$,
   neutralizing ion density $\rho_0 = 1$ on $[-2\pi, 2\pi]$, vanishing initial electron momentum
   density $\mathbb{M}_1(0, x) = 0$ and ion current $J_0 = 0$, and exact Gauss's law for
   $E(0, x) = -(\alpha / k)\sin(kx)$.
3. **Plasma sheath** (`sub:plasma_sheath`): strict positivity of the Maxwellian initial PDF for
   $\rho_0 > 0, \theta_0 > 0$, exact mass density $\rho_0$, vanishing momentum density $0$, and
   second velocity moment $\rho_0 \theta_0$.

## Main declarations

- `Papers.arxiv_2505_16243.manufacturedPDF`, `Papers.arxiv_2505_16243.manufacturedEField`,
  `Papers.arxiv_2505_16243.manufacturedForcing`: exact manufactured solution triple
  $(f, E, \psi)$.
- `Papers.arxiv_2505_16243.manufactured_satisfies_gaussLaw`: proof that
  $E_{,x}(t,x) = \sqrt{\pi} - \int_{-\infty}^\infty f(t,x,v)\,dv$.
- `Papers.arxiv_2505_16243.manufactured_satisfies_forcedVlasov`: proof that
  $f_{,t} + v f_{,x} - E f_{,v} = \psi(t,x,v)$.
- `Papers.arxiv_2505_16243.manufactured_plus_sign_counterexample`: counterexample disproving
  $f_{,t} + v f_{,x} + E f_{,v} = \psi(t,x,v)$ at $(t, x, v) = (0, \pi / 4, 0)$.
- `Papers.arxiv_2505_16243.landauInitialPDF`, `Papers.arxiv_2505_16243.landauInitialEField`:
  Landau damping initial condition and Gauss-consistent electric field.
- `Papers.arxiv_2505_16243.landau_gaussLaw`: proof of Gauss's law
  $E_{,x}(0,x) = \rho_0 - \rho(0,x)$ with $\rho_0 = 1$ on $[-2\pi, 2\pi]$.
- `Papers.arxiv_2505_16243.plasmaSheathInitialPDF`: plasma sheath Maxwellian initial PDF with
  exact zeroth, first, and second velocity moments.

## Source correspondence

- `examples.tex` (`\label{sec:examples}`, lines 28–115):
  `\label{sub:conv_test}`, and `\label{sub:plasma_sheath}`.
- Formalized from `arXiv:2505.16243v1` (submitted 2025-05-22).

## Formalization Notes

In `examples.tex` line 33, the forced Vlasov equation is written $f_{,t} + v f_{,x} + E f_{,v} =
\psi(t,x,v)$, whereas the manufactured formulas in lines 40–45 satisfy
$f_{,t} + v f_{,x} - E f_{,v} = \psi(t,x,v)$ (matching the electron charge sign convention of
`introduction.tex` line 11). Both the exact identity and the counterexample for the $+E f_{,v}$
typo are formalized below and documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2505_16243

open MeasureTheory Real

/-! ### Helper calculus and Gaussian moment lemmas -/

private lemma hasDerivAt_linear_sub (c d x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * y - d) c x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ c * y) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  simpa using h1.sub_const d

private lemma hasDerivAt_const_sub_linear (c d x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c - d * y) (-d) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ d * y) d x := by
    simpa using (hasDerivAt_id x).const_mul d
  have h2 : HasDerivAt (fun _ : ℝ ↦ c) 0 x := hasDerivAt_const x c
  convert h2.sub h1 using 1
  ring

private lemma integral_exp_neg_div_two_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫ v : ℝ, Real.exp (-v ^ 2 / (2 * a))) = Real.sqrt (2 * Real.pi * a) := by
  have hfun : (fun v : ℝ ↦ Real.exp (-v ^ 2 / (2 * a))) =
      fun v : ℝ ↦ Real.exp (-(1 / (2 * a)) * v ^ 2) := by
    ext v
    ring_nf
  rw [hfun, integral_gaussian (1 / (2 * a))]
  congr 1
  field_simp [ha.ne']

private lemma tendsto_exp_neg_div_two_mul_sq_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun v : ℝ ↦ (-a) * Real.exp (-v ^ 2 / (2 * a)))
      Filter.atTop (nhds 0) := by
  have hb : 0 < (1 / (2 * a) : ℝ) := by positivity
  have hlim : Filter.Tendsto (fun v : ℝ ↦ Real.exp (-(1 / (2 * a)) * v ^ 2))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
  have heq : (fun v : ℝ ↦ (-a) * Real.exp (-v ^ 2 / (2 * a))) =
      fun v : ℝ ↦ (-a) * Real.exp (-(1 / (2 * a)) * v ^ 2) := by
    ext v
    ring_nf
  rw [heq]
  simpa using hlim.const_mul (-a)

private lemma integral_mul_exp_neg_div_two_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫ v : ℝ, v * Real.exp (-v ^ 2 / (2 * a))) = 0 := by
  have hb : 0 < (1 / (2 * a) : ℝ) := by positivity
  have hint : Integrable (fun v : ℝ ↦ v * Real.exp (-v ^ 2 / (2 * a))) volume := by
    have hfun : (fun v : ℝ ↦ v * Real.exp (-v ^ 2 / (2 * a))) =
        fun v : ℝ ↦ v * Real.exp (-(1 / (2 * a)) * v ^ 2) := by
      ext v
      ring_nf
    rw [hfun]
    exact integrable_mul_exp_neg_mul_sq hb
  have hderiv : ∀ v : ℝ,
      HasDerivAt (fun u : ℝ ↦ (-a) * Real.exp (-u ^ 2 / (2 * a)))
        (v * Real.exp (-v ^ 2 / (2 * a))) v := fun v ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (2 * a)) (-v / a) v := by
      convert ((hasDerivAt_pow 2 v).neg.div_const (2 * a)) using 1
      field_simp [ha.ne']
      ring
    convert hp.exp.const_mul (-a) using 1
    field_simp [ha.ne']
  have htop := tendsto_exp_neg_div_two_mul_sq_atTop ha
  have hbot : Filter.Tendsto (fun v : ℝ ↦ (-a) * Real.exp (-v ^ 2 / (2 * a)))
      Filter.atBot (nhds 0) := by
    have hcomp : ((fun v : ℝ ↦ (-a) * Real.exp (-(-v) ^ 2 / (2 * a))) ∘ Neg.neg) =
        fun v : ℝ ↦ (-a) * Real.exp (-v ^ 2 / (2 * a)) := by
      ext v
      dsimp only [Function.comp_def]
      ring_nf
    have hneg : Filter.Tendsto (fun v : ℝ ↦ (-a) * Real.exp (-(-v) ^ 2 / (2 * a)))
        Filter.atTop (nhds 0) := by
      have hsame : (fun v : ℝ ↦ (-a) * Real.exp (-(-v) ^ 2 / (2 * a))) =
          fun v : ℝ ↦ (-a) * Real.exp (-v ^ 2 / (2 * a)) := by
        ext v
        ring_nf
      rw [hsame]
      exact htop
    rw [← hcomp]
    exact hneg.comp Filter.tendsto_neg_atBot_atTop
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [hftc, sub_zero]

private lemma tendsto_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun v : ℝ ↦ v * Real.exp (-b * v ^ 2)) Filter.atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hquad : Filter.Tendsto (fun v : ℝ ↦ b * v ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop hb
  have h2 : Filter.Tendsto (fun v : ℝ ↦ v ^ 2 * Real.exp (-b * v ^ 2)) Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto (fun v : ℝ ↦ (b * v ^ 2) ^ 1 * Real.exp (-(b * v ^ 2)))
        Filter.atTop (nhds 0) := h1.comp hquad
    have heq : (fun v : ℝ ↦ v ^ 2 * Real.exp (-b * v ^ 2)) =
        fun v : ℝ ↦ b⁻¹ * ((b * v ^ 2) ^ 1 * Real.exp (-(b * v ^ 2))) := by
      ext v
      rw [pow_one, neg_mul]
      field_simp [hb.ne']
    rw [heq]
    simpa using hcomp.const_mul b⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ))) h2 ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with v hv
    exact mul_nonneg hv (Real.exp_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with v hv
    have hv2 : v ≤ v ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hv2 (Real.exp_nonneg _)

private lemma integral_sq_mul_exp_neg_div_two_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫ v : ℝ, v ^ 2 * Real.exp (-v ^ 2 / (2 * a))) = a * Real.sqrt (2 * Real.pi * a) := by
  have hb : 0 < (1 / (2 * a) : ℝ) := by positivity
  have hint1 :
      Integrable (fun v : ℝ ↦ (-a * v) * ((-v / a) * Real.exp (-v ^ 2 / (2 * a)))) volume := by
    have h1 : (fun v : ℝ ↦ (-a * v) * ((-v / a) * Real.exp (-v ^ 2 / (2 * a)))) =
        fun v : ℝ ↦ v ^ 2 * Real.exp (-(1 / (2 * a)) * v ^ 2) := by
      ext v
      field_simp [ha.ne']
    rw [h1]
    simpa using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  have hint2 : Integrable (fun v : ℝ ↦ (-a) * Real.exp (-v ^ 2 / (2 * a))) volume := by
    have h2 : (fun v : ℝ ↦ (-a) * Real.exp (-v ^ 2 / (2 * a))) =
        fun v : ℝ ↦ (-a) * Real.exp (-(1 / (2 * a)) * v ^ 2) := by
      ext v
      ring_nf
    rw [h2]
    exact (integrable_exp_neg_mul_sq hb).const_mul (-a)
  have hderiv : ∀ v : ℝ,
      HasDerivAt (fun u : ℝ ↦ (-a * u) * Real.exp (-u ^ 2 / (2 * a)))
        ((-a) * Real.exp (-v ^ 2 / (2 * a)) +
          (-a * v) * ((-v / a) * Real.exp (-v ^ 2 / (2 * a)))) v := fun v ↦ by
    have hu1 : HasDerivAt (fun u : ℝ ↦ -a * u) (-a) v := by
      simpa using (hasDerivAt_id v).const_mul (-a)
    have hu2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2 / (2 * a)))
        ((-v / a) * Real.exp (-v ^ 2 / (2 * a))) v := by
      have hp : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (2 * a)) (-v / a) v := by
        convert ((hasDerivAt_pow 2 v).neg.div_const (2 * a)) using 1
        field_simp [ha.ne']
        ring
      convert hp.exp using 1
      ring
    exact hu1.mul hu2
  have hlim_top : Filter.Tendsto (fun v : ℝ ↦ (-a * v) * Real.exp (-v ^ 2 / (2 * a)))
      Filter.atTop (nhds 0) := by
    have heq : (fun v : ℝ ↦ (-a * v) * Real.exp (-v ^ 2 / (2 * a))) =
        fun v : ℝ ↦ (-a) * (v * Real.exp (-(1 / (2 * a)) * v ^ 2)) := by
      ext v
      ring_nf
    rw [heq]
    simpa using (tendsto_mul_exp_neg_mul_sq_atTop hb).const_mul (-a)
  have hlim_bot : Filter.Tendsto (fun v : ℝ ↦ (-a * v) * Real.exp (-v ^ 2 / (2 * a)))
      Filter.atBot (nhds 0) := by
    have hcomp : ((fun v : ℝ ↦ (-a * (-v)) * Real.exp (-(-v) ^ 2 / (2 * a))) ∘ Neg.neg) =
        fun v : ℝ ↦ (-a * v) * Real.exp (-v ^ 2 / (2 * a)) := by
      ext v
      dsimp only [Function.comp_def]
      ring_nf
    have hneg : Filter.Tendsto (fun v : ℝ ↦ (-a * (-v)) * Real.exp (-(-v) ^ 2 / (2 * a)))
        Filter.atTop (nhds 0) := by
      have hsame : (fun v : ℝ ↦ (-a * (-v)) * Real.exp (-(-v) ^ 2 / (2 * a))) =
          fun v : ℝ ↦ -((-a * v) * Real.exp (-v ^ 2 / (2 * a))) := by
        ext v
        ring_nf
      rw [hsame]
      simpa using hlim_top.neg
    rw [← hcomp]
    exact hneg.comp Filter.tendsto_neg_atBot_atTop
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv (hint2.add hint1) hlim_bot hlim_top
  rw [sub_self, integral_add hint2 hint1] at hftc
  have h1 : (∫ v : ℝ, (-a) * Real.exp (-v ^ 2 / (2 * a))) =
      -a * Real.sqrt (2 * Real.pi * a) := by
    rw [integral_const_mul, integral_exp_neg_div_two_mul_sq ha]
  have h2 : (∫ v : ℝ, (-a * v) * ((-v / a) * Real.exp (-v ^ 2 / (2 * a)))) =
      ∫ v : ℝ, v ^ 2 * Real.exp (-v ^ 2 / (2 * a)) := by
    congr 1
    ext v
    field_simp [ha.ne']
  rw [h1, h2] at hftc
  linarith

/-! ### Benchmark 1: Manufactured Vlasov–Poisson Solution -/

/-- Exact manufactured particle density function
$f(t, x, v) = (2 - \cos(2x - 2\pi t)) e^{-(4v - 1)^2 / 4}$. -/
noncomputable def manufacturedPDF (t x v : ℝ) : ℝ :=
  (2 - Real.cos (2 * x - 2 * Real.pi * t)) * Real.exp (-((4 * v - 1) ^ 2) / 4)

theorem manufacturedPDF_def (t x v : ℝ) :
    manufacturedPDF t x v =
      (2 - Real.cos (2 * x - 2 * Real.pi * t)) * Real.exp (-((4 * v - 1) ^ 2) / 4) := rfl

/-- Exact manufactured electric field $E(t, x) = \frac{\sqrt{\pi}}{4} \sin(2x - 2\pi t)$. -/
noncomputable def manufacturedEField (t x : ℝ) : ℝ :=
  (Real.sqrt Real.pi / 4) * Real.sin (2 * x - 2 * Real.pi * t)

theorem manufacturedEField_def (t x : ℝ) :
    manufacturedEField t x = (Real.sqrt Real.pi / 4) * Real.sin (2 * x - 2 * Real.pi * t) := rfl

/-- Exact manufactured forcing term
$\psi(t, x, v) = \frac{1}{2} S e^{-\frac{1}{4}(4v - 1)^2}
\left[(2\sqrt{\pi} + 1)(4v - 2\sqrt{\pi}) - \sqrt{\pi}(4v - 1) C\right]$
where $S = \sin(2x - 2\pi t)$ and $C = \cos(2x - 2\pi t)$. -/
noncomputable def manufacturedForcing (t x v : ℝ) : ℝ :=
  let S := Real.sin (2 * x - 2 * Real.pi * t)
  let C := Real.cos (2 * x - 2 * Real.pi * t)
  (1 / 2 : ℝ) * S * Real.exp (-(1 / 4 : ℝ) * (4 * v - 1) ^ 2) *
    ((2 * Real.sqrt Real.pi + 1) * (4 * v - 2 * Real.sqrt Real.pi) -
      Real.sqrt Real.pi * (4 * v - 1) * C)

theorem manufacturedForcing_def (t x v : ℝ) :
    manufacturedForcing t x v =
      let S := Real.sin (2 * x - 2 * Real.pi * t)
      let C := Real.cos (2 * x - 2 * Real.pi * t)
      (1 / 2 : ℝ) * S * Real.exp (-(1 / 4 : ℝ) * (4 * v - 1) ^ 2) *
        ((2 * Real.sqrt Real.pi + 1) * (4 * v - 2 * Real.sqrt Real.pi) -
          Real.sqrt Real.pi * (4 * v - 1) * C) := rfl

/-- Strict positivity of the manufactured PDF everywhere on phase space:
$0 < f(t, x, v)$. -/
theorem manufacturedPDF_pos (t x v : ℝ) : 0 < manufacturedPDF t x v := by
  rw [manufacturedPDF_def]
  have hcos : Real.cos (2 * x - 2 * Real.pi * t) ≤ 1 := Real.cos_le_one _
  exact mul_pos (by linarith) (Real.exp_pos _)

/-- Spatial $2\pi$-periodicity of the manufactured PDF and electric field. -/
theorem manufactured_periodic_x (t x : ℝ) :
    (∀ v : ℝ, manufacturedPDF t (x + 2 * Real.pi) v = manufacturedPDF t x v) ∧
      manufacturedEField t (x + 2 * Real.pi) = manufacturedEField t x := by
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [manufacturedPDF_def, manufacturedPDF_def]
    have harg : 2 * (x + 2 * Real.pi) - 2 * Real.pi * t =
        (2 * x - 2 * Real.pi * t) + 2 * Real.pi + 2 * Real.pi := by ring
    rw [harg, Real.cos_add_two_pi, Real.cos_add_two_pi]
  · rw [manufacturedEField_def, manufacturedEField_def]
    have harg : 2 * (x + 2 * Real.pi) - 2 * Real.pi * t =
        (2 * x - 2 * Real.pi * t) + 2 * Real.pi + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi, Real.sin_add_two_pi]

/-- Exact electron mass density of the manufactured solution:
$\int_{-\infty}^{\infty} f(t, x, v)\,dv = \sqrt{\pi} - \frac{\sqrt{\pi}}{2}\cos(2x - 2\pi t)$. -/
theorem electronMassDensity_manufactured (t x : ℝ) :
    electronMassDensity manufacturedPDF t x =
      Real.sqrt Real.pi - (Real.sqrt Real.pi / 2) * Real.cos (2 * x - 2 * Real.pi * t) := by
  rw [electronMassDensity_def]
  simp_rw [manufacturedPDF_def]
  rw [integral_const_mul]
  have hfun : (fun v : ℝ ↦ Real.exp (-((4 * v - 1) ^ 2) / 4)) =
      fun v : ℝ ↦ Real.exp (-4 * (v - 1 / 4) ^ 2) := by
    ext v
    ring_nf
  have hshift : (∫ v : ℝ, Real.exp (-4 * (v - 1 / 4) ^ 2)) =
      ∫ u : ℝ, Real.exp (-4 * u ^ 2) :=
    MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-4 * u ^ 2)) (1 / 4 : ℝ)
  rw [hfun, hshift, integral_gaussian (4 : ℝ)]
  have hsqrt : Real.sqrt (Real.pi / 4) = Real.sqrt Real.pi / 2 := by
    rw [Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [hsqrt]
  ring

/-- **Manufactured solution satisfies Gauss's law**:
$E_{,x}(t, x) = \sqrt{\pi} - \int_{-\infty}^{\infty} f(t, x, v)\,dv$
for all $t, x \in \mathbb{R}$. -/
theorem manufactured_satisfies_gaussLaw (t x : ℝ) :
    deriv (fun y ↦ manufacturedEField t y) x =
      Real.sqrt Real.pi - electronMassDensity manufacturedPDF t x := by
  have hd : HasDerivAt (fun y ↦ manufacturedEField t y)
      ((Real.sqrt Real.pi / 2) * Real.cos (2 * x - 2 * Real.pi * t)) x := by
    have hmul := (hasDerivAt_linear_sub 2 (2 * Real.pi * t) x).sin.const_mul
      (Real.sqrt Real.pi / 4)
    have heq : (fun y : ℝ ↦ (Real.sqrt Real.pi / 4) * Real.sin (2 * y - 2 * Real.pi * t)) =
        fun y ↦ manufacturedEField t y := rfl
    rw [← heq]
    convert hmul using 1
    ring
  rw [hd.deriv, electronMassDensity_manufactured]
  ring

/-- **Manufactured solution satisfies the forced 1D1V Vlasov equation**:
$f_{,t}(t, x, v) + v f_{,x}(t, x, v) - E(t, x) f_{,v}(t, x, v) = \psi(t, x, v)$ for all
$t, x, v \in \mathbb{R}$. -/
theorem manufactured_satisfies_forcedVlasov (t x v : ℝ) :
    deriv (fun s ↦ manufacturedPDF s x v) t +
      v * deriv (fun y ↦ manufacturedPDF t y v) x -
      manufacturedEField t x * deriv (fun u ↦ manufacturedPDF t x u) v =
      manufacturedForcing t x v := by
  let G : ℝ := Real.exp (-((4 * v - 1) ^ 2) / 4)
  have hdt : HasDerivAt (fun s ↦ manufacturedPDF s x v)
      (-2 * Real.pi * Real.sin (2 * x - 2 * Real.pi * t) * G) t := by
    have hsub := (hasDerivAt_const t (2 : ℝ)).sub
      (hasDerivAt_const_sub_linear (2 * x) (2 * Real.pi) t).cos
    have hmul := hsub.mul_const G
    have heq : (fun s : ℝ ↦ ((2 : ℝ) - Real.cos (2 * x - 2 * Real.pi * s)) * G) =
        fun s ↦ manufacturedPDF s x v := rfl
    rw [← heq]
    convert hmul using 1
    ring
  have hdx : HasDerivAt (fun y ↦ manufacturedPDF t y v)
      (2 * Real.sin (2 * x - 2 * Real.pi * t) * G) x := by
    have hsub := (hasDerivAt_const x (2 : ℝ)).sub
      (hasDerivAt_linear_sub 2 (2 * Real.pi * t) x).cos
    have hmul := hsub.mul_const G
    have heq : (fun y : ℝ ↦ ((2 : ℝ) - Real.cos (2 * y - 2 * Real.pi * t)) * G) =
        fun y ↦ manufacturedPDF t y v := rfl
    rw [← heq]
    convert hmul using 1
    ring
  have hdv : HasDerivAt (fun u ↦ manufacturedPDF t x u)
      ((2 - Real.cos (2 * x - 2 * Real.pi * t)) * (-2 * (4 * v - 1) * G)) v := by
    have hp : HasDerivAt (fun u : ℝ ↦ -((4 * u - 1) ^ 2) / 4) (-2 * (4 * v - 1)) v := by
      convert (((hasDerivAt_linear_sub 4 1 v).pow 2).neg.div_const 4) using 1
      ring
    have hmul := hp.exp.const_mul (2 - Real.cos (2 * x - 2 * Real.pi * t))
    have heq : (fun u : ℝ ↦ (2 - Real.cos (2 * x - 2 * Real.pi * t)) *
        Real.exp (-((4 * u - 1) ^ 2) / 4)) =
        fun u ↦ manufacturedPDF t x u := rfl
    rw [← heq]
    convert hmul using 1
    dsimp only [G]
    ring
  rw [hdt.deriv, hdx.deriv, hdv.deriv, manufacturedEField_def, manufacturedForcing_def]
  dsimp only [G]
  have hexp : Real.exp (-(1 / 4 : ℝ) * (4 * v - 1) ^ 2) =
      Real.exp (-((4 * v - 1) ^ 2) / 4) := by
    ring_nf
  rw [hexp]
  have hpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  linear_combination
    (2 * Real.sin (2 * x - 2 * Real.pi * t) * Real.exp (-((4 * v - 1) ^ 2) / 4)) * hpi

/-- **Counterexample to the `+ E f_{,v}` sign typo in `examples.tex:33`**: at
$(t, x, v) = (0, \pi / 4, 0)$, the left-hand side with $+ E f_{,v}$ equals
$\frac{1}{2}(-4\pi + 2\sqrt{\pi}) e^{-1/4}$, whereas $\psi(0, \pi / 4, 0) =
\frac{1}{2}(-4\pi - 2\sqrt{\pi}) e^{-1/4}$, so they differ by $2\sqrt{\pi} e^{-1/4} \ne 0$. -/
theorem manufactured_plus_sign_counterexample :
    deriv (fun s ↦ manufacturedPDF s (Real.pi / 4) 0) 0 +
      (0 : ℝ) * deriv (fun y ↦ manufacturedPDF 0 y 0) (Real.pi / 4) +
      manufacturedEField 0 (Real.pi / 4) * deriv (fun u ↦ manufacturedPDF 0 (Real.pi / 4) u) 0 ≠
      manufacturedForcing 0 (Real.pi / 4) 0 := by
  have hsub := manufactured_satisfies_forcedVlasov 0 (Real.pi / 4) 0
  have hdv : HasDerivAt (fun u ↦ manufacturedPDF 0 (Real.pi / 4) u)
      ((2 - Real.cos (2 * (Real.pi / 4) - 2 * Real.pi * 0)) *
        (2 * Real.exp (-1 / 4))) 0 := by
    have hp : HasDerivAt (fun u : ℝ ↦ -((4 * u - 1) ^ 2) / 4) 2 0 := by
      convert (((hasDerivAt_linear_sub 4 1 0).pow 2).neg.div_const 4) using 1
      norm_num
    have hmul := hp.exp.const_mul (2 - Real.cos (2 * (Real.pi / 4) - 2 * Real.pi * 0))
    have heq : (fun u : ℝ ↦ (2 - Real.cos (2 * (Real.pi / 4) - 2 * Real.pi * 0)) *
        Real.exp (-((4 * u - 1) ^ 2) / 4)) =
        fun u ↦ manufacturedPDF 0 (Real.pi / 4) u := rfl
    rw [← heq]
    convert hmul using 1
    norm_num [mul_comm]
  intro heq
  have hdiff : 2 * (manufacturedEField 0 (Real.pi / 4) *
      deriv (fun u ↦ manufacturedPDF 0 (Real.pi / 4) u) 0) = 0 := by linarith
  rw [hdv.deriv, manufacturedEField_def] at hdiff
  have harg : 2 * (Real.pi / 4) - 2 * Real.pi * 0 = Real.pi / 2 := by ring
  rw [harg, Real.sin_pi_div_two, Real.cos_pi_div_two] at hdiff
  have hpos : 0 < 2 * ((Real.sqrt Real.pi / 4 * 1) * ((2 - 0) * (2 * Real.exp (-1 / 4)))) := by
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hexp : 0 < Real.exp (-1 / 4) := Real.exp_pos _
    positivity
  linarith

/-! ### Benchmark 2: Weak and Strong Landau Damping Initial State -/

/-- Perturbed Maxwellian initial distribution function for weak ($\alpha = 0.01$) and strong
($\alpha = 0.5$) Landau damping:
$f(0, x, v) = (1 + \alpha \cos(k x)) \frac{1}{\sqrt{2\pi}} e^{-v^2 / 2}$. -/
noncomputable def landauInitialPDF (α k x v : ℝ) : ℝ :=
  (1 + α * Real.cos (k * x)) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-v ^ 2 / 2)

theorem landauInitialPDF_def (α k x v : ℝ) :
    landauInitialPDF α k x v =
      (1 + α * Real.cos (k * x)) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-v ^ 2 / 2) := rfl

/-- Gauss-consistent initial electric field $E(0, x) = -\frac{\alpha}{k} \sin(k x)$ for Landau
damping. -/
noncomputable def landauInitialEField (α k x : ℝ) : ℝ :=
  -(α / k) * Real.sin (k * x)

theorem landauInitialEField_def (α k x : ℝ) :
    landauInitialEField α k x = -(α / k) * Real.sin (k * x) := rfl

/-- Positivity of the Landau damping initial PDF for every perturbation amplitude $|\alpha| < 1$. -/
theorem landauInitialPDF_pos {α : ℝ} (hα : |α| < 1) (k x v : ℝ) :
    0 < landauInitialPDF α k x v := by
  rw [landauInitialPDF_def]
  have habs : |α * Real.cos (k * x)| < 1 := by
    rw [abs_mul]
    calc |α| * |Real.cos (k * x)| ≤ |α| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg α)
      _ = |α| := mul_one _
      _ < 1 := hα
  have h1 : 0 < 1 + α * Real.cos (k * x) := by linarith [(abs_lt.mp habs).1]
  have h2 : 0 < 1 / Real.sqrt (2 * Real.pi) := by
    have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    positivity
  exact mul_pos (mul_pos h1 h2) (Real.exp_pos _)

/-- Initial electron mass density for Landau damping:
$\rho(0, x) = \int_{-\infty}^{\infty} f(0, x, v)\,dv = 1 + \alpha \cos(k x)$. -/
theorem electronMassDensity_landau (α k x : ℝ) :
    electronMassDensity (fun _ ↦ landauInitialPDF α k) 0 x = 1 + α * Real.cos (k * x) := by
  rw [electronMassDensity_def]
  simp_rw [landauInitialPDF_def]
  rw [integral_const_mul]
  have h2 : (∫ v : ℝ, Real.exp (-v ^ 2 / 2)) = ∫ v : ℝ, Real.exp (-v ^ 2 / (2 * 1)) := by
    congr 1
    ext v
    ring_nf
  rw [h2, integral_exp_neg_div_two_mul_sq zero_lt_one]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmul : 2 * Real.pi * 1 = 2 * Real.pi := mul_one _
  rw [hmul]
  field_simp [hpi]

/-- Vanishing initial electron momentum density for Landau damping:
$\mathbb{M}_1(0, x) = \int_{-\infty}^{\infty} v f(0, x, v)\,dv = 0$. -/
theorem electronMomentumDensity_landau (α k x : ℝ) :
    electronMomentumDensity (fun _ ↦ landauInitialPDF α k) 0 x = 0 := by
  rw [electronMomentumDensity_def]
  have hfun : (fun v : ℝ ↦ v * landauInitialPDF α k x v) =
      fun v : ℝ ↦ ((1 + α * Real.cos (k * x)) * (1 / Real.sqrt (2 * Real.pi))) *
        (v * Real.exp (-v ^ 2 / (2 * 1))) := by
    ext v
    rw [landauInitialPDF_def]
    ring
  rw [hfun, integral_const_mul, integral_mul_exp_neg_div_two_mul_sq zero_lt_one, mul_zero]

/-- Stationary background ion mass density $\rho_0 = 1$ on $[-2\pi, 2\pi]$ for wave number
$k = 1/2$. -/
theorem backgroundIonMassDensity_landau (α : ℝ) :
    backgroundIonMassDensity (fun _ ↦ landauInitialPDF α (1 / 2)) (-2 * Real.pi) (2 * Real.pi) =
      1 := by
  rw [backgroundIonMassDensity_def]
  simp_rw [electronMassDensity_landau]
  have hderiv : ∀ x ∈ Set.uIcc (-2 * Real.pi) (2 * Real.pi),
      HasDerivAt (fun y : ℝ ↦ y + 2 * α * Real.sin ((1 / 2 : ℝ) * y))
        (1 + α * Real.cos ((1 / 2 : ℝ) * x)) x := fun x _ ↦ by
    have harg : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
    have hadd := (hasDerivAt_id x).add (harg.sin.const_mul (2 * α))
    have heq : (fun y : ℝ ↦ y + 2 * α * Real.sin ((1 / 2 : ℝ) * y)) =
        (id + fun y : ℝ ↦ 2 * α * Real.sin ((1 / 2 : ℝ) * y)) := rfl
    rw [heq]
    convert hadd using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ 1 + α * Real.cos ((1 / 2 : ℝ) * x))
      volume (-2 * Real.pi) (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi := by ring
  have h2 : (1 / 2 : ℝ) * (-2 * Real.pi) = -Real.pi := by ring
  rw [h1, h2, Real.sin_neg, Real.sin_pi]
  have hpi : (2 * Real.pi - -2 * Real.pi) ≠ 0 := by
    have : 0 < Real.pi := Real.pi_pos
    linarith
  field_simp [hpi]
  ring

/-- Vanishing background ion current $J_0 = 0$ on $[-2\pi, 2\pi]$ for Landau damping. -/
theorem backgroundIonMomentumDensity_landau (α k : ℝ) :
    backgroundIonMomentumDensity (fun _ ↦ landauInitialPDF α k) (-2 * Real.pi) (2 * Real.pi) =
      0 := by
  rw [backgroundIonMomentumDensity_def]
  simp_rw [electronMomentumDensity_landau]
  simp

/-- **Gauss's law for the Landau damping initial condition**: for $k \ne 0$,
$E_{,x}(0, x) = 1 - \rho(0, x)$. -/
theorem landau_gaussLaw (α : ℝ) {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    deriv (fun y ↦ landauInitialEField α k y) x =
      1 - electronMassDensity (fun _ ↦ landauInitialPDF α k) 0 x := by
  have hd : HasDerivAt (fun y ↦ landauInitialEField α k y) (-α * Real.cos (k * x)) x := by
    have harg : HasDerivAt (fun y : ℝ ↦ k * y) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have hmul := harg.sin.const_mul (-(α / k))
    have heq : (fun y : ℝ ↦ -(α / k) * Real.sin (k * y)) =
        fun y ↦ landauInitialEField α k y := rfl
    rw [← heq]
    convert hmul using 1
    field_simp [hk]
  rw [hd.deriv, electronMassDensity_landau]
  ring

/-! ### Benchmark 3: Plasma Sheath Initial Maxwellian State -/

/-- Maxwellian initial distribution function for the plasma sheath problem:
$f(0, x, v) = \frac{\rho_0}{\sqrt{2\pi \theta_0}} e^{-v^2 / (2\theta_0)}$. -/
noncomputable def plasmaSheathInitialPDF (ρ₀ θ₀ _x v : ℝ) : ℝ :=
  (ρ₀ / Real.sqrt (2 * Real.pi * θ₀)) * Real.exp (-v ^ 2 / (2 * θ₀))

theorem plasmaSheathInitialPDF_def (ρ₀ θ₀ x v : ℝ) :
    plasmaSheathInitialPDF ρ₀ θ₀ x v =
      (ρ₀ / Real.sqrt (2 * Real.pi * θ₀)) * Real.exp (-v ^ 2 / (2 * θ₀)) := rfl

/-- Strict positivity of the plasma sheath initial Maxwellian PDF for $\rho_0 > 0, \theta_0 > 0$. -/
theorem plasmaSheathInitialPDF_pos {ρ₀ θ₀ : ℝ} (hρ : 0 < ρ₀) (hθ : 0 < θ₀) (x v : ℝ) :
    0 < plasmaSheathInitialPDF ρ₀ θ₀ x v := by
  rw [plasmaSheathInitialPDF_def]
  have hden : 0 < Real.sqrt (2 * Real.pi * θ₀) := Real.sqrt_pos.mpr (by positivity)
  exact mul_pos (div_pos hρ hden) (Real.exp_pos _)

/-- Exact initial electron mass density $\int_{-\infty}^{\infty} f(0, x, v)\,dv = \rho_0$ for
the plasma sheath Maxwellian ($\theta_0 > 0$). -/
theorem electronMassDensity_plasmaSheath (ρ₀ : ℝ) {θ₀ : ℝ} (hθ : 0 < θ₀) (x : ℝ) :
    electronMassDensity (fun _ ↦ plasmaSheathInitialPDF ρ₀ θ₀) 0 x = ρ₀ := by
  rw [electronMassDensity_def]
  simp_rw [plasmaSheathInitialPDF_def]
  rw [integral_const_mul, integral_exp_neg_div_two_mul_sq hθ]
  have hden : Real.sqrt (2 * Real.pi * θ₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hden]

/-- Vanishing initial electron momentum density
$\int_{-\infty}^{\infty} v f(0, x, v)\,dv = 0$ for the plasma sheath Maxwellian ($\theta_0 > 0$). -/
theorem electronMomentumDensity_plasmaSheath (ρ₀ : ℝ) {θ₀ : ℝ} (hθ : 0 < θ₀) (x : ℝ) :
    electronMomentumDensity (fun _ ↦ plasmaSheathInitialPDF ρ₀ θ₀) 0 x = 0 := by
  rw [electronMomentumDensity_def]
  have hfun : (fun v : ℝ ↦ v * plasmaSheathInitialPDF ρ₀ θ₀ x v) =
      fun v : ℝ ↦ (ρ₀ / Real.sqrt (2 * Real.pi * θ₀)) * (v * Real.exp (-v ^ 2 / (2 * θ₀))) := by
    ext v
    rw [plasmaSheathInitialPDF_def]
    ring
  rw [hfun, integral_const_mul, integral_mul_exp_neg_div_two_mul_sq hθ, mul_zero]

/-- Exact second velocity moment $\int_{-\infty}^{\infty} v^2 f(0, x, v)\,dv = \rho_0 \theta_0$
for the plasma sheath Maxwellian ($\theta_0 > 0$). -/
theorem secondMoment_plasmaSheath (ρ₀ : ℝ) {θ₀ : ℝ} (hθ : 0 < θ₀) (x : ℝ) :
    (∫ v : ℝ, v ^ 2 * plasmaSheathInitialPDF ρ₀ θ₀ x v) = ρ₀ * θ₀ := by
  have hfun : (fun v : ℝ ↦ v ^ 2 * plasmaSheathInitialPDF ρ₀ θ₀ x v) =
      fun v : ℝ ↦ (ρ₀ / Real.sqrt (2 * Real.pi * θ₀)) *
        (v ^ 2 * Real.exp (-v ^ 2 / (2 * θ₀))) := by
    ext v
    rw [plasmaSheathInitialPDF_def]
    ring
  rw [hfun, integral_const_mul, integral_sq_mul_exp_neg_div_two_mul_sq hθ]
  have hden : Real.sqrt (2 * Real.pi * θ₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hden]

end Papers.arxiv_2505_16243

end
