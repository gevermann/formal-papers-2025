module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijia Zhai, "Is the Frequency Principle
   always valid?", arXiv:2508.17323 (v1), https://arxiv.org/abs/2508.17323. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17323.ModalOperators

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Spherical Harmonic Expansion of a Polar-Aligned Single ReLU Neuron

Formalizes the exact spherical harmonic expansion coefficients, axisymmetry selection rule,
Legendre half-moment reduction, and closed-form modal values for a polar-aligned single ReLU neuron
$\mathrm{ReLU}(\cos\tau)$ and shallow ReLU networks aligned with the north pole on $\mathbb{S}^2$,
corresponding to Section 3.1 (and its summary in Section 4.1) of `arXiv:2508.17323v1` (*Is the
Frequency Principle always valid?* by Qijia Zhai). Sign characterizations, strict even-mode decay,
and sharp $\Theta(\ell^{-2})$ asymptotics are proved in `SingleNeuronAsymptotics`. All proofs in
this module rely only on standard Lean axioms.

## Main declarations

* **Axisymmetry and Legendre half-moment reduction**: `polarHarmonicCoeffReal_const_mul`,
  `polarHarmonicCoeffReal_relu_cos`, `sphereHarmonicCoeff_relu_inner_northPole`,
  `polarHarmonicCoeffReal_shallowReluPolar_northPole`, `reluHarmonicCoeff_eq_legendre_half_moment`.
* **Exact Legendre half-moments and closed-form modal values**:
  `integral_mul_legendre_two_mul_add_three`, `reluHarmonicCoeff_two_mul_add_three`,
  `integral_mul_legendre_two_mul`, `reluHarmonicCoeff_two_mul`, `reluHarmonicCoeff_zero`,
  `reluHarmonicCoeff_zero_ne_pi_div_two`, `reluHarmonicCoeff_one`, `reluHarmonicCoeff_two`,
  `reluHarmonicCoeff_three`, `reluHarmonicCoeff_four`.

## Source correspondence

* Section 3.1, `\label{Sec:SingleNeuronExpansion}` (`sphereharmoic0331.tex`, lines 392–495):
  polar-aligned neuron `\eqref{NeuronCosTau}`, zonal spherical harmonic expansion
  `\eqref{expansionofReLU}`, Legendre half-moment integral (lines 437–446), low-degree and general
  coefficients (lines 449–465), and polar-aligned shallow network expansion (lines 475–492).
* Section 4.1 (`sphereharmoic0331.tex`, lines 1136–1163): local-frame summary of $c_\ell$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open MeasureTheory
open scoped Real Topology RealInnerProductSpace

/-! ### 1. Axisymmetry and Legendre Half-Moment Reduction -/

private lemma integral_exp_neg_I_int_mul_two_pi {j : ℤ} (hj : j ≠ 0) :
    ∫ φ in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (j : ℂ) * (φ : ℂ)) = 0 := by
  let c : ℂ := -Complex.I * (j : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hj)
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
        (Complex.exp (-Complex.I * (j : ℂ) * (φ : ℂ))) φ := by
    intro φ _
    have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c φ := by
      simpa [mul_one] using (hasDerivAt_id φ).ofReal_comp.const_mul c
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
        (Complex.exp (c * (φ : ℂ)) * c / c) φ := (h1.cexp).div_const c
    rwa [mul_div_cancel_right₀ _ hc] at h2
  have hint : IntervalIntegrable
      (fun φ : ℝ ↦ Complex.exp (-Complex.I * (j : ℂ) * (φ : ℂ))) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun φ : ℝ ↦
      Complex.exp (-Complex.I * (j : ℂ) * (φ : ℂ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp : Complex.exp (c * ((2 * π : ℝ) : ℂ)) = 1 := by
    have harg : c * ((2 * π : ℝ) : ℂ) = ((-j : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) := by
      simp [c]; ring
    rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma polarHarmonicCoeffReal_axisymmetric_zero_of_ne_zero (g : ℝ → ℝ) (ℓ : ℕ) {j : ℤ}
    (hj : j ≠ 0) :
    polarHarmonicCoeffReal (fun τ _ ↦ g τ) ℓ j = 0 := by
  rw [polarHarmonicCoeffReal_apply, polarHarmonicCoeff_def]
  have h1 : (fun (φ : ℝ) (τ : ℝ) ↦ (g τ : ℂ)) = fun _ τ ↦ (1 : ℂ) * (g τ : ℂ) := by
    ext φ τ; simp
  have h2 : SphericalHarmonic.sphericalHarmonic ℓ j = fun (φ : ℝ) (τ : ℝ) ↦
      Complex.exp (Complex.I * (j : ℂ) * (φ : ℂ)) *
        ((SphericalHarmonic.normFactor ℓ j * Real.assocLegendre ℓ j (Real.cos τ) : ℝ) : ℂ) := by
    ext φ τ; rw [SphericalHarmonic.sphericalHarmonic_def, mul_comm]
  rw [h1, h2, SphericalHarmonic.sphericalInner_mul_sep]
  have haz : (fun θ : ℝ ↦ (1 : ℂ) * star (Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)))) =
      fun θ : ℝ ↦ Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ)) := by
    ext θ
    rw [one_mul, Complex.star_def, ← Complex.exp_conj]
    congr 1; simp
  rw [haz, integral_exp_neg_I_int_mul_two_pi hj, zero_mul]

private lemma polarHarmonicCoeffReal_axisymmetric_zero_right (g : ℝ → ℝ) (ℓ : ℕ) :
    polarHarmonicCoeffReal (fun τ _ ↦ g τ) ℓ 0 =
      ((2 * π * Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
        ∫ τ in (0 : ℝ)..π,
          g τ * (Polynomial.legendre ℓ).eval (Real.cos τ) * Real.sin τ : ℝ) : ℂ) := by
  rw [polarHarmonicCoeffReal_apply, polarHarmonicCoeff_apply]
  have hinner : ∀ τ : ℝ,
      (∫ φ in (0 : ℝ)..(2 * π), (g τ : ℂ) * star (polarHarmonic ℓ 0 τ φ)) * (Real.sin τ : ℂ) =
        ((2 * π * Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
          (g τ * (Polynomial.legendre ℓ).eval (Real.cos τ) * Real.sin τ) : ℝ) : ℂ) := by
    intro τ
    have hconst : (fun φ : ℝ ↦ (g τ : ℂ) * star (polarHarmonic ℓ 0 τ φ)) =
        fun _ : ℝ ↦ ((g τ * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
          (Polynomial.legendre ℓ).eval (Real.cos τ)) : ℝ) : ℂ) := by
      ext φ
      rw [polarHarmonic_zero_right, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [hconst, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast; ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]

/-- Scalar-multiplication linearity of `polarHarmonicCoeffReal` in the real input function. -/
theorem polarHarmonicCoeffReal_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeffReal (fun τ φ ↦ c * f τ φ) ℓ j =
      (c : ℂ) * polarHarmonicCoeffReal f ℓ j := by
  rw [polarHarmonicCoeffReal_apply, polarHarmonicCoeffReal_apply, polarHarmonicCoeff_apply,
    polarHarmonicCoeff_apply]
  have hinner : ∀ τ : ℝ,
      (∫ φ in (0 : ℝ)..(2 * π), ((c * f τ φ : ℝ) : ℂ) * star (polarHarmonic ℓ j τ φ)) *
          (Real.sin τ : ℂ) =
        (c : ℂ) * ((∫ φ in (0 : ℝ)..(2 * π), (f τ φ : ℂ) * star (polarHarmonic ℓ j τ φ)) *
          (Real.sin τ : ℂ)) := by
    intro τ
    have hfun : (fun φ : ℝ ↦ ((c * f τ φ : ℝ) : ℂ) * star (polarHarmonic ℓ j τ φ)) =
        fun φ : ℝ ↦ (c : ℂ) * ((f τ φ : ℂ) * star (polarHarmonic ℓ j τ φ)) := by
      ext φ; push_cast; ring
    rw [hfun, intervalIntegral.integral_const_mul, mul_assoc]
  simp_rw [hinner, intervalIntegral.integral_const_mul]

/-- Azimuthal selection rule for the polar-aligned single ReLU neuron $\mathrm{ReLU}(\cos\tau)$:
its $( \ell, j )$ spherical harmonic coefficient equals `reluHarmonicCoeff ℓ` when $j = 0$ and
vanishes for all $j \neq 0$. -/
theorem polarHarmonicCoeffReal_relu_cos (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeffReal (fun τ _ ↦ Real.relu (Real.cos τ)) ℓ j =
      if j = 0 then (reluHarmonicCoeff ℓ : ℂ) else 0 := by
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte]
    rw [reluHarmonicCoeff_def,
      polarHarmonicCoeffReal_axisymmetric_zero_right (fun τ ↦ Real.relu (Real.cos τ)) ℓ,
      Complex.ofReal_re]
  · simp only [hj, ↓reduceIte]
    exact polarHarmonicCoeffReal_axisymmetric_zero_of_ne_zero _ ℓ hj

/-- Intrinsic surface-integral form of the polar-aligned single-neuron expansion: on $\mathbb{S}^2$,
the harmonic coefficient of $\omega \mapsto \mathrm{ReLU}(\langle e_3, \omega \rangle)$ equals
`reluHarmonicCoeff ℓ` for $j = 0$ and vanishes for $j \neq 0$. -/
theorem sphereHarmonicCoeff_relu_inner_northPole (ℓ : ℕ) (j : ℤ) :
    sphereHarmonicCoeff
      (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (Real.relu (inner ℝ northPole (ω : EuclideanSpace ℝ (Fin 3))) : ℂ)) ℓ j =
      if j = 0 then (reluHarmonicCoeff ℓ : ℂ) else 0 := by
  have hcont : Continuous
      (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (Real.relu (inner ℝ northPole (ω : EuclideanSpace ℝ (Fin 3))) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_relu.comp ((continuous_const.inner continuous_subtype_val)))
  have hint : Integrable
      (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (Real.relu (inner ℝ northPole (ω : EuclideanSpace ℝ (Fin 3))) : ℂ))
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [sphereHarmonicCoeff_eq_polarHarmonicCoeff hint ℓ j]
  have hpull : (fun τ φ ↦
      (Real.relu (inner ℝ northPole
        (SphericalHarmonic.colatSpherePoint τ φ : EuclideanSpace ℝ (Fin 3))) : ℂ)) =
      fun τ _ ↦ (Real.relu (Real.cos τ) : ℂ) := by
    ext τ φ; rw [inner_northPole_colatSpherePoint]
  rw [hpull, ← polarHarmonicCoeffReal_apply, polarHarmonicCoeffReal_relu_cos]

/-- Spherical harmonic coefficients of a shallow ReLU network whose neuron directions are all
aligned with `northPole`: $u_{\ell j} = (\sum_i a_i) c_\ell \delta_{j, 0}$. -/
theorem polarHarmonicCoeffReal_shallowReluPolar_northPole {m : ℕ} (a : Fin m → ℝ)
    (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeffReal (shallowReluPolar a (fun _ ↦ northPole)) ℓ j =
      if j = 0 then (((∑ i : Fin m, a i) * reluHarmonicCoeff ℓ : ℝ) : ℂ) else 0 := by
  have hnet : shallowReluPolar a (fun _ ↦ northPole) =
      fun τ φ ↦ (∑ i : Fin m, a i) * Real.relu (Real.cos τ) := by
    ext τ φ; exact shallowReluPolar_const_northPole a τ φ
  rw [hnet, polarHarmonicCoeffReal_const_mul, polarHarmonicCoeffReal_relu_cos]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj]

/-- Reduction of the zonal ReLU harmonic coefficient $c_\ell$ to the half-interval Legendre moment
$\sqrt{\pi (2\ell + 1)} \int_0^1 t P_\ell(t) \, dt$. -/
theorem reluHarmonicCoeff_eq_legendre_half_moment (ℓ : ℕ) :
    reluHarmonicCoeff ℓ =
      Real.sqrt (π * (2 * (ℓ : ℝ) + 1)) *
        ∫ t in (0 : ℝ)..1, t * (Polynomial.legendre ℓ).eval t := by
  rw [reluHarmonicCoeff_def,
    polarHarmonicCoeffReal_axisymmetric_zero_right (fun τ ↦ Real.relu (Real.cos τ)) ℓ,
    Complex.ofReal_re]
  have hpre : 2 * π * Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) =
      Real.sqrt (π * (2 * (ℓ : ℝ) + 1)) := by
    have hpi : 0 < π := Real.pi_pos
    have hℓ0 : 0 ≤ 2 * (ℓ : ℝ) + 1 := by positivity
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * π)]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp; ring
  rw [hpre]
  congr 1
  let f : ℝ → ℝ := fun τ ↦ Real.relu (Real.cos τ) * (Polynomial.legendre ℓ).eval (Real.cos τ) *
    Real.sin τ
  have hf_cont : Continuous f := by
    refine ((Real.continuous_relu.comp Real.continuous_cos).mul ?_).mul Real.continuous_sin
    exact (Polynomial.legendre ℓ).continuous.comp Real.continuous_cos
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable 0 (π / 2)) (hf_cont.intervalIntegrable (π / 2) π)]
  have hupper : ∫ τ in (π / 2)..π, f τ = 0 := by
    have hzero : Set.EqOn f (fun _ ↦ 0) (Set.uIcc (π / 2) π) := by
      intro τ hτ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hτ
      have hcos : Real.cos τ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hτ.1 (by linarith [hτ.2, Real.pi_pos])
      simp [f, Real.relu_of_nonpos hcos]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  rw [hupper, add_zero]
  have hlower : Set.EqOn f
      (fun τ ↦ (Real.cos τ * (Polynomial.legendre ℓ).eval (Real.cos τ)) * Real.sin τ)
      (Set.uIcc (0 : ℝ) (π / 2)) := by
    intro τ hτ
    rw [Set.uIcc_of_le (by positivity)] at hτ
    have hcos : 0 ≤ Real.cos τ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hτ.1], hτ.2⟩
    simp [f, Real.relu_of_nonneg hcos]
  rw [intervalIntegral.integral_congr hlower]
  let g : ℝ → ℝ := fun t ↦ t * (Polynomial.legendre ℓ).eval t
  have hg_cont : Continuous g := continuous_id.mul (Polynomial.legendre ℓ).continuous
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := π / 2)
    (f := Real.cos) (f' := fun τ ↦ -Real.sin τ) (g := g)
    (fun τ _ ↦ Real.hasDerivAt_cos τ) (Continuous.continuousOn (by fun_prop)) hg_cont
  have hsymm : (∫ t in (1 : ℝ)..0, g t) = -∫ t in (0 : ℝ)..1, g t := by
    rw [intervalIntegral.integral_symm]
  simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg] at hsub
  rw [Real.cos_zero, Real.cos_pi_div_two, hsymm] at hsub
  dsimp only [g] at hsub
  linarith

/-! ### 2. Exact Legendre Half-Moments and Closed-Form Modal Values -/

private lemma mul_integral_mul_legendre (ℓ : ℕ) :
    ((ℓ : ℝ) - 1) * ((ℓ : ℝ) + 2) * ∫ t in (0 : ℝ)..1, t * (Polynomial.legendre ℓ).eval t =
      -(Polynomial.legendre ℓ).eval 0 := by
  let P : Polynomial ℝ := Polynomial.legendre ℓ
  let Q : Polynomial ℝ :=
    (1 - Polynomial.X ^ 2) * (Polynomial.X * Polynomial.derivative P - P)
  have hQ_deriv : ∀ t : ℝ, (Polynomial.derivative Q).eval t =
      (2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) * (t * P.eval t) := by
    intro t
    have hode := congrArg (Polynomial.eval t) (Polynomial.legendre_ode ℓ)
    simp only [Q, P, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      Function.iterate_succ_apply', Function.iterate_zero_apply, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one] at hode ⊢
    linear_combination t * hode
  have hftc : ∫ t in (0 : ℝ)..1, (Polynomial.derivative Q).eval t = Q.eval 1 - Q.eval 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Q.hasDerivAt t)
      ((Polynomial.derivative Q).continuous.intervalIntegrable 0 1)
  have heval : (fun t : ℝ ↦ (Polynomial.derivative Q).eval t) =
      fun t : ℝ ↦ (2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) * (t * P.eval t) :=
    funext hQ_deriv
  rw [heval, intervalIntegral.integral_const_mul] at hftc
  have hQ1 : Q.eval 1 = 0 := by simp [Q]
  have hQ0 : Q.eval 0 = -P.eval 0 := by simp [Q]
  rw [hQ1, hQ0, zero_sub, neg_neg] at hftc
  linear_combination -hftc

private lemma integral_mul_legendre_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∫ t in (0 : ℝ)..1, t * (Polynomial.legendre ℓ).eval t =
      -(Polynomial.legendre ℓ).eval 0 / (((ℓ : ℝ) - 1) * ((ℓ : ℝ) + 2)) := by
  have hℓ_cast : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ1 : 0 < (ℓ : ℝ) - 1 := by linarith
  have hden : ((ℓ : ℝ) - 1) * ((ℓ : ℝ) + 2) ≠ 0 := by positivity
  rw [eq_div_iff hden, mul_comm]
  exact mul_integral_mul_legendre ℓ

private lemma succ_mul_centralBinom (k : ℕ) :
    (k + 1) * (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h1 : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose (k + 1) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ',
      ← Nat.choose_symm_half k]
    ring
  have h2 := Nat.add_one_mul_choose_eq (2 * k) k
  calc (k + 1) * (2 * k + 2).choose (k + 1)
      = 2 * ((2 * k + 1).choose (k + 1) * (k + 1)) := by rw [h1]; ring
    _ = 2 * ((2 * k + 1) * (2 * k).choose k) := by rw [← h2]
    _ = 2 * (2 * k + 1) * (2 * k).choose k := by ring

private lemma legendre_eval_zero_two_mul_add_one (k : ℕ) :
    (Polynomial.legendre (2 * k + 1)).eval 0 = 0 := by
  have h := Polynomial.legendre_eval_neg (2 * k + 1) 0
  have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [neg_zero, hp] at h
  linarith

private lemma legendre_eval_zero_two_mul (m : ℕ) :
    (Polynomial.legendre (2 * m)).eval 0 =
      (-1 : ℝ) ^ m * ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) := by
  induction m with
  | zero => simp [Polynomial.legendre_zero]
  | succ k ih =>
    have hrec := congrArg (Polynomial.eval 0) (Polynomial.legendre_three_term_recurrence (2 * k))
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, mul_zero] at hrec
    have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k]
    have hbin : (((k : ℝ) + 1) * ((2 * k + 2).choose (k + 1) : ℝ)) =
        2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
      exact_mod_cast succ_mul_centralBinom k
    have hpos : (2 : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    have heq : ((2 * k : ℕ) + 2 : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
    have heq1 : ((2 * k : ℕ) + 1 : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [heq, heq1, ih] at hrec
    have htarget : 2 * ((k : ℝ) + 1) *
        ((-1 : ℝ) ^ (k + 1) * ((2 * k + 2).choose (k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 2)) +
        (2 * (k : ℝ) + 1) * ((-1 : ℝ) ^ k * ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k)) = 0 := by
      have hpow2 : (2 : ℝ) ^ (2 * k + 2) = 4 * (2 : ℝ) ^ (2 * k) := by ring
      rw [hpow2, pow_succ]
      field_simp
      linear_combination -2 * (-1 : ℝ) ^ k * hbin
    exact mul_left_cancel₀ hpos (by linarith)

/-- Vanishing of the Legendre half-moment $\int_0^1 t P_{2k+3}(t) \, dt = 0$ for all odd degrees
$\ell = 2k + 3 \ge 3$. -/
theorem integral_mul_legendre_two_mul_add_three (k : ℕ) :
    ∫ t in (0 : ℝ)..1, t * (Polynomial.legendre (2 * k + 3)).eval t = 0 := by
  rw [integral_mul_legendre_of_two_le (by omega),
    show 2 * k + 3 = 2 * (k + 1) + 1 by omega, legendre_eval_zero_two_mul_add_one, neg_zero,
    zero_div]

/-- Vanishing of the zonal ReLU harmonic coefficient $c_{2k+3} = 0$ for every odd degree
$\ell = 2k + 3 \ge 3$. -/
theorem reluHarmonicCoeff_two_mul_add_three (k : ℕ) :
    reluHarmonicCoeff (2 * k + 3) = 0 := by
  rw [reluHarmonicCoeff_eq_legendre_half_moment, integral_mul_legendre_two_mul_add_three, mul_zero]

/-- Exact closed form of the Legendre half-moment $\int_0^1 t P_{2m}(t) \, dt$ for every positive
even degree $\ell = 2m$ ($m \ge 1$). -/
theorem integral_mul_legendre_two_mul {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in (0 : ℝ)..1, t * (Polynomial.legendre (2 * m)).eval t =
      (-1 : ℝ) ^ (m - 1) * ((2 * m - 2).choose (m - 1) : ℝ) /
        ((2 : ℝ) ^ (2 * m) * (m : ℝ) * ((m : ℝ) + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1 + k = k + 1 by omega, integral_mul_legendre_of_two_le (by omega),
    legendre_eval_zero_two_mul (k + 1)]
  simp only [Nat.add_sub_cancel, show 2 * (k + 1) = 2 * k + 2 by omega]
  have hbin : (((k : ℝ) + 1) * ((2 * k + 2).choose (k + 1) : ℝ)) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
    exact_mod_cast succ_mul_centralBinom k
  push_cast
  have hsub1 : (2 * (k : ℝ) + 2 - 1) = 2 * (k : ℝ) + 1 := by ring
  have hsub2 : (2 * (k : ℝ) + 2 + 2) = 2 * ((k : ℝ) + 2) := by ring
  have hsub3 : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
  rw [hsub1, hsub2, hsub3, pow_succ]
  have hden1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hden2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hden3 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hden4 : (2 : ℝ) ^ (2 * k + 2) ≠ 0 := by positivity
  field_simp
  linear_combination hbin

/-- Exact alternating central-binomial formula for the even-degree zonal ReLU harmonic coefficients
$c_{2m}$ ($m \ge 1$). -/
theorem reluHarmonicCoeff_two_mul {m : ℕ} (hm : 1 ≤ m) :
    reluHarmonicCoeff (2 * m) =
      Real.sqrt (π * (4 * (m : ℝ) + 1)) * (-1 : ℝ) ^ (m - 1) *
        ((2 * m - 2).choose (m - 1) : ℝ) /
          ((2 : ℝ) ^ (2 * m) * (m : ℝ) * ((m : ℝ) + 1)) := by
  rw [reluHarmonicCoeff_eq_legendre_half_moment (2 * m), integral_mul_legendre_two_mul hm]
  push_cast
  ring_nf

/-- Degree-$0$ zonal ReLU harmonic coefficient $c_0 = \sqrt{\pi} / 2$. -/
theorem reluHarmonicCoeff_zero : reluHarmonicCoeff 0 = Real.sqrt π / 2 := by
  have hint := mul_integral_mul_legendre 0
  simp only [Nat.cast_zero, Polynomial.legendre_zero, Polynomial.eval_one] at hint
  have hval : ∫ t in (0 : ℝ)..1, t * (Polynomial.legendre 0).eval t = 1 / 2 := by
    rw [Polynomial.legendre_zero]
    simp only [Polynomial.eval_one] at hint ⊢
    linarith
  rw [reluHarmonicCoeff_eq_legendre_half_moment 0, hval]
  simp [div_eq_mul_inv]

/-- Non-equality $c_0 \neq \pi / 2$ for the degree-$0$ zonal ReLU harmonic coefficient
$c_0 = \sqrt{\pi} / 2$. -/
theorem reluHarmonicCoeff_zero_ne_pi_div_two : reluHarmonicCoeff 0 ≠ π / 2 := by
  rw [reluHarmonicCoeff_zero]
  intro h
  have hsqrt : Real.sqrt π = π := by linarith
  have hsq : (Real.sqrt π) ^ 2 = π ^ 2 := congrArg (· ^ 2) hsqrt
  rw [Real.sq_sqrt Real.pi_pos.le] at hsq
  nlinarith [Real.two_le_pi]

/-- Degree-$1$ zonal ReLU harmonic coefficient $c_1 = \sqrt{3\pi} / 3$. -/
theorem reluHarmonicCoeff_one : reluHarmonicCoeff 1 = Real.sqrt (3 * π) / 3 := by
  rw [reluHarmonicCoeff_eq_legendre_half_moment 1, Polynomial.legendre_one]
  have hint : ∫ t in (0 : ℝ)..1, t * (Polynomial.X : Polynomial ℝ).eval t = 1 / 3 := by
    have hsq : (fun t : ℝ ↦ t * (Polynomial.X : Polynomial ℝ).eval t) = fun t : ℝ ↦ t ^ 2 := by
      ext t; simp [sq]
    rw [hsq, integral_pow]
    norm_num
  rw [hint]
  have harg : π * (2 * ((1 : ℕ) : ℝ) + 1) = 3 * π := by push_cast; ring
  rw [harg]
  ring

/-- Degree-$2$ zonal ReLU harmonic coefficient $c_2 = \sqrt{5\pi} / 8$. -/
theorem reluHarmonicCoeff_two : reluHarmonicCoeff 2 = Real.sqrt (5 * π) / 8 := by
  have h := reluHarmonicCoeff_two_mul (m := 1) (by omega)
  have hch : ((2 * 1 - 2).choose (1 - 1) : ℝ) = 1 := by norm_num
  rw [h, hch]
  have harg : π * (4 * ((1 : ℕ) : ℝ) + 1) = 5 * π := by push_cast; ring
  rw [harg]
  push_cast; ring

/-- Degree-$3$ zonal ReLU harmonic coefficient $c_3 = 0$. -/
theorem reluHarmonicCoeff_three : reluHarmonicCoeff 3 = 0 := by
  simpa using reluHarmonicCoeff_two_mul_add_three 0

/-- Degree-$4$ zonal ReLU harmonic coefficient $c_4 = -\sqrt{\pi} / 16$. -/
theorem reluHarmonicCoeff_four : reluHarmonicCoeff 4 = -Real.sqrt π / 16 := by
  have h := reluHarmonicCoeff_two_mul (m := 2) (by omega)
  have hch : ((2 * 2 - 2).choose (2 - 1) : ℝ) = 2 := by norm_num
  rw [show (4 : ℕ) = 2 * 2 by rfl, h, hch]
  have hsqrt : Real.sqrt (π * (4 * ((2 : ℕ) : ℝ) + 1)) = 3 * Real.sqrt π := by
    rw [show π * (4 * ((2 : ℕ) : ℝ) + 1) = (3 : ℝ) ^ 2 * π by push_cast; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  push_cast; ring

end Papers.arxiv_2508_17323
