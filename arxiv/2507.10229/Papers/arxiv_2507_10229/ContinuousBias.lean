module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Quantized Orbital Angular
   Momentum from Discrete Chaotic Phase Surfaces", arXiv:2507.10229 (v1),
   https://arxiv.org/abs/2507.10229. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10229.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Continuous Bias Models and Azimuthal Overlap Kernel

This module formalizes Section 7 (`Comparison with Continuous Bias Models`) of `arXiv:2507.10229v1`
(`CT_11.tex`), analyzing phase surfaces
$\phi(r, \theta) = \alpha \theta + \delta(r, \theta)$ in which the azimuthal slope $\alpha$ is a
real-valued random variable rather than being restricted to integer values.

## Main declarations

- `Papers.arxiv_2507_10229.continuousBiasPhase`: phase surface
  $\phi(\omega, r, \theta) = \alpha(\omega)\theta + \delta(\omega, r, \theta)$.
- `Papers.arxiv_2507_10229.continuousBiasKernel`: exact azimuthal overlap kernel
  $K_\ell(a) = \frac{1}{2\pi}\int_0^{2\pi} e^{i(a - \ell)\theta}\, d\theta$.
- `Papers.arxiv_2507_10229.continuousBiasKernel_eq_one_of_eq`,
  `Papers.arxiv_2507_10229.continuousBiasKernel_eq_div_of_ne`,
  `Papers.arxiv_2507_10229.continuousBiasKernel_eq_zero_of_int_ne`, and
  `Papers.arxiv_2507_10229.continuousBiasKernel_ne_zero_of_not_int`: exact closed-form
  evaluation showing $K_\ell(\ell) = 1$, $K_\ell(k) = 0$ for integers $k \ne \ell$, and
  $K_\ell(a) \ne 0$ for every non-integer $a \notin \mathbb{Z}$.
- `Papers.arxiv_2507_10229.ensembleOamAmplitude_continuousBias`: exact factorization
  $\langle a_\ell(r) \rangle = E_0 e^{-v/2} \mathbb{E}[K_\ell(\alpha)]$ for independent Gaussian
  phase noise $\delta(r, \theta) \sim \mathcal{N}(0, v)$.
- `Papers.arxiv_2507_10229.continuousBias_gaussian_suppression`,
  `Papers.arxiv_2507_10229.continuousBias_gaussian_suppression_bound`, and
  `Papers.arxiv_2507_10229.continuousBias_gaussian_suppression_tendsto_zero`: high-temperature
  Gaussian suppression bound, explicit $O(v_\alpha^{-1/2})$ decay bound, and $v_\alpha \to \infty$
  limit when $\alpha \sim \mathcal{N}(\mu_\alpha, v_\alpha)$.
- `Papers.arxiv_2507_10229.ensembleOamAmplitude_continuousBias_gaussian_centered` and
  `Papers.arxiv_2507_10229.continuousBias_gaussian_centered_ne_zero`: exact amplitude identity
  and strict non-vanishing for centered Gaussian bias $\alpha \sim \mathcal{N}(\ell, v_\alpha)$.
- `Papers.arxiv_2507_10229.uniformUnitMeasure`,
  `Papers.arxiv_2507_10229.continuousBias_uniformUnit_im_pos`, and
  `Papers.arxiv_2507_10229.continuousBias_uniformUnit_ne_zero`: atomless continuous uniform
  distribution on $(0, 1]$ giving $\langle a_0(0) \rangle \ne 0$, refuting the claim in Eq. (20)
  that continuous bias distributions always yield $\langle a_\ell(r) \rangle = 0$.

## Source correspondence

Formalizes Section 7 (`Comparison with Continuous Bias Models`, lines 369--394) of
`arXiv:2507.10229v1` (`CT_11.tex`).

In Section 7.1, Eq. (20) (`CT_11.tex:379--381`) and its conclusion (`CT_11.tex:384`), the paper
replaces the azimuthal overlap integral
$\frac{1}{2\pi}\int_0^{2\pi} e^{i(\alpha - \ell)\theta}\, d\theta$ for continuous
$\alpha \in \mathbb{R}$ by a Kronecker delta $\delta_{\alpha,\ell}$ and concludes that
$\langle a_\ell(r) \rangle = 0$ for every continuous distribution of $\alpha$. Because
$K_\ell(a) \ne 0$ for all $a \notin \mathbb{Z}$, a continuous atomless distribution such as the
uniform distribution on $(0, 1]$ produces $\mathrm{Im}\langle a_0(0) \rangle > 0$ and
hence $\langle a_0(0) \rangle \ne 0$, and a centered Gaussian bias
$\alpha \sim \mathcal{N}(\ell, v_\alpha)$ also yields $\langle a_\ell(r) \rangle \ne 0$.
-/

public section

open MeasureTheory Set

open scoped NNReal Real

namespace Papers.arxiv_2507_10229

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma two_pi_complex_ne_zero : (2 * Real.pi : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero two_pi_complex_ne_zero Complex.I_ne_zero

/-- Continuous-bias optical phase surface
$\phi(\omega, r, \theta) = \alpha(\omega)\theta + \delta(\omega, r, \theta)$ where $\alpha$ is a
real-valued random slope and $\delta$ is a random phase fluctuation. -/
@[expose] def continuousBiasPhase {Ω : Type*} (α : Ω → ℝ) (δ : Ω → ℝ → ℝ → ℝ)
    (ω : Ω) (r θ : ℝ) : ℝ :=
  α ω * θ + δ ω r θ

/-- Defining equation for `continuousBiasPhase`. -/
lemma continuousBiasPhase_def {Ω : Type*} (α : Ω → ℝ) (δ : Ω → ℝ → ℝ → ℝ)
    (ω : Ω) (r θ : ℝ) :
    continuousBiasPhase α δ ω r θ = α ω * θ + δ ω r θ :=
  rfl

/-- Exact azimuthal overlap kernel
$K_\ell(a) = \frac{1}{2\pi}\int_0^{2\pi} e^{i(a - \ell)\theta}\, d\theta$ between a continuous
azimuthal phase slope $a \in \mathbb{R}$ and OAM mode $\ell \in \mathbb{Z}$. -/
@[expose] noncomputable def continuousBiasKernel (l : ℤ) (a : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * ((a : ℂ) - (l : ℂ)) * (θ : ℂ))

/-- Defining equation for `continuousBiasKernel`. -/
lemma continuousBiasKernel_def (l : ℤ) (a : ℝ) :
    continuousBiasKernel l a =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * ((a : ℂ) - (l : ℂ)) * (θ : ℂ)) :=
  rfl

/-- When $a = \ell$, the azimuthal overlap kernel evaluates to $1$. -/
theorem continuousBiasKernel_eq_one_of_eq (l : ℤ) {a : ℝ} (ha : a = (l : ℝ)) :
    continuousBiasKernel l a = 1 := by
  subst ha
  rw [continuousBiasKernel_def]
  simp only [Complex.ofReal_intCast, sub_self, mul_zero, zero_mul, Complex.exp_zero,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_one]
  exact one_div_mul_cancel two_pi_complex_ne_zero

/-- Exact closed form of `continuousBiasKernel l a` for $a \ne \ell$:
$$K_\ell(a) = \frac{e^{i(a - \ell)2\pi} - 1}{2\pi i (a - \ell)}.$$ -/
theorem continuousBiasKernel_eq_div_of_ne (l : ℤ) {a : ℝ} (ha : a ≠ (l : ℝ)) :
    continuousBiasKernel l a =
      (Complex.exp (Complex.I * ((a : ℂ) - (l : ℂ)) * (2 * Real.pi : ℂ)) - 1) /
        (2 * Real.pi * Complex.I * ((a : ℂ) - (l : ℂ))) := by
  have hdiff : (a : ℂ) - (l : ℂ) ≠ 0 := by
    intro h
    apply ha
    exact Complex.ofReal_injective (sub_eq_zero.mp h)
  have hc : Complex.I * ((a : ℂ) - (l : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero hdiff
  rw [continuousBiasKernel_def]
  have hint :
      (∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * ((a : ℂ) - (l : ℂ)) * (θ : ℂ))) =
        (Complex.exp (Complex.I * ((a : ℂ) - (l : ℂ)) * (2 * Real.pi : ℂ)) - 1) /
          (Complex.I * ((a : ℂ) - (l : ℂ))) := by
    have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi) hc
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero] at h
    convert h using 2
  rw [hint]
  have hpi := two_pi_complex_ne_zero
  field_simp [hpi, hc]

/-- For distinct integers $k \ne \ell$, the azimuthal overlap kernel vanishes: $K_\ell(k) = 0$. -/
theorem continuousBiasKernel_eq_zero_of_int_ne (l : ℤ) {k : ℤ} (hk : k ≠ l) :
    continuousBiasKernel l (k : ℝ) = 0 := by
  have hne : (k : ℝ) ≠ (l : ℝ) := by exact_mod_cast hk
  rw [continuousBiasKernel_eq_div_of_ne l hne]
  have hexp :
      Complex.exp (Complex.I * (((k : ℝ) : ℂ) - (l : ℂ)) * (2 * Real.pi : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨k - l, ?_⟩
    push_cast
    ring
  rw [hexp, sub_self, zero_div]

/-- For every non-integer real slope $a \notin \mathbb{Z}$, the azimuthal overlap kernel is
strictly non-zero: $K_\ell(a) \ne 0$. This explains why non-integer continuous slopes do not
cancel under azimuthal integration. -/
theorem continuousBiasKernel_ne_zero_of_not_int (l : ℤ) {a : ℝ} (ha : ∀ k : ℤ, a ≠ (k : ℝ)) :
    continuousBiasKernel l a ≠ 0 := by
  rw [continuousBiasKernel_eq_div_of_ne l (ha l)]
  rw [Ne, div_eq_zero_iff]
  rintro (hnum | hden)
  · have hexp :
        Complex.exp (Complex.I * ((a : ℂ) - (l : ℂ)) * (2 * Real.pi : ℂ)) = 1 :=
      sub_eq_zero.mp hnum
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    have hmul :
        (2 * Real.pi * Complex.I) * ((a : ℂ) - (l : ℂ)) =
          (2 * Real.pi * Complex.I) * (n : ℂ) := by
      calc
        (2 * Real.pi * Complex.I) * ((a : ℂ) - (l : ℂ))
          = Complex.I * ((a : ℂ) - (l : ℂ)) * (2 * Real.pi : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
    have hsub : (a : ℂ) - (l : ℂ) = (n : ℂ) := mul_left_cancel₀ two_pi_I_ne_zero hmul
    have ha_int : a = ((n + l : ℤ) : ℝ) := by
      apply Complex.ofReal_injective
      push_cast
      exact sub_eq_iff_eq_add.mp hsub
    exact ha (n + l) ha_int
  · have hdiff : (a : ℂ) - (l : ℂ) = 0 := by
      have hden' : (2 * Real.pi * Complex.I) * ((a : ℂ) - (l : ℂ)) = 0 := by
        simpa [mul_assoc] using hden
      exact (mul_eq_zero.mp hden').resolve_left two_pi_I_ne_zero
    exact ha l (Complex.ofReal_injective (sub_eq_zero.mp hdiff))

private lemma continuous_continuousBiasKernel (l : ℤ) :
    Continuous (continuousBiasKernel l) := by
  unfold continuousBiasKernel
  have hcont : Continuous
      (Function.uncurry fun (a θ : ℝ) ↦
        Complex.exp (Complex.I * ((a : ℂ) - (l : ℂ)) * (θ : ℂ))) := by
    unfold Function.uncurry
    fun_prop
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 (2 * Real.pi))

private lemma integral_cexp_I_mul_gaussianReal (v : ℝ≥0) :
    (∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) ∂(ProbabilityTheory.gaussianReal 0 v)) =
      Complex.exp (-(v : ℂ) / 2) := by
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := v) (1 : ℝ)
  rw [MeasureTheory.charFun_eq_integral_probChar] at hcf
  have hlint :
      (∫ x : ℝ, (Real.probChar (inner ℝ x (1 : ℝ)) : ℂ)
        ∂(ProbabilityTheory.gaussianReal 0 v)) =
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) ∂(ProbabilityTheory.gaussianReal 0 v) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Real.probChar_apply, RCLike.inner_apply, conj_trivial]
    congr 1
    ring
  rw [hlint] at hcf
  convert hcf using 2
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, one_pow, mul_one,
    zero_sub]
  ring

/-- Exact ensemble-averaged OAM amplitude for a continuous-bias phase surface
$\phi(\omega, r, \theta) = \alpha(\omega)\theta + \delta(\omega, r, \theta)$ when $\alpha$ is
independent of $\delta(\cdot, r, \theta)$ and each $\delta(\cdot, r, \theta)$ has centered
Gaussian law $\mathcal{N}(0, v)$:
$$\langle a_\ell(r) \rangle = E_0 e^{-v/2} \int_\Omega K_\ell(\alpha(\omega))\, dP(\omega).$$ -/
theorem ensembleOamAmplitude_continuousBias {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    (α : Ω → ℝ) (δ : Ω → ℝ → ℝ → ℝ) (v : ℝ≥0) (l : ℤ) (r : ℝ)
    (hα : Measurable α)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = ProbabilityTheory.gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, ProbabilityTheory.IndepFun α (fun ω ↦ δ ω r θ) P) :
    ensembleOamAmplitude P E₀ (continuousBiasPhase α δ) l r =
      E₀ * Complex.exp (-(v : ℂ) / 2) * ∫ ω, continuousBiasKernel l (α ω) ∂P := by
  have hphase : ∀ θ : ℝ,
      ensemblePhaseFactor P (continuousBiasPhase α δ) r θ =
        (∫ ω, Complex.exp (Complex.I * (α ω : ℂ) * (θ : ℂ)) ∂P) *
          Complex.exp (-(v : ℂ) / 2) := by
    intro θ
    rw [ensemblePhaseFactor_def]
    have hsplit :
        (∫ ω, Complex.exp (Complex.I * (continuousBiasPhase α δ ω r θ : ℂ)) ∂P) =
          ∫ ω, Complex.exp (Complex.I * (α ω : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (δ ω r θ : ℂ)) ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [continuousBiasPhase_def, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hsplit]
    let f : ℝ → ℂ := fun a ↦ Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ))
    let g : ℝ → ℂ := fun d ↦ Complex.exp (Complex.I * (d : ℂ))
    have hf_meas : AEStronglyMeasurable f (P.map α) := by fun_prop
    have hg_meas : AEStronglyMeasurable g (P.map (fun ω ↦ δ ω r θ)) := by fun_prop
    have hprod := (hindep θ).integral_fun_comp_mul_comp
      hα.aemeasurable (hδ_meas θ).aemeasurable hf_meas hg_meas
    change ∫ ω, f (α ω) * g (δ ω r θ) ∂P = _
    rw [hprod]
    congr 1
    have hmap :
        (∫ ω, g (δ ω r θ) ∂P) = ∫ x : ℝ, g x ∂(P.map (fun ω ↦ δ ω r θ)) := by
      refine (integral_map (hδ_meas θ).aemeasurable ?_).symm
      fun_prop
    rw [hmap, hδ_law θ]
    exact integral_cexp_I_mul_gaussianReal v
  rw [ensembleOamAmplitude_def]
  have hint_θ :
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        ensemblePhaseFactor P (continuousBiasPhase α δ) r θ *
          Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ))) =
      Complex.exp (-(v : ℂ) / 2) *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (∫ ω, Complex.exp (Complex.I * (α ω : ℂ) * (θ : ℂ)) ∂P) *
            Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hphase θ]
    ring
  rw [hint_θ]
  have hfubini :
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        (∫ ω, Complex.exp (Complex.I * (α ω : ℂ) * (θ : ℂ)) ∂P) *
          Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ))) =
      ∫ ω,
        (∫ θ in (0 : ℝ)..2 * Real.pi,
          Complex.exp (Complex.I * ((α ω : ℂ) - (l : ℂ)) * (θ : ℂ))) ∂P := by
    rw [intervalIntegral.integral_of_le two_pi_pos.le]
    simp_rw [intervalIntegral.integral_of_le two_pi_pos.le, ← integral_mul_const]
    let H : Ω × ℝ → ℂ := fun p ↦
      Complex.exp (Complex.I * (α p.1 : ℂ) * (p.2 : ℂ)) *
        Complex.exp (-Complex.I * (l : ℂ) * (p.2 : ℂ))
    have hH_meas : StronglyMeasurable H := by
      have hm : Measurable H := by
        unfold H
        fun_prop
      exact hm.stronglyMeasurable
    have hH_int : Integrable H (P.prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
      refine Integrable.of_bound hH_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
      dsimp only [H]
      rw [norm_mul,
        show Complex.I * (α p.1 : ℂ) * (p.2 : ℂ) = Complex.I * ((α p.1 * p.2 : ℝ) : ℂ) by
          push_cast; ring,
        Complex.norm_exp_I_mul_ofReal,
        show -Complex.I * (l : ℂ) * (p.2 : ℂ) = Complex.I * ((-(l : ℝ) * p.2 : ℝ) : ℂ) by
          push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    rw [← integral_integral_swap hH_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hfubini]
  simp_rw [continuousBiasKernel_def, integral_const_mul]
  ring

private lemma integral_continuousBiasKernel_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (α : Ω → ℝ) (l : ℤ) (hα_meas : Measurable α) :
    (∫ ω, continuousBiasKernel l (α ω) ∂P) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (∫ ω, Complex.exp (Complex.I * (α ω : ℂ) * (θ : ℂ)) ∂P) *
            Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ)) := by
  simp_rw [continuousBiasKernel_def, integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_of_le two_pi_pos.le]
  simp_rw [intervalIntegral.integral_of_le two_pi_pos.le, ← integral_mul_const]
  let H : Ω × ℝ → ℂ := fun p ↦
    Complex.exp (Complex.I * (α p.1 : ℂ) * (p.2 : ℂ)) *
      Complex.exp (-Complex.I * (l : ℂ) * (p.2 : ℂ))
  have hH_meas : StronglyMeasurable H := by
    have hm : Measurable H := by
      unfold H
      fun_prop
    exact hm.stronglyMeasurable
  have hH_int : Integrable H (P.prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
    refine Integrable.of_bound hH_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    dsimp only [H]
    rw [norm_mul,
      show Complex.I * (α p.1 : ℂ) * (p.2 : ℂ) = Complex.I * ((α p.1 * p.2 : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_exp_I_mul_ofReal,
      show -Complex.I * (l : ℂ) * (p.2 : ℂ) = Complex.I * ((-(l : ℝ) * p.2 : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hrewrite :
      (∫ ω : Ω, (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        Complex.exp (Complex.I * ((α ω : ℂ) - (l : ℂ)) * (θ : ℂ))) ∂P) =
      ∫ ω : Ω, (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), H (ω, θ)) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω : Ω ↦ ?_)
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    dsimp only [H]
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hrewrite, integral_integral_swap hH_int]

private lemma integral_cexp_I_mul_gaussianReal_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : Ω → ℝ) (μ_α : ℝ) (v_α : ℝ≥0)
    (hα_meas : Measurable α) (hα_law : P.map α = ProbabilityTheory.gaussianReal μ_α v_α)
    (θ : ℝ) :
    (∫ ω, Complex.exp (Complex.I * (α ω : ℂ) * (θ : ℂ)) ∂P) =
      Complex.exp ((θ : ℂ) * (μ_α : ℂ) * Complex.I - (v_α : ℂ) * (θ : ℂ) ^ 2 / 2) := by
  have hmap :
      (∫ ω, Complex.exp (Complex.I * (α ω : ℂ) * (θ : ℂ)) ∂P) =
        ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (θ : ℂ)) ∂(P.map α) := by
    refine (integral_map hα_meas.aemeasurable
      (by fun_prop : AEStronglyMeasurable
        (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (θ : ℂ))) (P.map α))).symm
  rw [hmap, hα_law]
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := μ_α) (v := v_α) θ
  rw [MeasureTheory.charFun_eq_integral_probChar] at hcf
  have hlint :
      (∫ x : ℝ, (Real.probChar (inner ℝ x θ) : ℂ)
        ∂(ProbabilityTheory.gaussianReal μ_α v_α)) =
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (θ : ℂ))
        ∂(ProbabilityTheory.gaussianReal μ_α v_α) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Real.probChar_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
    congr 1
    ring
  rw [hlint] at hcf
  exact hcf

/-- High-temperature / wide-Gaussian continuous-bias suppression bound: when
$\alpha \sim \mathcal{N}(\mu_\alpha, v_\alpha)$,
$$\|\langle a_\ell(r) \rangle\| \le \|E_0\| e^{-v/2} \cdot \frac{1}{2\pi} \int_0^{2\pi}
e^{-v_\alpha \theta^2 / 2}\, d\theta.$$ -/
theorem continuousBias_gaussian_suppression {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    (α : Ω → ℝ) (δ : Ω → ℝ → ℝ → ℝ) (v : ℝ≥0) (μ_α : ℝ) (v_α : ℝ≥0) (l : ℤ) (r : ℝ)
    (hα_meas : Measurable α)
    (hα_law : P.map α = ProbabilityTheory.gaussianReal μ_α v_α)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = ProbabilityTheory.gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, ProbabilityTheory.IndepFun α (fun ω ↦ δ ω r θ) P) :
    ‖ensembleOamAmplitude P E₀ (continuousBiasPhase α δ) l r‖ ≤
      ‖E₀‖ * Real.exp (-(v : ℝ) / 2) *
        ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-(v_α : ℝ) * θ ^ 2 / 2)) := by
  rw [ensembleOamAmplitude_continuousBias P E₀ α δ v l r hα_meas hδ_meas hδ_law hindep]
  rw [norm_mul, norm_mul]
  have hnorm_v : ‖Complex.exp (-(v : ℂ) / 2)‖ = Real.exp (-(v : ℝ) / 2) := by
    rw [Complex.norm_exp]
    simp [neg_div]
  rw [hnorm_v]
  have hchar_norm : ∀ θ : ℝ,
      ‖(∫ ω, Complex.exp (Complex.I * (α ω : ℂ) * (θ : ℂ)) ∂P) *
        Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ))‖ =
      Real.exp (-(v_α : ℝ) * θ ^ 2 / 2) := by
    intro θ
    rw [norm_mul,
      show -Complex.I * (l : ℂ) * (θ : ℂ) = Complex.I * ((-(l : ℝ) * θ : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one,
      integral_cexp_I_mul_gaussianReal_eq P α μ_α v_α hα_meas hα_law θ, Complex.norm_exp]
    congr 1
    have h1 : ((θ : ℂ) * (μ_α : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    have h2 : ((v_α : ℂ) * (θ : ℂ) ^ 2 / 2).re = (v_α : ℝ) * θ ^ 2 / 2 := by
      norm_cast
    rw [Complex.sub_re, h1, h2]
    ring
  have hint_le :
      ‖∫ ω, continuousBiasKernel l (α ω) ∂P‖ ≤
        (1 / (2 * Real.pi)) *
          ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-(v_α : ℝ) * θ ^ 2 / 2) := by
    rw [integral_continuousBiasKernel_eq P α l hα_meas, norm_mul]
    have hpi : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, one_div]
    rw [hpi]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          (∫ ω, Complex.exp (Complex.I * (α ω : ℂ) * (θ : ℂ)) ∂P) *
            Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ))‖
        ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
            ‖(∫ ω, Complex.exp (Complex.I * (α ω : ℂ) * (θ : ℂ)) ∂P) *
              Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm two_pi_pos.le
      _ = ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-(v_α : ℝ) * θ ^ 2 / 2) :=
          intervalIntegral.integral_congr fun θ _ ↦ hchar_norm θ
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

private lemma gaussian_intervalIntegral_le {c : ℝ} (hc : 0 < c) :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-c * θ ^ 2 / 2) ≤
      1 / (2 * Real.sqrt (2 * Real.pi * c)) := by
  have hcongr :
      (∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-c * θ ^ 2 / 2)) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-(c / 2) * θ ^ 2) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    congr 1
    ring
  have hint_ioi :
      (∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-(c / 2) * θ ^ 2)) ≤
        ∫ θ in Ioi (0 : ℝ), Real.exp (-(c / 2) * θ ^ 2) := by
    rw [intervalIntegral.integral_of_le two_pi_pos.le]
    refine setIntegral_mono_set
      (integrable_exp_neg_mul_sq (by positivity : 0 < c / 2)).integrableOn
      (Filter.Eventually.of_forall fun θ ↦ Real.exp_nonneg _)
      (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  rw [hcongr]
  calc
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-(c / 2) * θ ^ 2)
      ≤ (1 / (2 * Real.pi)) * ∫ θ in Ioi (0 : ℝ), Real.exp (-(c / 2) * θ ^ 2) :=
          mul_le_mul_of_nonneg_left hint_ioi (by positivity)
    _ = (1 / (2 * Real.pi)) * (Real.sqrt (Real.pi / (c / 2)) / 2) := by
          rw [integral_gaussian_Ioi (c / 2)]
    _ = 1 / (2 * Real.sqrt (2 * Real.pi * c)) := by
          have hsπ : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pi_pos
          have hsc : Real.sqrt c ≠ 0 := Real.sqrt_ne_zero'.mpr hc
          have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt two_pi_pos.le
          have hdiv : Real.pi / (c / 2) = (2 * Real.pi) / c := by ring
          rw [hdiv, Real.sqrt_div two_pi_pos.le c, Real.sqrt_mul two_pi_pos.le c]
          nth_rw 1 [← hsq]
          field_simp [hsπ, hsc]

/-- Explicit $O(v_\alpha^{-1/2})$ wide-Gaussian continuous-bias suppression bound: when
$\alpha \sim \mathcal{N}(\mu_\alpha, v_\alpha)$ with $v_\alpha > 0$,
$$\|\langle a_\ell(r) \rangle\| \le \frac{\|E_0\| e^{-v/2}}{2\sqrt{2\pi v_\alpha}}.$$ -/
theorem continuousBias_gaussian_suppression_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    (α : Ω → ℝ) (δ : Ω → ℝ → ℝ → ℝ) (v : ℝ≥0) (μ_α : ℝ) (v_α : ℝ≥0) (l : ℤ) (r : ℝ)
    (hv_α : 0 < (v_α : ℝ))
    (hα_meas : Measurable α)
    (hα_law : P.map α = ProbabilityTheory.gaussianReal μ_α v_α)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = ProbabilityTheory.gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, ProbabilityTheory.IndepFun α (fun ω ↦ δ ω r θ) P) :
    ‖ensembleOamAmplitude P E₀ (continuousBiasPhase α δ) l r‖ ≤
      ‖E₀‖ * Real.exp (-(v : ℝ) / 2) / (2 * Real.sqrt (2 * Real.pi * (v_α : ℝ))) := by
  calc
    ‖ensembleOamAmplitude P E₀ (continuousBiasPhase α δ) l r‖
      ≤ ‖E₀‖ * Real.exp (-(v : ℝ) / 2) *
          ((1 / (2 * Real.pi)) *
            ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-(v_α : ℝ) * θ ^ 2 / 2)) :=
          continuousBias_gaussian_suppression P E₀ α δ v μ_α v_α l r
            hα_meas hα_law hδ_meas hδ_law hindep
    _ ≤ ‖E₀‖ * Real.exp (-(v : ℝ) / 2) * (1 / (2 * Real.sqrt (2 * Real.pi * (v_α : ℝ)))) :=
          mul_le_mul_of_nonneg_left (gaussian_intervalIntegral_le hv_α) (by positivity)
    _ = ‖E₀‖ * Real.exp (-(v : ℝ) / 2) / (2 * Real.sqrt (2 * Real.pi * (v_α : ℝ))) :=
          mul_one_div _ _

/-- Asymptotic vanishing of the wide-Gaussian continuous-bias suppression factor as
$v_\alpha \to \infty$:
$$\lim_{v_\alpha \to \infty} \frac{1}{2\pi} \int_0^{2\pi} e^{-v_\alpha \theta^2 / 2}\, d\theta
= 0.$$ -/
theorem continuousBias_gaussian_suppression_tendsto_zero :
    Filter.Tendsto
      (fun v_α : ℝ ↦ (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-v_α * θ ^ 2 / 2))
      Filter.atTop (nhds 0) := by
  have hlow : ∀ v_α : ℝ,
      0 ≤ (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-v_α * θ ^ 2 / 2) := by
    intro v_α
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg two_pi_pos.le fun θ _ ↦ Real.exp_nonneg _
  have hupp : ∀ᶠ v_α : ℝ in Filter.atTop,
      (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-v_α * θ ^ 2 / 2) ≤
      1 / (2 * Real.sqrt (2 * Real.pi * v_α)) :=
    (Filter.eventually_gt_atTop (0 : ℝ)).mono fun _ hv ↦ gaussian_intervalIntegral_le hv
  have htend :
      Filter.Tendsto (fun v_α : ℝ ↦ 1 / (2 * Real.sqrt (2 * Real.pi * v_α)))
        Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun v_α : ℝ ↦ 2 * Real.pi * v_α) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop two_pi_pos Filter.tendsto_id
    have h2 : Filter.Tendsto (fun v_α : ℝ ↦ 2 * Real.sqrt (2 * Real.pi * v_α))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop two_pos (Real.tendsto_sqrt_atTop.comp h1)
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htend (Filter.Eventually.of_forall hlow) hupp

/-- Exact ensemble-averaged OAM amplitude for centered Gaussian continuous bias
$\alpha \sim \mathcal{N}(\ell, v_\alpha)$:
$$\langle a_\ell(r) \rangle = E_0 e^{-v/2} \cdot \frac{1}{2\pi} \int_0^{2\pi}
e^{-v_\alpha \theta^2 / 2}\, d\theta.$$ -/
theorem ensembleOamAmplitude_continuousBias_gaussian_centered {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    (α : Ω → ℝ) (δ : Ω → ℝ → ℝ → ℝ) (v : ℝ≥0) (v_α : ℝ≥0) (l : ℤ) (r : ℝ)
    (hα_meas : Measurable α)
    (hα_law : P.map α = ProbabilityTheory.gaussianReal (l : ℝ) v_α)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = ProbabilityTheory.gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, ProbabilityTheory.IndepFun α (fun ω ↦ δ ω r θ) P) :
    ensembleOamAmplitude P E₀ (continuousBiasPhase α δ) l r =
      E₀ * Complex.exp (-(v : ℂ) / 2) *
        (((1 / (2 * Real.pi)) *
          ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-(v_α : ℝ) * θ ^ 2 / 2) : ℝ) : ℂ) := by
  rw [ensembleOamAmplitude_continuousBias P E₀ α δ v l r hα_meas hδ_meas hδ_law hindep,
    integral_continuousBiasKernel_eq P α l hα_meas]
  have hchar_eq : ∀ θ : ℝ,
      (∫ ω, Complex.exp (Complex.I * (α ω : ℂ) * (θ : ℂ)) ∂P) *
        Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ)) =
      ((Real.exp (-(v_α : ℝ) * θ ^ 2 / 2) : ℝ) : ℂ) := by
    intro θ
    rw [integral_cexp_I_mul_gaussianReal_eq P α (l : ℝ) v_α hα_meas hα_law θ,
      ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hint_eq :
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        (∫ ω, Complex.exp (Complex.I * (α ω : ℂ) * (θ : ℂ)) ∂P) *
          Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ))) =
      ((∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-(v_α : ℝ) * θ ^ 2 / 2) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr fun θ _ ↦ hchar_eq θ]
    exact intervalIntegral.integral_ofReal
  rw [hint_eq]
  push_cast
  ring

/-- Non-vanishing of the ensemble-averaged OAM amplitude $\langle a_\ell(r) \rangle \ne 0$ for
centered Gaussian continuous bias $\alpha \sim \mathcal{N}(\ell, v_\alpha)$ whenever $E_0 \ne 0$,
refuting the claim in Eq. (20) (`CT_11.tex:379--381`, `CT_11.tex:384`) that continuous bias
distributions always yield $\langle a_\ell(r) \rangle = 0$. -/
theorem continuousBias_gaussian_centered_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    (α : Ω → ℝ) (δ : Ω → ℝ → ℝ → ℝ) (v : ℝ≥0) (v_α : ℝ≥0) (l : ℤ) (r : ℝ)
    (hE₀ : E₀ ≠ 0)
    (hα_meas : Measurable α)
    (hα_law : P.map α = ProbabilityTheory.gaussianReal (l : ℝ) v_α)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = ProbabilityTheory.gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, ProbabilityTheory.IndepFun α (fun ω ↦ δ ω r θ) P) :
    ensembleOamAmplitude P E₀ (continuousBiasPhase α δ) l r ≠ 0 := by
  rw [ensembleOamAmplitude_continuousBias_gaussian_centered
    P E₀ α δ v v_α l r hα_meas hα_law hδ_meas hδ_law hindep]
  refine mul_ne_zero (mul_ne_zero hE₀ (Complex.exp_ne_zero _)) ?_
  rw [Complex.ofReal_ne_zero]
  refine ne_of_gt (mul_pos (by positivity) ?_)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    (fun θ _ ↦ Real.exp_pos _) two_pi_pos

/-- Standard continuous uniform probability measure on $(0, 1] \subset \mathbb{R}$. -/
@[expose] noncomputable def uniformUnitMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- Defining equation for `uniformUnitMeasure`. -/
lemma uniformUnitMeasure_def :
    uniformUnitMeasure = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
  rfl

scoped instance instIsProbabilityMeasureUniformUnitMeasure :
    IsProbabilityMeasure uniformUnitMeasure :=
  ⟨by simp [uniformUnitMeasure]⟩

scoped instance instNullSingletonClassUniformUnitMeasure :
    NullSingletonClass uniformUnitMeasure :=
  ⟨fun x ↦ by simp [uniformUnitMeasure]⟩

/-- The uniform distribution on $(0, 1]$ is atomless (`uniformUnitMeasure {x} = 0` for all
$x \in \mathbb{R}$, including every integer). -/
theorem uniformUnitMeasure_noAtoms : NullSingletonClass uniformUnitMeasure :=
  inferInstance

private lemma continuousBiasKernel_zero_im_of_ne {a : ℝ} (ha : a ≠ 0) :
    (continuousBiasKernel 0 a).im = (1 - Real.cos (2 * Real.pi * a)) / (2 * Real.pi * a) := by
  have ha' : a ≠ ((0 : ℤ) : ℝ) := by simpa using ha
  rw [continuousBiasKernel_eq_div_of_ne 0 ha']
  have hexp :
      Complex.exp (Complex.I * ((a : ℂ) - ((0 : ℤ) : ℂ)) * (2 * Real.pi : ℂ)) - 1 =
        (Real.cos (2 * Real.pi * a) - 1 : ℝ) + (Real.sin (2 * Real.pi * a) : ℂ) * Complex.I := by
    have harg :
        Complex.I * ((a : ℂ) - ((0 : ℤ) : ℂ)) * (2 * Real.pi : ℂ) =
          ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I]
    push_cast
    ring
  have hden :
      2 * Real.pi * Complex.I * ((a : ℂ) - ((0 : ℤ) : ℂ)) =
        ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, hden, div_mul_eq_div_div_swap, Complex.div_ofReal_im, Complex.div_I]
  simp only [Complex.neg_im, Complex.mul_im, Complex.add_re, Complex.ofReal_re,
    Complex.mul_I_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, neg_div]
  ring

private lemma continuousBiasKernel_zero_im_nonneg {a : ℝ} (ha : 0 < a) :
    0 ≤ (continuousBiasKernel 0 a).im := by
  rw [continuousBiasKernel_zero_im_of_ne ha.ne']
  have hnum : 0 ≤ 1 - Real.cos (2 * Real.pi * a) := sub_nonneg.mpr (Real.cos_le_one _)
  have hden : 0 < 2 * Real.pi * a := mul_pos two_pi_pos ha
  exact div_nonneg hnum hden.le

private lemma continuousBiasKernel_zero_im_ge_of_mem_Icc {a : ℝ}
    (ha : a ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    (2 * Real.pi)⁻¹ ≤ (continuousBiasKernel 0 a).im := by
  have ha_pos : 0 < a := by linarith [ha.1]
  have ha_le : a ≤ 1 := by linarith [ha.2]
  rw [continuousBiasKernel_zero_im_of_ne ha_pos.ne']
  have hcos : Real.cos (2 * Real.pi * a) ≤ 0 := by
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
    · nlinarith [Real.pi_pos, ha.1]
    · nlinarith [Real.pi_pos, ha.2]
  have hnum : 1 ≤ 1 - Real.cos (2 * Real.pi * a) := by linarith
  have hden_pos : 0 < 2 * Real.pi * a := mul_pos two_pi_pos ha_pos
  have hden_le : 2 * Real.pi * a ≤ 2 * Real.pi := by nlinarith [Real.pi_pos]
  calc
    (2 * Real.pi)⁻¹ = 1 / (2 * Real.pi) := (one_div _).symm
    _ ≤ 1 / (2 * Real.pi * a) := one_div_le_one_div_of_le hden_pos hden_le
    _ ≤ (1 - Real.cos (2 * Real.pi * a)) / (2 * Real.pi * a) :=
        div_le_div_of_nonneg_right hnum hden_pos.le

/-- Counterexample to Eq. (20) (`CT_11.tex:379--381`) and its conclusion (`CT_11.tex:384`): for the
atomless continuous uniform slope $\alpha \sim \mathrm{Unif}(0, 1]$ and $\delta = 0$, the imaginary
part of the $\ell = 0$ ensemble-averaged OAM amplitude is strictly positive. -/
theorem continuousBias_uniformUnit_im_pos :
    0 < (ensembleOamAmplitude uniformUnitMeasure 1
      (continuousBiasPhase id (fun _ _ _ ↦ 0)) 0 0).im := by
  have hamp := ensembleOamAmplitude_continuousBias uniformUnitMeasure 1
    (id : ℝ → ℝ) (fun _ _ _ ↦ (0 : ℝ)) 0 0 0
    measurable_id
    (fun _ ↦ measurable_const)
    (fun _ ↦ by
      rw [ProbabilityTheory.gaussianReal_zero_var]
      simp)
    (fun _ ↦ ProbabilityTheory.indepFun_const_right id (0 : ℝ))
  simp only [NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_div, Complex.exp_zero,
    mul_one, one_mul, id_eq] at hamp
  rw [hamp, uniformUnitMeasure_def]
  have hint_im :
      (∫ a in Set.Ioc (0 : ℝ) 1, continuousBiasKernel 0 a).im =
        ∫ a in Set.Ioc (0 : ℝ) 1, (continuousBiasKernel 0 a).im :=
    (Complex.imCLM.integral_comp_comm
      ((continuous_continuousBiasKernel 0).integrableOn_Ioc)).symm
  rw [hint_im]
  have hint_im_int :
      IntegrableOn (fun a ↦ (continuousBiasKernel 0 a).im) (Set.Ioc (0 : ℝ) 1) :=
    (Complex.continuous_im.comp (continuous_continuousBiasKernel 0)).integrableOn_Ioc
  have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro a ha
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hmono_set :
      (∫ a in Set.Icc (1 / 4 : ℝ) (3 / 4), (continuousBiasKernel 0 a).im) ≤
        ∫ a in Set.Ioc (0 : ℝ) 1, (continuousBiasKernel 0 a).im := by
    refine setIntegral_mono_set hint_im_int ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact continuousBiasKernel_zero_im_nonneg ha.1
  have hlower :
      (1 / 2 : ℝ) * (2 * Real.pi)⁻¹ ≤
        ∫ a in Set.Icc (1 / 4 : ℝ) (3 / 4), (continuousBiasKernel 0 a).im := by
    have hconst_int :
        (∫ _ in Set.Icc (1 / 4 : ℝ) (3 / 4), (2 * Real.pi)⁻¹) =
          (1 / 2 : ℝ) * (2 * Real.pi)⁻¹ := by
      simp
      norm_num
    rw [← hconst_int]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (hint_im_int.mono_set hsub) measurableSet_Icc fun a ha ↦ ?_
    exact continuousBiasKernel_zero_im_ge_of_mem_Icc ha
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (2 * Real.pi)⁻¹ := by positivity
  linarith

/-- Non-vanishing of the ensemble-averaged OAM amplitude $\langle a_0(0) \rangle \ne 0$ under the
atomless continuous uniform distribution on $(0, 1]$, refuting Eq. (20) (`CT_11.tex:379--381`) and
its conclusion (`CT_11.tex:384`). -/
theorem continuousBias_uniformUnit_ne_zero :
    ensembleOamAmplitude uniformUnitMeasure 1
      (continuousBiasPhase id (fun _ _ _ ↦ 0)) 0 0 ≠ 0 := by
  intro h
  have him := congr_arg Complex.im h
  simp at him
  linarith [continuousBias_uniformUnit_im_pos]

end Papers.arxiv_2507_10229
