module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import Papers.arxiv_2503_13096.MontrollWeiss
public import Papers.arxiv_2503_13096.RenewalAndGreen

import PaperLib.Analysis.FractionalCalculus.Substantial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# Regular Diffusion as a Limiting Case of the Montroll–Weiss Equation

Formalizes Section 2.3 (`ex_article.tex`, lines 390–450) of Cypres Verbeeck and Nikolaos
Sfakianakis, *"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic
Systems"* (`arXiv:2503.13096v1`): moments and diffusion coefficient (`meanWaitingTime`,
`jumpVariance`, `diffusionCoeff`), small-$s$ Laplace and small-$k$ Fourier asymptotics, the
parabolic limit `tendsto_parabolic_montrollWeiss` (`\label{LFp}`, `\label{LPdif}`), Fourier–Laplace
derivative identities and heat-equation equivalences (`\label{51}`, `\label{52}`,
`\label{regdiff}`), and the Gaussian heat-kernel witness `exists_regularDiffusion_witness`.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_13096

open Complex Filter FourierTransform MeasureTheory Set
open scoped ContDiff ENNReal NNReal Real Topology

/-! ### Section 2.3.1: Moments and Diffusion Coefficient -/

/-- Mean waiting time $\overline{T} = \int_0^\infty t\,\eta(t)\,\mathrm{d}t$. -/
def meanWaitingTime (η : ℝ → ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), t * η t

lemma meanWaitingTime_def (η : ℝ → ℝ) : meanWaitingTime η = ∫ t in Ioi (0 : ℝ), t * η t := by rfl

/-- Second spatial moment $\sigma^2 = \int_{\mathbb{R}} z^2 w(z)\,\mathrm{d}z$. -/
def jumpVariance (w : ℝ → ℝ) : ℝ := ∫ z : ℝ, z ^ 2 * w z

lemma jumpVariance_def (w : ℝ → ℝ) : jumpVariance w = ∫ z : ℝ, z ^ 2 * w z := by rfl

/-- Macroscopic Brownian diffusion coefficient $D = \sigma^2 / (2 \overline{T})$. -/
def diffusionCoeff (η w : ℝ → ℝ) : ℝ := jumpVariance w / (2 * meanWaitingTime η)

lemma diffusionCoeff_def (η w : ℝ → ℝ) :
    diffusionCoeff η w = jumpVariance w / (2 * meanWaitingTime η) := by rfl

/-! ### Section 2.3.2: Small-$s$ Laplace Expansion and Abelian First-Moment Limit -/

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hnn : ∀ x ≥ 0, 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun y (hy : 0 ≤ y) ↦ (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hd y (interior_Ici (a := (0 : ℝ)) ▸ hy).le).hasDerivWithinAt)
    (fun y hy ↦ hnn y (interior_Ici (a := (0 : ℝ)) ▸ hy).le)
  simpa [hf0] using hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx

private lemma exp_neg_sub_linear_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-x)], ?_⟩
  have hup := nonneg_of_deriv_nonneg (f := fun u ↦ u ^ 2 / 2 - (Real.exp (-u) - (1 - u)))
    (f' := fun u ↦ u + Real.exp (-u) - 1) (by simp) (fun u _ ↦ (((hasDerivAt_pow 2 u).div_const
      2).sub (((hasDerivAt_neg u).exp).sub ((hasDerivAt_const u 1).sub
      (hasDerivAt_id u)))).congr_deriv (by ring))
    (fun u _ ↦ by linarith [Real.add_one_le_exp (-u)]) hx
  linarith

private lemma one_sub_exp_neg_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x :=
  ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)],
   by linarith [(exp_neg_sub_linear_bounds hx).1]⟩

private lemma integrableOn_exp_neg_mul_of_nonneg {η : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hη : IntegrableOn η (Ioi 0) volume) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * η t) (Ioi 0) volume := by
  refine hη.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    hη.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Quadratic small-$s$ Taylor bound for `LaplaceTransform.realLaplaceTransform`. -/
theorem abs_realLaplaceTransform_sub_linear_le {η : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hη_nn : ∀ t > 0, 0 ≤ η t) (hη_int : IntegrableOn η (Ioi 0) volume)
    (hη : ∫ t in Ioi (0 : ℝ), η t = 1) (hη1 : IntegrableOn (fun t ↦ t * η t) (Ioi 0) volume)
    (hη2 : IntegrableOn (fun t ↦ t ^ 2 * η t) (Ioi 0) volume) :
    |LaplaceTransform.realLaplaceTransform η s - (1 - s * meanWaitingTime η)| ≤
      s ^ 2 / 2 * ∫ t in Ioi (0 : ℝ), t ^ 2 * η t := by
  have he := integrableOn_exp_neg_mul_of_nonneg hs hη_int
  have hlin : IntegrableOn (fun t : ℝ ↦ (1 - s * t) * η t) (Ioi 0) volume :=
    (hη_int.sub (hη1.const_mul s)).congr_fun (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring)
      measurableSet_Ioi
  have hlin_int : (∫ t in Ioi (0 : ℝ), (1 - s * t) * η t) = 1 - s * meanWaitingTime η := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ show (1 - s * t) * η t =
        η t - s * (t * η t) by ring), integral_sub hη_int (hη1.const_mul s),
      integral_const_mul, hη, meanWaitingTime_def]
  rw [LaplaceTransform.realLaplaceTransform_def, ← hlin_int, ← integral_sub he hlin]
  refine abs_integral_le_integral_abs.trans (by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (he.sub hlin).abs (hη2.const_mul _) measurableSet_Ioi fun t ht ↦ ?_
    have hb := exp_neg_sub_linear_bounds (mul_nonneg hs (mem_Ioi.mp ht).le)
    rw [show Real.exp (-s * t) * η t - (1 - s * t) * η t =
        (Real.exp (-(s * t)) - (1 - s * t)) * η t by rw [neg_mul]; ring,
      abs_of_nonneg (mul_nonneg hb.1 (hη_nn t ht)),
      show s ^ 2 / 2 * (t ^ 2 * η t) = (s * t) ^ 2 / 2 * η t by ring]
    exact mul_le_mul_of_nonneg_right hb.2 (hη_nn t ht))

/-- Abelian first-moment limit $(1 - \mathcal{L}[\eta](s)) / s \to \overline{T}$ as $s \to 0^+$. -/
theorem tendsto_one_sub_realLaplaceTransform_div {η : ℝ → ℝ}
    (hη_int : IntegrableOn η (Ioi 0) volume) (hη : ∫ t in Ioi (0 : ℝ), η t = 1)
    (hη1 : IntegrableOn (fun t ↦ t * η t) (Ioi 0) volume) :
    Tendsto (fun s : ℝ ↦ (1 - LaplaceTransform.realLaplaceTransform η s) / s)
      (𝓝[>] 0) (𝓝 (meanWaitingTime η)) := by
  let F : ℝ → ℝ → ℝ := fun s t ↦ ((1 - Real.exp (-s * t)) / s) * η t
  have hF_eq : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (1 - LaplaceTransform.realLaplaceTransform η s) / s = ∫ t in Ioi (0 : ℝ), F s t := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [LaplaceTransform.realLaplaceTransform_def, ← hη,
      ← integral_sub hη_int (integrableOn_exp_neg_mul_of_nonneg hs.le hη_int),
      div_eq_mul_inv, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [F]; ring
  rw [tendsto_congr' hF_eq, meanWaitingTime_def]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ |t * η t|) ?_ ?_ hη1.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with s _
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hη_int.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hb := one_sub_exp_neg_bounds (mul_nonneg hs.le ht.le)
    dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht, neg_mul,
      abs_of_nonneg (div_nonneg hb.1 hs.le)]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr (by linarith [hb.2])) (abs_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom : Tendsto (fun s : ℝ ↦ s * (t ^ 2 / 2 * |η t|)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun s : ℝ ↦ s * (t ^ 2 / 2 * |η t|)).tendsto
        (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hb := exp_neg_sub_linear_bounds (mul_nonneg hs.le ht.le)
    have hrew : F s t - t * η t = -((Real.exp (-(s * t)) - (1 - s * t)) / s) * η t := by
      dsimp only [F]; field_simp [hs.ne']; ring
    rw [hrew, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hb.1 hs.le),
      show s * (t ^ 2 / 2 * |η t|) = (s * (t ^ 2 / 2)) * |η t| by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr (by nlinarith [hb.2])) (abs_nonneg _)

/-- Complex `PaleyWiener.oneSidedLaplace` form of `tendsto_one_sub_realLaplaceTransform_div`. -/
theorem tendsto_one_sub_oneSidedLaplace_div {η : ℝ → ℝ}
    (hη_int : IntegrableOn η (Ioi 0) volume) (hη : ∫ t in Ioi (0 : ℝ), η t = 1)
    (hη1 : IntegrableOn (fun t ↦ t * η t) (Ioi 0) volume) :
    Tendsto (fun s : ℝ ↦
        (1 - PaleyWiener.oneSidedLaplace (fun t ↦ (η t : ℂ)) (s : ℂ)) / (s : ℂ))
      (𝓝[>] 0) (𝓝 (meanWaitingTime η : ℂ)) := by
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_one_sub_realLaplaceTransform_div hη_int hη hη1)).congr fun s ↦ ?_
  rw [Function.comp_apply, oneSidedLaplace_ofReal]; push_cast; rfl

/-! ### Section 2.3.3: Small-$k$ Fourier Expansion for Even Jump Densities -/

private lemma cos_sub_quad_bounds (u : ℝ) :
    0 ≤ Real.cos u - (1 - u ^ 2 / 2) ∧ Real.cos u - (1 - u ^ 2 / 2) ≤ |u| ^ 3 / 6 := by
  have ha1 : ∀ v ≥ 0, 0 ≤ v - Real.sin v := fun v hv ↦ nonneg_of_deriv_nonneg (by simp)
    (fun y _ ↦ (hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
    (fun y _ ↦ by linarith [Real.cos_le_one y]) hv
  have ha2 : ∀ v ≥ 0, 0 ≤ Real.cos v - (1 - v ^ 2 / 2) := fun v hv ↦
    nonneg_of_deriv_nonneg (by simp) (fun y _ ↦ ((Real.hasDerivAt_cos y).sub
      ((hasDerivAt_const y 1).sub ((hasDerivAt_pow 2 y).div_const 2))).congr_deriv (by ring)) ha1 hv
  have ha3 : ∀ v ≥ 0, 0 ≤ Real.sin v - (v - v ^ 3 / 6) := fun v hv ↦
    nonneg_of_deriv_nonneg (by simp) (fun y _ ↦ ((Real.hasDerivAt_sin y).sub
      ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6))).congr_deriv (by ring)) ha2 hv
  have ha4 : ∀ v ≥ 0, 0 ≤ 1 - v ^ 2 / 2 + v ^ 4 / 24 - Real.cos v := fun v hv ↦
    nonneg_of_deriv_nonneg (by simp) (fun y _ ↦ ((((hasDerivAt_const y 1).sub
      ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 4 y).div_const 24)).sub
      (Real.hasDerivAt_cos y)).congr_deriv (by ring)) ha3 hv
  have hcos : Real.cos |u| = Real.cos u := by
    rcases le_total 0 u with hu | hu <;> simp [abs_of_nonneg, abs_of_nonpos, *]
  refine ⟨by have h := ha2 |u| (abs_nonneg u); rwa [hcos, sq_abs] at h, ?_⟩
  rcases le_or_gt |u| 4 with hle | hgt
  · have h4 := ha4 |u| (abs_nonneg u); rw [hcos, sq_abs] at h4
    nlinarith [pow_nonneg (abs_nonneg u) 3, show |u| ^ 4 = |u| ^ 3 * |u| by ring]
  · rw [← sq_abs]
    nlinarith [Real.cos_le_one u, sq_nonneg |u|, show |u| ^ 3 = |u| ^ 2 * |u| by ring]

private lemma one_sub_cos_bounds (u : ℝ) :
    0 ≤ 1 - Real.cos u ∧ 1 - Real.cos u ≤ u ^ 2 / 2 :=
  ⟨by linarith [Real.cos_le_one u], by linarith [(cos_sub_quad_bounds u).1]⟩

private lemma integrable_cos_mul {w : ℝ → ℝ} (hw : Integrable w volume) (k : ℝ) :
    Integrable (fun x : ℝ ↦ Real.cos (k * x) * w x) volume :=
  hw.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hw.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

/-- Cosine integral form of `angularFourier` for an even integrable jump density $w$. -/
theorem angularFourier_of_even {w : ℝ → ℝ} (hw_int : Integrable w volume)
    (hw_even : ∀ x, w (-x) = w x) (k : ℝ) :
    angularFourier (fun x ↦ (w x : ℂ)) k = ((∫ x : ℝ, Real.cos (k * x) * w x : ℝ) : ℂ) := by
  have hc_int := integrable_cos_mul hw_int k
  have hs_int : Integrable (fun x : ℝ ↦ Real.sin (k * x) * w x) volume :=
    hw_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      hw_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
  have hs_zero : (∫ x : ℝ, Real.sin (k * x) * w x) = 0 := by
    have hneg := integral_neg_eq_self (fun x : ℝ ↦ Real.sin (k * x) * w x) volume
    have hodd : (∫ x : ℝ, Real.sin (k * (-x)) * w (-x)) = -∫ x : ℝ, Real.sin (k * x) * w x := by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [mul_neg, Real.sin_neg, hw_even x, neg_mul])
    linarith [hneg, hodd]
  have hexp : ∀ x : ℝ, Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (w x : ℂ) =
      ((Real.cos (k * x) * w x : ℝ) : ℂ) - Complex.I * ((Real.sin (k * x) * w x : ℝ) : ℂ) :=
    fun x ↦ by
      rw [show -(Complex.I * (k : ℂ) * (x : ℂ)) = ((-(k * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hcC : Integrable (fun x : ℝ ↦ ((Real.cos (k * x) * w x : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hc_int
  have hsC : Integrable (fun x : ℝ ↦ Complex.I * ((Real.sin (k * x) * w x : ℝ) : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp hs_int).const_mul Complex.I
  rw [angularFourier_def]; simp_rw [hexp]
  rw [integral_sub hcC hsC, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    hs_zero]; simp

/-- Cubic small-$k$ Taylor bound for `angularFourier` of an even normalized jump density $w$. -/
theorem norm_angularFourier_sub_quad_le {w : ℝ → ℝ} (hw_int : Integrable w volume)
    (hw : ∫ x : ℝ, w x = 1) (hw_even : ∀ x, w (-x) = w x)
    (hw2 : Integrable (fun x ↦ x ^ 2 * w x) volume)
    (hw3 : Integrable (fun x ↦ |x| ^ 3 * |w x|) volume) (k : ℝ) :
    ‖angularFourier (fun x ↦ (w x : ℂ)) k - ((1 - k ^ 2 / 2 * jumpVariance w : ℝ) : ℂ)‖ ≤
      |k| ^ 3 / 6 * ∫ x : ℝ, |x| ^ 3 * |w x| := by
  have hc_int := integrable_cos_mul hw_int k
  have hq_int : Integrable (fun x : ℝ ↦ (1 - (k * x) ^ 2 / 2) * w x) volume :=
    (hw_int.sub (hw2.const_mul (k ^ 2 / 2))).congr (ae_of_all _ fun _ ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have hq_eq : (∫ x : ℝ, (1 - (k * x) ^ 2 / 2) * w x) = 1 - k ^ 2 / 2 * jumpVariance w := by
    rw [show (fun x : ℝ ↦ (1 - (k * x) ^ 2 / 2) * w x) =
        fun x ↦ w x - k ^ 2 / 2 * (x ^ 2 * w x) from funext fun _ ↦ by ring,
      integral_sub hw_int (hw2.const_mul _), integral_const_mul, hw, jumpVariance_def]
  rw [angularFourier_of_even hw_int hw_even k, ← hq_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← integral_sub hc_int hq_int]
  refine abs_integral_le_integral_abs.trans (by
    rw [← integral_const_mul]
    refine integral_mono (hc_int.sub hq_int).abs (hw3.const_mul _) fun x ↦ ?_
    have hb := cos_sub_quad_bounds (k * x)
    rw [show Real.cos (k * x) * w x - (1 - (k * x) ^ 2 / 2) * w x =
        (Real.cos (k * x) - (1 - (k * x) ^ 2 / 2)) * w x by ring,
      abs_mul, abs_of_nonneg hb.1, show |k| ^ 3 / 6 * (|x| ^ 3 * |w x|) =
        |k * x| ^ 3 / 6 * |w x| by rw [abs_mul, mul_pow]; ring]
    exact mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _))

/-- Second-moment small-$k$ limit $(1 - \mathcal{F}[w](k)) / k^2 \to \sigma^2 / 2$ as $k \to 0$. -/
theorem tendsto_one_sub_angularFourier_div_sq {w : ℝ → ℝ} (hw_int : Integrable w volume)
    (hw : ∫ x : ℝ, w x = 1) (hw_even : ∀ x, w (-x) = w x)
    (hw2 : Integrable (fun x ↦ x ^ 2 * w x) volume) :
    Tendsto (fun k : ℝ ↦ (1 - angularFourier (fun x ↦ (w x : ℂ)) k) / ((k ^ 2 : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 ((jumpVariance w / 2 : ℝ) : ℂ)) := by
  let F : ℝ → ℝ → ℝ := fun k x ↦ ((1 - Real.cos (k * x)) / k ^ 2) * w x
  have hreal : Tendsto (fun k : ℝ ↦ (1 - ∫ x : ℝ, Real.cos (k * x) * w x) / k ^ 2)
      (𝓝[≠] 0) (𝓝 (jumpVariance w / 2)) := by
    have hF_eq : ∀ᶠ k : ℝ in 𝓝[≠] 0,
        (1 - ∫ x : ℝ, Real.cos (k * x) * w x) / k ^ 2 = ∫ x : ℝ, F k x := by
      filter_upwards [self_mem_nhdsWithin] with k (_ : k ≠ 0)
      rw [← hw, ← integral_sub hw_int (integrable_cos_mul hw_int k),
        div_eq_mul_inv, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [F]; ring)
    have hlim_int : jumpVariance w / 2 = ∫ x : ℝ, x ^ 2 / 2 * w x := by
      rw [jumpVariance_def, div_eq_mul_inv, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [tendsto_congr' hF_eq, hlim_int]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ |x ^ 2 * w x| / 2) ?_ ?_ (hw2.norm.div_const 2) ?_
    · filter_upwards [self_mem_nhdsWithin] with k _
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hw_int.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with k (hk : k ≠ 0)
      refine ae_of_all _ fun x ↦ ?_
      have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
      have hb := one_sub_cos_bounds (k * x)
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x),
        abs_of_nonneg (div_nonneg hb.1 hk2.le), mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hk2).mpr ?_) (abs_nonneg _)
      linarith [hb.2, show (k * x) ^ 2 / 2 = x ^ 2 / 2 * k ^ 2 by ring]
    · refine ae_of_all _ fun x ↦ ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hdom : Tendsto (fun k : ℝ ↦ |k| * (|x| ^ 3 / 6 * |w x|)) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((by fun_prop : Continuous fun k : ℝ ↦ |k| * (|x| ^ 3 / 6 * |w x|)).tendsto
          (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
      filter_upwards [self_mem_nhdsWithin] with k (hk : k ≠ 0)
      have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
      have hb := cos_sub_quad_bounds (k * x)
      have hrew : F k x - x ^ 2 / 2 * w x =
          -((Real.cos (k * x) - (1 - (k * x) ^ 2 / 2)) / k ^ 2) * w x := by
        dsimp only [F]; field_simp [hk]; ring
      rw [hrew, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hb.1 hk2.le)]
      have hq : (Real.cos (k * x) - (1 - (k * x) ^ 2 / 2)) / k ^ 2 ≤ |k| * (|x| ^ 3 / 6) := by
        rw [div_le_iff₀ hk2]
        have hkx : |k * x| ^ 3 = |k| * k ^ 2 * |x| ^ 3 := by
          rw [abs_mul, mul_pow, show |k| ^ 3 = |k| * |k| ^ 2 by ring, sq_abs]
        linarith [hb.2, hkx]
      exact (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans_eq (by ring)
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun k ↦ ?_
  rw [Function.comp_apply, angularFourier_of_even hw_int hw_even k]; push_cast; rfl

/-! ### Section 2.3.4: Parabolic Diffusive Limit of Montroll–Weiss -/

private lemma oneSidedLaplace_rescaled (η : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (σ : ℝ) :
    PaleyWiener.oneSidedLaplace (fun τ ↦ ((η (τ / r) / r : ℝ) : ℂ)) (σ : ℂ) =
      (LaplaceTransform.realLaplaceTransform η (r * σ) : ℂ) := by
  rw [oneSidedLaplace_ofReal, LaplaceTransform.realLaplaceTransform_def,
    LaplaceTransform.realLaplaceTransform_def]; congr 1
  have hsub := integral_comp_mul_left_Ioi' (fun u : ℝ ↦ Real.exp (-(r * σ) * u) * η u) 0
    (inv_pos.mpr hr)
  simp only [mul_zero, smul_eq_mul] at hsub; rw [← hsub, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by field_simp [hr.ne']

private lemma angularFourier_rescaled (w : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (k : ℝ) :
    angularFourier (fun x ↦ ((w (x / h) / h : ℝ) : ℂ)) k =
      angularFourier (fun x ↦ (w x : ℂ)) (h * k) := by
  rw [angularFourier_def, angularFourier_def]
  have hsub := Measure.integral_comp_div
    (fun u : ℝ ↦ Complex.exp (-(Complex.I * ((h * k : ℝ) : ℂ) * (u : ℂ))) * (w u : ℂ)) h
  rw [abs_of_pos hh, Complex.real_smul] at hsub
  have hrew : (fun x : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
      ((w (x / h) / h : ℝ) : ℂ)) = fun x : ℝ ↦ ((h⁻¹ : ℝ) : ℂ) *
      (Complex.exp (-(Complex.I * ((h * k : ℝ) : ℂ) * ((x / h : ℝ) : ℂ))) * (w (x / h) : ℂ)) := by
    ext x; rw [show -(Complex.I * (k : ℂ) * (x : ℂ)) =
      -(Complex.I * ((h * k : ℝ) : ℂ) * ((x / h : ℝ) : ℂ)) by push_cast; field_simp [hh.ne']]
    push_cast; field_simp [hh.ne']
  rw [hrew, integral_const_mul, hsub, ← mul_assoc,
    show ((h⁻¹ : ℝ) : ℂ) * (h : ℂ) = 1 by exact_mod_cast inv_mul_cancel₀ hh.ne', one_mul]

/-- **Parabolic diffusive limit of Montroll–Weiss** under $r = \lambda$, $h = \sqrt{\lambda}$ as
$\lambda \to 0^+$ to $\mathcal{F}[p_0](\kappa) / (D \kappa^2 + \sigma)$. -/
theorem tendsto_parabolic_montrollWeiss {w η : ℝ → ℝ} (p₀ : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume) (hw : ∫ x : ℝ, w x = 1)
    (hw_even : ∀ x, w (-x) = w x) (hw2 : Integrable (fun x ↦ x ^ 2 * w x) volume)
    (hη_int : IntegrableOn η (Ioi 0) volume) (hη : ∫ t in Ioi (0 : ℝ), η t = 1)
    (hη1 : IntegrableOn (fun t ↦ t * η t) (Ioi 0) volume) (hT : 0 < meanWaitingTime η) (κ : ℝ) :
    Tendsto (fun lam : ℝ ↦ montrollWeissTransform p₀
        (fun x ↦ w (x / Real.sqrt lam) / Real.sqrt lam)
        (fun τ ↦ η (τ / lam) / lam) κ (σ : ℂ)) (𝓝[>] 0)
      (𝓝 (angularFourier (fun x ↦ (p₀ x : ℂ)) κ /
        ((diffusionCoeff η w * κ ^ 2 + σ : ℝ) : ℂ))) := by
  have hmul_0 : Tendsto (fun lam : ℝ ↦ lam * σ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun lam : ℝ ↦ lam * σ).tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds
  have hmul_σ : Tendsto (fun lam : ℝ ↦ lam * σ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hmul_0, by filter_upwards [self_mem_nhdsWithin] with lam hlam using mul_pos hlam hσ⟩
  have hL_div : Tendsto (fun lam : ℝ ↦
      (1 - LaplaceTransform.realLaplaceTransform η (lam * σ)) / (lam * σ))
      (𝓝[>] 0) (𝓝 (meanWaitingTime η)) :=
    (tendsto_one_sub_realLaplaceTransform_div hη_int hη hη1).comp hmul_σ
  have hL_one : Tendsto (fun lam : ℝ ↦ LaplaceTransform.realLaplaceTransform η (lam * σ))
      (𝓝[>] 0) (𝓝 1) := by
    have hmul := hL_div.mul hmul_0; rw [mul_zero] at hmul
    have hsub0 : Tendsto (fun lam : ℝ ↦ 1 - LaplaceTransform.realLaplaceTransform η (lam * σ))
        (𝓝[>] 0) (𝓝 0) := hmul.congr' (by
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      exact div_mul_cancel₀ _ (mul_pos hlam hσ).ne')
    simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub0
  by_cases hκ : κ = 0
  · subst hκ
    have hFw0 : angularFourier (fun x ↦ (w x : ℂ)) 0 = 1 := by
      rw [angularFourier_of_even hw_int hw_even 0]; simp [hw]
    have hne : ∀ᶠ lam : ℝ in 𝓝[>] 0,
        (1 : ℂ) - (LaplaceTransform.realLaplaceTransform η (lam * σ) : ℂ) ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin, hL_div.eventually (eventually_gt_nhds hT)] with
        lam (hlam : 0 < lam) hpos
      exact_mod_cast ((div_pos_iff_of_pos_right (mul_pos hlam hσ)).mp hpos).ne'
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hne] with lam (hlam : 0 < lam) h1L
    rw [montrollWeissTransform_def, oneSidedLaplace_rescaled η hlam σ,
      angularFourier_rescaled w (Real.sqrt_pos.mpr hlam) 0, mul_zero, hFw0, one_mul,
      div_self h1L, mul_one]; simp
  · have hsqrt_0 : Tendsto (fun lam : ℝ ↦ Real.sqrt lam * κ) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun lam : ℝ ↦ Real.sqrt lam * κ).tendsto
        (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hsqrt_ne : Tendsto (fun lam : ℝ ↦ Real.sqrt lam * κ) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsqrt_0, by
        filter_upwards [self_mem_nhdsWithin] with lam hlam
        exact mul_ne_zero (Real.sqrt_pos.mpr hlam).ne' hκ⟩
    have hF_div := (tendsto_one_sub_angularFourier_div_sq hw_int hw hw_even hw2).comp hsqrt_ne
    have hnum_lim : Tendsto (fun lam : ℝ ↦
        (((1 - LaplaceTransform.realLaplaceTransform η (lam * σ)) / (lam * σ) * σ : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 ((meanWaitingTime η * σ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hL_div.mul_const σ)
    have hden_lim : Tendsto (fun lam : ℝ ↦
        (1 - angularFourier (fun x ↦ (w x : ℂ)) (Real.sqrt lam * κ)) /
          (((Real.sqrt lam * κ) ^ 2 : ℝ) : ℂ) * ((κ ^ 2 : ℝ) : ℂ) *
          (LaplaceTransform.realLaplaceTransform η (lam * σ) : ℂ) +
        (((1 - LaplaceTransform.realLaplaceTransform η (lam * σ)) / (lam * σ) * σ : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (((jumpVariance w / 2 * κ ^ 2 + meanWaitingTime η * σ : ℝ) : ℂ))) := by
      have h2 := ((hF_div.mul_const ((κ ^ 2 : ℝ) : ℂ)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hL_one)).add hnum_lim
      rw [show ((jumpVariance w / 2 : ℝ) : ℂ) * ((κ ^ 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) +
          ((meanWaitingTime η * σ : ℝ) : ℂ) =
          ((jumpVariance w / 2 * κ ^ 2 + meanWaitingTime η * σ : ℝ) : ℂ) by push_cast; ring] at h2
      exact h2.congr fun _ ↦ rfl
    have hjv_nn : 0 ≤ jumpVariance w := integral_nonneg fun z ↦ mul_nonneg (sq_nonneg z) (hw_nn z)
    have hden_pos : 0 < jumpVariance w / 2 * κ ^ 2 + meanWaitingTime η * σ := by
      nlinarith [mul_nonneg (show 0 ≤ jumpVariance w / 2 by positivity) (sq_nonneg κ),
        mul_pos hT hσ]
    have hden_ne : ((jumpVariance w / 2 * κ ^ 2 + meanWaitingTime η * σ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hden_pos.ne'
    have hfull := (tendsto_const_nhds (x := angularFourier (fun x ↦ (p₀ x : ℂ)) κ / (σ : ℂ))).mul
      (hnum_lim.div hden_lim hden_ne)
    have htarget_eq : angularFourier (fun x ↦ (p₀ x : ℂ)) κ / (σ : ℂ) *
        (((meanWaitingTime η * σ : ℝ) : ℂ) /
          ((jumpVariance w / 2 * κ ^ 2 + meanWaitingTime η * σ : ℝ) : ℂ)) =
        angularFourier (fun x ↦ (p₀ x : ℂ)) κ / ((diffusionCoeff η w * κ ^ 2 + σ : ℝ) : ℂ) := by
      have hD_pos : 0 < diffusionCoeff η w * κ ^ 2 + σ := by
        rw [diffusionCoeff_def]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hjv_nn (by positivity))
          (sq_nonneg κ)) hσ
      have hD_ne : ((diffusionCoeff η w * κ ^ 2 + σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      have hσ_ne : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
      have hT_ne : (meanWaitingTime η : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      rw [diffusionCoeff_def]; push_cast; field_simp [hden_ne, hD_ne, hσ_ne, hT_ne]
    rw [← htarget_eq]; refine hfull.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [montrollWeissTransform_def, oneSidedLaplace_rescaled η hlam σ,
      angularFourier_rescaled w (Real.sqrt_pos.mpr hlam) κ]; congr 1; rw [Pi.div_apply]
    set Fw : ℂ := angularFourier (fun x ↦ (w x : ℂ)) (Real.sqrt lam * κ)
    set Lη : ℝ := LaplaceTransform.realLaplaceTransform η (lam * σ)
    have hsq_lam : (Real.sqrt lam * κ) ^ 2 = lam * κ ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam.le]
    have hlam_ne : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
    have hσ_ne : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    have hκ_ne : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    have hnum_eq : (((1 - Lη) / (lam * σ) * σ : ℝ) : ℂ) = (1 - (Lη : ℂ)) / (lam : ℂ) := by
      push_cast; field_simp [hlam_ne, hσ_ne]
    have hden_eq : (1 - Fw) / (((Real.sqrt lam * κ) ^ 2 : ℝ) : ℂ) * ((κ ^ 2 : ℝ) : ℂ) * (Lη : ℂ) +
        (((1 - Lη) / (lam * σ) * σ : ℝ) : ℂ) = (1 - Fw * (Lη : ℂ)) / (lam : ℂ) := by
      rw [hsq_lam, hnum_eq]; push_cast; field_simp [hlam_ne, hκ_ne]; ring
    rw [hden_eq, hnum_eq, div_div_div_cancel_right₀ hlam_ne]

/-! ### Section 2.3.5: Fourier–Laplace Derivative Identities and Heat Equation -/

private lemma deriv_ofReal_comp_real (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  simpa only [fderiv_apply_one_eq_deriv] using TauCeti.fderiv_ofReal_comp_apply f x 1

private lemma angularFourier_deriv_ofReal {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hg : Integrable g volume) (hg' : Integrable (deriv g) volume) (k : ℝ) :
    angularFourier (fun x ↦ ((deriv g x : ℝ) : ℂ)) k =
      Complex.I * (k : ℂ) * angularFourier (fun x ↦ (g x : ℂ)) k := by
  let G : ℝ → ℂ := fun x ↦ (g x : ℂ)
  have hG_int : Integrable G volume := Complex.ofRealCLM.integrable_comp hg
  have hG_deriv : deriv G = fun x ↦ ((deriv g x : ℝ) : ℂ) := funext (deriv_ofReal_comp_real g)
  have hG'_int : Integrable (deriv G) volume := hG_deriv ▸ Complex.ofRealCLM.integrable_comp hg'
  have hf := congrFun (Real.fourier_deriv hG_int (fun x ↦ (hg_diff x).ofReal_comp) hG'_int)
    (k / (2 * Real.pi))
  rw [← hG_deriv, angularFourier_eq_fourier, angularFourier_eq_fourier, hf, smul_eq_mul]
  congr 1; have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast; field_simp [hpi]

/-- Second spatial derivative multiplier $\mathcal{F}[f''](k) = -k^2 \mathcal{F}[f](k)$. -/
theorem angularFourier_iteratedDeriv_two {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 2 f)
    (hf : Integrable f volume) (hf1 : Integrable (deriv f) volume)
    (hf2 : Integrable (iteratedDeriv 2 f) volume) (k : ℝ) :
    angularFourier (fun x ↦ ((iteratedDeriv 2 f x : ℝ) : ℂ)) k =
      -((k ^ 2 : ℝ) : ℂ) * angularFourier (fun x ↦ (f x : ℂ)) k := by
  have hf1_diff : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using
      hf_cd.differentiable_iteratedDeriv 1 (by norm_num : ((1 : ℕ) : WithTop ℕ∞) < 2)
  have h2_eq : iteratedDeriv 2 f = deriv (deriv f) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2_eq] at hf2 ⊢
  rw [angularFourier_deriv_ofReal hf1_diff hf1 hf2 k,
    angularFourier_deriv_ofReal (hf_cd.differentiable (by norm_num)) hf hf1 k, ← mul_assoc]
  congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Spatial second-derivative multiplier $-k^2$ for `fourierLaplace`. -/
theorem fourierLaplace_spaceDeriv_two {p : ℝ → ℝ → ℝ}
    (hp_cd : ∀ t > 0, ContDiff ℝ 2 (fun x ↦ p x t))
    (hp_int : ∀ t > 0, Integrable (fun x ↦ p x t) volume)
    (hp1_int : ∀ t > 0, Integrable (deriv (fun x ↦ p x t)) volume)
    (hp2_int : ∀ t > 0, Integrable (iteratedDeriv 2 (fun x ↦ p x t)) volume) (k : ℝ) (s : ℂ) :
    fourierLaplace (fun x t ↦ iteratedDeriv 2 (fun y ↦ p y t) x) k s =
      -((k ^ 2 : ℝ) : ℂ) * fourierLaplace p k s := by
  rw [fourierLaplace_def, fourierLaplace_def, PaleyWiener.oneSidedLaplace_def,
    PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [angularFourier_iteratedDeriv_two (hp_cd t ht) (hp_int t ht) (hp1_int t ht) (hp2_int t ht) k]
  ring

private lemma norm_cexp_fourier_one (k x : ℝ) :
    ‖Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (k : ℂ) * (x : ℂ)) = -Complex.I * ((k * x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp]; simp

/-- Interchange of $\partial_t$ and `angularFourier` under local-in-time $L^1(\mathbb{R})$
domination of $\partial_t p(x, t)$. -/
theorem angularFourier_timeDeriv {p : ℝ → ℝ → ℝ} {U : Set ℝ} {B : ℝ → ℝ} {t₀ : ℝ}
    (hU : U ∈ 𝓝 t₀) (hp_meas : ∀ t ∈ U, AEStronglyMeasurable (fun x ↦ p x t) volume)
    (hp_int : Integrable (fun x ↦ p x t₀) volume)
    (hp'_meas : AEStronglyMeasurable (fun x ↦ deriv (p x) t₀) volume) (hB : Integrable B volume)
    (hdiff : ∀ x, ∀ t ∈ U, DifferentiableAt ℝ (p x) t)
    (hbound : ∀ x, ∀ t ∈ U, |deriv (p x) t| ≤ B x) (k : ℝ) :
    HasDerivAt (fun t ↦ angularFourier (fun x ↦ (p x t : ℂ)) k)
      (angularFourier (fun x ↦ ((deriv (p x) t₀ : ℝ) : ℂ)) k) t₀ := by
  let F : ℝ → ℝ → ℂ := fun t x ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (p x t : ℂ)
  let F' : ℝ → ℝ → ℂ := fun t x ↦
    Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * ((deriv (p x) t : ℝ) : ℂ)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume := by
    filter_upwards [hU] with t ht using (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hp_meas t ht))
  have hF_int : Integrable (F t₀) volume :=
    hp_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hp_int.aestronglyMeasurable))
      (ae_of_all _ fun x ↦ by
        dsimp only [F]; rw [norm_mul, norm_cexp_fourier_one, one_mul, Complex.norm_real])
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hp'_meas)
  have h_bd : ∀ᵐ x : ℝ ∂volume, ∀ t ∈ U, ‖F' t x‖ ≤ B x := ae_of_all _ fun x t ht ↦ by
    dsimp only [F']; rw [norm_mul, norm_cexp_fourier_one, one_mul, Complex.norm_real,
      Real.norm_eq_abs]; exact hbound x t ht
  have h_df : ∀ᵐ x : ℝ ∂volume, ∀ t ∈ U, HasDerivAt (F · x) (F' t x) t :=
    ae_of_all _ fun x t ht ↦ ((hdiff x t ht).hasDerivAt.ofReal_comp).const_mul _
  simpa only [angularFourier_def, F, F'] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hF_meas hF_int hF'_meas h_bd hB h_df).2

private lemma integrableOn_exp_angularFourier_of_prod {q : ℝ → ℝ → ℝ} {s : ℂ}
    (hq : Integrable (fun r : ℝ × ℝ ↦ Real.exp (-s.re * r.2) * q r.1 r.2)
      (volume.prod (volume.restrict (Ioi 0)))) (k : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ (q x t : ℂ)) k)
      (Ioi 0) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  have hq_meas : AEStronglyMeasurable (Function.uncurry q) (volume.prod μ₀) :=
    (((Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun r : ℝ × ℝ ↦ Real.exp (s.re * r.2))).mul
      hq.aestronglyMeasurable)).congr (ae_of_all _ fun r ↦ by
        dsimp only [Function.uncurry, Pi.mul_apply]; rw [← mul_assoc, ← Real.exp_add]; simp)
  let K : ℝ × ℝ → ℂ := fun r ↦ Complex.exp (-s * (r.2 : ℂ)) *
    (Complex.exp (-(Complex.I * (k : ℂ) * (r.1 : ℂ))) * (q r.1 r.2 : ℂ))
  have hK : Integrable K (volume.prod μ₀) :=
    hq.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hq_meas))) (ae_of_all _ fun r ↦ by
        dsimp only [K]; rw [norm_mul, norm_mul, norm_cexp_fourier_one, one_mul, Complex.norm_exp,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]; exact le_of_eq (by congr 2; simp [Complex.mul_re]))
  exact hK.integral_prod_right.congr (ae_of_all _ fun t ↦ by
    dsimp only [K]; rw [integral_const_mul, ← angularFourier_def])

private lemma tendsto_angularFourier_nhdsGT_zero {p : ℝ → ℝ → ℝ}
    (hp_int : ∀ t ≥ 0, Integrable (fun x ↦ p x t) volume)
    (hp0_lim : ∀ x, Tendsto (p x) (𝓝[>] 0) (𝓝 (p x 0)))
    (hp0_dom : ∃ δ > 0, ∃ B₀ : ℝ → ℝ, Integrable B₀ volume ∧ ∀ t ∈ Ioo 0 δ, ∀ x, |p x t| ≤ B₀ x)
    (k : ℝ) :
    Tendsto (fun t ↦ angularFourier (fun x ↦ (p x t : ℂ)) k) (𝓝[>] 0)
      (𝓝 (angularFourier (fun x ↦ (p x 0 : ℂ)) k)) := by
  rcases hp0_dom with ⟨δ, hδ, B₀, hB₀, hbd⟩; simp only [angularFourier_def]
  refine tendsto_integral_filter_of_dominated_convergence B₀ ?_ ?_ hB₀ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hp_int t ht.le).aestronglyMeasurable)
  · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht using ae_of_all _ fun x ↦ by
      rw [norm_mul, norm_cexp_fourier_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hbd t ht x
  · exact ae_of_all _ fun x ↦
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hp0_lim x))

section HeatEquationTransform

variable {p : ℝ → ℝ → ℝ} {D k : ℝ} {s : ℂ}
  (hp_cd : ∀ t > 0, ContDiff ℝ 2 (fun x ↦ p x t))
  (hp_int : ∀ t ≥ 0, Integrable (fun x ↦ p x t) volume)
  (hp1_int : ∀ t > 0, Integrable (deriv (fun x ↦ p x t)) volume)
  (hp2_int : ∀ t > 0, Integrable (iteratedDeriv 2 (fun x ↦ p x t)) volume)
  (hp_loc : ∀ t₀ > 0, ∃ U ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B volume ∧
    (∀ t ∈ U, AEStronglyMeasurable (fun x ↦ p x t) volume) ∧
    AEStronglyMeasurable (fun x ↦ deriv (p x) t₀) volume ∧
    (∀ x, ∀ t ∈ U, DifferentiableAt ℝ (p x) t ∧ |deriv (p x) t| ≤ B x))
  (hp0_lim : ∀ x, Tendsto (p x) (𝓝[>] 0) (𝓝 (p x 0)))
  (hp0_dom : ∃ δ > 0, ∃ B₀ : ℝ → ℝ, Integrable B₀ volume ∧ ∀ t ∈ Ioo 0 δ, ∀ x, |p x t| ≤ B₀ x)
  (hp_lap : Integrable (fun r : ℝ × ℝ ↦ Real.exp (-s.re * r.2) * p r.1 r.2)
    (volume.prod (volume.restrict (Ioi 0))))
  (hp'_lap : Integrable (fun r : ℝ × ℝ ↦ Real.exp (-s.re * r.2) * deriv (p r.1) r.2)
    (volume.prod (volume.restrict (Ioi 0))))

include hp_int hp_loc hp0_lim hp0_dom hp_lap hp'_lap in
/-- Temporal derivative identity for `fourierLaplace`. -/
theorem fourierLaplace_timeDeriv :
    PaleyWiener.oneSidedLaplace (deriv (fun t ↦ angularFourier (fun x ↦ (p x t : ℂ)) k)) s =
        fourierLaplace (fun x t ↦ deriv (p x) t) k s ∧
      fourierLaplace (fun x t ↦ deriv (p x) t) k s =
        s * fourierLaplace p k s - angularFourier (fun x ↦ (p x 0 : ℂ)) k := by
  let h : ℝ → ℂ := fun t ↦ angularFourier (fun x ↦ (p x t : ℂ)) k
  have h_has : ∀ t > 0, HasDerivAt h (angularFourier (fun x ↦ ((deriv (p x) t : ℝ) : ℂ)) k) t := by
    intro t ht; rcases hp_loc t ht with ⟨U, hU, B, hB, hm, hm', hdf⟩
    exact angularFourier_timeDeriv hU hm (hp_int t ht.le) hm' hB
      (fun x τ hτ ↦ (hdf x τ hτ).1) (fun x τ hτ ↦ (hdf x τ hτ).2) k
  have hcomm : PaleyWiener.oneSidedLaplace (deriv h) s =
      fourierLaplace (fun x t ↦ deriv (p x) t) k s := by
    rw [fourierLaplace_def, PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by rw [(h_has t ht).deriv]
  have hh'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * deriv h t) (Ioi 0) :=
    (integrableOn_exp_angularFourier_of_prod hp'_lap k).congr_fun
      (fun t (ht : 0 < t) ↦ by dsimp only; rw [(h_has t ht).deriv]) measurableSet_Ioi
  have hibp := MeasureTheory.oneSidedLaplace_deriv_of_tendsto (h := h) (z := s)
    (fun t ht ↦ (h_has t ht).differentiableAt)
    (tendsto_angularFourier_nhdsGT_zero hp_int hp0_lim hp0_dom k)
    (integrableOn_exp_angularFourier_of_prod hp_lap k) hh'_int
  exact ⟨hcomm, by rw [← hcomm, hibp, fourierLaplace_def]⟩

include hp_cd hp_int hp1_int hp2_int hp_loc hp0_lim hp0_dom hp_lap hp'_lap in
/-- Equivalence (`\eqref{51}`) between $(D k^2 + s)\,\mathcal{L}[\mathcal{F}[p]](k, s) =
\mathcal{F}[p(\cdot, 0)](k)$ and `-D * L[F[∂_x^2 p]] + L[∂_t F[p]] + F[p_0]`. -/
theorem regularDiffusion_fourierLaplace_eq51_iff :
    (((D * k ^ 2 : ℝ) : ℂ) + s) * fourierLaplace p k s =
        angularFourier (fun x ↦ (p x 0 : ℂ)) k ↔
      angularFourier (fun x ↦ (p x 0 : ℂ)) k =
        -(D : ℂ) * fourierLaplace (fun x t ↦ iteratedDeriv 2 (fun y ↦ p y t) x) k s +
          PaleyWiener.oneSidedLaplace
            (deriv (fun t ↦ angularFourier (fun x ↦ (p x t : ℂ)) k)) s +
          angularFourier (fun x ↦ (p x 0 : ℂ)) k := by
  have hsp := fourierLaplace_spaceDeriv_two hp_cd (fun t ht ↦ hp_int t ht.le) hp1_int hp2_int k s
  have htm := fourierLaplace_timeDeriv hp_int hp_loc hp0_lim hp0_dom hp_lap hp'_lap (k := k)
  rw [hsp, htm.1, htm.2]; push_cast; constructor <;> intro h <;> linear_combination -h

include hp_cd hp_int hp1_int hp2_int hp_loc hp0_lim hp0_dom hp_lap hp'_lap in
/-- Equivalence (`\eqref{52}`) between $(D k^2 + s)\,\mathcal{L}[\mathcal{F}[p]](k, s) =
\mathcal{F}[p(\cdot, 0)](k)$ and $\mathcal{L}[\mathcal{F}[D\,\partial_x^2 p]](k, s) =
\mathcal{L}[\mathcal{F}[\partial_t p]](k, s)$. -/
theorem regularDiffusion_fourierLaplace_iff :
    (((D * k ^ 2 : ℝ) : ℂ) + s) * fourierLaplace p k s =
        angularFourier (fun x ↦ (p x 0 : ℂ)) k ↔
      fourierLaplace (fun x t ↦ D * iteratedDeriv 2 (fun y ↦ p y t) x) k s =
        fourierLaplace (fun x t ↦ deriv (p x) t) k s := by
  have hD_pull : fourierLaplace (fun x t ↦ D * iteratedDeriv 2 (fun y ↦ p y t) x) k s =
      (D : ℂ) * fourierLaplace (fun x t ↦ iteratedDeriv 2 (fun y ↦ p y t) x) k s := by
    rw [fourierLaplace_def, fourierLaplace_def, PaleyWiener.oneSidedLaplace_def,
      PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show angularFourier (fun x ↦ ((D * iteratedDeriv 2 (fun y ↦ p y t) x : ℝ) : ℂ)) k =
        (D : ℂ) * angularFourier (fun x ↦ ((iteratedDeriv 2 (fun y ↦ p y t) x : ℝ) : ℂ)) k by
      rw [angularFourier_def, angularFourier_def, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring)]; ring
  have hsp := fourierLaplace_spaceDeriv_two hp_cd (fun t ht ↦ hp_int t ht.le) hp1_int hp2_int k s
  have htm := (fourierLaplace_timeDeriv hp_int hp_loc hp0_lim hp0_dom hp_lap hp'_lap (k := k)).2
  rw [hD_pull, hsp, htm]; push_cast; constructor <;> intro h <;> linear_combination -h

end HeatEquationTransform

/-- Any classical solution of $\partial_t p(x, t) = D\,\partial_x^2 p(x, t)$ on $t > 0$ satisfies
$\mathcal{L}[\mathcal{F}[p]](k, s) = \mathcal{F}[p(\cdot, 0)](k) / (D k^2 + s)$ when
$D k^2 + s \ne 0$. -/
theorem fourierLaplace_of_regularDiffusion {p : ℝ → ℝ → ℝ} {D k : ℝ} {s : ℂ}
    (hpde : ∀ t > 0, ∀ x : ℝ, deriv (p x) t = D * iteratedDeriv 2 (fun y ↦ p y t) x)
    (hp_cd : ∀ t > 0, ContDiff ℝ 2 (fun x ↦ p x t))
    (hp_int : ∀ t ≥ 0, Integrable (fun x ↦ p x t) volume)
    (hp1_int : ∀ t > 0, Integrable (deriv (fun x ↦ p x t)) volume)
    (hp2_int : ∀ t > 0, Integrable (iteratedDeriv 2 (fun x ↦ p x t)) volume)
    (hp_loc : ∀ t₀ > 0, ∃ U ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B volume ∧
      (∀ t ∈ U, AEStronglyMeasurable (fun x ↦ p x t) volume) ∧
      (∀ x, ∀ t ∈ U, DifferentiableAt ℝ (p x) t ∧ |deriv (p x) t| ≤ B x))
    (hp0_lim : ∀ x, Tendsto (p x) (𝓝[>] 0) (𝓝 (p x 0)))
    (hp0_dom : ∃ δ > 0, ∃ B₀ : ℝ → ℝ, Integrable B₀ volume ∧ ∀ t ∈ Ioo 0 δ, ∀ x, |p x t| ≤ B₀ x)
    (hp_lap : Integrable (fun r : ℝ × ℝ ↦ Real.exp (-s.re * r.2) * p r.1 r.2)
      (volume.prod (volume.restrict (Ioi 0))))
    (hp'_lap : Integrable (fun r : ℝ × ℝ ↦ Real.exp (-s.re * r.2) * deriv (p r.1) r.2)
      (volume.prod (volume.restrict (Ioi 0))))
    (hne : ((D * k ^ 2 : ℝ) : ℂ) + s ≠ 0) :
    fourierLaplace p k s =
      angularFourier (fun x ↦ (p x 0 : ℂ)) k / (((D * k ^ 2 : ℝ) : ℂ) + s) := by
  have hp_loc' : ∀ t₀ > 0, ∃ U ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B volume ∧
      (∀ t ∈ U, AEStronglyMeasurable (fun x ↦ p x t) volume) ∧
      AEStronglyMeasurable (fun x ↦ deriv (p x) t₀) volume ∧
      (∀ x, ∀ t ∈ U, DifferentiableAt ℝ (p x) t ∧ |deriv (p x) t| ≤ B x) := fun t₀ ht₀ ↦ by
    rcases hp_loc t₀ ht₀ with ⟨U, hU, B, hB, hm, hdf⟩; refine ⟨U, hU, B, hB, hm, ?_, hdf⟩
    rw [show (fun x ↦ deriv (p x) t₀) = fun x ↦ D * iteratedDeriv 2 (fun y ↦ p y t₀) x from
      funext (hpde t₀ ht₀)]; exact ((hp2_int t₀ ht₀).const_mul D).aestronglyMeasurable
  have heq : fourierLaplace (fun x t ↦ D * iteratedDeriv 2 (fun y ↦ p y t) x) k s =
      fourierLaplace (fun x t ↦ deriv (p x) t) k s := by
    rw [fourierLaplace_def, fourierLaplace_def, PaleyWiener.oneSidedLaplace_def,
      PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      congr 2; ext x; rw [hpde t ht x]
  rw [eq_div_iff hne, mul_comm]
  exact (regularDiffusion_fourierLaplace_iff hp_cd hp_int hp1_int hp2_int
    hp_loc' hp0_lim hp0_dom hp_lap hp'_lap).mpr heq

/-! ### Section 2.3.6: Joint Non-Vacuity Witness -/

private lemma integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) volume := by
  simpa only [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)

private lemma prod_integrable_of_slice_le {q g : ℝ → ℝ → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hae_eq : ∀ t > 0, ∀ x, q x t = g x t)
    {C σ : ℝ} (hσ : 0 < σ) (hC0 : 0 ≤ C)
    (hslice : ∀ t > 0, Integrable (fun x ↦ g x t) volume ∧ ∫ x : ℝ, |g x t| ≤ C) :
    Integrable (fun r : ℝ × ℝ ↦ Real.exp (-σ * r.2) * q r.1 r.2)
      (volume.prod (volume.restrict (Ioi 0))) := by
  let G : ℝ × ℝ → ℝ := fun r ↦ Real.exp (-σ * r.2) * g r.1 r.2
  have hG_meas : Measurable G := (Continuous.measurable (by fun_prop)).mul hg_meas
  have hae_pos : ∀ᵐ r : ℝ × ℝ ∂volume.prod (volume.restrict (Ioi 0)), 0 < r.2 := by
    rw [ae_iff, show {r : ℝ × ℝ | ¬ 0 < r.2} = univ ×ˢ (Ioi (0 : ℝ))ᶜ by ext r; simp,
      Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self,
      measure_empty, mul_zero]
  refine Integrable.congr ⟨hG_meas.aestronglyMeasurable, ?_⟩
    (hae_pos.mono fun r hr ↦ by dsimp only [G]; rw [hae_eq r.2 hr r.1])
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hG_meas.aestronglyMeasurable.eNorm]
  have hle : ∀ t ∈ Ioi (0 : ℝ),
      (∫⁻ x : ℝ, ‖G (x, t)‖ₑ) ≤ ENNReal.ofReal (Real.exp (-σ * t) * C) := fun t (ht : 0 < t) ↦ by
    have hint := ((hslice t ht).1.abs).const_mul (Real.exp (-σ * t))
    have hpt : ∀ x : ℝ, ‖G (x, t)‖ₑ = ENNReal.ofReal (Real.exp (-σ * t) * |g x t|) := fun x ↦ by
      dsimp only [G]; rw [← eNorm_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    simp_rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hslice t ht).2 (Real.exp_pos _).le)
  refine (setLIntegral_mono' measurableSet_Ioi hle).trans_lt ?_
  have he : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * C) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).mul_const C
  refine (lintegral_mono_ae ?_).trans_lt he.2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le hC0)]

/-- Joint non-vacuity witness for Section 2.3: $\eta(t) = e^{-t}$,
$w(x) = (4\pi)^{-1/2} e^{-x^2 / 4}$ ($D = 1$), and
$p(x, t) = (4\pi(t + 1))^{-1/2} e^{-x^2 / (4(t + 1))}$ ($t > -1/2$) jointly satisfy all
hypotheses of `tendsto_parabolic_montrollWeiss` and `fourierLaplace_of_regularDiffusion`. -/
theorem exists_regularDiffusion_witness :
    ∃ (η w : ℝ → ℝ) (p : ℝ → ℝ → ℝ),
      (∀ x, 0 ≤ w x) ∧ Integrable w volume ∧ (∫ x : ℝ, w x = 1) ∧
      (∀ x, w (-x) = w x) ∧ Integrable (fun x ↦ x ^ 2 * w x) volume ∧
      IntegrableOn η (Ioi 0) volume ∧ (∫ t in Ioi (0 : ℝ), η t = 1) ∧
      IntegrableOn (fun t ↦ t * η t) (Ioi 0) volume ∧ 0 < meanWaitingTime η ∧
      diffusionCoeff η w = 1 ∧ (∀ x, p x 0 = w x) ∧ (∫ x : ℝ, p x 0 = 1) ∧
      (∀ t > 0, ∀ x : ℝ, deriv (p x) t = diffusionCoeff η w * iteratedDeriv 2 (fun y ↦ p y t) x) ∧
      ∀ (k : ℝ) {σ : ℝ}, 0 < σ →
        fourierLaplace p k (σ : ℂ) =
          angularFourier (fun x ↦ (w x : ℂ)) k / (((diffusionCoeff η w * k ^ 2 + σ : ℝ) : ℂ)) ∧
        Tendsto (fun lam : ℝ ↦ montrollWeissTransform (fun x ↦ p x 0)
            (fun x ↦ w (x / Real.sqrt lam) / Real.sqrt lam)
            (fun τ ↦ η (τ / lam) / lam) k (σ : ℂ))
          (𝓝[>] 0) (𝓝 (fourierLaplace p k (σ : ℂ))) := by
  let η : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let c : ℝ := (2 * Real.sqrt Real.pi)⁻¹
  let u : ℝ → ℝ := fun t ↦ max (t + 1) 2⁻¹
  have hu_pos : ∀ t, 0 < u t := fun t ↦ lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hu_eq : ∀ {t : ℝ}, -2⁻¹ ≤ t → u t = t + 1 := fun ht ↦ max_eq_left (by linarith)
  let p : ℝ → ℝ → ℝ := fun x t ↦ c * (Real.sqrt (u t))⁻¹ * Real.exp (-(x ^ 2 / 4) * (u t)⁻¹)
  let w : ℝ → ℝ := fun x ↦ p x 0
  have hp_int_all : ∀ t : ℝ, Integrable (fun x ↦ p x t) volume := fun t ↦
    ((integrable_exp_neg_mul_sq (by positivity [hu_pos t] : 0 < (4 * u t)⁻¹)).const_mul
      (c * (Real.sqrt (u t))⁻¹)).congr (ae_of_all _ fun _ ↦ by dsimp only [p]; congr 2; field_simp)
  have hp_one_all : ∀ t : ℝ, ∫ x : ℝ, p x t = 1 := fun t ↦ by
    rw [show (fun x : ℝ ↦ p x t) = fun x ↦ (c * (Real.sqrt (u t))⁻¹) *
        Real.exp (-(4 * u t)⁻¹ * x ^ 2) from funext fun _ ↦ by dsimp only [p]; congr 2; field_simp,
      integral_const_mul, integral_gaussian,
      show Real.pi / (4 * u t)⁻¹ = (2 : ℝ) ^ 2 * (Real.pi * u t) by
        field_simp [(hu_pos t).ne']; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul Real.pi_pos.le]
    dsimp only [c]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr (hu_pos t)).ne']
  have hp_green : ∀ {t : ℝ}, -2⁻¹ ≤ t → ∀ x : ℝ, p x t = spaceFracGreenPDF 2 x (t + 1) := by
    intro t ht x; have ht1 : 0 < t + 1 := by linarith
    rw [spaceFracGreenPDF_two ht1 x, show (2 * Real.sqrt (Real.pi * (t + 1)))⁻¹ =
        c * (Real.sqrt (t + 1))⁻¹ by dsimp only [c]; rw [Real.sqrt_mul Real.pi_pos.le, ← mul_assoc,
          mul_inv], show -x ^ 2 / (4 * (t + 1)) = -(x ^ 2 / 4) * (t + 1)⁻¹ by field_simp [ht1.ne']]
    dsimp only [p]; rw [hu_eq ht]
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ by dsimp only [w, p, c]; positivity
  have hw_even : ∀ x, w (-x) = w x := fun x ↦ by dsimp only [w, p]; ring_nf
  have hx2_p_int : ∀ t : ℝ, Integrable (fun x ↦ x ^ 2 * p x t) volume := fun t ↦
    ((integrable_sq_mul_exp_neg_mul_sq (by positivity [hu_pos t] : 0 < (4 * u t)⁻¹)).const_mul
      (c * (Real.sqrt (u t))⁻¹)).congr (ae_of_all _ fun x ↦ by
        dsimp only [p]; rw [show c * (Real.sqrt (u t))⁻¹ * (x ^ 2 * Real.exp (-(4 * u t)⁻¹ * x ^ 2))
          = x ^ 2 * (c * (Real.sqrt (u t))⁻¹ * Real.exp (-(4 * u t)⁻¹ * x ^ 2)) by ring]
        congr 3; field_simp)
  have hjv : jumpVariance w = 2 := by
    rw [jumpVariance_def, show (fun z : ℝ ↦ z ^ 2 * w z) = fun z ↦ z ^ 2 * spaceFracGreenPDF 2 z 1
      from funext fun z ↦ by dsimp only [w]; rw [hp_green (by norm_num) z, zero_add]]
    simpa using integral_sq_mul_spaceFracGreenPDF_two one_pos
  have hη_int : IntegrableOn η (Ioi 0) volume := by
    simpa [η, neg_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hη_one : ∫ t in Ioi (0 : ℝ), η t = 1 := by
    simpa [η] using integral_Ioi_exp_waiting one_pos 0
  have hη1 : IntegrableOn (fun t ↦ t * η t) (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 1) (by norm_num) one_pos
      one_pos).congr_fun (fun _ _ ↦ by simp [η]) measurableSet_Ioi
  have hT_eq : meanWaitingTime η = 1 := by
    have h2 := oneSidedLaplace_ofReal (fun t ↦ t) 1
    simp only [Complex.ofReal_one, MeasureTheory.oneSidedLaplace_id (z := (1 : ℂ)) (by norm_num),
      one_pow, inv_one] at h2
    have h3 : LaplaceTransform.realLaplaceTransform (fun t ↦ t) 1 = meanWaitingTime η := by
      rw [LaplaceTransform.realLaplaceTransform_def, meanWaitingTime_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [η]; ring_nf
    exact Complex.ofReal_injective (by rw [← h3, ← h2, Complex.ofReal_one])
  have hD_eq : diffusionCoeff η w = 1 := by rw [diffusionCoeff_def, hjv, hT_eq]; norm_num
  let q_coef : ℝ → ℝ → ℝ := fun x t ↦ -(2⁻¹ * (u t)⁻¹) + x ^ 2 / 4 * ((u t) ^ 2)⁻¹
  have hp_tderiv : ∀ {t : ℝ}, -2⁻¹ < t → ∀ x : ℝ, HasDerivAt (p x) (q_coef x t * p x t) t := by
    intro t ht x; have ht1 : 0 < t + 1 := by linarith
    have hev : p x =ᶠ[𝓝 t] fun τ ↦
        c * (Real.sqrt (τ + 1))⁻¹ * Real.exp (-(x ^ 2 / 4) * (τ + 1)⁻¹) := by
      filter_upwards [Ioi_mem_nhds ht] with τ hτ; dsimp only [p]; rw [hu_eq (le_of_lt hτ)]
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ + 1) 1 t := by
      simpa only [id_eq] using (hasDerivAt_id t).add_const (1 : ℝ)
    have hd1 : HasDerivAt (fun τ : ℝ ↦ (Real.sqrt (τ + 1))⁻¹)
        (-(2⁻¹ * (t + 1)⁻¹ * (Real.sqrt (t + 1))⁻¹)) t := by
      refine ((hlin.sqrt ht1.ne').fun_inv (Real.sqrt_pos.mpr ht1).ne').congr_deriv ?_
      have hsq : Real.sqrt (t + 1) ^ 2 = t + 1 := Real.sq_sqrt ht1.le
      field_simp [(Real.sqrt_pos.mpr ht1).ne', ht1.ne']; linear_combination hsq
    have hd2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(x ^ 2 / 4) * (τ + 1)⁻¹))
        (Real.exp (-(x ^ 2 / 4) * (t + 1)⁻¹) * (x ^ 2 / 4 * ((t + 1) ^ 2)⁻¹)) t :=
      (((hlin.fun_inv ht1.ne').const_mul (-(x ^ 2 / 4))).exp).congr_deriv (by ring)
    refine (((hd1.const_mul c).mul hd2).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [q_coef, p]; rw [hu_eq ht.le]; ring
  have hp_xderiv1 : ∀ t x : ℝ, HasDerivAt (fun y ↦ p y t) (-(2⁻¹ * (u t)⁻¹ * x) * p x t) x :=
    fun t x ↦ by
      have hd_pow : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 4) * (u t)⁻¹) (-(2⁻¹ * (u t)⁻¹ * x)) x :=
        ((((hasDerivAt_pow 2 x).div_const 4).neg).mul_const (u t)⁻¹).congr_deriv (by ring)
      exact (hd_pow.exp.const_mul (c * (Real.sqrt (u t))⁻¹)).congr_deriv (by dsimp only [p]; ring)
  have hp_xderiv2 : ∀ t x : ℝ, iteratedDeriv 2 (fun y ↦ p y t) x = q_coef x t * p x t :=
    fun t x ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun y ↦ p y t) = fun y ↦ -(2⁻¹ * (u t)⁻¹ * y) * p y t from
          funext fun y ↦ (hp_xderiv1 t y).deriv]
      have hd_lin : HasDerivAt (fun y : ℝ ↦ -(2⁻¹ * (u t)⁻¹ * y)) (-(2⁻¹ * (u t)⁻¹)) x := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (2⁻¹ * (u t)⁻¹)).fun_neg
      exact ((hd_lin.mul (hp_xderiv1 t x)).congr_deriv (by dsimp only [q_coef]; ring)).deriv
  have hpde : ∀ t > 0, ∀ x : ℝ,
      deriv (p x) t = diffusionCoeff η w * iteratedDeriv 2 (fun y ↦ p y t) x := fun t ht x ↦ by
    rw [hD_eq, one_mul, (hp_tderiv (by linarith) x).deriv, hp_xderiv2 t x]
  refine ⟨η, w, p, hw_nn, hp_int_all 0, hp_one_all 0, hw_even, hx2_p_int 0, hη_int, hη_one,
    hη1, by linarith [hT_eq], hD_eq, fun _ ↦ rfl, hp_one_all 0, hpde, fun k {σ} hσ ↦ ?_⟩
  have hp_le_env : ∀ {T t : ℝ}, 0 ≤ t → t ≤ T → ∀ x : ℝ,
      p x t ≤ c * Real.exp (-(4 * (T + 1))⁻¹ * x ^ 2) := fun {T t} ht0 htT x ↦ by
    have hu_ge : (1 : ℝ) ≤ u t := by rw [hu_eq (by linarith)]; linarith
    have hu_le : u t ≤ T + 1 := by rw [hu_eq (by linarith)]; linarith
    have hsqrt_le : (Real.sqrt (u t))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
      ((Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; exact hu_ge))
    have hexp_le : Real.exp (-(x ^ 2 / 4) * (u t)⁻¹) ≤ Real.exp (-(4 * (T + 1))⁻¹ * x ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left (inv_anti₀ (hu_pos t) hu_le)
        (show 0 ≤ x ^ 2 / 4 by positivity)
      have heq : x ^ 2 / 4 * (T + 1)⁻¹ = (4 * (T + 1))⁻¹ * x ^ 2 := by field_simp
      linarith
    dsimp only [p]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by dsimp [c]; positivity))
      hexp_le (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hp1_int : ∀ t > 0, Integrable (deriv (fun x ↦ p x t)) volume := fun t _ ↦ by
    rw [show deriv (fun x ↦ p x t) = fun x ↦ -(2⁻¹ * (u t)⁻¹ * x) * p x t from
      funext fun x ↦ (hp_xderiv1 t x).deriv]
    exact ((integrable_mul_exp_neg_mul_sq (by positivity [hu_pos t] : 0 < (4 * u t)⁻¹)).const_mul
      (-(2⁻¹ * (u t)⁻¹ * (c * (Real.sqrt (u t))⁻¹)))).congr (ae_of_all _ fun x ↦ by
        dsimp only [p]; rw [show -(2⁻¹ * (u t)⁻¹ * (c * (Real.sqrt (u t))⁻¹)) *
          (x * Real.exp (-(4 * u t)⁻¹ * x ^ 2)) =
          -(2⁻¹ * (u t)⁻¹ * x) * (c * (Real.sqrt (u t))⁻¹ * Real.exp (-(4 * u t)⁻¹ * x ^ 2)) by
          ring]; congr 3; field_simp)
  have hp2_int : ∀ t > 0, Integrable (iteratedDeriv 2 (fun x ↦ p x t)) volume := fun t _ ↦ by
    rw [show iteratedDeriv 2 (fun x ↦ p x t) = fun x ↦ q_coef x t * p x t from
      funext (hp_xderiv2 t)]
    exact (((hp_int_all t).const_mul (-(2⁻¹ * (u t)⁻¹))).add
      ((hx2_p_int t).const_mul (4⁻¹ * ((u t) ^ 2)⁻¹))).congr
      (ae_of_all _ fun _ ↦ by dsimp only [q_coef, Pi.add_apply]; ring)
  have hp_loc : ∀ t₀ > 0, ∃ U ∈ 𝓝 t₀, ∃ B : ℝ → ℝ, Integrable B volume ∧
      (∀ t ∈ U, AEStronglyMeasurable (fun x ↦ p x t) volume) ∧
      (∀ x, ∀ t ∈ U, DifferentiableAt ℝ (p x) t ∧ |deriv (p x) t| ≤ B x) := fun t₀ ht₀ ↦ by
    let b : ℝ := (4 * ((t₀ + 1) + 1))⁻¹
    have hb : 0 < b := by positivity
    let B : ℝ → ℝ := fun x ↦ c * (1 + x ^ 2) * Real.exp (-b * x ^ 2)
    have hB : Integrable B volume :=
      (((integrable_exp_neg_mul_sq hb).const_mul c).add
        ((integrable_sq_mul_exp_neg_mul_sq hb).const_mul c)).congr
        (ae_of_all _ fun _ ↦ by dsimp only [B, Pi.add_apply]; ring)
    refine ⟨Ioo 0 (t₀ + 1), Ioo_mem_nhds ht₀ (by linarith), B, hB,
      fun t _ ↦ (hp_int_all t).aestronglyMeasurable, fun x t ht ↦ ?_⟩
    have ht' : -2⁻¹ < t := by linarith [ht.1]
    have hu_ge : (1 : ℝ) ≤ u t := by rw [hu_eq ht'.le]; linarith [ht.1]
    refine ⟨(hp_tderiv ht' x).differentiableAt, ?_⟩
    have hp_nn : 0 ≤ p x t := by dsimp only [p, c]; positivity [hu_pos t]
    rw [(hp_tderiv ht' x).deriv, abs_mul, abs_of_nonneg hp_nn]
    have hcoef : |q_coef x t| ≤ 1 + x ^ 2 := by
      have hi1 : (u t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu_ge
      have hi2 : ((u t) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have htri := (abs_add_le (-(2⁻¹ * (u t)⁻¹)) (x ^ 2 / 4 * ((u t) ^ 2)⁻¹)).trans_eq
        (by rw [abs_neg, abs_of_nonneg (by positivity [hu_pos t]),
          abs_of_nonneg (by positivity [hu_pos t])])
      dsimp only [q_coef]; nlinarith [sq_nonneg x]
    exact (mul_le_mul hcoef (hp_le_env ht.1.le ht.2.le x) hp_nn (by positivity)).trans_eq
      (by dsimp only [B, b]; ring)
  have hp0_lim : ∀ x, Tendsto (p x) (𝓝[>] 0) (𝓝 (p x 0)) := fun x ↦
    ((hp_tderiv (by norm_num : (-2⁻¹ : ℝ) < 0) x).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hp0_dom : ∃ δ > 0, ∃ B₀ : ℝ → ℝ, Integrable B₀ volume ∧
      ∀ t ∈ Ioo 0 δ, ∀ x, |p x t| ≤ B₀ x :=
    ⟨1, one_pos, fun x ↦ c * Real.exp (-(4 * ((1 : ℝ) + 1))⁻¹ * x ^ 2),
      (integrable_exp_neg_mul_sq (by norm_num)).const_mul c, fun t ht x ↦ by
        rw [abs_of_nonneg (by dsimp only [p, c]; positivity [hu_pos t])]
        exact hp_le_env ht.1.le ht.2.le x⟩
  have hp_meas : Measurable (Function.uncurry p) := by
    have h_ne : ∀ r : ℝ × ℝ, Real.sqrt (u r.2) ≠ 0 := fun r ↦ (Real.sqrt_pos.mpr (hu_pos r.2)).ne'
    have hu_ne : ∀ r : ℝ × ℝ, u r.2 ≠ 0 := fun r ↦ (hu_pos r.2).ne'
    exact Continuous.measurable
      (by dsimp only [Function.uncurry, p, u]; fun_prop (disch := assumption))
  have hp_lap : Integrable (fun r : ℝ × ℝ ↦ Real.exp (-(σ : ℂ).re * r.2) * p r.1 r.2)
      (volume.prod (volume.restrict (Ioi 0))) := by
    simp only [Complex.ofReal_re]
    refine prod_integrable_of_slice_le hp_meas (fun _ _ _ ↦ rfl) hσ zero_le_one fun t _ ↦
      ⟨hp_int_all t, le_of_eq ?_⟩
    rw [show (fun x : ℝ ↦ |p x t|) = fun x ↦ p x t from
      funext fun x ↦ abs_of_nonneg (by dsimp only [p, c]; positivity [hu_pos t])]
    exact hp_one_all t
  have hp'_lap : Integrable (fun r : ℝ × ℝ ↦ Real.exp (-(σ : ℂ).re * r.2) * deriv (p r.1) r.2)
      (volume.prod (volume.restrict (Ioi 0))) := by
    simp only [Complex.ofReal_re]
    let g : ℝ → ℝ → ℝ := fun x t ↦ q_coef x t * p x t
    have hg_meas : Measurable (Function.uncurry g) := by
      have hu_ne : ∀ r : ℝ × ℝ, u r.2 ≠ 0 := fun r ↦ (hu_pos r.2).ne'
      have hu2_ne : ∀ r : ℝ × ℝ, (u r.2) ^ 2 ≠ 0 := fun r ↦ pow_ne_zero 2 (hu_pos r.2).ne'
      exact (Continuous.measurable
        (by dsimp only [Function.uncurry, q_coef, u]; fun_prop (disch := assumption))).mul hp_meas
    have hg_int : ∀ t > 0, Integrable (fun x ↦ g x t) volume := fun t ht ↦
      (hp2_int t ht).congr (ae_of_all _ fun x ↦ hp_xderiv2 t x)
    refine prod_integrable_of_slice_le hg_meas
      (fun t ht x ↦ (hp_tderiv (by linarith) x).deriv) hσ zero_le_one fun t ht ↦ ⟨hg_int t ht, ?_⟩
    have hu_t : u t = t + 1 := hu_eq (by linarith)
    let maj : ℝ → ℝ := fun x ↦ 2⁻¹ * p x t + (4⁻¹ * (t + 1)⁻¹) * (x ^ 2 * p x t)
    have hmaj_int : Integrable maj volume :=
      ((hp_int_all t).const_mul 2⁻¹).add ((hx2_p_int t).const_mul (4⁻¹ * (t + 1)⁻¹))
    have hle_pt : ∀ x : ℝ, |g x t| ≤ maj x := fun x ↦ by
      have hp_nn : 0 ≤ p x t := by dsimp only [p, c]; positivity [hu_pos t]
      have hi1 : (t + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hi2 : ((t + 1) ^ 2)⁻¹ ≤ (t + 1)⁻¹ := by
        rw [sq]; exact inv_anti₀ (by positivity) (by nlinarith)
      have htri : |-(2⁻¹ * (t + 1)⁻¹) + x ^ 2 / 4 * ((t + 1) ^ 2)⁻¹| ≤
          2⁻¹ + 4⁻¹ * (t + 1)⁻¹ * x ^ 2 := by
        have h1 := (abs_add_le (-(2⁻¹ * (t + 1)⁻¹)) (x ^ 2 / 4 * ((t + 1) ^ 2)⁻¹)).trans_eq
          (by rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
        nlinarith [mul_le_mul_of_nonneg_left hi2 (show 0 ≤ x ^ 2 / 4 by positivity)]
      change |q_coef x t * p x t| ≤ _; rw [abs_mul, abs_of_nonneg hp_nn]; dsimp only [q_coef, maj]
      rw [hu_t]; exact (mul_le_mul_of_nonneg_right htri hp_nn).trans_eq (by ring)
    refine (integral_mono (hg_int t ht).abs hmaj_int hle_pt).trans_eq ?_
    have hx2_val : (∫ x : ℝ, x ^ 2 * p x t) = 2 * (t + 1) := by
      rw [show (fun x ↦ x ^ 2 * p x t) = fun x ↦ x ^ 2 * spaceFracGreenPDF 2 x (t + 1) from
        funext fun x ↦ by rw [hp_green (by linarith)]]
      exact integral_sq_mul_spaceFracGreenPDF_two (by linarith)
    dsimp only [maj]
    rw [integral_add ((hp_int_all t).const_mul (2⁻¹ : ℝ))
        ((hx2_p_int t).const_mul (4⁻¹ * (t + 1)⁻¹)),
      integral_const_mul 2⁻¹ (fun x ↦ p x t),
      integral_const_mul (4⁻¹ * (t + 1)⁻¹) (fun x ↦ x ^ 2 * p x t), hp_one_all t, hx2_val]
    field_simp [(by linarith : (t + 1 : ℝ) ≠ 0)]; norm_num
  have hne : (((diffusionCoeff η w * k ^ 2 : ℝ) : ℂ) + (σ : ℂ)) ≠ 0 := by
    rw [hD_eq, one_mul, ← Complex.ofReal_add]
    exact_mod_cast (show 0 < k ^ 2 + σ by nlinarith [sq_nonneg k]).ne'
  have hfl := fourierLaplace_of_regularDiffusion hpde
    (fun t _ ↦ by dsimp only [p]; fun_prop) (fun t _ ↦ hp_int_all t) hp1_int hp2_int hp_loc
    hp0_lim hp0_dom hp_lap hp'_lap hne
  have hfl_eq : fourierLaplace p k (σ : ℂ) =
      angularFourier (fun x ↦ (w x : ℂ)) k / (((diffusionCoeff η w * k ^ 2 + σ : ℝ) : ℂ)) := by
    rw [hfl]; congr 1; push_cast; ring
  exact ⟨hfl_eq, hfl_eq ▸ tendsto_parabolic_montrollWeiss (fun x ↦ p x 0) hσ hw_nn
    (hp_int_all 0) (hp_one_all 0) hw_even (hx2_p_int 0) hη_int hη_one hη1
    (by linarith [hT_eq]) k⟩

end Papers.arxiv_2503_13096
