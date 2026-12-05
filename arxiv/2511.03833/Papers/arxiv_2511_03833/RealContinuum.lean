module

/-
Source paper attribution (adapted work):
- Title: "The Mean-Field Ott-Antonsen Manifold is an Unstable Manifold in the Continuum Limit"
- Authors / Creators: Christian Kuehn, Giacomo Landi
- Source: arXiv:2511.03833v1 (https://arxiv.org/abs/2511.03833)
- Copyright: Copyright © 2025 Christian Kuehn, Giacomo Landi (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties of any kind per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source
  preprint; any statement discrepancies are documented in `README.md#formalization-notes`.
- Non-endorsement: Nothing herein implies endorsement by the original authors or licensors.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2511_03833.EmpiricalContinuum
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Real-Line Aggregation Hypotheses, Sobolev Embeddings, and Unbounded-Domain Quantile PDE

This module formalizes the unbounded phase-space ($\mathbb{R}$) theory from Section 2 of Christian
Kuehn and Giacomo Landi, *"The Mean-Field Ott-Antonsen Manifold is an Unstable Manifold in the
Continuum Limit"* (`arXiv:2511.03833v1`): the Sobolev and distributional aggregation hypotheses
`(A1)` and `(A2)`, their concrete Gaussian, bimodal, and singular Morse instantiations, the
one-dimensional Sobolev embedding $H^k(\mathbb{R}) \hookrightarrow C_0(\mathbb{R}) \cap
C^{0, 1/2}(\mathbb{R})$ and Lions–Magenes time-continuity, the unbounded-domain quantile transport
reduction from the mean-field aggregation PDE to the continuum-limit integro-differential equation,
and the topological dimension obstruction against smooth invertible CDF extensions to $\mathbb{R}^d$
for $d \ge 2$. All declarations live in `namespace Papers.«arxiv-2511.03833»`.

## Main declarations

* `IsInitialAggregationDatum`, `gaussianInitialDensity`,
  `isInitialAggregationDatum_gaussianInitialDensity`, `bimodalInitialDensity`,
  `isInitialAggregationDatum_bimodalInitialDensity`: initial density regularity hypothesis `(A1)`
  on `TauCeti.Wkp` and `TauCeti.W1p`, instantiated on both the Gaussian density and a bimodal
  density vanishing at $0$ while strictly positive almost everywhere.
* `IsGradientAggregationKernel`, `morsePotential`, `morseInteraction`,
  `isGradientAggregationKernel_morseInteraction`: gradient interaction hypothesis `(A2)` with
  distributional second derivative $\Phi'' = h + b\delta_0$ in $\mathcal{D}'(\mathbb{R})$,
  instantiated on the singular attractive Morse kernel with $b = 2 \ne 0$.
* `exists_zeroAtInfty_and_holderHalf_of_wkp`,
  `exists_continuousOn_Icc_ae_eq_of_memLp_top_weakDeriv`,
  `exists_continuousOn_Icc_wkp_ae_eq_of_memLp_top_weakDeriv`: Sobolev embedding into continuous
  functions vanishing at $\pm\infty$ with $\frac{1}{2}$-Hölder regularity and Lions–Magenes
  time-continuity on $[0, T]$.
* `realMeanFieldMeasure`, `realMeanFieldQuantile`, `IsRealMeanFieldSolution`,
  `continuousOn_interaction_of_bounded_diff_kernel`: mean-field density evolution on $\mathbb{R}$,
  its quantile map $x_t(\xi) = F_t^{-1}(\xi)$, and automatic continuity of the interaction drift for
  bounded measurable difference kernels.
* `hasDerivAt_cdf_realMeanFieldMeasure`, `hasWeakLineDerivOn_cdf_realMeanFieldMeasure`,
  `realMeanFieldQuantile_solves_continuumLimit`,
  `ae_unitLabelMeasure_realMeanFieldQuantile_solves_continuumLimit`: classical, almost-everywhere,
  and scalar distributional evolution of $F_t(x)$ and $x_t(\xi)$, instantiated on both
  `isRealMeanFieldSolution_translating_gaussian` and `isRealMeanFieldSolution_translating_bimodal`.
* `isEmpty_homeomorph_Ioo_euclideanSpace_of_two_le`: topological non-existence of a homeomorphism
  between $(0, 1)$ and $\mathbb{R}^d$ for $d \ge 2$.

## Source correspondence

* Initial datum and singular gradient kernel hypotheses `(A1)` and `(A2)` (`main_result.tex`,
  lines 27–36): `IsInitialAggregationDatum`, `isInitialAggregationDatum_gaussianInitialDensity`,
  `isInitialAggregationDatum_bimodalInitialDensity`, `IsGradientAggregationKernel`,
  `isGradientAggregationKernel_morseInteraction`.
* Sobolev embedding $H^k(\mathbb{R}) \hookrightarrow C_0(\mathbb{R}) \cap C^{0, 1/2}(\mathbb{R})$,
  spatial decay $\lim_{x \to \pm\infty} f_t(x) = 0$, and time-continuity $C^0([0, T];
  H^{k-1}(\mathbb{R}))$ (`main_result.tex`, lines 38–43, 63):
  `exists_zeroAtInfty_and_holderHalf_of_wkp`,
  `exists_continuousOn_Icc_ae_eq_of_memLp_top_weakDeriv`,
  `exists_continuousOn_Icc_wkp_ae_eq_of_memLp_top_weakDeriv`.
* Inverse-CDF continuum-limit reduction on $\mathbb{R}$ (`\label{prop1}`, `main_result.tex`,
  lines 17–26, 50–74, 113): `realMeanFieldMeasure`, `realMeanFieldQuantile`,
  `IsRealMeanFieldSolution`, `hasDerivAt_cdf_realMeanFieldMeasure`,
  `hasWeakLineDerivOn_cdf_realMeanFieldMeasure`, `realMeanFieldQuantile_solves_continuumLimit`,
  `ae_unitLabelMeasure_realMeanFieldQuantile_solves_continuumLimit`,
  `isRealMeanFieldSolution_translating_gaussian`, `isRealMeanFieldSolution_translating_bimodal`,
  `realMeanFieldQuantile_translating_bimodal_half`.
* Multidimensional topological obstruction (`main_result.tex`, lines 120–125):
  `isEmpty_homeomorph_Ioo_euclideanSpace_of_two_le`.
-/

public section

namespace Papers.arxiv_2511_03833

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal ZeroAtInfty

/-! ### Aggregation initial-density and kernel hypotheses on Sobolev and distributional carriers -/

/-- Initial density Sobolev regularity and unit normalization on $\mathbb{R}$: for $k \ge 1$,
$f_0 \ge 0$ almost everywhere, $f_0 \in H^k(\mathbb{R}) \cap W^{1,1}(\mathbb{R})$, and
$\|f_0\|_{L^1(\mathbb{R})} = 1$. -/
def IsInitialAggregationDatum (k : ℕ) (f₀ : ℝ → ℝ) : Prop :=
  1 ≤ k ∧ (0 ≤ᵐ[volume] f₀) ∧
    (∃ wH : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 k,
      (TauCeti.Wkp.value k wH : ℝ → ℝ) =ᵐ[volume] f₀) ∧
    (∃ w1 : TauCeti.W1p (volume : Measure ℝ) ⊤ 1,
      (TauCeti.W1p.value w1 : ℝ → ℝ) =ᵐ[volume] f₀) ∧
    Integrable f₀ volume ∧ ∫ x, |f₀ x| = 1

/-- Explicit characterization of `IsInitialAggregationDatum`. -/
theorem isInitialAggregationDatum_def (k : ℕ) (f₀ : ℝ → ℝ) :
    IsInitialAggregationDatum k f₀ ↔
      1 ≤ k ∧ (0 ≤ᵐ[volume] f₀) ∧
        (∃ wH : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 k,
          (TauCeti.Wkp.value k wH : ℝ → ℝ) =ᵐ[volume] f₀) ∧
        (∃ w1 : TauCeti.W1p (volume : Measure ℝ) ⊤ 1,
          (TauCeti.W1p.value w1 : ℝ → ℝ) =ᵐ[volume] f₀) ∧
        Integrable f₀ volume ∧ ∫ x, |f₀ x| = 1 := by rfl

@[simp, grind =]
theorem isInitialAggregationDatum_iff {k : ℕ} {f₀ : ℝ → ℝ} :
    IsInitialAggregationDatum k f₀ ↔
      1 ≤ k ∧ (0 ≤ᵐ[volume] f₀) ∧
        (∃ wH : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 k,
          (TauCeti.Wkp.value k wH : ℝ → ℝ) =ᵐ[volume] f₀) ∧
        (∃ w1 : TauCeti.W1p (volume : Measure ℝ) ⊤ 1,
          (TauCeti.W1p.value w1 : ℝ → ℝ) =ᵐ[volume] f₀) ∧
        Integrable f₀ volume ∧ ∫ x, |f₀ x| = 1 := by rfl

private lemma exists_w1p_top_of_contDiff_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : MemLp u p volume) (hg : MemLp (deriv u) p volume) :
    ∃ w : TauCeti.W1p (volume : Measure ℝ) ⊤ p,
      (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume] u := by
  have hμ : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by simp
  have hgrad : ∇ u = deriv u := funext fun x ↦ by
    have h := inner_gradient_left (𝕜 := ℝ) (f := u) (x := x) (y := 1)
    rw [real_inner_comm, RCLike.inner_apply, conj_trivial, mul_one] at h
    exact h.trans rfl
  obtain ⟨w, hw, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn (p := p)
    hu.contDiffOn (by rwa [hμ]) (by rwa [hμ, hgrad])
  exact ⟨w, by simpa only [hμ] using hw⟩

private lemma memLp_two_of_integrable_sq {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    (hu_sq : Integrable (fun x ↦ (u x) ^ 2) volume) : MemLp u 2 volume :=
  (memLp_two_iff_integrable_sq_norm hu_meas).2 (by simpa [Real.norm_eq_abs] using hu_sq)

private lemma integrable_abs_pow_mul_exp_mul_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun y : ℝ ↦ |y| ^ n * Real.exp (-b * y ^ 2)) volume := by
  have hIoi : IntegrableOn (fun y : ℝ ↦ y ^ (n : ℝ) * Real.exp (-b * y ^ 2)) (Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul_sq hb (by linarith [n.cast_nonneg (α := ℝ)])
  have hIoi_abs : IntegrableOn (fun y : ℝ ↦ |y| ^ n * Real.exp (-b * y ^ 2)) (Ioi 0) volume :=
    hIoi.congr_fun (fun y hy ↦ by dsimp only; rw [abs_of_pos hy, Real.rpow_natCast])
      measurableSet_Ioi
  have hIic_abs : IntegrableOn (fun y : ℝ ↦ |y| ^ n * Real.exp (-b * y ^ 2)) (Iic 0) volume := by
    rw [← integrableOn_Ici_iff_integrableOn_Ioi] at hIoi_abs
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding
      (f := fun y : ℝ ↦ |y| ^ n * Real.exp (-b * y ^ 2)) (s := Ici 0)
    rw [show Neg.neg ⁻¹' Ici (0 : ℝ) = Iic 0 by ext; simp] at hneg
    exact (hneg.2 hIoi_abs).congr_fun (fun _ _ ↦ by simp) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hIic_abs, hIoi_abs⟩

private lemma isInitialAggregationDatum_one_of_contDiff {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hnn : ∀ x, 0 ≤ u x) (hu_int : Integrable u volume) (hu_norm : ∫ x, u x = 1)
    (hd_int : Integrable (deriv u) volume) (hu_sq : Integrable (fun x ↦ (u x) ^ 2) volume)
    (hd_sq : Integrable (fun x ↦ (deriv u x) ^ 2) volume) :
    IsInitialAggregationDatum 1 u := by
  obtain ⟨w2, hw2⟩ := exists_w1p_top_of_contDiff_memLp (p := 2) hu
    (memLp_two_of_integrable_sq hu.continuous.aestronglyMeasurable hu_sq)
    (memLp_two_of_integrable_sq (hu.continuous_deriv le_rfl).aestronglyMeasurable hd_sq)
  obtain ⟨w1, hw1⟩ := exists_w1p_top_of_contDiff_memLp (p := 1) hu
    (memLp_one_iff_integrable.2 hu_int) (memLp_one_iff_integrable.2 hd_int)
  let w2' : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1 := w2
  have hw2' : (TauCeti.Wkp.value 1 w2' : ℝ → ℝ) =ᵐ[volume] u := by
    rw [TauCeti.Wkp.value_one w2]; exact hw2
  refine ⟨le_rfl, .of_forall hnn, ⟨w2', hw2'⟩, ⟨w1, hw1⟩, hu_int, ?_⟩
  simp_rw [abs_of_nonneg (hnn _)]; exact hu_norm

/-- Standard normalized Gaussian initial probability density
$f_0(x) = \pi^{-1/2} e^{-x^2}$ on $\mathbb{R}$. -/
noncomputable def gaussianInitialDensity (x : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)

/-- Explicit formula for `gaussianInitialDensity`. -/
theorem gaussianInitialDensity_def (x : ℝ) :
    gaussianInitialDensity x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by rfl

@[simp, grind =]
theorem gaussianInitialDensity_zero : gaussianInitialDensity 0 = (Real.sqrt Real.pi)⁻¹ := by
  simp [gaussianInitialDensity_def]

/-- Strict positivity of `gaussianInitialDensity` everywhere on $\mathbb{R}$. -/
theorem gaussianInitialDensity_pos (x : ℝ) : 0 < gaussianInitialDensity x := by
  rw [gaussianInitialDensity_def]; have := Real.sqrt_pos.2 Real.pi_pos; positivity

private lemma integrable_gaussianInitialDensity : Integrable gaussianInitialDensity volume := by
  have h : gaussianInitialDensity = fun x ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-1 * x ^ 2) :=
    funext fun x ↦ by simp [gaussianInitialDensity_def]
  rw [h]; exact (integrable_exp_neg_mul_sq zero_lt_one).const_mul _

/-- Unit normalization $\int_{\mathbb{R}} f_0(x)\,\mathrm{d}x = 1$ of `gaussianInitialDensity`. -/
theorem integral_gaussianInitialDensity : ∫ x, gaussianInitialDensity x = 1 := by
  have h : gaussianInitialDensity = fun x ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-1 * x ^ 2) :=
    funext fun x ↦ by simp [gaussianInitialDensity_def]
  rw [h, integral_const_mul, integral_gaussian 1, div_one,
    inv_mul_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne']

private lemma hasDerivAt_gaussianInitialDensity (x : ℝ) :
    HasDerivAt gaussianInitialDensity (-2 * (Real.sqrt Real.pi)⁻¹ * x * Real.exp (-x ^ 2)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-(2 * x ^ (2 - 1))) x := (hasDerivAt_pow 2 x).neg
  exact ((hd.exp).const_mul (Real.sqrt Real.pi)⁻¹).congr_deriv (by ring)

/-- `gaussianInitialDensity` satisfies `IsInitialAggregationDatum` at order $k = 1$. -/
theorem isInitialAggregationDatum_gaussianInitialDensity :
    IsInitialAggregationDatum 1 gaussianInitialDensity := by
  have hcd : ContDiff ℝ 1 gaussianInitialDensity := by
    change ContDiff ℝ 1 (fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)); fun_prop
  have hd_eq : deriv gaussianInitialDensity =
      fun x ↦ -2 * (Real.sqrt Real.pi)⁻¹ * (x * Real.exp (-1 * x ^ 2)) :=
    funext fun x ↦ by rw [(hasDerivAt_gaussianInitialDensity x).deriv]; ring_nf
  refine isInitialAggregationDatum_one_of_contDiff hcd (fun x ↦ (gaussianInitialDensity_pos x).le)
    integrable_gaussianInitialDensity integral_gaussianInitialDensity
    (hd_eq ▸ (integrable_mul_exp_neg_mul_sq zero_lt_one).const_mul _) ?_ ?_
  · have hsq : (fun x ↦ (gaussianInitialDensity x) ^ 2) =
        fun x ↦ ((Real.sqrt Real.pi)⁻¹) ^ 2 * (|x| ^ 0 * Real.exp (-2 * x ^ 2)) := funext fun x ↦ by
      rw [gaussianInitialDensity_def, pow_zero, mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [hsq]; exact (integrable_abs_pow_mul_exp_mul_sq zero_lt_two 0).const_mul _
  · have hsq : (fun x ↦ (deriv gaussianInitialDensity x) ^ 2) =
        fun x ↦ (-2 * (Real.sqrt Real.pi)⁻¹) ^ 2 * (|x| ^ 2 * Real.exp (-2 * x ^ 2)) :=
      funext fun x ↦ by
        rw [(hasDerivAt_gaussianInitialDensity x).deriv, sq_abs, mul_pow, ← Real.exp_nat_mul]
        ring_nf
    rw [hsq]; exact (integrable_abs_pow_mul_exp_mul_sq zero_lt_two 2).const_mul _

/-- Bimodal initial probability density
$f_0(x) = 2\pi^{-1/2} x^2 e^{-x^2}$ on $\mathbb{R}$, which vanishes at $x = 0$ while being
strictly positive Lebesgue-almost everywhere. -/
noncomputable def bimodalInitialDensity (x : ℝ) : ℝ :=
  2 * (Real.sqrt Real.pi)⁻¹ * x ^ 2 * Real.exp (-x ^ 2)

/-- Explicit formula for `bimodalInitialDensity`. -/
theorem bimodalInitialDensity_def (x : ℝ) :
    bimodalInitialDensity x = 2 * (Real.sqrt Real.pi)⁻¹ * x ^ 2 * Real.exp (-x ^ 2) := by rfl

@[simp, grind =]
theorem bimodalInitialDensity_zero : bimodalInitialDensity 0 = 0 := by
  simp [bimodalInitialDensity_def]

/-- Nonnegativity of `bimodalInitialDensity` everywhere on $\mathbb{R}$. -/
theorem bimodalInitialDensity_nonneg (x : ℝ) : 0 ≤ bimodalInitialDensity x := by
  rw [bimodalInitialDensity_def]; have := Real.sqrt_pos.2 Real.pi_pos; positivity

/-- `bimodalInitialDensity` is strictly positive almost everywhere on $\mathbb{R}$. -/
theorem ae_pos_bimodalInitialDensity : ∀ᵐ x ∂volume, 0 < bimodalInitialDensity x := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  rw [bimodalInitialDensity_def]
  have := Real.sqrt_pos.2 Real.pi_pos; have := sq_pos_of_ne_zero hx; positivity

private lemma integrable_bimodalInitialDensity : Integrable bimodalInitialDensity volume := by
  have h : bimodalInitialDensity =
      fun x ↦ (2 * (Real.sqrt Real.pi)⁻¹) * (|x| ^ 2 * Real.exp (-1 * x ^ 2)) :=
    funext fun x ↦ by rw [bimodalInitialDensity_def, sq_abs]; ring_nf
  rw [h]; exact (integrable_abs_pow_mul_exp_mul_sq zero_lt_one 2).const_mul _

/-- Unit normalization $\int_{\mathbb{R}} f_0(x)\,\mathrm{d}x = 1$ of `bimodalInitialDensity`. -/
theorem integral_bimodalInitialDensity : ∫ x, bimodalInitialDensity x = 1 := by
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-x ^ 2)) volume := by
    simpa [sq_abs] using integrable_abs_pow_mul_exp_mul_sq zero_lt_one 2
  have hF_deriv : ∀ x : ℝ, HasDerivAt (fun y ↦ -(1 / 2 : ℝ) * y * Real.exp (-y ^ 2))
      (-(1 / 2 : ℝ) * Real.exp (-1 * x ^ 2) + x ^ 2 * Real.exp (-x ^ 2)) x := fun x ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ -(1 / 2 : ℝ) * y) (-(1 / 2 : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(1 / 2 : ℝ))
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2))
        (Real.exp (-x ^ 2) * -(2 * x ^ (2 - 1))) x := ((hasDerivAt_pow 2 x).neg).exp
    exact (hd1.mul hd2).congr_deriv (by ring_nf)
  have hF_int : Integrable (fun y : ℝ ↦ -(1 / 2 : ℝ) * y * Real.exp (-y ^ 2)) volume := by
    simpa [mul_assoc] using (integrable_mul_exp_neg_mul_sq zero_lt_one).const_mul (-(1 / 2 : ℝ))
  have hF'_int := ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (-(1 / 2 : ℝ))).add hsq_int
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hF_deriv hF'_int hF_int
  rw [integral_add ((integrable_exp_neg_mul_sq zero_lt_one).const_mul _) hsq_int,
    integral_const_mul, integral_gaussian 1, div_one] at hzero
  have hmom : ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by linarith
  have hrew : bimodalInitialDensity =
      fun x ↦ (2 * (Real.sqrt Real.pi)⁻¹) * (x ^ 2 * Real.exp (-x ^ 2)) :=
    funext fun x ↦ by rw [bimodalInitialDensity_def]; ring
  rw [hrew, integral_const_mul, hmom]
  field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']

private lemma hasDerivAt_bimodalInitialDensity (x : ℝ) :
    HasDerivAt bimodalInitialDensity
      (2 * (Real.sqrt Real.pi)⁻¹ * (2 * x - 2 * x ^ 3) * Real.exp (-x ^ 2)) x := by
  have hd1 := (hasDerivAt_pow 2 x).const_mul (2 * (Real.sqrt Real.pi)⁻¹)
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2))
      (Real.exp (-x ^ 2) * -(2 * x ^ (2 - 1))) x := ((hasDerivAt_pow 2 x).neg).exp
  exact (hd1.mul hd2).congr_deriv (by ring)

/-- `bimodalInitialDensity` satisfies `IsInitialAggregationDatum` at order $k = 1$. -/
theorem isInitialAggregationDatum_bimodalInitialDensity :
    IsInitialAggregationDatum 1 bimodalInitialDensity := by
  have hcd : ContDiff ℝ 1 bimodalInitialDensity := by
    change ContDiff ℝ 1 (fun x : ℝ ↦ 2 * (Real.sqrt Real.pi)⁻¹ * x ^ 2 * Real.exp (-x ^ 2))
    fun_prop
  let c : ℝ := 4 * (Real.sqrt Real.pi)⁻¹
  refine isInitialAggregationDatum_one_of_contDiff hcd bimodalInitialDensity_nonneg
    integrable_bimodalInitialDensity integral_bimodalInitialDensity ?_ ?_ ?_
  · refine (((integrable_abs_pow_mul_exp_mul_sq zero_lt_one 1).const_mul c).add
      ((integrable_abs_pow_mul_exp_mul_sq zero_lt_one 3).const_mul c)).mono'
      (hcd.continuous_deriv le_rfl).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, (hasDerivAt_bimodalInitialDensity x).deriv]
    have h1 : |2 * x - 2 * x ^ 3| ≤ 2 * |x| + 2 * |x| ^ 3 :=
      (abs_sub _ _).trans (by simp [abs_mul, abs_pow])
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (Real.sqrt Real.pi)⁻¹))
      (Real.exp_pos (-x ^ 2)).le
    have habs : |2 * (Real.sqrt Real.pi)⁻¹ * (2 * x - 2 * x ^ 3) * Real.exp (-x ^ 2)| =
        2 * (Real.sqrt Real.pi)⁻¹ * |2 * x - 2 * x ^ 3| * Real.exp (-x ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
        abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
    change |2 * (Real.sqrt Real.pi)⁻¹ * (2 * x - 2 * x ^ 3) * Real.exp (-x ^ 2)| ≤
      c * (|x| ^ 1 * Real.exp (-1 * x ^ 2)) + c * (|x| ^ 3 * Real.exp (-1 * x ^ 2))
    rw [habs, show -1 * x ^ 2 = -x ^ 2 by ring, pow_one]; dsimp [c]; linarith
  · have hsq : (fun x ↦ (bimodalInitialDensity x) ^ 2) =
        fun x ↦ (2 * (Real.sqrt Real.pi)⁻¹) ^ 2 * (|x| ^ 4 * Real.exp (-2 * x ^ 2)) :=
      funext fun x ↦ by
        rw [bimodalInitialDensity_def, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs,
          mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [hsq]; exact (integrable_abs_pow_mul_exp_mul_sq zero_lt_two 4).const_mul _
  · refine (((integrable_abs_pow_mul_exp_mul_sq zero_lt_two 2).const_mul (2 * c ^ 2)).add
      ((integrable_abs_pow_mul_exp_mul_sq zero_lt_two 6).const_mul (2 * c ^ 2))).mono'
      ((hcd.continuous_deriv le_rfl).pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    change ‖(deriv bimodalInitialDensity x) ^ 2‖ ≤
      2 * c ^ 2 * (|x| ^ 2 * Real.exp (-2 * x ^ 2)) +
        2 * c ^ 2 * (|x| ^ 6 * Real.exp (-2 * x ^ 2))
    rw [Real.norm_of_nonneg (sq_nonneg _), (hasDerivAt_bimodalInitialDensity x).deriv]
    have h1 : (2 * (Real.sqrt Real.pi)⁻¹ * (2 * x - 2 * x ^ 3) * Real.exp (-x ^ 2)) ^ 2 =
        c ^ 2 * (x - x ^ 3) ^ 2 * Real.exp (-2 * x ^ 2) := by
      dsimp [c]; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    have h2 : (x - x ^ 3) ^ 2 ≤ 2 * |x| ^ 2 + 2 * |x| ^ 6 := by
      rw [sq_abs, show |x| ^ 6 = (|x| ^ 2) ^ 3 by ring, sq_abs]
      nlinarith [sq_nonneg (x + x ^ 3)]
    rw [h1]
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg c)) (Real.exp_pos (-2 * x ^ 2)).le]

/-- Gradient aggregation interaction kernel on $\mathbb{R}$: $\phi(x, y) = \Phi'(x - y)$ for a
weakly differentiable potential $\Phi$ with $\Phi' \in L^2(\mathbb{R}) \cap L^\infty(\mathbb{R})$
whose distributional derivative $\Phi''$ decomposes as $h + b\delta_0$ in $\mathcal{D}'(\mathbb{R})$
for some $h \in L^p(\mathbb{R})$ with $p \in [1, 2]$ and $b \in \mathbb{R}$. -/
def IsGradientAggregationKernel (φ : ℝ → ℝ → ℝ) : Prop :=
  ∃ Φ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ Φ g 1 ∧
    (∀ x y, φ x y = g (x - y)) ∧ MemLp g 2 volume ∧ MemLp g ⊤ volume ∧
    ∃ p ∈ Icc (1 : ℝ≥0∞) 2, ∃ h : ℝ → ℝ, ∃ b : ℝ, MemLp h p volume ∧
      ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
        -∫ z, deriv (ψ : ℝ → ℝ) z * g z = (∫ z, (ψ : ℝ → ℝ) z * h z) + b * (ψ : ℝ → ℝ) 0

/-- Explicit characterization of `IsGradientAggregationKernel`. -/
theorem isGradientAggregationKernel_def (φ : ℝ → ℝ → ℝ) :
    IsGradientAggregationKernel φ ↔
      ∃ Φ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ Φ g 1 ∧
        (∀ x y, φ x y = g (x - y)) ∧ MemLp g 2 volume ∧ MemLp g ⊤ volume ∧
        ∃ p ∈ Icc (1 : ℝ≥0∞) 2, ∃ h : ℝ → ℝ, ∃ b : ℝ, MemLp h p volume ∧
          ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
            -∫ z, deriv (ψ : ℝ → ℝ) z * g z =
              (∫ z, (ψ : ℝ → ℝ) z * h z) + b * (ψ : ℝ → ℝ) 0 := by rfl

@[simp, grind =]
theorem isGradientAggregationKernel_iff {φ : ℝ → ℝ → ℝ} :
    IsGradientAggregationKernel φ ↔
      ∃ Φ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ Φ g 1 ∧
        (∀ x y, φ x y = g (x - y)) ∧ MemLp g 2 volume ∧ MemLp g ⊤ volume ∧
        ∃ p ∈ Icc (1 : ℝ≥0∞) 2, ∃ h : ℝ → ℝ, ∃ b : ℝ, MemLp h p volume ∧
          ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
            -∫ z, deriv (ψ : ℝ → ℝ) z * g z =
              (∫ z, (ψ : ℝ → ℝ) z * h z) + b * (ψ : ℝ → ℝ) 0 := by rfl

/-- Attractive singular Morse potential $\Phi(z) = -e^{-|z|}$ on $\mathbb{R}$. -/
noncomputable def morsePotential (z : ℝ) : ℝ := -Real.exp (-|z|)

/-- Explicit formula for `morsePotential`. -/
theorem morsePotential_def (z : ℝ) : morsePotential z = -Real.exp (-|z|) := by rfl

@[simp, grind =]
theorem morsePotential_zero : morsePotential 0 = -1 := by simp [morsePotential_def]

/-- Singular Morse interaction kernel $\phi(x, y) = \mathrm{sgn}_+(x - y) e^{-|x - y|}$ with jump
discontinuity of amplitude $2$ along the diagonal $x = y$. -/
noncomputable def morseInteraction (x y : ℝ) : ℝ :=
  if 0 ≤ x - y then Real.exp (-(x - y)) else -Real.exp (x - y)

/-- Explicit piecewise formula for `morseInteraction`. -/
theorem morseInteraction_def (x y : ℝ) :
    morseInteraction x y = if 0 ≤ x - y then Real.exp (-(x - y)) else -Real.exp (x - y) := by rfl

@[simp, grind =]
theorem morseInteraction_self (x : ℝ) : morseInteraction x x = 1 := by simp [morseInteraction_def]

private noncomputable def morseSlope (z : ℝ) : ℝ :=
  if 0 ≤ z then Real.exp (-z) else -Real.exp z

private lemma integrable_exp_neg_abs : Integrable (fun z : ℝ ↦ Real.exp (-|z|)) volume := by
  have hlim : Tendsto (fun y : ℝ ↦ -Real.exp (-y)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  have hIoi : IntegrableOn (fun z : ℝ ↦ Real.exp (-z)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun z _ ↦ (((hasDerivAt_neg z).exp).neg).congr_deriv (by ring))
      (fun _ _ ↦ (Real.exp_pos _).le) hlim
  have hIoi_abs : IntegrableOn (fun z : ℝ ↦ Real.exp (-|z|)) (Ioi 0) volume :=
    hIoi.congr_fun (fun z hz ↦ by dsimp only; rw [abs_of_pos hz]) measurableSet_Ioi
  have hIic_abs : IntegrableOn (fun z : ℝ ↦ Real.exp (-|z|)) (Iic 0) volume := by
    rw [← integrableOn_Ici_iff_integrableOn_Ioi] at hIoi_abs
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun z : ℝ ↦ Real.exp (-|z|)) (s := Ici 0)
    rw [show Neg.neg ⁻¹' Ici (0 : ℝ) = Iic 0 by ext; simp] at hneg
    exact (hneg.2 hIoi_abs).congr_fun (fun _ _ ↦ by simp) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hIic_abs, hIoi_abs⟩

private lemma integral_deriv_testFunction_piecewise {F₁ F₂ f₁ f₂ U u : ℝ → ℝ}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) (hU_meas : Measurable U) (hu_meas : Measurable u)
    (hU_bdd : ∀ z, ‖U z‖ ≤ 1) (hu_bdd : ∀ z, ‖u z‖ ≤ 1)
    (hd₁ : ∀ z < 0, HasDerivAt F₁ (f₁ z) z) (hd₂ : ∀ z > 0, HasDerivAt F₂ (f₂ z) z)
    (hU₁ : ∀ z < 0, U z = F₁ z) (hU₂ : ∀ z > 0, U z = F₂ z)
    (hu₁ : ∀ z < 0, u z = f₁ z) (hu₂ : ∀ z > 0, u z = f₂ z) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (∫ z, deriv (ψ : ℝ → ℝ) z * U z) + (∫ z, (ψ : ℝ → ℝ) z * u z) =
      (ψ : ℝ → ℝ) 0 * (F₁ 0 - F₂ 0) := by
  have hψ1 : ContDiff ℝ 1 (ψ : ℝ → ℝ) := ψ.contDiff.of_le (by simp)
  have hlim : ∀ w : ℝ → ℝ, Tendsto (fun z ↦ (ψ : ℝ → ℝ) z * w z) atBot (𝓝 0) ∧
      Tendsto (fun z ↦ (ψ : ℝ → ℝ) z * w z) atTop (𝓝 0) := fun w ↦ by
    have hs := ψ.hasCompactSupport.mul_right (f' := w)
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hs
    exact ⟨(hs.filter_mono _root_.atBot_le_cocompact).tendsto,
      (hs.filter_mono _root_.atTop_le_cocompact).tendsto⟩
  have h1_int : Integrable (fun z ↦ deriv (ψ : ℝ → ℝ) z * U z) volume :=
    ((hψ1.continuous_deriv le_rfl).norm.integrable_of_hasCompactSupport
      ψ.hasCompactSupport.deriv.norm).mono'
      ((hψ1.continuous_deriv le_rfl).aestronglyMeasurable.mul hU_meas.aestronglyMeasurable)
      (.of_forall fun z ↦ by
        change ‖deriv (ψ : ℝ → ℝ) z * U z‖ ≤ ‖deriv (ψ : ℝ → ℝ) z‖
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hU_bdd z))
  have h2_int : Integrable (fun z ↦ (ψ : ℝ → ℝ) z * u z) volume :=
    (ψ.continuous.norm.integrable_of_hasCompactSupport ψ.hasCompactSupport.norm).mono'
      (ψ.continuous.aestronglyMeasurable.mul hu_meas.aestronglyMeasurable)
      (.of_forall fun z ↦ by
        change ‖(ψ : ℝ → ℝ) z * u z‖ ≤ ‖(ψ : ℝ → ℝ) z‖
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hu_bdd z))
  have hsum : Integrable (fun z ↦ deriv (ψ : ℝ → ℝ) z * U z + (ψ : ℝ → ℝ) z * u z) volume :=
    h1_int.add h2_int
  have hIic : ∫ z in Iic (0 : ℝ), (deriv (ψ : ℝ → ℝ) z * U z + (ψ : ℝ → ℝ) z * u z) =
      (ψ : ℝ → ℝ) 0 * F₁ 0 := by
    have hae : (fun z ↦ deriv (ψ : ℝ → ℝ) z * U z + (ψ : ℝ → ℝ) z * u z)
        =ᵐ[volume.restrict (Iic 0)]
        fun z ↦ deriv (ψ : ℝ → ℝ) z * F₁ z + (ψ : ℝ → ℝ) z * f₁ z := by
      filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0),
        ae_restrict_mem measurableSet_Iic] with z hzne hz
      have hlt : z < 0 := lt_of_le_of_ne hz hzne
      simp [hU₁ z hlt, hu₁ z hlt]
    rw [integral_congr_ae hae,
      integral_Iic_of_hasDerivAt_of_tendsto (f := fun z ↦ (ψ : ℝ → ℝ) z * F₁ z)
        (ψ.continuous.mul hF₁).continuousWithinAt
        (fun z hz ↦ ((hψ1.differentiable one_ne_zero z).hasDerivAt.mul (hd₁ z hz))
          |>.congr_deriv (by ring))
        (hsum.integrableOn.congr hae) (hlim F₁).1, sub_zero]
  have hIoi : ∫ z in Ioi (0 : ℝ), (deriv (ψ : ℝ → ℝ) z * U z + (ψ : ℝ → ℝ) z * u z) =
      -((ψ : ℝ → ℝ) 0 * F₂ 0) := by
    have hc : EqOn (fun z ↦ deriv (ψ : ℝ → ℝ) z * U z + (ψ : ℝ → ℝ) z * u z)
        (fun z ↦ deriv (ψ : ℝ → ℝ) z * F₂ z + (ψ : ℝ → ℝ) z * f₂ z) (Ioi 0) :=
      fun z hz ↦ by simp [hU₂ z hz, hu₂ z hz]
    rw [setIntegral_congr_fun measurableSet_Ioi hc, integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun z ↦ (ψ : ℝ → ℝ) z * F₂ z)
      (ψ.continuous.mul hF₂).continuousWithinAt
      (fun z hz ↦ ((hψ1.differentiable one_ne_zero z).hasDerivAt.mul (hd₂ z hz))
        |>.congr_deriv (by ring))
      (hsum.integrableOn.congr_fun hc measurableSet_Ioi) (hlim F₂).2, zero_sub]
  have htot : ∫ z, (deriv (ψ : ℝ → ℝ) z * U z + (ψ : ℝ → ℝ) z * u z) =
      (ψ : ℝ → ℝ) 0 * (F₁ 0 - F₂ 0) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hsum.integrableOn
        hsum.integrableOn, hIic, hIoi]; ring
  rwa [integral_add h1_int h2_int] at htot

/-- `morseInteraction` satisfies `IsGradientAggregationKernel` with $h(z) = -e^{-|z|} \in
L^2(\mathbb{R})$ and non-zero Dirac weight $b = 2$ at the origin. -/
theorem isGradientAggregationKernel_morseInteraction :
    IsGradientAggregationKernel morseInteraction := by
  have hg_meas : Measurable morseSlope :=
    Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)
  have hh_cont : Continuous morsePotential := by rw [funext morsePotential_def]; fun_prop
  have hg_abs : ∀ z : ℝ, |morseSlope z| = Real.exp (-|z|) := fun z ↦ by
    dsimp [morseSlope]; split_ifs with hz
    · rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg hz]
    · rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_of_neg (not_le.1 hz), neg_neg]
  have hg_le : ∀ z : ℝ, ‖morseSlope z‖ ≤ 1 := fun z ↦ by
    rw [Real.norm_eq_abs, hg_abs z]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg z))
  have hh_le : ∀ z : ℝ, ‖morsePotential z‖ ≤ 1 := fun z ↦ by
    rw [morsePotential_def, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg z))
  have hsq_le : ∀ z : ℝ, (Real.exp (-|z|)) ^ 2 ≤ Real.exp (-|z|) := fun z ↦ by
    nlinarith [(Real.exp_pos (-|z|)).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg z))]
  have hg_l2 : MemLp morseSlope 2 volume :=
    memLp_two_of_integrable_sq hg_meas.aestronglyMeasurable <|
      integrable_exp_neg_abs.mono' (hg_meas.pow_const 2).aestronglyMeasurable
        (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, hg_abs z]; exact hsq_le z)
  have hh_l2 : MemLp morsePotential 2 volume :=
    memLp_two_of_integrable_sq hh_cont.aestronglyMeasurable <|
      integrable_exp_neg_abs.mono' (hh_cont.pow 2).aestronglyMeasurable
        (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), morsePotential_def, neg_sq]; exact hsq_le z)
  have hg_int : Integrable morseSlope volume :=
    integrable_exp_neg_abs.mono' hg_meas.aestronglyMeasurable
      (.of_forall fun z ↦ by rw [Real.norm_eq_abs, hg_abs z])
  have hweak : TauCeti.HasWeakLineDerivOn volume ⊤ morsePotential morseSlope 1 := by
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, hh_cont.locallyIntegrable.locallyIntegrableOn _,
        hg_int.locallyIntegrable.locallyIntegrableOn _, fun ψ ↦ ?_⟩
    have hibp := integral_deriv_testFunction_piecewise
      (F₁ := fun z ↦ -Real.exp z) (F₂ := fun z ↦ -Real.exp (-z))
      (f₁ := fun z ↦ -Real.exp z) (f₂ := fun z ↦ Real.exp (-z))
      (by fun_prop) (by fun_prop) hh_cont.measurable hg_meas hh_le hg_le
      (fun z _ ↦ (Real.hasDerivAt_exp z).neg)
      (fun z _ ↦ (((hasDerivAt_neg z).exp).neg).congr_deriv (by ring))
      (fun z hz ↦ by simp [morsePotential_def, abs_of_neg hz])
      (fun z hz ↦ by simp [morsePotential_def, abs_of_pos hz])
      (fun z hz ↦ by simp [morseSlope, not_le.2 hz])
      (fun z hz ↦ by simp [morseSlope, hz.le]) ψ
    simp only [TauCeti.lineDeriv_one, smul_eq_mul]
    simp only [neg_zero, Real.exp_zero, sub_self, mul_zero] at hibp; linarith
  refine ⟨morsePotential, morseSlope, hweak, fun _ _ ↦ rfl, hg_l2,
    memLp_top_of_bound hg_meas.aestronglyMeasurable 1 (.of_forall hg_le),
    2, ⟨one_le_two, le_rfl⟩, morsePotential, 2, hh_l2, fun ψ ↦ ?_⟩
  have hibp := integral_deriv_testFunction_piecewise
    (F₁ := fun z ↦ -Real.exp z) (F₂ := fun z ↦ Real.exp (-z))
    (f₁ := fun z ↦ -Real.exp z) (f₂ := fun z ↦ -Real.exp (-z))
    (by fun_prop) (by fun_prop) hg_meas hh_cont.measurable hg_le hh_le
    (fun z _ ↦ (Real.hasDerivAt_exp z).neg)
    (fun z _ ↦ ((hasDerivAt_neg z).exp).congr_deriv (by ring))
    (fun z hz ↦ by simp [morseSlope, not_le.2 hz])
    (fun z hz ↦ by simp [morseSlope, hz.le])
    (fun z hz ↦ by simp [morsePotential_def, abs_of_neg hz])
    (fun z hz ↦ by simp [morsePotential_def, abs_of_pos hz]) ψ
  simp only [neg_zero, Real.exp_zero] at hibp; linarith

/-! ### Sobolev $H^k(\mathbb{R}) \hookrightarrow C_0(\mathbb{R}) \cap C^{0, 1/2}(\mathbb{R})$ and
Lions–Magenes time-continuity -/

/-- **One-dimensional Sobolev embedding into $C_0(\mathbb{R}) \cap C^{0, 1/2}(\mathbb{R})$.**
Every $u \in H^k(\mathbb{R})$ ($k \ge 1$) admits a unique continuous almost-everywhere
representative $g : \mathbb{R} \to \mathbb{R}$, which vanishes at both $+\infty$ and $-\infty$ and
is globally $\frac{1}{2}$-Hölder continuous. -/
theorem exists_zeroAtInfty_and_holderHalf_of_wkp {k : ℕ} (hk : 1 ≤ k)
    (u : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ∃! g : ℝ → ℝ, Continuous g ∧
      (TauCeti.Wkp.value k u : ℝ → ℝ) =ᵐ[volume] g ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) ∧
      ∃ C : ℝ≥0, HolderWith C (1 / 2 : ℝ≥0) g := by
  have hk_dim : Module.finrank ℝ ℝ < 2 * k := by rw [Module.finrank_self]; omega
  let g₀ : C₀(ℝ, ℝ) := TauCeti.Wkp.toZeroAtInfty hk_dim u
  let g : ℝ → ℝ := g₀
  have hg_ae : (TauCeti.Wkp.value k u : ℝ → ℝ) =ᵐ[volume] g :=
    TauCeti.Wkp.value_ae_eq_toZeroAtInfty hk_dim u
  have hg_holder : ∃ C : ℝ≥0, HolderWith C (1 / 2 : ℝ≥0) g := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    let w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 := TauCeti.Wkp.firstOrder m u
    let w' : ℝ → ℝ := TauCeti.W1p.gradient w
    have hμ : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by simp
    have hw_ae : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (⊤ : Opens ℝ)]
        g := by
      rw [TauCeti.Wkp.value_firstOrder m u]
      simpa only [Opens.coe_top, Measure.restrict_univ] using hg_ae
    have hw_weak : TauCeti.HasWeakLineDerivOn volume ⊤ g w' 1 :=
      (((TauCeti.W1p.hasWeakFDerivOn w).hasWeakLineDerivOn 1).congr_ae hw_ae).congr_ae_deriv
        (.of_forall fun x ↦ by simp [w'])
    have hw'_memLp : MemLp w' 2 volume := by
      simpa only [hμ] using Lp.memLp (TauCeti.W1p.gradient w)
    have hw'_sq_int : Integrable (fun r ↦ ‖w' r‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hw'_memLp.aestronglyMeasurable).1 hw'_memLp
    have hw'_sq_eq : ∫ r, ‖w' r‖ ^ 2 = ‖TauCeti.W1p.gradient w‖ ^ 2 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w
    have hw'_loc : LocallyIntegrableOn w' (⊤ : Opens ℝ) volume :=
      TauCeti.W1p.locallyIntegrableOn_gradient w
    let M : ℝ≥0 := ‖TauCeti.W1p.gradient w‖₊
    have hdist_le : ∀ x y : ℝ, x < y → dist (g x) (g y) ≤ (M : ℝ) * (y - x) ^ (1 / 2 : ℝ) := by
      intro x y hxy
      have hw'_Icc : IntegrableOn w' (Icc x y) volume :=
        hw'_loc.integrableOn_compact_subset (subset_univ _) isCompact_Icc
      have hw'_Ioo := hw'_Icc.mono_set Ioo_subset_Icc_self
      have hftc : ∫ r in x..y, w' r = g y - g x :=
        (hw_weak.mono (Ω' := ⟨Ioo x y, isOpen_Ioo⟩) le_top).integral_eq_sub hw'_Ioo
          (v := g) g₀.continuous.continuousOn EventuallyEq.rfl (left_mem_Icc.2 hxy.le)
          (right_mem_Icc.2 hxy.le)
      have hw'_Ioc := (hw'_Icc.mono_set Ioc_subset_Icc_self).norm
      let I : ℝ := ∫ r in Ioc x y, ‖w' r‖
      let D : ℝ := y - x
      have hD_pos : 0 < D := sub_pos.2 hxy
      have hstep1 : dist (g x) (g y) ≤ I := by
        rw [dist_comm, Real.dist_eq, ← Real.norm_eq_abs, ← hftc,
          intervalIntegral.integral_of_le hxy.le]
        exact norm_integral_le_integral_norm _
      have hcs : I ^ 2 ≤ (M : ℝ) ^ 2 * D := by
        let A : ℝ := I / D
        have hint1 := hw'_Ioc.const_mul (2 * A)
        have hint2 : IntegrableOn (fun _ : ℝ ↦ A ^ 2) (Ioc x y) volume :=
          integrableOn_const measure_Ioc_lt_top.ne
        have hle1 : ∫ r in Ioc x y, (2 * A * ‖w' r‖ - A ^ 2) ≤ ∫ r in Ioc x y, ‖w' r‖ ^ 2 :=
          setIntegral_mono_on (hint1.sub hint2) hw'_sq_int.integrableOn measurableSet_Ioc
            fun r _ ↦ by nlinarith [sq_nonneg (‖w' r‖ - A)]
        have hle2 : ∫ r in Ioc x y, ‖w' r‖ ^ 2 ≤ (M : ℝ) ^ 2 := by
          rw [coe_nnNorm, ← hw'_sq_eq]
          exact setIntegral_le_integral hw'_sq_int (.of_forall fun _ ↦ sq_nonneg _)
        rw [integral_sub hint1 hint2, integral_const_mul, setIntegral_const,
          Real.volume_real_Ioc_of_le hxy.le, smul_eq_mul] at hle1
        have hlhs : 2 * A * I - D * A ^ 2 = I ^ 2 / D := by
          dsimp [A]; field_simp [hD_pos.ne']; ring
        exact (div_le_iff₀ hD_pos).1 (by linarith)
      have hrhs_eq : ((M : ℝ) * D ^ (1 / 2 : ℝ)) ^ 2 = (M : ℝ) ^ 2 * D := by
        rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hD_pos.le]
      have hpos_rhs : 0 ≤ (M : ℝ) * D ^ (1 / 2 : ℝ) := by positivity
      exact hstep1.trans (by nlinarith [hcs, hrhs_eq, hpos_rhs])
    refine ⟨M, fun x y ↦ ?_⟩
    have hreal : dist (g x) (g y) ≤ (M : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · rw [Real.dist_eq (x := x), abs_of_neg (sub_neg.2 hxy), neg_sub]
        simpa using hdist_le x y hxy
      · simp
      · rw [dist_comm (g x), Real.dist_eq (x := x), abs_of_pos (sub_pos.2 hyx)]
        simpa using hdist_le y x hyx
    rw [edist_dist, edist_dist]
    exact (ENNReal.ofReal_le_ofReal hreal).trans_eq <| by
      rw [ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
  refine ⟨g, ⟨g₀.continuous, hg_ae, g₀.zero_at_infty'.mono_left _root_.atTop_le_cocompact,
    g₀.zero_at_infty'.mono_left _root_.atBot_le_cocompact, hg_holder⟩, ?_⟩
  rintro g' ⟨hg'_cont, hg'_ae, -, -, -⟩
  exact (hg'_cont.ae_eq_iff_eq volume g₀.continuous).1 (hg'_ae.symm.trans hg_ae)

/-- **Lions–Magenes time-continuity for $L^\infty$ weak time derivatives.** If $u : \mathbb{R} \to
F$ has weak derivative $u' \in L^\infty((0, T); F)$ on $(0, T)$ ($T > 0$), then $u$ agrees almost
everywhere on $(0, T)$ with a function $v$ continuous on $[0, T]$ satisfying the Bochner
fundamental theorem of calculus on $[0, T]$ and uniquely determined everywhere on $[0, T]$. -/
theorem exists_continuousOn_Icc_ae_eq_of_memLp_top_weakDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : ℝ} (hT : 0 < T) {u u' : ℝ → F}
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1)
    (hu' : MemLp u' ⊤ (volume.restrict (Ioo 0 T))) :
    ∃ v : ℝ → F, ContinuousOn v (Icc 0 T) ∧
      u =ᵐ[volume.restrict (Ioo 0 T)] v ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, v t - v s = ∫ r in s..t, u' r) ∧
      ∀ w : ℝ → F, ContinuousOn w (Icc 0 T) →
        u =ᵐ[volume.restrict (Ioo 0 T)] w → EqOn w v (Icc 0 T) := by
  have hu'_int : IntegrableOn u' (Ioo 0 T) volume := hu'.integrable le_top
  obtain ⟨v, hv_cont, hv_ae⟩ := hw.exists_continuousOn_ae_eq hu'_int
  refine ⟨v, hv_cont, hv_ae,
    fun s hs t ht ↦ (hw.integral_eq_sub hu'_int hv_cont hv_ae hs ht).symm,
    fun w hw_cont hw_ae ↦ ?_⟩
  exact (Measure.eqOn_open_of_ae_eq (hw_ae.symm.trans hv_ae) isOpen_Ioo
    (hw_cont.mono Ioo_subset_Icc_self) (hv_cont.mono Ioo_subset_Icc_self)).of_subset_closure
    hw_cont hv_cont Ioo_subset_Icc_self (closure_Ioo hT.ne).ge

/-- Specialization of `exists_continuousOn_Icc_ae_eq_of_memLp_top_weakDeriv` to the Sobolev target
$H^{k-1}(\mathbb{R}) = W^{k-1, 2}(\mathbb{R})$, realizing $f \in C^0([0, T]; H^{k-1}(\mathbb{R}))$
so that evaluation at $t = 0$ is uniquely defined. -/
theorem exists_continuousOn_Icc_wkp_ae_eq_of_memLp_top_weakDeriv {k : ℕ} {T : ℝ} (hT : 0 < T)
    {u u' : ℝ → TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 (k - 1)}
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1)
    (hu' : MemLp u' ⊤ (volume.restrict (Ioo 0 T))) :
    ∃ v : ℝ → TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 (k - 1), ContinuousOn v (Icc 0 T) ∧
      u =ᵐ[volume.restrict (Ioo 0 T)] v ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, v t - v s = ∫ r in s..t, u' r) ∧
      ∀ w : ℝ → TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 (k - 1), ContinuousOn w (Icc 0 T) →
        u =ᵐ[volume.restrict (Ioo 0 T)] w → EqOn w v (Icc 0 T) :=
  exists_continuousOn_Icc_ae_eq_of_memLp_top_weakDeriv hT hw hu'

/-! ### Unbounded-domain mean-field solutions, CDF evolution, and quantile PDE -/

/-- Time-indexed real-line measure $\mu_t = f_t\,\mathcal{L}^1$ with density $f_t$. -/
noncomputable def realMeanFieldMeasure (f : ℝ → ℝ → ℝ) (t : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f t x))

/-- Explicit density formula for `realMeanFieldMeasure`. -/
theorem realMeanFieldMeasure_def (f : ℝ → ℝ → ℝ) (t : ℝ) :
    realMeanFieldMeasure f t = volume.withDensity (fun x ↦ ENNReal.ofReal (f t x)) := by rfl

/-- Quantile trajectory $x_t(\xi) = F_t^{-1}(\xi)$ associated with `realMeanFieldMeasure f t`. -/
noncomputable def realMeanFieldQuantile (f : ℝ → ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  (realMeanFieldMeasure f t).quantile ξ

/-- Explicit quantile formula for `realMeanFieldQuantile`. -/
theorem realMeanFieldQuantile_def (f : ℝ → ℝ → ℝ) (t ξ : ℝ) :
    realMeanFieldQuantile f t ξ = (realMeanFieldMeasure f t).quantile ξ := by rfl

/-- Solution predicate on $[0, T] \times \mathbb{R}$ for the one-dimensional mean-field aggregation
equation $\partial_t f_t(x) + \partial_x\bigl(f_t(x)\int_{\mathbb{R}}\phi(x,y)f_t(y)\,\mathrm{d}y
\bigr) = 0$ with bounded measurable (possibly discontinuous) interaction $\phi$, almost-everywhere
strictly positive density $f_t > 0$, and left-tail decay $\lim_{x \to -\infty} f_t(x) = 0$. -/
def IsRealMeanFieldSolution (T : ℝ) (φ f : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ Measurable (Function.uncurry φ) ∧ (∃ B : ℝ, ∀ x y, |φ x y| ≤ B) ∧
    ContDiff ℝ 1 (Function.uncurry f) ∧
    (∀ t ∈ Icc 0 T, (∀ x, 0 ≤ f t x) ∧ (∀ᵐ x ∂volume, 0 < f t x) ∧ Integrable (f t) volume ∧
      (∫ x, f t x = 1) ∧ Tendsto (f t) atBot (𝓝 0)) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y, φ p.2 y * f p.1 y) (Icc 0 T ×ˢ univ) ∧
    (∀ x : ℝ, ∃ G : ℝ → ℝ, IntegrableOn G (Iic x) volume ∧
      ∀ t ∈ Icc 0 T, ∀ y ∈ Iic x, ‖fderiv ℝ (Function.uncurry f) (t, y) (1, 0)‖ ≤ G y) ∧
    (∀ t ∈ Icc 0 T, Differentiable ℝ (fun z ↦ f t z * ∫ y, φ z y * f t y)) ∧
    ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivAt (fun s ↦ f s x) (-deriv (fun z ↦ f t z * ∫ y, φ z y * f t y) x) t

/-- Explicit characterization of `IsRealMeanFieldSolution`. -/
theorem isRealMeanFieldSolution_def (T : ℝ) (φ f : ℝ → ℝ → ℝ) :
    IsRealMeanFieldSolution T φ f ↔
      0 < T ∧ Measurable (Function.uncurry φ) ∧ (∃ B : ℝ, ∀ x y, |φ x y| ≤ B) ∧
        ContDiff ℝ 1 (Function.uncurry f) ∧
        (∀ t ∈ Icc 0 T, (∀ x, 0 ≤ f t x) ∧ (∀ᵐ x ∂volume, 0 < f t x) ∧ Integrable (f t) volume ∧
          (∫ x, f t x = 1) ∧ Tendsto (f t) atBot (𝓝 0)) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y, φ p.2 y * f p.1 y) (Icc 0 T ×ˢ univ) ∧
        (∀ x : ℝ, ∃ G : ℝ → ℝ, IntegrableOn G (Iic x) volume ∧
          ∀ t ∈ Icc 0 T, ∀ y ∈ Iic x, ‖fderiv ℝ (Function.uncurry f) (t, y) (1, 0)‖ ≤ G y) ∧
        (∀ t ∈ Icc 0 T, Differentiable ℝ (fun z ↦ f t z * ∫ y, φ z y * f t y)) ∧
        ∀ t ∈ Icc 0 T, ∀ x : ℝ,
          HasDerivAt (fun s ↦ f s x)
            (-deriv (fun z ↦ f t z * ∫ y, φ z y * f t y) x) t := by rfl

@[simp, grind =]
theorem isRealMeanFieldSolution_iff {T : ℝ} {φ f : ℝ → ℝ → ℝ} :
    IsRealMeanFieldSolution T φ f ↔
      0 < T ∧ Measurable (Function.uncurry φ) ∧ (∃ B : ℝ, ∀ x y, |φ x y| ≤ B) ∧
        ContDiff ℝ 1 (Function.uncurry f) ∧
        (∀ t ∈ Icc 0 T, (∀ x, 0 ≤ f t x) ∧ (∀ᵐ x ∂volume, 0 < f t x) ∧ Integrable (f t) volume ∧
          (∫ x, f t x = 1) ∧ Tendsto (f t) atBot (𝓝 0)) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y, φ p.2 y * f p.1 y) (Icc 0 T ×ˢ univ) ∧
        (∀ x : ℝ, ∃ G : ℝ → ℝ, IntegrableOn G (Iic x) volume ∧
          ∀ t ∈ Icc 0 T, ∀ y ∈ Iic x, ‖fderiv ℝ (Function.uncurry f) (t, y) (1, 0)‖ ≤ G y) ∧
        (∀ t ∈ Icc 0 T, Differentiable ℝ (fun z ↦ f t z * ∫ y, φ z y * f t y)) ∧
        ∀ t ∈ Icc 0 T, ∀ x : ℝ,
          HasDerivAt (fun s ↦ f s x)
            (-deriv (fun z ↦ f t z * ∫ y, φ z y * f t y) x) t := by rfl

/-- **Difference-kernel drift continuity.** For any bounded measurable difference kernel
$\phi(x, y) = g(x - y)$ (including discontinuous kernels such as `morseInteraction`) and any
jointly continuous density family $f$ dominated on $[0, T]$ by an integrable envelope $G \in
L^1(\mathbb{R})$, substituting $z = x - y$ yields $\int_{\mathbb{R}} \phi(x, y) f_t(y)\,\mathrm{d}y
= \int_{\mathbb{R}} g(z) f_t(x - z)\,\mathrm{d}z$ and joint continuity of $(t, x) \mapsto
\int_{\mathbb{R}} \phi(x, y) f_t(y)\,\mathrm{d}y$ on $[0, T] \times \mathbb{R}$. -/
theorem continuousOn_interaction_of_bounded_diff_kernel {T : ℝ} {g : ℝ → ℝ} {φ f : ℝ → ℝ → ℝ}
    (hg_meas : Measurable g) (hφ : ∀ x y, φ x y = g (x - y))
    (hg_bdd : ∃ B : ℝ, ∀ z, |g z| ≤ B) (hf_cont : Continuous (Function.uncurry f))
    (hf_dom : ∃ G : ℝ → ℝ, Integrable G volume ∧ ∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ G y) :
    (∀ t x, ∫ y, φ x y * f t y = ∫ z, g z * f t (x - z)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y, φ p.2 y * f p.1 y) (Icc 0 T ×ˢ univ) := by
  have hsub : ∀ t x, ∫ y, φ x y * f t y = ∫ z, g z * f t (x - z) := fun t x ↦ by
    simp_rw [hφ]
    simpa [sub_sub_self] using (integral_sub_left_eq_self (fun y ↦ g (x - y) * f t y) volume x).symm
  refine ⟨hsub, ?_⟩
  obtain ⟨B₀, hB₀⟩ := hg_bdd; obtain ⟨G, hG_int, hG⟩ := hf_dom
  let B : ℝ := max B₀ 0
  have hB : ∀ z, |g z| ≤ B := fun z ↦ (hB₀ z).trans (le_max_left _ _)
  have hf_int : ∀ t ∈ Icc 0 T, Integrable (f t) volume := fun t ht ↦
    hG_int.mono' (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hG t ht y)
  have hprod_int : ∀ t ∈ Icc 0 T, ∀ x : ℝ, Integrable (fun y ↦ g (x - y) * f t y) volume :=
    fun t ht x ↦ ((hf_int t ht).norm.const_mul B).mono'
      ((hg_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        (hf_int t ht).aestronglyMeasurable)
      (.of_forall fun y ↦ by
        change ‖g (x - y) * f t y‖ ≤ B * ‖f t y‖
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  intro ⟨t₀, x₀⟩ hp₀
  have ht₀ : t₀ ∈ Icc 0 T := hp₀.1
  have hlim_time : Tendsto (fun p : ℝ × ℝ ↦ B * ∫ y, ‖f p.1 y - f t₀ y‖)
      (𝓝[Icc 0 T ×ˢ univ] (t₀, x₀)) (𝓝 0) := by
    have h0 : Tendsto (fun p : ℝ × ℝ ↦ ∫ y, ‖f p.1 y - f t₀ y‖)
        (𝓝[Icc 0 T ×ˢ univ] (t₀, x₀)) (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ 2 * G y)
        (.of_forall fun p ↦ ((hf_cont.comp (continuous_const.prodMk continuous_id)).sub
          (hf_cont.comp (continuous_const.prodMk continuous_id))).norm.aestronglyMeasurable) ?_
        (hG_int.const_mul 2) (.of_forall fun y ↦ ?_)
      · filter_upwards [self_mem_nhdsWithin] with p hp
        refine .of_forall fun y ↦ ?_
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
        linarith [abs_sub (f p.1 y) (f t₀ y), hG p.1 hp.1 y, hG t₀ ht₀ y]
      · have hc : Continuous (fun p : ℝ × ℝ ↦ ‖f p.1 y - f t₀ y‖) :=
          ((hf_cont.comp (continuous_fst.prodMk continuous_const)).sub continuous_const).norm
        simpa using (hc.tendsto (t₀, x₀)).mono_left nhdsWithin_le_nhds
    simpa only [integral_zero, mul_zero] using h0.const_mul B
  have hlim_space : Tendsto (fun p : ℝ × ℝ ↦ B * ∫ u, ‖f t₀ (u - (x₀ - p.2)) - f t₀ (u - 0)‖)
      (𝓝[Icc 0 T ×ˢ univ] (t₀, x₀)) (𝓝 0) := by
    have hc : Tendsto (fun p : ℝ × ℝ ↦ x₀ - p.2) (𝓝[Icc 0 T ×ˢ univ] (t₀, x₀)) (𝓝 0) := by
      have hc0 : Continuous (fun p : ℝ × ℝ ↦ x₀ - p.2) := by fun_prop
      simpa using (hc0.tendsto (t₀, x₀)).mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using ((hf_int t₀ ht₀).tendsto_integral_norm_translate_sub hc).const_mul B
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [add_zero] using hlim_time.add hlim_space)
  filter_upwards [self_mem_nhdsWithin] with p hp
  simp_rw [hφ]
  have hsplit : (∫ y, g (p.2 - y) * f p.1 y) - (∫ y, g (x₀ - y) * f t₀ y) =
      (∫ y, g (p.2 - y) * (f p.1 y - f t₀ y)) +
        ((∫ y, g (p.2 - y) * f t₀ y) - ∫ y, g (x₀ - y) * f t₀ y) := by
    have h1 := integral_sub (hprod_int p.1 hp.1 p.2) (hprod_int t₀ ht₀ p.2)
    simp_rw [← mul_sub] at h1; linarith
  have hb1 : ‖∫ y, g (p.2 - y) * (f p.1 y - f t₀ y)‖ ≤ B * ∫ y, ‖f p.1 y - f t₀ y‖ := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _)
      (((hf_int p.1 hp.1).sub (hf_int t₀ ht₀)).norm.const_mul B) (.of_forall fun y ↦ ?_)).trans_eq
      (integral_const_mul _ _))
    change ‖g (p.2 - y) * (f p.1 y - f t₀ y)‖ ≤ B * ‖f p.1 y - f t₀ y‖
    rw [norm_mul, Real.norm_eq_abs (g _)]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have hb2 : ‖(∫ y, g (p.2 - y) * f t₀ y) - ∫ y, g (x₀ - y) * f t₀ y‖ ≤
      B * ∫ u, ‖f t₀ (u - (x₀ - p.2)) - f t₀ (u - 0)‖ := by
    have hc_var : ∀ w, ∫ y, g (w - y) * f t₀ y = ∫ z, g z * f t₀ (w - z) := fun w ↦ by
      simpa [sub_sub_self] using
        (integral_sub_left_eq_self (fun y ↦ g (w - y) * f t₀ y) volume w).symm
    have hi_var : ∀ w, Integrable (fun z ↦ g z * f t₀ (w - z)) volume := fun w ↦ by
      have := (Measure.measurePreserving_sub_left volume w).integrable_comp_emb
        (Homeomorph.subLeft w).measurableEmbedding (g := fun y ↦ g (w - y) * f t₀ y)
      simpa [Function.comp_def, sub_sub_self] using this.2 (hprod_int t₀ ht₀ w)
    have hdiff_int : Integrable (fun z ↦ ‖f t₀ (p.2 - z) - f t₀ (x₀ - z)‖) volume :=
      (((hf_int t₀ ht₀).comp_sub_left p.2).sub ((hf_int t₀ ht₀).comp_sub_left x₀)).norm
    have hchg : ∫ z, ‖f t₀ (p.2 - z) - f t₀ (x₀ - z)‖ =
        ∫ u, ‖f t₀ (u - (x₀ - p.2)) - f t₀ (u - 0)‖ := by
      rw [← integral_sub_left_eq_self (fun z ↦ ‖f t₀ (p.2 - z) - f t₀ (x₀ - z)‖) volume x₀]
      exact integral_congr_ae (.of_forall fun u ↦ by ring_nf)
    rw [hc_var p.2, hc_var x₀, ← integral_sub (hi_var p.2) (hi_var x₀)]
    simp_rw [← mul_sub]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) (hdiff_int.const_mul B) (.of_forall fun z ↦ ?_)).trans_eq
      (by rw [integral_const_mul, hchg]))
    change ‖g z * (f t₀ (p.2 - z) - f t₀ (x₀ - z))‖ ≤ B * ‖f t₀ (p.2 - z) - f t₀ (x₀ - z)‖
    rw [norm_mul, Real.norm_eq_abs (g z)]
    exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
  rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hb1 hb2)

private lemma hasDerivAt_f_time {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (s y : ℝ) : HasDerivAt (fun r ↦ f r y) (fderiv ℝ (Function.uncurry f) (s, y) (1, 0)) s := by
  have hfd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (s, y))
      ((fun r : ℝ ↦ (r, y)) s) := (hf.differentiable one_ne_zero (s, y)).hasFDerivAt
  have hemb : HasFDerivAt (fun r : ℝ ↦ (r, y))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const y s)
  simpa [Function.comp_def] using (hfd.comp s hemb).hasDerivAt

private lemma measureReal_withDensity_ofReal_eq {f : ℝ → ℝ} {s : Set ℝ}
    (hnn : ∀ y, 0 ≤ f y) (hs : MeasurableSet s) (hint : IntegrableOn f s volume) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (f y)).real s = ∫ y in s, f y := by
  rw [measureReal_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

private lemma cdf_realMeanFieldMeasure_eq_setIntegral {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsRealMeanFieldSolution T φ f) {s : ℝ} (hs : s ∈ Icc 0 T) (x : ℝ) :
    ProbabilityTheory.cdf (realMeanFieldMeasure f s) x = ∫ y in Iic x, f s y := by
  obtain ⟨hnn, -, hint, hnorm, -⟩ := hsol.2.2.2.2.1 s hs
  have : IsProbabilityMeasure (realMeanFieldMeasure f s) :=
    isProbabilityMeasure_withDensity_of_integral_eq_one hint (.of_forall hnn) hnorm
  rw [cdf_eq_real, realMeanFieldMeasure_def,
    measureReal_withDensity_ofReal_eq hnn measurableSet_Iic hint.integrableOn]

private lemma integral_quantile_interaction_eq {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsRealMeanFieldSolution T φ f) {s : ℝ} (hs : s ∈ Icc 0 T) (x : ℝ) :
    ∫ ξ in Icc 0 1, φ x (realMeanFieldQuantile f s ξ) = ∫ y, φ x y * f s y := by
  obtain ⟨hnn, -, hint, hnorm, -⟩ := hsol.2.2.2.2.1 s hs
  have : IsProbabilityMeasure (realMeanFieldMeasure f s) :=
    isProbabilityMeasure_withDensity_of_integral_eq_one hint (.of_forall hnn) hnorm
  have hmeas_x : Measurable (φ x) := hsol.2.1.comp (measurable_const.prodMk measurable_id)
  simp_rw [realMeanFieldQuantile_def]
  rw [integral_quantile_unitLabelMeasure (realMeanFieldMeasure f s) hmeas_x.aestronglyMeasurable,
    realMeanFieldMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal hint.aemeasurable (.of_forall hnn)]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

/-- Time-continuity on $[0, T]$ of the CDF $s \mapsto F_s(x)$ along `IsRealMeanFieldSolution`. -/
theorem continuousOn_cdf_realMeanFieldMeasure {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsRealMeanFieldSolution T φ f) (x : ℝ) :
    ContinuousOn (fun s ↦ ProbabilityTheory.cdf (realMeanFieldMeasure f s) x) (Icc 0 T) := by
  rcases hsol with ⟨hT, -, -, hf_cd, hdens, -, hdom, -⟩
  obtain ⟨G, hG_int, hG⟩ := hdom x
  have hf0_int : IntegrableOn (f 0) (Iic x) volume := (hdens 0 ⟨le_rfl, hT.le⟩).2.2.1.integrableOn
  have hf_cont : Continuous (Function.uncurry f) := hf_cd.continuous
  have hbound : ∀ s ∈ Icc 0 T, ∀ y ∈ Iic x, ‖f s y‖ ≤ ‖f 0 y‖ + T * G y := fun s hs y hy ↦ by
    have hG_nn : 0 ≤ G y := (norm_nonneg _).trans (hG 0 ⟨le_rfl, hT.le⟩ y hy)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 s)
      (fun r _ ↦ (hasDerivAt_f_time hf_cd r y).hasDerivWithinAt)
      (fun r hr ↦ hG r ⟨hr.1, hr.2.trans hs.2⟩ y hy) (convex_Icc 0 s)
      ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
    rw [sub_zero, Real.norm_of_nonneg hs.1] at hmvt
    nlinarith [norm_le_insert' (f s y) (f 0 y), hs.2]
  have hcont_int : ContinuousOn (fun s ↦ ∫ y in Iic x, f s y) (Icc 0 T) := fun t₀ _ ↦
    tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f 0 y‖ + T * G y)
      (.of_forall fun _ ↦
        (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by filter_upwards [self_mem_nhdsWithin] with s hs
          exact (ae_restrict_iff' measurableSet_Iic).2 (.of_forall fun y hy ↦ hbound s hs y hy))
      (hf0_int.norm.add (hG_int.const_mul T))
      ((ae_restrict_iff' measurableSet_Iic).2 (.of_forall fun _ _ ↦
        ((hf_cont.comp (continuous_id.prodMk continuous_const)).tendsto t₀).mono_left
          nhdsWithin_le_nhds))
  refine hcont_int.congr fun s hs ↦ ?_
  obtain ⟨hnn, -, hint, hnorm, -⟩ := hdens s hs
  have : IsProbabilityMeasure (realMeanFieldMeasure f s) :=
    isProbabilityMeasure_withDensity_of_integral_eq_one hint (.of_forall hnn) hnorm
  rw [cdf_eq_real, realMeanFieldMeasure_def,
    measureReal_withDensity_ofReal_eq hnn measurableSet_Iic hint.integrableOn]

/-- **Classical time derivative of the CDF on $(0, T)$.** Along an unbounded-domain mean-field
solution $f_t$, the cumulative distribution function $F_t(x)$ satisfies
$\partial_t F_t(x) = -f_t(x) \int_0^1 \phi(x, x_t(\xi))\,\mathrm{d}\xi$ at every $t \in (0, T)$. -/
theorem hasDerivAt_cdf_realMeanFieldMeasure {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsRealMeanFieldSolution T φ f) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ ProbabilityTheory.cdf (realMeanFieldMeasure f s) x)
      (-f t x * ∫ ξ in Icc 0 1, φ x (realMeanFieldQuantile f t ξ)) t := by
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hev : (fun s ↦ ProbabilityTheory.cdf (realMeanFieldMeasure f s) x) =ᶠ[𝓝 t]
      fun s ↦ ∫ y in Iic x, f s y := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact cdf_realMeanFieldMeasure_eq_setIntegral hsol (Ioo_subset_Icc_self hs) x
  have hpush := integral_quantile_interaction_eq hsol htI x
  rcases hsol with ⟨-, -, ⟨B₀, hB₀⟩, hf_cd, hdens, -, hdom, hJ_diff, hpde⟩
  obtain ⟨G, hG_int, hG⟩ := hdom x
  let F' : ℝ → ℝ → ℝ := fun s y ↦ fderiv ℝ (Function.uncurry f) (s, y) (1, 0)
  have hf_cont := hf_cd.continuous
  have hF'_cont : Continuous (Function.uncurry F') :=
    (hf_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨hF't_int, hd_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := F') (s := Ioo 0 T) (Ioo_mem_nhds ht.1 ht.2)
    (.of_forall fun _ ↦ (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (hdens t htI).2.2.1.integrableOn
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Iic).2
      (.of_forall fun y hy s hs ↦ hG s (Ioo_subset_Icc_self hs) y hy))
    hG_int (.of_forall fun y s _ ↦ hasDerivAt_f_time hf_cd s y)
  let J : ℝ → ℝ := fun z ↦ f t z * ∫ y, φ z y * f t y
  have hnegJ_deriv : ∀ z ∈ Iic x, HasDerivAt (fun w ↦ -J w) (F' t z) z := fun z _ ↦ by
    have hF't_eq : F' t z = -deriv J z := (hasDerivAt_f_time hf_cd t z).unique (hpde t htI z)
    rw [hF't_eq]; exact (hJ_diff t htI z).hasDerivAt.neg
  obtain ⟨hft_nn, -, hft_int, hft_norm, hft_bot⟩ := hdens t htI
  let B : ℝ := max B₀ 0
  have hJ_bot : Tendsto (fun w ↦ -J w) atBot (𝓝 0) := by
    have h0 : Tendsto J atBot (𝓝 0) := by
      refine squeeze_zero_norm (fun z ↦ ?_) (by simpa using hft_bot.norm.mul_const B)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (.of_forall fun _ ↦ norm_nonneg _) (hft_int.const_mul B) (.of_forall fun y ↦ ?_)).trans_eq
        (by rw [integral_const_mul, hft_norm, mul_one]))
      change ‖φ z y * f t y‖ ≤ B * f t y
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hft_nn y)]
      exact mul_le_mul_of_nonneg_right ((hB₀ z y).trans (le_max_left _ _)) (hft_nn y)
    simpa using h0.neg
  have hint_eq := integral_Iic_of_hasDerivAt_of_tendsto' hnegJ_deriv hF't_int hJ_bot
  rw [sub_zero] at hint_eq
  refine (hd_int.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hint_eq, hpush]; dsimp [J]; ring

/-- **Scalar distributional time derivative of the CDF on $(0, T)$.** -/
theorem hasWeakLineDerivOn_cdf_realMeanFieldMeasure {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsRealMeanFieldSolution T φ f) (x : ℝ) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ProbabilityTheory.cdf (realMeanFieldMeasure f t) x)
      (fun t ↦ -f t x * ∫ ξ in Icc 0 1, φ x (realMeanFieldQuantile f t ξ)) 1 := by
  have hu_cont := (continuousOn_cdf_realMeanFieldMeasure hsol x).mono Ioo_subset_Icc_self
  have hV_cont : ContinuousOn (fun t ↦ -f t x * ∫ y, φ x y * f t y) (Ioo 0 T) :=
    ((hsol.2.2.2.1.continuous.comp (continuous_id.prodMk continuous_const)).neg.continuousOn).mul
      (hsol.2.2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ ht ↦ ⟨Ioo_subset_Icc_self ht, mem_univ x⟩)
  have hrhs_eq : EqOn (fun t ↦ -f t x * ∫ ξ in Icc 0 1, φ x (realMeanFieldQuantile f t ξ))
      (fun t ↦ -f t x * ∫ y, φ x y * f t y) (Ioo 0 T) := fun t ht ↦ by
    dsimp only; rw [integral_quantile_interaction_eq hsol (Ioo_subset_Icc_self ht) x]
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hu_cont.locallyIntegrableOn measurableSet_Ioo)
    ((hV_cont.congr hrhs_eq).locallyIntegrableOn measurableSet_Ioo) fun t ht ↦ ?_
  simpa using (hasDerivAt_cdf_realMeanFieldMeasure hsol x ht).hasFDerivAt.hasLineDerivAt 1

/-- Time-continuity on $[0, T]$ of the quantile trajectory $t \mapsto x_t(\xi)$ for every interior
label $\xi \in (0, 1)$. -/
theorem continuousOn_realMeanFieldQuantile {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsRealMeanFieldSolution T φ f) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) :
    ContinuousOn (fun t ↦ realMeanFieldQuantile f t ξ) (Icc 0 T) := by
  let q : ℝ → ℝ := fun s ↦ realMeanFieldQuantile f s ξ
  let F : ℝ → ℝ → ℝ := fun s z ↦ ProbabilityTheory.cdf (realMeanFieldMeasure f s) z
  have hinv : ∀ s ∈ Icc 0 T, StrictMono (F s) ∧ F s (q s) = ξ := fun s hs ↦ by
    obtain ⟨-, hpos, hint, hnorm, -⟩ := hsol.2.2.2.2.1 s hs
    obtain ⟨-, -, hstrict, -, hcdf_q, -⟩ :=
      strictMono_cdf_and_quantile_inv_of_ae_pos_density hint hpos hnorm
    exact ⟨hstrict, hcdf_q ξ hξ⟩
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hlt1 : F t (q t - ε / 2) < ξ := (hinv t ht).2 ▸ (hinv t ht).1 (by linarith)
  have hlt2 : ξ < F t (q t + ε / 2) := (hinv t ht).2 ▸ (hinv t ht).1 (by linarith)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.1
    (continuousOn_cdf_realMeanFieldMeasure hsol (q t - ε / 2) t ht) (ξ - F t (q t - ε / 2))
    (sub_pos.2 hlt1)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.1
    (continuousOn_cdf_realMeanFieldMeasure hsol (q t + ε / 2) t ht) (F t (q t + ε / 2) - ξ)
    (sub_pos.2 hlt2)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {s} hsI hs_dist ↦ ?_⟩
  have hs1_raw := hb₁ hsI (lt_of_lt_of_le hs_dist (min_le_left _ _))
  have hs2_raw := hb₂ hsI (lt_of_lt_of_le hs_dist (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at hs1_raw hs2_raw
  have hs1 : F s (q t - ε / 2) < F s (q s) := by linarith [(hinv s hsI).2, hs1_raw.2]
  have hs2 : F s (q s) < F s (q t + ε / 2) := by linarith [(hinv s hsI).2, hs2_raw.1]
  have hx1 : q t - ε / 2 < q s := by by_contra! hle; linarith [(hinv s hsI).1.monotone hle]
  have hx2 : q s < q t + ε / 2 := by by_contra! hge; linarith [(hinv s hsI).1.monotone hge]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_cdf_along_line {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsRealMeanFieldSolution T φ f) (x₀ c t₀ : ℝ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 T) :
    let γ := fun r ↦ x₀ + c * (r - t₀)
    HasDerivAt (fun r ↦ ProbabilityTheory.cdf (realMeanFieldMeasure f r) (γ r))
      (f r₀ (γ r₀) * (c - ∫ y, φ (γ r₀) y * f r₀ y)) r₀ := by
  intro γ
  let F : ℝ → ℝ → ℝ := fun r z ↦ ProbabilityTheory.cdf (realMeanFieldMeasure f r) z
  let z₀ : ℝ := γ r₀
  have hd_time := hasDerivAt_cdf_realMeanFieldMeasure hsol z₀ hr₀
  rw [integral_quantile_interaction_eq hsol (Ioo_subset_Icc_self hr₀) z₀] at hd_time
  have hf_cont : Continuous (Function.uncurry f) := hsol.2.2.2.1.continuous
  have hd_space : HasDerivAt (fun r ↦ F r (γ r) - F r z₀) (c * f r₀ z₀) r₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun η hη ↦ ?_
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.1 (hf_cont.continuousAt (x := (r₀, z₀)))
      (η / (|c| + 1)) (div_pos hη (by positivity))
    let δ₂ : ℝ := δ₁ / (|c| + 1)
    have hδ₂ : 0 < δ₂ := div_pos hδ₁ (by positivity)
    have h1 : ∀ᶠ h in 𝓝 (0 : ℝ), r₀ + h ∈ Ioo 0 T := by
      have hc0 : Continuous (fun h : ℝ ↦ r₀ + h) := by fun_prop
      have hc : Tendsto (fun h : ℝ ↦ r₀ + h) (𝓝 0) (𝓝 r₀) := by simpa using hc0.tendsto 0
      exact hc.eventually (Ioo_mem_nhds hr₀.1 hr₀.2)
    have h2 : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < min δ₁ δ₂ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₁ hδ₂)] with h hh
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    filter_upwards [h1.and h2] with h ⟨hrh, hh⟩
    obtain ⟨hnn, -, hint, hnorm, -⟩ := hsol.2.2.2.2.1 (r₀ + h) (Ioo_subset_Icc_self hrh)
    have : IsProbabilityMeasure (realMeanFieldMeasure f (r₀ + h)) :=
      isProbabilityMeasure_withDensity_of_integral_eq_one hint (.of_forall hnn) hnorm
    have hγ_sub : γ (r₀ + h) - z₀ = c * h := by dsimp [γ, z₀]; ring
    have hcdf_diff := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity
      (realMeanFieldMeasure_def f (r₀ + h)) hint.aemeasurable (.of_forall hnn) z₀ (γ (r₀ + h))
    have hfr_cont : Continuous (f (r₀ + h)) := hf_cont.comp (continuous_const.prodMk continuous_id)
    have hrem : (F (r₀ + h) (γ (r₀ + h)) - F (r₀ + h) z₀) - (F r₀ z₀ - F r₀ z₀) -
        h • (c * f r₀ z₀) = ∫ y in z₀..γ (r₀ + h), (f (r₀ + h) y - f r₀ z₀) := by
      rw [sub_self, sub_zero, hcdf_diff,
        intervalIntegral.integral_sub (hfr_cont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, hγ_sub]; ring
    have hbound_y : ∀ y ∈ Set.uIoc z₀ (γ (r₀ + h)),
        ‖f (r₀ + h) y - f r₀ z₀‖ ≤ η / (|c| + 1) := fun y hy ↦ by
      have hh₁ : |h| < δ₁ := lt_of_lt_of_le hh (min_le_left _ _)
      have hh₂ : |h| < δ₂ := lt_of_lt_of_le hh (min_le_right _ _)
      have hch : |c * h| < δ₁ := by
        rw [abs_mul]
        have hlt2 := mul_lt_mul_of_pos_left hh₂ (by positivity : 0 < |c| + 1)
        rw [mul_div_cancel₀ δ₁ (by positivity)] at hlt2
        nlinarith [abs_nonneg h]
      have hy_dist : dist y z₀ < δ₁ := by
        rw [Real.dist_eq]
        have h1' : |y - z₀| ≤ |γ (r₀ + h) - z₀| := by
          rcases Set.mem_uIcc.1 (Set.uIoc_subset_uIcc hy) with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        exact (h1'.trans_eq (congrArg abs hγ_sub)).trans_lt hch
      have hp : dist (r₀ + h, y) (r₀, z₀) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left]; exact max_lt hh₁ hy_dist
      simpa [dist_eq_norm] using (hball₁ hp).le
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_y
    rw [hγ_sub, abs_mul] at hint_le; rw [hrem, Real.norm_eq_abs h]
    have hle : (η / (|c| + 1)) * |c| ≤ η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [hη]
    nlinarith [hint_le, abs_nonneg h]
  refine ((hd_time.add hd_space).congr_of_eventuallyEq
    (.of_forall fun r ↦ by dsimp; ring)).congr_deriv ?_
  dsimp [z₀]; ring

/-- **Classical pointwise derivative of `realMeanFieldQuantile` via barrier comparison.** For every
mean-field solution $f_t$ (even where $f_t(x_t(\xi)) = 0$) and every $\xi \in (0, 1)$,
$\partial_t x_t(\xi) = \int_0^1 \phi(x_t(\xi), x_t(z))\,\mathrm{d}z$ holds classically at every
interior time $t \in (0, T)$. -/
theorem hasDerivAt_realMeanFieldQuantile {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsRealMeanFieldSolution T φ f) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ realMeanFieldQuantile f s ξ)
      (∫ z in Icc 0 1, φ (realMeanFieldQuantile f t ξ) (realMeanFieldQuantile f t z)) t := by
  let q : ℝ → ℝ := fun s ↦ realMeanFieldQuantile f s ξ
  let x₀ : ℝ := q t
  let V : ℝ → ℝ → ℝ := fun r z ↦ ∫ y, φ z y * f r y
  let F : ℝ → ℝ → ℝ := fun r z ↦ ProbabilityTheory.cdf (realMeanFieldMeasure f r) z
  have hinv : ∀ s ∈ Icc 0 T, StrictMono (F s) ∧ F s (q s) = ξ := fun s hs ↦ by
    obtain ⟨-, hpos, hint, hnorm, -⟩ := hsol.2.2.2.2.1 s hs
    obtain ⟨-, -, hstrict, -, hcdf_q, -⟩ :=
      strictMono_cdf_and_quantile_inv_of_ae_pos_density hint hpos hnorm
    exact ⟨hstrict, hcdf_q ξ hξ⟩
  have hV_cat : ContinuousAt (fun p : ℝ × ℝ ↦ V p.1 p.2) (t, x₀) :=
    (hsol.2.2.2.2.2.1.mono (prod_mono_left Ioo_subset_Icc_self)).continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
  rw [integral_quantile_interaction_eq hsol (Ioo_subset_Icc_self ht) x₀,
    hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let ε' : ℝ := ε / 2
  let c₁ : ℝ := V t x₀ + ε'; let c₂ : ℝ := V t x₀ - ε'
  let γ₁ : ℝ → ℝ := fun r ↦ x₀ + c₁ * (r - t); let γ₂ : ℝ → ℝ := fun r ↦ x₀ + c₂ * (r - t)
  have hV_comp : ∀ c : ℝ, ContinuousAt (fun r ↦ V r (x₀ + c * (r - t))) t := fun c ↦
    ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ V p.1 p.2)
      (f := fun r : ℝ ↦ (r, x₀ + c * (r - t))) (by simpa using hV_cat)
      (Continuous.continuousAt (by fun_prop))
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.1 (hV_comp c₁) ε' (half_pos hε)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.1 (hV_comp c₂) ε' (half_pos hε)
  let δ : ℝ := min (min (t / 2) ((T - t) / 2)) (min δ₁ δ₂)
  have hδ : 0 < δ :=
    lt_min (lt_min (half_pos ht.1) (half_pos (sub_pos.2 ht.2))) (lt_min hδ₁ hδ₂)
  let D : Set ℝ := Ioo (t - δ) (t + δ)
  have hD_sub : D ⊆ Ioo 0 T := fun r hr ↦
    ⟨by linarith [hr.1, ht.1, (min_le_left _ _ |>.trans (min_le_left _ _) : δ ≤ t / 2)],
      by linarith [hr.2, ht.2, (min_le_left _ _ |>.trans (min_le_right _ _) : δ ≤ (T - t) / 2)]⟩
  have hD_int : interior D = D := isOpen_Ioo.interior_eq
  let H₁ : ℝ → ℝ := fun r ↦ F r (γ₁ r); let H₂ : ℝ → ℝ := fun r ↦ F r (γ₂ r)
  have hH₁_hd : ∀ r ∈ D, HasDerivAt H₁ (f r (γ₁ r) * (c₁ - V r (γ₁ r))) r :=
    fun r hr ↦ hasDerivAt_cdf_along_line hsol x₀ c₁ t (hD_sub hr)
  have hH₂_hd : ∀ r ∈ D, HasDerivAt H₂ (f r (γ₂ r) * (c₂ - V r (γ₂ r))) r :=
    fun r hr ↦ hasDerivAt_cdf_along_line hsol x₀ c₂ t (hD_sub hr)
  have hH₁_mono : MonotoneOn H₁ D := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
      (fun r hr ↦ (hH₁_hd r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hH₁_hd r (hD_int ▸ hr)).hasDerivWithinAt) fun r hr ↦ ?_
    have hrD : r ∈ D := hD_int ▸ hr
    have hr_dist : dist r t < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      have : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith [hrD.1], by linarith [hrD.2]⟩
    have hv : |V r (γ₁ r) - V t x₀| < ε' := by simpa [Real.dist_eq, γ₁] using hb₁ hr_dist
    exact mul_nonneg ((hsol.2.2.2.2.1 r (Ioo_subset_Icc_self (hD_sub hrD))).1 (γ₁ r))
      (by dsimp [c₁]; linarith [(abs_lt.1 hv).2])
  have hH₂_anti : AntitoneOn H₂ D := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
      (fun r hr ↦ (hH₂_hd r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hH₂_hd r (hD_int ▸ hr)).hasDerivWithinAt) fun r hr ↦ ?_
    have hrD : r ∈ D := hD_int ▸ hr
    have hr_dist : dist r t < δ₂ := by
      rw [Real.dist_eq, abs_lt]
      have : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hrD.1], by linarith [hrD.2]⟩
    have hv : |V r (γ₂ r) - V t x₀| < ε' := by simpa [Real.dist_eq, γ₂] using hb₂ hr_dist
    exact mul_nonpos_of_nonneg_of_nonpos
      ((hsol.2.2.2.2.1 r (Ioo_subset_Icc_self (hD_sub hrD))).1 (γ₂ r))
      (by dsimp [c₂]; linarith [(abs_lt.1 hv).1])
  have htD : t ∈ D := ⟨by linarith, by linarith⟩
  have hH₁_t : H₁ t = ξ := by simp [H₁, γ₁, x₀, (hinv t (Ioo_subset_Icc_self ht)).2]
  have hH₂_t : H₂ t = ξ := by simp [H₂, γ₂, x₀, (hinv t (Ioo_subset_Icc_self ht)).2]
  refine ⟨δ, hδ, fun {s} hst hs_dist ↦ ?_⟩
  have hsD : s ∈ D := by
    rw [Real.dist_eq, abs_lt] at hs_dist; exact ⟨by linarith [hs_dist.1], by linarith [hs_dist.2]⟩
  obtain ⟨hs_mono, hs_inv⟩ := hinv s (Ioo_subset_Icc_self (hD_sub hsD))
  have hs_ne : s ≠ t := hst
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  · have hpos : 0 < t - s := sub_pos.2 hlt
    have hle1 : γ₁ s ≤ q s := hs_mono.le_iff_le.1 ((hH₁_mono hsD htD hlt.le).trans_eq
      (hH₁_t.trans hs_inv.symm))
    have hle2 : q s ≤ γ₂ s := hs_mono.le_iff_le.1 ((hs_inv.trans hH₂_t.symm).le.trans
      (hH₂_anti hsD htD hlt.le))
    have hdiv_eq : slope q t s = (x₀ - q s) / (t - s) := by
      simp only [slope_def_field, x₀]; field_simp [sub_ne_zero.2 hs_ne, hpos.ne']; ring
    have hlo : c₂ ≤ (x₀ - q s) / (t - s) := (le_div_iff₀ hpos).2 (by dsimp [γ₂] at hle2; linarith)
    have hhi : (x₀ - q s) / (t - s) ≤ c₁ := (div_le_iff₀ hpos).2 (by dsimp [γ₁] at hle1; linarith)
    rw [hdiv_eq, Real.dist_eq, abs_lt]; dsimp [c₁, c₂, ε'] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  · have hpos : 0 < s - t := sub_pos.2 hgt
    have hle1 : q s ≤ γ₁ s := hs_mono.le_iff_le.1 ((hs_inv.trans hH₁_t.symm).le.trans
      (hH₁_mono htD hsD hgt.le))
    have hle2 : γ₂ s ≤ q s := hs_mono.le_iff_le.1 ((hH₂_anti htD hsD hgt.le).trans_eq
      (hH₂_t.trans hs_inv.symm))
    have hdiv_eq : slope q t s = (q s - x₀) / (s - t) := by simp [slope_def_field, x₀]
    have hlo : c₂ ≤ (q s - x₀) / (s - t) := (le_div_iff₀ hpos).2 (by dsimp [γ₂] at hle2; linarith)
    have hhi : (q s - x₀) / (s - t) ≤ c₁ := (div_le_iff₀ hpos).2 (by dsimp [γ₁] at hle1; linarith)
    rw [hdiv_eq, Real.dist_eq, abs_lt]; dsimp [c₁, c₂, ε'] at hlo hhi
    exact ⟨by linarith, by linarith⟩

/-- **Unbounded-domain quantile reduction.** Given any solution $f_t$ of the
mean-field aggregation equation on $[0, T] \times \mathbb{R}$, for every interior label
$\xi \in (0, 1)$ the inverse-CDF trajectory $x_t(\xi) = F_t^{-1}(\xi)$ satisfies the continuum-limit
integro-differential equation
$\partial_t x(t, \xi) = \int_0^1 \phi(x(t, \xi), x(t, z))\,\mathrm{d}z$ classically at every
$t \in (0, T)$, almost everywhere on $[0, T]$, and in the scalar distributional sense on $(0, T)$,
and is continuous on $[0, T]$. -/
theorem realMeanFieldQuantile_solves_continuumLimit {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsRealMeanFieldSolution T φ f) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) :
    (∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ realMeanFieldQuantile f s ξ)
        (∫ z in Icc 0 1, φ (realMeanFieldQuantile f t ξ) (realMeanFieldQuantile f t z)) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ realMeanFieldQuantile f s ξ)
        (∫ z in Icc 0 1, φ (realMeanFieldQuantile f t ξ) (realMeanFieldQuantile f t z)) t) ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ realMeanFieldQuantile f t ξ)
      (fun t ↦ ∫ z in Icc 0 1,
        φ (realMeanFieldQuantile f t ξ) (realMeanFieldQuantile f t z)) 1 ∧
    ContinuousOn (fun t ↦ realMeanFieldQuantile f t ξ) (Icc 0 T) := by
  have hpt : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ realMeanFieldQuantile f s ξ)
      (∫ z in Icc 0 1, φ (realMeanFieldQuantile f t ξ) (realMeanFieldQuantile f t z)) t :=
    fun _ ht ↦ hasDerivAt_realMeanFieldQuantile hsol hξ ht
  have ht_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioo 0 T :=
    (Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0 : ℝ) T =ᵐ[volume] Icc 0 T)).symm ▸
      ae_restrict_mem measurableSet_Ioo
  have hae := ht_mem.mono fun t ht ↦ hpt t ht
  have hcont := continuousOn_realMeanFieldQuantile hsol hξ
  let q : ℝ → ℝ := fun t ↦ realMeanFieldQuantile f t ξ
  have hV_cont : ContinuousOn (fun t ↦ ∫ y, φ (q t) y * f t y) (Ioo 0 T) :=
    hsol.2.2.2.2.2.1.comp (continuousOn_id.prodMk (hcont.mono Ioo_subset_Icc_self))
      fun _ ht ↦ ⟨Ioo_subset_Icc_self ht, mem_univ _⟩
  have hV_eq : EqOn (fun t ↦ ∫ z in Icc 0 1, φ (q t) (realMeanFieldQuantile f t z))
      (fun t ↦ ∫ y, φ (q t) y * f t y) (Ioo 0 T) := fun t ht ↦
    integral_quantile_interaction_eq hsol (Ioo_subset_Icc_self ht) (q t)
  refine ⟨hpt, hae, TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    ((hcont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
    ((hV_cont.congr hV_eq).locallyIntegrableOn measurableSet_Ioo)
    (fun t ht ↦ by simpa using (hpt t ht).hasFDerivAt.hasLineDerivAt 1), hcont⟩

/-- Almost-everywhere label corollary of `realMeanFieldQuantile_solves_continuumLimit` with respect
to `unitLabelMeasure` on $[0, 1]$. -/
theorem ae_unitLabelMeasure_realMeanFieldQuantile_solves_continuumLimit
    {T : ℝ} {φ f : ℝ → ℝ → ℝ} (hsol : IsRealMeanFieldSolution T φ f) :
    ∀ᵐ ξ ∂unitLabelMeasure,
      (∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ realMeanFieldQuantile f s ξ)
          (∫ z in Icc 0 1, φ (realMeanFieldQuantile f t ξ) (realMeanFieldQuantile f t z)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun s ↦ realMeanFieldQuantile f s ξ)
          (∫ z in Icc 0 1, φ (realMeanFieldQuantile f t ξ) (realMeanFieldQuantile f t z)) t) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ realMeanFieldQuantile f t ξ)
        (fun t ↦ ∫ z in Icc 0 1,
          φ (realMeanFieldQuantile f t ξ) (realMeanFieldQuantile f t z)) 1 ∧
      ContinuousOn (fun t ↦ realMeanFieldQuantile f t ξ) (Icc 0 T) := by
  have hmem : ∀ᵐ ξ ∂unitLabelMeasure, ξ ∈ Ioo 0 1 := by
    rw [unitLabelMeasure_def, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  exact hmem.mono fun _ hξ ↦ realMeanFieldQuantile_solves_continuumLimit hsol hξ

private lemma isRealMeanFieldSolution_translating_of_density {T : ℝ} (hT : 0 < T) {f₀ : ℝ → ℝ}
    (hf₀_cd : ContDiff ℝ 1 f₀) (hf₀_nn : ∀ u, 0 ≤ f₀ u) (hf₀_pos : ∀ᵐ u ∂volume, 0 < f₀ u)
    (hf₀_int : Integrable f₀ volume) (hf₀_norm : ∫ u, f₀ u = 1) (hf₀_bot : Tendsto f₀ atBot (𝓝 0))
    (hf₀_dom : ∃ G : ℝ → ℝ, Integrable G volume ∧
      ∀ t ∈ Icc 0 T, ∀ y : ℝ, ‖deriv f₀ (y - t)‖ ≤ G y) :
    IsRealMeanFieldSolution T (fun _ _ ↦ 1) (fun t x ↦ f₀ (x - t)) := by
  obtain ⟨G, hG_int, hG⟩ := hf₀_dom
  have hint_shift : ∀ t : ℝ, ∫ y, (1 : ℝ) * f₀ (y - t) = 1 := fun t ↦ by
    simp only [one_mul]; rw [integral_sub_right_eq_self f₀ t]; exact hf₀_norm
  have hdt_lem : ∀ y t : ℝ, HasDerivAt (fun s ↦ f₀ (y - s)) (-deriv f₀ (y - t)) t := fun y t ↦ by
    have h1 := (hf₀_cd.differentiable one_ne_zero (y - t)).hasDerivAt.hasFDerivAt
    have h2 := ((hasDerivAt_const t y).sub (hasDerivAt_id t)).hasFDerivAt
    simpa [Function.comp_def] using (h1.comp t h2).hasDerivAt
  refine ⟨hT, measurable_const, ⟨1, fun _ _ ↦ by norm_num⟩,
    hf₀_cd.comp (contDiff_snd.sub contDiff_fst), fun t _ ↦ ?_, ?_, fun x ↦ ⟨G, hG_int.integrableOn,
      fun t ht y _ ↦ ?_⟩, fun t _ ↦ ?_, fun t _ x ↦ ?_⟩
  · refine ⟨fun x ↦ hf₀_nn (x - t), ?_, hf₀_int.comp_sub_right t, ?_,
      hf₀_bot.comp (tendsto_id.atBot_add tendsto_const_nhds)⟩
    · simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right volume (-t)).quasiMeasurePreserving.ae hf₀_pos
    · rw [integral_sub_right_eq_self f₀ t]; exact hf₀_norm
  · rw [show (fun p : ℝ × ℝ ↦ ∫ y, (1 : ℝ) * f₀ (y - p.1)) = fun _ ↦ (1 : ℝ) from
      funext fun p ↦ hint_shift p.1]
    exact continuousOn_const
  · rw [(hasDerivAt_f_time (f := fun s z ↦ f₀ (z - s))
      (hf₀_cd.comp (contDiff_snd.sub contDiff_fst)) t y).unique (hdt_lem y t), norm_neg]
    exact hG t ht y
  · simp_rw [hint_shift t, mul_one]
    exact (hf₀_cd.comp (contDiff_id.sub contDiff_const)).differentiable one_ne_zero
  · simp_rw [hint_shift t, mul_one]
    have hdx : HasDerivAt (fun z ↦ f₀ (z - t)) (deriv f₀ (x - t)) x := by
      have h1 := (hf₀_cd.differentiable one_ne_zero (x - t)).hasDerivAt.hasFDerivAt
      have h2 := ((hasDerivAt_id x).sub_const t).hasFDerivAt
      simpa [Function.comp_def] using (h1.comp x h2).hasDerivAt
    rw [hdx.deriv]; exact hdt_lem x t

private lemma exp_neg_sub_sq_le {T t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) :
    Real.exp (-(y - t) ^ 2) ≤ Real.exp (T ^ 2) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
  rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
  nlinarith [ht.1, ht.2, sq_nonneg (y - 2 * t)]

/-- **Non-stationary Gaussian mean-field evolution witness.** Under constant unit drift
$\phi(x, y) = 1$, the translating Gaussian density $f_t(x) = \pi^{-1/2} e^{-(x - t)^2}$ satisfies
`IsRealMeanFieldSolution` on $[0, T]$ for every $T > 0$. -/
theorem isRealMeanFieldSolution_translating_gaussian {T : ℝ} (hT : 0 < T) :
    IsRealMeanFieldSolution T (fun _ _ ↦ 1) (fun t x ↦ gaussianInitialDensity (x - t)) := by
  have hcd : ContDiff ℝ 1 gaussianInitialDensity := by
    change ContDiff ℝ 1 (fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)); fun_prop
  have hbot : Tendsto gaussianInitialDensity atBot (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ ↦ -x ^ 2) atBot atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_neg_atBot_atTop |>.congr fun x ↦ by simp)
    rw [show gaussianInitialDensity = fun x ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) from rfl]
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt Real.pi)⁻¹
  let C : ℝ := 2 * (Real.sqrt Real.pi)⁻¹ * Real.exp (T ^ 2)
  let G : ℝ → ℝ := fun y ↦ C * (|y| ^ 1 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) +
    C * T * (|y| ^ 0 * Real.exp (-(1 / 2 : ℝ) * y ^ 2))
  refine isRealMeanFieldSolution_translating_of_density hT hcd
    (fun u ↦ (gaussianInitialDensity_pos u).le) (.of_forall gaussianInitialDensity_pos)
    integrable_gaussianInitialDensity integral_gaussianInitialDensity hbot
    ⟨G, ((integrable_abs_pow_mul_exp_mul_sq (by positivity) 1).const_mul C).add
      ((integrable_abs_pow_mul_exp_mul_sq (by positivity) 0).const_mul (C * T)), fun t ht y ↦ ?_⟩
  rw [(hasDerivAt_gaussianInitialDensity (y - t)).deriv, Real.norm_eq_abs]
  have hyt : |y - t| ≤ |y| + T := (abs_sub _ _).trans (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
  have hexp := exp_neg_sub_sq_le ht y
  have habs : |-2 * (Real.sqrt Real.pi)⁻¹ * (y - t) * Real.exp (-(y - t) ^ 2)| =
      2 * (Real.sqrt Real.pi)⁻¹ * |y - t| * Real.exp (-(y - t) ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]; ring
  rw [habs]
  calc 2 * (Real.sqrt Real.pi)⁻¹ * |y - t| * Real.exp (-(y - t) ^ 2)
      ≤ 2 * (Real.sqrt Real.pi)⁻¹ * (|y| + T) *
          (Real.exp (T ^ 2) * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hyt (by positivity)) hexp
          (Real.exp_pos _).le (by positivity)
    _ = G y := by dsimp [G, C]; ring

/-- **Non-stationary bimodal mean-field evolution witness.** Under constant unit drift
$\phi(x, y) = 1$, the translating bimodal density
$f_t(x) = 2\pi^{-1/2} (x - t)^2 e^{-(x - t)^2}$ satisfies `IsRealMeanFieldSolution` on $[0, T]$ for
every $T > 0$, vanishing along the moving nodal line $x = t$ while remaining strictly positive
almost everywhere. -/
theorem isRealMeanFieldSolution_translating_bimodal {T : ℝ} (hT : 0 < T) :
    IsRealMeanFieldSolution T (fun _ _ ↦ 1) (fun t x ↦ bimodalInitialDensity (x - t)) := by
  have hcd : ContDiff ℝ 1 bimodalInitialDensity := by
    change ContDiff ℝ 1 (fun x : ℝ ↦ 2 * (Real.sqrt Real.pi)⁻¹ * x ^ 2 * Real.exp (-x ^ 2))
    fun_prop
  have hbot : Tendsto bimodalInitialDensity atBot (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ (2 : ℝ) * Real.exp (-1 * x ^ 2)) atTop (𝓝 0) :=
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg zero_lt_one 2).tendsto_zero_of_tendsto
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)))
    have h1 : Tendsto (fun x : ℝ ↦ bimodalInitialDensity (-x)) atTop (𝓝 0) := by
      have heq : (fun x : ℝ ↦ bimodalInitialDensity (-x)) =
          fun x ↦ (2 * (Real.sqrt Real.pi)⁻¹) * (x ^ (2 : ℝ) * Real.exp (-1 * x ^ 2)) :=
        funext fun x ↦ by rw [bimodalInitialDensity_def, Real.rpow_two]; ring_nf
      rw [heq]; simpa using h0.const_mul (2 * (Real.sqrt Real.pi)⁻¹)
    simpa [Function.comp_def] using h1.comp tendsto_neg_atBot_atTop
  let C : ℝ := 4 * (Real.sqrt Real.pi)⁻¹ * Real.exp (T ^ 2)
  let G : ℝ → ℝ := fun y ↦ C * (|y| ^ 1 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) +
    4 * C * (|y| ^ 3 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) +
    C * (T + 4 * T ^ 3) * (|y| ^ 0 * Real.exp (-(1 / 2 : ℝ) * y ^ 2))
  have hG_int : Integrable G volume :=
    (((integrable_abs_pow_mul_exp_mul_sq (by positivity) 1).const_mul C).add
      ((integrable_abs_pow_mul_exp_mul_sq (by positivity) 3).const_mul (4 * C))).add
      ((integrable_abs_pow_mul_exp_mul_sq (by positivity) 0).const_mul (C * (T + 4 * T ^ 3)))
  refine isRealMeanFieldSolution_translating_of_density hT hcd bimodalInitialDensity_nonneg
    ae_pos_bimodalInitialDensity integrable_bimodalInitialDensity integral_bimodalInitialDensity
    hbot ⟨G, hG_int, fun t ht y ↦ ?_⟩
  rw [(hasDerivAt_bimodalInitialDensity (y - t)).deriv, Real.norm_eq_abs]
  have hyt : |y - t| ≤ |y| + T := (abs_sub _ _).trans (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
  have hpoly : |2 * (y - t) - 2 * (y - t) ^ 3| ≤ 2 * (|y| + T + 4 * |y| ^ 3 + 4 * T ^ 3) := by
    have hc3 : (|y| + T) ^ 3 ≤ 4 * |y| ^ 3 + 4 * T ^ 3 := by
      nlinarith [abs_nonneg y, hT.le, sq_nonneg (|y| - T),
        mul_nonneg (abs_nonneg y) (sq_nonneg (|y| - T)), mul_nonneg hT.le (sq_nonneg (|y| - T))]
    have hpow3 : |(y - t) ^ 3| ≤ 4 * |y| ^ 3 + 4 * T ^ 3 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hyt 3).trans hc3
    have hsub := abs_sub (2 * (y - t)) (2 * (y - t) ^ 3)
    simp only [abs_mul, Nat.abs_ofNat] at hsub; linarith
  have hexp := exp_neg_sub_sq_le ht y
  have habs : |2 * (Real.sqrt Real.pi)⁻¹ * (2 * (y - t) - 2 * (y - t) ^ 3) *
      Real.exp (-(y - t) ^ 2)| =
      2 * (Real.sqrt Real.pi)⁻¹ * |2 * (y - t) - 2 * (y - t) ^ 3| *
        Real.exp (-(y - t) ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
  rw [habs]
  calc 2 * (Real.sqrt Real.pi)⁻¹ * |2 * (y - t) - 2 * (y - t) ^ 3| * Real.exp (-(y - t) ^ 2)
      ≤ 2 * (Real.sqrt Real.pi)⁻¹ * (2 * (|y| + T + 4 * |y| ^ 3 + 4 * T ^ 3)) *
          (Real.exp (T ^ 2) * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity)) hexp
          (Real.exp_pos _).le (by positivity)
    _ = G y := by dsimp [G, C]; ring

/-- At the median $\xi = \frac{1}{2}$, the translating bimodal solution has quantile trajectory
$x_t(\frac{1}{2}) = t$, where the density $f_t(t) = 0$ vanishes identically while $x_t(\frac{1}{2})$
smoothly evolves at unit speed. -/
theorem realMeanFieldQuantile_translating_bimodal_half (t : ℝ) :
    bimodalInitialDensity (t - t) = 0 ∧
      realMeanFieldQuantile (fun s x ↦ bimodalInitialDensity (x - s)) t (1 / 2) = t := by
  refine ⟨by simp, ?_⟩
  let ft : ℝ → ℝ := fun x ↦ bimodalInitialDensity (x - t)
  have hft_int : Integrable ft volume := integrable_bimodalInitialDensity.comp_sub_right t
  have hft_pos : ∀ᵐ x ∂volume, 0 < ft x := by
    simpa only [ft, sub_eq_add_neg] using
      (measurePreserving_add_right volume (-t)).quasiMeasurePreserving.ae
        ae_pos_bimodalInitialDensity
  have hft_norm : ∫ x, ft x = 1 := by
    dsimp [ft]; rw [integral_sub_right_eq_self bimodalInitialDensity t,
      integral_bimodalInitialDensity]
  obtain ⟨hprob, -, -, -, -, hq_cdf⟩ :=
    strictMono_cdf_and_quantile_inv_of_ae_pos_density hft_int hft_pos hft_norm
  have : IsProbabilityMeasure
      (realMeanFieldMeasure (fun s x ↦ bimodalInitialDensity (x - s)) t) :=
    realMeanFieldMeasure_def _ t ▸ hprob
  have hhalf0 : ∫ u in Iic (0 : ℝ), bimodalInitialDensity u = 1 / 2 := by
    have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
      integrable_bimodalInitialDensity
    rw [compl_Ioi, integral_bimodalInitialDensity] at hsplit
    have hneg0 : ∫ u in Iic (0 : ℝ), bimodalInitialDensity u =
        ∫ u in Ioi (0 : ℝ), bimodalInitialDensity (-u) := by
      simp [integral_comp_neg_Ioi (0 : ℝ) bimodalInitialDensity]
    have hsymm : ∫ u in Iic (0 : ℝ), bimodalInitialDensity u =
        ∫ u in Ioi (0 : ℝ), bimodalInitialDensity u :=
      hneg0.trans <| setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        simp [bimodalInitialDensity_def]
    linarith
  have hcdf_t : ProbabilityTheory.cdf (realMeanFieldMeasure
      (fun s x ↦ bimodalInitialDensity (x - s)) t) t = 1 / 2 := by
    rw [cdf_eq_real, realMeanFieldMeasure_def,
      measureReal_withDensity_ofReal_eq (fun x ↦ bimodalInitialDensity_nonneg (x - t))
        measurableSet_Iic hft_int.integrableOn]
    have hpre : (fun x : ℝ ↦ x + -t) ⁻¹' Iic (0 : ℝ) = Iic t := by
      ext x; simp [← sub_eq_add_neg]
    have hchg := (measurePreserving_add_right volume (-t)).setIntegral_preimage_emb
      (Homeomorph.addRight (-t)).measurableEmbedding bimodalInitialDensity (Iic (0 : ℝ))
    rw [hpre] at hchg; simpa only [sub_eq_add_neg] using hchg.trans hhalf0
  rw [realMeanFieldQuantile_def, ← hcdf_t]; exact hq_cdf t

/-! ### Multidimensional topological obstruction -/

/-- **Multidimensional topological obstruction ($d \ge 2$).** There is no homeomorphism between the
open unit label interval $(0, 1)$ and $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) for $d \ge 2$:
removing $\frac{1}{2}$ disconnects $(0, 1)$, whereas the complement of any singleton in
$\mathbb{R}^d$ is connected for $d \ge 2$. -/
theorem isEmpty_homeomorph_Ioo_euclideanSpace_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    IsEmpty (Ioo (0 : ℝ) 1 ≃ₜ EuclideanSpace ℝ (Fin d)) := by
  refine ⟨fun e ↦ ?_⟩
  let q₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₀ : EuclideanSpace ℝ (Fin d) := e q₀
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)
  have hconn_Rd : IsConnected ({p₀}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
    (Set.countable_singleton p₀).isConnected_compl_of_one_lt_rank hrank
  have himg : e.symm '' ({p₀}ᶜ : Set (EuclideanSpace ℝ (Fin d))) =
      ({q₀}ᶜ : Set (Ioo (0 : ℝ) 1)) := by
    ext q; simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    refine ⟨fun ⟨y, hy, hyq⟩ hqq₀ ↦ hy ?_, fun hq ↦ ⟨e q, fun heq ↦ hq (e.injective heq),
      e.symm_apply_apply q⟩⟩
    rw [← hyq] at hqq₀; exact (e.apply_symm_apply y).symm.trans (by rw [hqq₀])
  have hpre : IsPreconnected ({q₀}ᶜ : Set (Ioo (0 : ℝ) 1)) :=
    (himg ▸ hconn_Rd.image e.symm e.symm.continuous.continuousOn).isPreconnected
  let U : Set (Ioo (0 : ℝ) 1) := {q | (q : ℝ) < 1 / 2}
  let V : Set (Ioo (0 : ℝ) 1) := {q | (1 / 2 : ℝ) < (q : ℝ)}
  have hsub : ({q₀}ᶜ : Set (Ioo (0 : ℝ) 1)) ⊆ U ∪ V := fun q hq ↦
    lt_or_gt_of_ne fun hval ↦ hq (Subtype.ext hval)
  have hq₁ : (⟨1 / 4, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1) ∈ ({q₀}ᶜ) ∩ U :=
    ⟨fun h ↦ by have := congrArg Subtype.val h; norm_num at this, by dsimp [U]; norm_num⟩
  have hq₂ : (⟨3 / 4, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1) ∈ ({q₀}ᶜ) ∩ V :=
    ⟨fun h ↦ by have := congrArg Subtype.val h; norm_num at this, by dsimp [V]; norm_num⟩
  obtain ⟨q, -, hqU, hqV⟩ := hpre U V (isOpen_lt continuous_subtype_val continuous_const)
    (isOpen_lt continuous_const continuous_subtype_val) hsub ⟨_, hq₁⟩ ⟨_, hq₂⟩
  dsimp [U, V] at hqU hqV; linarith

end Papers.arxiv_2511_03833
