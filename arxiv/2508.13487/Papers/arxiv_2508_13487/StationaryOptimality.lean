module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Giovanni Giacomin, Enrico
   Valdinoci, "The Lévy flight foraging hypothesis: comparison between stationary distributions
   and anomalous diffusion", arXiv:2508.13487, https://arxiv.org/abs/2508.13487. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2508_13487.Efficiency
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Stationary Optimality, $L^2$ Monotonicity, and Oscillation Examples

This module proves:
1. **Theorem 3.1** (`gbearacdf43s0`): for measurable sets $\Omega_1 \subseteq \Omega_2 \subset
   \mathbb{R}^n$ of positive finite volume, a stationary uniform forager on $\Omega_2$ achieves
   efficiency $|\Omega_2|^{-1}$, which strictly dominates the diffusive efficiency for every
   $s \in [0, 1]$ and $T > 0$ (when $n \ge 1$, and also for $n = 0$ when $s = 0$).
2. **Theorem 3.5 (Parts 2–3)** (`0ojrt9-43hgoiuf6hb7v65yTHMSMD`): continuity on $[0, \infty)$,
   differentiation under the integral sign on $(0, 1)$, and strict monotonicity/optimality of the
   $L^2$ efficiency functional when $\widehat{p}$ is supported inside or outside the ball
   $B_{1/(2\pi)}$.
3. **Remark 4.1 & Figure 1 identities**: $L^2$ modulation `modulateLp` translating $\widehat{p}$,
   existence of internal critical points $r_0 \in (0, 3/(2\pi))$ under frequency shifts, exact
   1D sinc/exponential Fourier formulas for shifted intervals, and an explicit non-vacuous $L^2$
   example supported in $B_{1/(3\pi)}$.

## Source correspondence

* `STATIONARY_REVISED.tex` (`arXiv:2508.13487`):
  * Theorem `gbearacdf43s0` (lines 430–444, proof lines 823–839):
    `stationaryEfficiency_uniform_eq`, `efficiency_diffusiveForager_le_stationaryEfficiency`,
    `efficiency_diffusiveForager_lt_stationaryEfficiency`.
  * Theorem `0ojrt9-43hgoiuf6hb7v65yTHMSMD` (lines 655–666, proof lines 893–962):
    `l2DerivIntegrand`, `continuousOn_l2Efficiency`, `hasDerivAt_l2Efficiency`,
    `strictMonoOn_l2Efficiency_of_fourier_ball`, `strictAntiOn_l2Efficiency_of_fourier_compl`.
  * Remark 4.1 & Figure 1 (lines 673, 722–726, 964–977):
    `modulateLp`, `exists_criticalPoint_l2Efficiency_modulate`, `fourier_Ioo_symm`,
    `fourierInv_Ioo_half_sub`, `re_fourierInv_Ioo_half_sub`, `example_ball_one_third_pi`.

## Source notes

* Figure 1 caption (line 673) writes $y = \frac{\cos(2\pi a x)\sin(\pi x)}{\pi x}$ for the
  inverse Fourier transform of $\chi_{(-1/2, 1/2)}(\xi - a)$; this formula is the real part
  $\mathrm{Re}\,\mathcal{F}^{-1}[\chi_{(-1/2, 1/2)}(\cdot - a)](x)$ (and the exact inverse
  Fourier transform of the symmetrized shift
  $\tfrac{1}{2}(\chi_{(-1/2, 1/2)}(\xi - a) + \chi_{(-1/2, 1/2)}(\xi + a))$), while the
  complex-valued inverse Fourier transform equals $e^{2\pi i a x}\frac{\sin(\pi x)}{\pi x}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13487

open Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace NNReal Pointwise Real

/-! ### Theorem 3.1: Optimality of Stationary Uniform Foragers -/

section StationaryOptimality

variable {n : ℕ}

private lemma sigma_lt_one {x : ℝ} (hx : 0 < x) : sigma x < 1 := by
  rw [sigma_of_ne_zero hx.ne', div_lt_one hx]
  linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]

private lemma volume_univ_eq_top (hn : 0 < n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) univ = ⊤ := by
  by_contra htop
  have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) univ :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one) (measure_mono (subset_univ _))
  have hdil := volume_dilateSet zero_le_two (univ : Set (EuclideanSpace ℝ (Fin n)))
  have huniv : dilateSet (2 : ℝ) (univ : Set (EuclideanSpace ℝ (Fin n))) = univ := by
    ext x
    rw [mem_dilateSet_iff two_ne_zero]
    simp
  rw [huniv] at hdil
  have hreal := congrArg ENNReal.toReal hdil
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hvr : 0 < (volume (univ : Set (EuclideanSpace ℝ (Fin n)))).toReal :=
    ENNReal.toReal_pos hpos.ne' htop
  have h2n : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
  nlinarith

private lemma uniformDensity_mul_eq {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hsub : Ω₁ ⊆ Ω₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    uniformDensity n Ω₂ x * uniformDensity n Ω₁ x =
      (volume.real Ω₂)⁻¹ * uniformDensity n Ω₁ x := by
  by_cases hx : x ∈ Ω₁
  · rw [uniformDensity_of_mem (hsub hx)]
  · simp [uniformDensity_of_notMem hx]

/-- **Theorem 3.1 (Stationary value)**: for measurable sets $\Omega_1 \subseteq \Omega_2 \subset
\mathbb{R}^n$ of positive finite volume and $T > 0$, the stationary efficiency of uniform
forager $p_{\Omega_2}$ against uniform prey $p_{\Omega_1}$ equals $|\Omega_2|^{-1}$. -/
theorem stationaryEfficiency_uniform_eq {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hΩ₁pos : 0 < volume Ω₁)
    (hΩ₁top : volume Ω₁ ≠ ⊤) (hΩ₂top : volume Ω₂ ≠ ⊤) (hsub : Ω₁ ⊆ Ω₂)
    {T : ℝ} (hT : 0 < T) :
    stationaryEfficiency n (uniformDensity n Ω₂) (uniformDensity n Ω₁) T =
      (volume.real Ω₂)⁻¹ := by
  rw [stationaryEfficiency_eq_integral hT]
  have hvol₂_pos : 0 < volume.real Ω₂ :=
    ENNReal.toReal_pos (lt_of_lt_of_le hΩ₁pos (measure_mono hsub)).ne' hΩ₂top
  have hvol₁_pos : 0 < volume.real Ω₁ := ENNReal.toReal_pos hΩ₁pos.ne' hΩ₁top
  have hind : (fun x : EuclideanSpace ℝ (Fin n) ↦
      uniformDensity n Ω₂ x * uniformDensity n Ω₁ x) =
      fun x ↦ ((volume.real Ω₂)⁻¹ * (volume.real Ω₁)⁻¹) *
        (Ω₁ ∩ Ω₂).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    by_cases hx : x ∈ Ω₁
    · simp only [uniformDensity_of_mem hx, uniformDensity_of_mem (hsub hx),
        indicator_of_mem (mem_inter hx (hsub hx)), mul_one]
    · have hxn : x ∉ Ω₁ ∩ Ω₂ := fun h ↦ hx h.1
      simp only [uniformDensity_of_notMem hx, indicator_of_notMem hxn, mul_zero]
  rw [hind, integral_const_mul, show (fun x : EuclideanSpace ℝ (Fin n) ↦
      (Ω₁ ∩ Ω₂).indicator (fun _ ↦ (1 : ℝ)) x) = (Ω₁ ∩ Ω₂).indicator 1 from rfl,
    integral_indicator_one (hΩ₁.inter hΩ₂), inter_eq_left.mpr hsub]
  simp only [Measure.real] at hvol₁_pos hvol₂_pos ⊢
  field_simp [hvol₁_pos.ne', hvol₂_pos.ne']

private lemma integrable_fractionalHeatKernel_mul_uniformDensity {s t : ℝ} (hs₀ : 0 < s)
    (hs₁ : s ≤ 1) (ht : 0 < t) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (hΩtop : volume Ω ≠ ⊤) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ FractionalEvolution.fractionalHeatKernel n s t (x - y) *
      uniformDensity n Ω y) := by
  have hK_int : Integrable (fun y ↦ FractionalEvolution.fractionalHeatKernel n s t (x - y)) := by
    simpa using (integrable_fractionalHeatKernel (n := n) hs₀ hs₁ ht).comp_sub_left x
  refine (hK_int.const_mul (volume.real Ω)⁻¹).mono' ?_ ?_
  · exact ((FractionalEvolution.continuous_fractionalHeatKernel n hs₀ ht).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        (integrable_uniformDensity hΩ hΩtop).aestronglyMeasurable
  · refine ae_of_all _ fun y ↦ ?_
    have hKnn := fractionalHeatKernel_nonneg (n := n) hs₀ hs₁ ht (x - y)
    rw [Real.norm_of_nonneg (mul_nonneg hKnn (uniformDensity_nonneg Ω y)), mul_comm]
    exact mul_le_mul_of_nonneg_right (uniformDensity_le_inv Ω y) hKnn

private lemma diffusiveForager_le_inv_volume {s t : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ht : 0 < t)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) (hΩtop : volume Ω ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ diffusiveForager n s (uniformDensity n Ω) t x ∧
      diffusiveForager n s (uniformDensity n Ω) t x ≤ (volume.real Ω)⁻¹ := by
  rcases hs₀.eq_or_lt with rfl | hs_pos
  · rw [diffusiveForager_zero]
    refine ⟨mul_nonneg (Real.exp_pos _).le (uniformDensity_nonneg Ω x), ?_⟩
    exact (mul_le_of_le_one_left (uniformDensity_nonneg Ω x)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))).trans (uniformDensity_le_inv Ω x)
  · rw [diffusiveForager_of_pos n hs_pos, FractionalEvolution.fractionalHeatSemigroup_apply]
    have hK_int :
        Integrable (fun y ↦ FractionalEvolution.fractionalHeatKernel n s t (x - y)) := by
      simpa using (integrable_fractionalHeatKernel (n := n) hs_pos hs₁ ht).comp_sub_left x
    have hK_eq_one :
        ∫ y : EuclideanSpace ℝ (Fin n), FractionalEvolution.fractionalHeatKernel n s t (x - y) =
          1 := by
      rw [integral_sub_left_eq_self (FractionalEvolution.fractionalHeatKernel n s t) volume x]
      exact integral_fractionalHeatKernel_eq_one hs_pos hs₁ ht
    have hprod_int := integrable_fractionalHeatKernel_mul_uniformDensity hs_pos hs₁ ht hΩ hΩtop x
    refine ⟨integral_nonneg fun y ↦ mul_nonneg (fractionalHeatKernel_nonneg hs_pos hs₁ ht _)
      (uniformDensity_nonneg Ω y), ?_⟩
    calc ∫ y : EuclideanSpace ℝ (Fin n),
          FractionalEvolution.fractionalHeatKernel n s t (x - y) * uniformDensity n Ω y
        ≤ ∫ y : EuclideanSpace ℝ (Fin n),
            FractionalEvolution.fractionalHeatKernel n s t (x - y) * (volume.real Ω)⁻¹ := by
          refine integral_mono hprod_int (hK_int.mul_const _) fun y ↦ ?_
          exact mul_le_mul_of_nonneg_left (uniformDensity_le_inv Ω y)
            (fractionalHeatKernel_nonneg hs_pos hs₁ ht _)
      _ = (volume.real Ω)⁻¹ := by rw [integral_mul_const, hK_eq_one, one_mul]

private lemma diffusiveForager_lt_inv_volume (hn : 0 < n) {s t : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (ht : 0 < t) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (hΩpos : 0 < volume Ω) (hΩtop : volume Ω ≠ ⊤) (x : EuclideanSpace ℝ (Fin n)) :
    diffusiveForager n s (uniformDensity n Ω) t x < (volume.real Ω)⁻¹ := by
  have hvr_pos : 0 < (volume.real Ω)⁻¹ := inv_pos.mpr (ENNReal.toReal_pos hΩpos.ne' hΩtop)
  rcases hs₀.eq_or_lt with rfl | hs_pos
  · rw [diffusiveForager_zero]
    have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    exact (mul_le_mul_of_nonneg_left (uniformDensity_le_inv Ω x)
      (Real.exp_pos (-t)).le).trans_lt (mul_lt_of_lt_one_left hvr_pos hexp_lt)
  · rw [diffusiveForager_of_pos n hs_pos, FractionalEvolution.fractionalHeatSemigroup_apply]
    have hK_int :
        Integrable (fun y ↦ FractionalEvolution.fractionalHeatKernel n s t (x - y)) := by
      simpa using (integrable_fractionalHeatKernel (n := n) hs_pos hs₁ ht).comp_sub_left x
    have hK_eq_one :
        ∫ y : EuclideanSpace ℝ (Fin n), FractionalEvolution.fractionalHeatKernel n s t (x - y) =
          1 := by
      rw [integral_sub_left_eq_self (FractionalEvolution.fractionalHeatKernel n s t) volume x]
      exact integral_fractionalHeatKernel_eq_one hs_pos hs₁ ht
    have hprod_int := integrable_fractionalHeatKernel_mul_uniformDensity hs_pos hs₁ ht hΩ hΩtop x
    set F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      FractionalEvolution.fractionalHeatKernel n s t (x - y) *
        ((volume.real Ω)⁻¹ - uniformDensity n Ω y)
    have hsub_eq : F = fun y ↦
        FractionalEvolution.fractionalHeatKernel n s t (x - y) * (volume.real Ω)⁻¹ -
        FractionalEvolution.fractionalHeatKernel n s t (x - y) * uniformDensity n Ω y := by
      ext y; ring
    have hF_int : Integrable F := by
      rw [hsub_eq]; exact (hK_int.mul_const _).sub hprod_int
    have hF_nn : 0 ≤ᵐ[volume] F := ae_of_all _ fun y ↦
      mul_nonneg (fractionalHeatKernel_nonneg hs_pos hs₁ ht _)
        (sub_nonneg.mpr (uniformDensity_le_inv Ω y))
    have hF_sup : Ωᶜ ⊆ Function.support F := fun y hy ↦ by
      rw [Function.mem_support]
      simp only [F, uniformDensity_of_notMem hy, sub_zero]
      exact (mul_pos (fractionalHeatKernel_pos hs_pos hs₁ ht (x - y)) hvr_pos).ne'
    have hcompl_pos : 0 < volume (Ωᶜ) := by
      have hle : volume (univ : Set (EuclideanSpace ℝ (Fin n))) ≤ volume Ω + volume (Ωᶜ) := by
        calc volume (univ : Set (EuclideanSpace ℝ (Fin n)))
            = volume (Ω ∪ Ωᶜ) := by rw [union_compl_self]
          _ ≤ volume Ω + volume (Ωᶜ) := measure_union_le _ _
      rw [volume_univ_eq_top hn] at hle
      have hne0 : volume (Ωᶜ) ≠ 0 := fun h0 ↦ by
        rw [h0, add_zero, top_le_iff] at hle
        exact hΩtop hle
      exact pos_iff_ne_zero.mpr hne0
    have hF_pos : 0 < ∫ y, F y :=
      (integral_pos_iff_support_of_nonneg_ae hF_nn hF_int).mpr
        (lt_of_lt_of_le hcompl_pos (measure_mono hF_sup))
    have hF_eval : ∫ y, F y = (volume.real Ω)⁻¹ -
        ∫ y, FractionalEvolution.fractionalHeatKernel n s t (x - y) * uniformDensity n Ω y := by
      rw [hsub_eq, integral_sub (hK_int.mul_const _) hprod_int, integral_mul_const, hK_eq_one,
        one_mul]
    linarith

private lemma spatial_integral_eq_inner {s t : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ht : 0 < t)
    {u₀ p : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁ : Integrable u₀) (hu₂ : MemLp u₀ 2 volume)
    (hp₂ : MemLp p 2 volume) :
    ∫ x, diffusiveForager n s u₀ t x * p x =
      (inner ℂ ((Complex.ofRealCLM.comp_memLp' hp₂).toLp (Complex.ofRealCLM ∘ p))
        (fractionalHeatEvolution n s t
          ((Complex.ofRealCLM.comp_memLp' hu₂).toLp (Complex.ofRealCLM ∘ u₀)))).re := by
  set u₀C := (Complex.ofRealCLM.comp_memLp' hu₂).toLp (Complex.ofRealCLM ∘ u₀)
  set pC := (Complex.ofRealCLM.comp_memLp' hp₂).toLp (Complex.ofRealCLM ∘ p)
  rw [L2.inner_def]
  change _ = Complex.reCLM (∫ x, ⟪(pC : _ → ℂ) x,
      (fractionalHeatEvolution n s t u₀C : _ → ℂ) x⟫_ℂ)
  rw [← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner pC (fractionalHeatEvolution n s t u₀C))]
  refine integral_congr_ae ?_
  filter_upwards [(Complex.ofRealCLM.comp_memLp' hp₂).coeFn_toLp,
    coeFn_fractionalHeatEvolution_eq_diffusiveForager hs₀ hs₁ ht hu₁ hu₂] with x hx1 hx2
  rw [hx1, hx2, Function.comp_apply, Complex.ofRealCLM_apply, RCLike.inner_apply,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re, mul_comm]

private lemma intervalIntegrable_diffusiveForager_mul {s T : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hT : 0 < T) {u₀ p : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁ : Integrable u₀)
    (hu₂ : MemLp u₀ 2 volume) (hp₂ : MemLp p 2 volume) :
    IntervalIntegrable (fun t ↦ ∫ x, diffusiveForager n s u₀ t x * p x) volume 0 T := by
  set u₀C := (Complex.ofRealCLM.comp_memLp' hu₂).toLp (Complex.ofRealCLM ∘ u₀)
  set pC := (Complex.ofRealCLM.comp_memLp' hp₂).toLp (Complex.ofRealCLM ∘ p)
  set h : ℝ → ℝ := fun t ↦
    (∫ ξ : EuclideanSpace ℝ (Fin n),
      (FractionalEvolution.fractionalHeatSymbol n s t ξ : ℂ) *
        inner ℂ ((𝓕 pC : Lp ℂ 2 volume) ξ) ((𝓕 u₀C : Lp ℂ 2 volume) ξ)).re
  have hcont : ContinuousOn h (Ici 0) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    refine continuousOn_of_dominated (bound := fun ξ ↦
        ‖inner ℂ ((𝓕 pC : Lp ℂ 2 volume) ξ) ((𝓕 u₀C : Lp ℂ 2 volume) ξ)‖) ?_ ?_ ?_ ?_
    · intro t _
      exact ((Complex.continuous_ofReal.comp
        (FractionalEvolution.continuous_fractionalHeatSymbol n hs₀ t)).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable (𝓕 pC)).inner (Lp.aestronglyMeasurable (𝓕 u₀C)))
    · intro t ht
      refine ae_of_all _ fun ξ ↦ ?_
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (FractionalEvolution.fractionalHeatSymbol_nonneg n s t ξ)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (FractionalEvolution.fractionalHeatSymbol_le_one n s ht ξ)
    · exact (L2.integrable_inner (𝓕 pC) (𝓕 u₀C)).norm
    · refine ae_of_all _ fun ξ ↦ ?_
      have hsym : Continuous (fun t : ℝ ↦
          (FractionalEvolution.fractionalHeatSymbol n s t ξ : ℂ)) := by
        refine Complex.continuous_ofReal.comp ?_
        simp_rw [FractionalEvolution.fractionalHeatSymbol_apply]
        exact Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)
      exact (hsym.mul continuous_const).continuousOn
  have hh_int : IntervalIntegrable h volume 0 T :=
    (hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hh_int ⊢
  refine hh_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
  have ht_pos : 0 < t := ht.1
  rw [spatial_integral_eq_inner hs₀ hs₁ ht_pos hu₁ hu₂ hp₂,
    fractionalHeatEvolution_def, Lp.inner_fourierMultiplierCLM_apply]
  refine congrArg Complex.re (integral_congr_ae ?_)
  filter_upwards [coeFn_fractionalHeatSymbolLTop (n := n) hs₀ ht_pos.le] with ξ hξ
  rw [hξ]

private lemma integrable_diffusiveForager_mul_uniformDensity {s t : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (ht : 0 < t) {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₁ : MeasurableSet Ω₁)
    (hΩ₂ : MeasurableSet Ω₂) (hΩ₁top : volume Ω₁ ≠ ⊤) (hΩ₂top : volume Ω₂ ≠ ⊤) :
    Integrable (fun x ↦ diffusiveForager n s (uniformDensity n Ω₂) t x *
      uniformDensity n Ω₁ x) := by
  have hae := coeFn_fractionalHeatEvolution_eq_diffusiveForager (n := n) hs₀ hs₁ ht
    (integrable_uniformDensity hΩ₂ hΩ₂top) (memLp_uniformDensity hΩ₂ hΩ₂top)
  have hre : (fun x ↦ ((fractionalHeatEvolution n s t
      ((Complex.ofRealCLM.comp_memLp' (memLp_uniformDensity hΩ₂ hΩ₂top)).toLp
        (Complex.ofRealCLM ∘ uniformDensity n Ω₂)) : _ → ℂ) x).re) =ᵐ[volume]
      fun x ↦ diffusiveForager n s (uniformDensity n Ω₂) t x :=
    hae.mono fun x hx ↦ by dsimp only; rw [hx, Complex.ofReal_re]
  have hmeas_u : AEStronglyMeasurable
      (fun x ↦ diffusiveForager n s (uniformDensity n Ω₂) t x) volume :=
    (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).congr hre
  refine ((integrable_uniformDensity hΩ₁ hΩ₁top).const_mul (volume.real Ω₂)⁻¹).mono' ?_ ?_
  · exact hmeas_u.mul (integrable_uniformDensity hΩ₁ hΩ₁top).aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    have hbd := diffusiveForager_le_inv_volume hs₀ hs₁ ht hΩ₂ hΩ₂top x
    rw [Real.norm_of_nonneg (mul_nonneg hbd.1 (uniformDensity_nonneg Ω₁ x))]
    exact mul_le_mul_of_nonneg_right hbd.2 (uniformDensity_nonneg Ω₁ x)

/-- **Theorem 3.1 (Non-strict comparison)**: for measurable $\Omega_1 \subseteq \Omega_2 \subset
\mathbb{R}^n$ of positive finite volume, $s \in [0, 1]$, and $T > 0$, the diffusive efficiency
never exceeds the stationary efficiency $|\Omega_2|^{-1}$. -/
theorem efficiency_diffusiveForager_le_stationaryEfficiency
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (hΩ₁pos : 0 < volume Ω₁) (hΩ₁top : volume Ω₁ ≠ ⊤) (hΩ₂top : volume Ω₂ ≠ ⊤)
    (hsub : Ω₁ ⊆ Ω₂) {s T : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hT : 0 < T) :
    efficiency n (diffusiveForager n s (uniformDensity n Ω₂)) (fun _ x ↦ uniformDensity n Ω₁ x) T
      ≤ stationaryEfficiency n (uniformDensity n Ω₂) (uniformDensity n Ω₁) T := by
  rw [stationaryEfficiency_uniform_eq hΩ₁ hΩ₂ hΩ₁pos hΩ₁top hΩ₂top hsub hT, efficiency_def]
  have hint_t : IntervalIntegrable
      (fun t ↦ ∫ x, diffusiveForager n s (uniformDensity n Ω₂) t x * uniformDensity n Ω₁ x)
      volume 0 T :=
    intervalIntegrable_diffusiveForager_mul hs₀ hs₁ hT (integrable_uniformDensity hΩ₂ hΩ₂top)
      (memLp_uniformDensity hΩ₂ hΩ₂top) (memLp_uniformDensity hΩ₁ hΩ₁top)
  have hle_t : ∀ t ∈ Ioc (0 : ℝ) T,
      (∫ x, diffusiveForager n s (uniformDensity n Ω₂) t x * uniformDensity n Ω₁ x) ≤
        (volume.real Ω₂)⁻¹ := by
    intro t ht
    have hint_x := integrable_diffusiveForager_mul_uniformDensity hs₀ hs₁ ht.1 hΩ₁ hΩ₂ hΩ₁top
      hΩ₂top
    have hpt : ∀ x, diffusiveForager n s (uniformDensity n Ω₂) t x * uniformDensity n Ω₁ x ≤
        (volume.real Ω₂)⁻¹ * uniformDensity n Ω₁ x := fun x ↦
      mul_le_mul_of_nonneg_right
        (diffusiveForager_le_inv_volume hs₀ hs₁ ht.1 hΩ₂ hΩ₂top x).2
        (uniformDensity_nonneg Ω₁ x)
    calc ∫ x, diffusiveForager n s (uniformDensity n Ω₂) t x * uniformDensity n Ω₁ x
        ≤ ∫ x, (volume.real Ω₂)⁻¹ * uniformDensity n Ω₁ x :=
          integral_mono hint_x ((integrable_uniformDensity hΩ₁ hΩ₁top).const_mul _) hpt
      _ = (volume.real Ω₂)⁻¹ := by
          rw [integral_const_mul, integral_uniformDensity_eq_one hΩ₁ hΩ₁pos hΩ₁top, mul_one]
  calc T⁻¹ * ∫ t in (0 : ℝ)..T,
        ∫ x, diffusiveForager n s (uniformDensity n Ω₂) t x * uniformDensity n Ω₁ x
      ≤ T⁻¹ * ∫ _ in (0 : ℝ)..T, (volume.real Ω₂)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hint_t
        exact setIntegral_mono_on hint_t (integrableOn_const (by simp)) measurableSet_Ioc hle_t
    _ = (volume.real Ω₂)⁻¹ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hT.ne', one_mul]

/-- **Theorem 3.1 (Strict optimality for $s = 0$, all dimensions $n$)**: for $s = 0$ and $T > 0$,
the diffusive efficiency equals $\sigma(T)|\Omega_2|^{-1} < |\Omega_2|^{-1}$. -/
theorem efficiency_diffusiveForager_zero_lt_stationaryEfficiency
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (hΩ₁pos : 0 < volume Ω₁) (hΩ₁top : volume Ω₁ ≠ ⊤) (hΩ₂top : volume Ω₂ ≠ ⊤)
    (hsub : Ω₁ ⊆ Ω₂) {T : ℝ} (hT : 0 < T) :
    efficiency n (diffusiveForager n 0 (uniformDensity n Ω₂)) (fun _ x ↦ uniformDensity n Ω₁ x) T
      < stationaryEfficiency n (uniformDensity n Ω₂) (uniformDensity n Ω₁) T := by
  rw [stationaryEfficiency_uniform_eq hΩ₁ hΩ₂ hΩ₁pos hΩ₁top hΩ₂top hsub hT, efficiency_def]
  have hvol₂_pos : 0 < (volume.real Ω₂)⁻¹ :=
    inv_pos.mpr (ENNReal.toReal_pos (lt_of_lt_of_le hΩ₁pos (measure_mono hsub)).ne' hΩ₂top)
  have hinner : ∀ t : ℝ,
      (∫ x, diffusiveForager n 0 (uniformDensity n Ω₂) t x * uniformDensity n Ω₁ x) =
        Real.exp (-t) * (volume.real Ω₂)⁻¹ := fun t ↦ by
    have heq : (fun x ↦ diffusiveForager n 0 (uniformDensity n Ω₂) t x * uniformDensity n Ω₁ x) =
        fun x ↦ (Real.exp (-t) * (volume.real Ω₂)⁻¹) * uniformDensity n Ω₁ x := by
      ext x
      rw [diffusiveForager_zero, mul_assoc, uniformDensity_mul_eq hsub x, mul_assoc]
    rw [heq, integral_const_mul, integral_uniformDensity_eq_one hΩ₁ hΩ₁pos hΩ₁top, mul_one]
  simp_rw [hinner, intervalIntegral.integral_mul_const]
  rw [show (fun t : ℝ ↦ Real.exp (-t)) = fun t ↦ Real.exp (-1 * t) from funext fun t ↦ by
      rw [neg_one_mul],
    intervalIntegral_exp_neg_mul hT.le, mul_one, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ hT.ne', one_mul]
  exact mul_lt_of_lt_one_left hvol₂_pos (sigma_lt_one hT)

/-- **Theorem 3.1 (Strict optimality in $\mathbb{R}^n$, $n \ge 1$)**: for measurable
$\Omega_1 \subseteq \Omega_2 \subset \mathbb{R}^n$ ($n \ge 1$) of positive finite volume,
$s \in [0, 1]$, and $T > 0$, the stationary uniform forager strictly outperforms the diffusive
forager. -/
theorem efficiency_diffusiveForager_lt_stationaryEfficiency (hn : 0 < n)
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (hΩ₁pos : 0 < volume Ω₁) (hΩ₁top : volume Ω₁ ≠ ⊤) (hΩ₂top : volume Ω₂ ≠ ⊤)
    (hsub : Ω₁ ⊆ Ω₂) {s T : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hT : 0 < T) :
    efficiency n (diffusiveForager n s (uniformDensity n Ω₂)) (fun _ x ↦ uniformDensity n Ω₁ x) T
      < stationaryEfficiency n (uniformDensity n Ω₂) (uniformDensity n Ω₁) T := by
  rw [stationaryEfficiency_uniform_eq hΩ₁ hΩ₂ hΩ₁pos hΩ₁top hΩ₂top hsub hT, efficiency_def]
  have hint_t : IntervalIntegrable
      (fun t ↦ ∫ x, diffusiveForager n s (uniformDensity n Ω₂) t x * uniformDensity n Ω₁ x)
      volume 0 T :=
    intervalIntegrable_diffusiveForager_mul hs₀ hs₁ hT (integrable_uniformDensity hΩ₂ hΩ₂top)
      (memLp_uniformDensity hΩ₂ hΩ₂top) (memLp_uniformDensity hΩ₁ hΩ₁top)
  have hlt_t : ∀ t ∈ Ioc (0 : ℝ) T,
      (∫ x, diffusiveForager n s (uniformDensity n Ω₂) t x * uniformDensity n Ω₁ x) <
        (volume.real Ω₂)⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hint_x := integrable_diffusiveForager_mul_uniformDensity hs₀ hs₁ ht_pos hΩ₁ hΩ₂ hΩ₁top
      hΩ₂top
    set G : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      ((volume.real Ω₂)⁻¹ - diffusiveForager n s (uniformDensity n Ω₂) t x) *
        uniformDensity n Ω₁ x
    have hsub_eq : G = fun x ↦
        (volume.real Ω₂)⁻¹ * uniformDensity n Ω₁ x -
        diffusiveForager n s (uniformDensity n Ω₂) t x * uniformDensity n Ω₁ x := by
      ext x; ring
    have hG_int : Integrable G := by
      rw [hsub_eq]; exact ((integrable_uniformDensity hΩ₁ hΩ₁top).const_mul _).sub hint_x
    have hG_nn : 0 ≤ᵐ[volume] G := ae_of_all _ fun x ↦
      mul_nonneg
        (sub_nonneg.mpr (diffusiveForager_le_inv_volume hs₀ hs₁ ht_pos hΩ₂ hΩ₂top x).2)
        (uniformDensity_nonneg Ω₁ x)
    have hG_sup : Ω₁ ⊆ Function.support G := fun x hx ↦ by
      rw [Function.mem_support]
      have hlt := diffusiveForager_lt_inv_volume hn hs₀ hs₁ ht_pos hΩ₂
        (lt_of_lt_of_le hΩ₁pos (measure_mono hsub)) hΩ₂top x
      have hpos_u : 0 < uniformDensity n Ω₁ x := by
        rw [uniformDensity_of_mem hx]
        exact inv_pos.mpr (ENNReal.toReal_pos hΩ₁pos.ne' hΩ₁top)
      exact (mul_pos (sub_pos.mpr hlt) hpos_u).ne'
    have hG_pos : 0 < ∫ x, G x :=
      (integral_pos_iff_support_of_nonneg_ae hG_nn hG_int).mpr
        (lt_of_lt_of_le hΩ₁pos (measure_mono hG_sup))
    have hG_eval : ∫ x, G x = (volume.real Ω₂)⁻¹ -
        ∫ x, diffusiveForager n s (uniformDensity n Ω₂) t x * uniformDensity n Ω₁ x := by
      rw [hsub_eq, integral_sub ((integrable_uniformDensity hΩ₁ hΩ₁top).const_mul _) hint_x,
        integral_const_mul, integral_uniformDensity_eq_one hΩ₁ hΩ₁pos hΩ₁top, mul_one]
    linarith
  have hlt_int : (∫ t in (0 : ℝ)..T,
      ∫ x, diffusiveForager n s (uniformDensity n Ω₂) t x * uniformDensity n Ω₁ x) <
      ∫ _ in (0 : ℝ)..T, (volume.real Ω₂)⁻¹ := by
    refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
      hT.le hint_t intervalIntegrable_const ?_ ?_
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ ?_)
      exact (hlt_t t ht).le
    · have hset : {t | (∫ x, diffusiveForager n s (uniformDensity n Ω₂) t x *
          uniformDensity n Ω₁ x) < (volume.real Ω₂)⁻¹} ∩ Ioc 0 T = Ioc 0 T := by
        ext t
        exact ⟨fun h ↦ h.2, fun ht ↦ ⟨hlt_t t ht, ht⟩⟩
      rw [Measure.restrict_apply' measurableSet_Ioc, hset, Real.volume_Ioc, sub_zero]
      exact (ENNReal.ofReal_pos.mpr hT).ne'
  calc T⁻¹ * ∫ t in (0 : ℝ)..T,
        ∫ x, diffusiveForager n s (uniformDensity n Ω₂) t x * uniformDensity n Ω₁ x
      < T⁻¹ * ∫ _ in (0 : ℝ)..T, (volume.real Ω₂)⁻¹ :=
        mul_lt_mul_of_pos_left hlt_int (inv_pos.mpr hT)
    _ = (volume.real Ω₂)⁻¹ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hT.ne', one_mul]

end StationaryOptimality

/-! ### Theorem 3.5: Continuity, Differentiation, and Monotonicity of `l2Efficiency` -/

section L2Monotonicity

variable {n : ℕ}

/-- Frequency-space integrand for $\partial_s \mathcal{J}(s, T; p)$:
$$-2 T \ln(2\pi\|\xi\|)\,\theta\bigl(T(2\pi\|\xi\|)^{2s}\bigr),$$
satisfying $\partial_s [T \sigma(T (2\pi\|\xi\|)^{2s})] =
\mathrm{l2DerivIntegrand}(T, s, \xi)$. -/
def l2DerivIntegrand {n : ℕ} (T s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -2 * T * Real.log (2 * Real.pi * ‖ξ‖) * theta (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s))

/-- Definitional unfolding of `l2DerivIntegrand`. -/
theorem l2DerivIntegrand_def {n : ℕ} (T s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    l2DerivIntegrand T s ξ =
      -2 * T * Real.log (2 * Real.pi * ‖ξ‖) * theta (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) := by
  unfold l2DerivIntegrand; rfl

/-- Value of `l2DerivIntegrand` at the origin $\xi = 0$. -/
@[simp]
theorem l2DerivIntegrand_zero (T s : ℝ) :
    l2DerivIntegrand T s (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [l2DerivIntegrand_def]

private lemma nontrivial_euclideanSpace (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)), 0, fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    simp at this⟩⟩

private lemma integrable_norm_sq_fourier
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2) :=
  ((Lp.memLp (𝓕 p)).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).congr
    (ae_of_all _ fun ξ ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two])

private lemma measurable_theta : Measurable theta := by
  have heq : theta = fun x : ℝ ↦ if x = 0 then 0 else (1 - Real.exp (-x) * (x + 1)) / x :=
    funext theta_def
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (((measurable_const.sub ((Real.continuous_exp.comp continuous_neg).measurable.mul
      (continuous_id.add continuous_const).measurable))).div measurable_id)

private lemma measurable_l2DerivIntegrand (T : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ l2DerivIntegrand T s ξ) := by
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ l2DerivIntegrand T s ξ) =
      fun ξ ↦ -2 * T * Real.log (2 * Real.pi * ‖ξ‖) *
        theta (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
    funext (l2DerivIntegrand_def T s)
  rw [heq]
  have ha : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ 2 * Real.pi * ‖ξ‖) :=
    (continuous_const.mul continuous_norm).measurable
  have harpow : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
    ((continuous_const.mul continuous_norm).rpow_const fun _ ↦ Or.inr (by linarith)).measurable
  exact ((measurable_const.mul (Real.measurable_log.comp ha)).mul
    (measurable_theta.comp (measurable_const.mul harpow)))

private lemma continuousOn_theta_Ioi : ContinuousOn theta (Ioi 0) := by
  have hc : ContinuousOn (fun x : ℝ ↦ (1 - Real.exp (-x) * (x + 1)) / x) (Ioi 0) := by
    intro x hx
    have hx' : x ≠ 0 := (mem_Ioi.mp hx).ne'
    exact (((continuousAt_const.sub (((Real.continuous_exp.comp continuous_neg).continuousAt).mul
      (continuousAt_id.add continuousAt_const)))).div continuousAt_id hx').continuousWithinAt
  exact hc.congr fun x hx ↦ theta_of_ne_zero (mem_Ioi.mp hx).ne'

private lemma continuous_l2DerivIntegrand {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ l2DerivIntegrand T s ξ) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  by_cases hξ₀ : ξ₀ = 0
  · subst hξ₀
    rw [ContinuousAt, l2DerivIntegrand_zero, ← nhdsWithin_univ,
      ← union_compl_self {(0 : EuclideanSpace ℝ (Fin n))}, nhdsWithin_union, tendsto_sup,
      nhdsWithin_singleton]
    refine ⟨?_, ?_⟩
    · rw [← l2DerivIntegrand_zero (n := n) T s]
      exact tendsto_pure_nhds _ 0
    have htend_a : Tendsto (fun ξ : EuclideanSpace ℝ (Fin n) ↦ 2 * Real.pi * ‖ξ‖)
        (𝓝[≠] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : 2 * Real.pi * ‖(0 : EuclideanSpace ℝ (Fin n))‖ = 0 := by simp
        rw [← h0]
        exact (continuous_const.mul continuous_norm).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ξ hξ
        rw [mem_compl_iff, mem_singleton_iff] at hξ
        exact mul_pos (by positivity) (norm_pos_iff.mpr hξ)
    have hlog_lim : Tendsto (fun x : ℝ ↦ -(T ^ 2 * (Real.log x * x ^ (2 * s))))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero (by linarith : 0 < 2 * s)).const_mul
        (T ^ 2) |>.neg
    have hupper : Tendsto (fun x : ℝ ↦ T ^ 2 * (-Real.log x * x ^ (2 * s)))
        (𝓝[>] 0) (𝓝 0) := hlog_lim.congr fun x ↦ by ring
    have hlim_abs : Tendsto (fun ξ : EuclideanSpace ℝ (Fin n) ↦ |l2DerivIntegrand T s ξ|)
        (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hupper.comp htend_a)
        (Eventually.of_forall fun ξ ↦ abs_nonneg _) ?_
      have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) ∈ 𝓝[≠] 0 :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (by positivity))
      filter_upwards [hball, self_mem_nhdsWithin] with ξ hξball hξne
      rw [mem_compl_iff, mem_singleton_iff] at hξne
      rw [Metric.mem_ball, dist_zero_right] at hξball
      have ha_pos : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξne)
      have ha_lt : 2 * Real.pi * ‖ξ‖ < 1 := by
        calc 2 * Real.pi * ‖ξ‖ < 2 * Real.pi * (1 / (2 * Real.pi)) :=
              mul_lt_mul_of_pos_left hξball (by positivity)
          _ = 1 := by field_simp
      have hlog_neg : Real.log (2 * Real.pi * ‖ξ‖) < 0 := Real.log_neg ha_pos ha_lt
      have hth_nn : 0 ≤ theta (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
        theta_nonneg (mul_nonneg hT.le (Real.rpow_nonneg ha_pos.le _))
      have hth_le : theta (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) ≤
          T * (2 * Real.pi * ‖ξ‖) ^ (2 * s) / 2 :=
        theta_le_half_mul (mul_nonneg hT.le (Real.rpow_nonneg ha_pos.le _))
      rw [l2DerivIntegrand_def, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
        abs_of_pos hT, abs_of_neg hlog_neg, abs_of_nonneg hth_nn]
      calc 2 * T * (-Real.log (2 * Real.pi * ‖ξ‖)) * theta (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s))
          ≤ 2 * T * (-Real.log (2 * Real.pi * ‖ξ‖)) * (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s) / 2) :=
            mul_le_mul_of_nonneg_left hth_le
              (mul_nonneg (by positivity) (neg_nonneg.mpr hlog_neg.le))
        _ = T ^ 2 * (-Real.log (2 * Real.pi * ‖ξ‖) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) := by ring
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr hlim_abs
  · have ha_pos : 0 < 2 * Real.pi * ‖ξ₀‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ₀)
    have hcont_a : ContinuousAt (fun ξ : EuclideanSpace ℝ (Fin n) ↦ 2 * Real.pi * ‖ξ‖) ξ₀ :=
      (continuous_const.mul continuous_norm).continuousAt
    have hcont_log : ContinuousAt (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Real.log (2 * Real.pi * ‖ξ‖)) ξ₀ :=
      hcont_a.log ha_pos.ne'
    have hcont_arg : ContinuousAt (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) ξ₀ :=
      continuousAt_const.mul (hcont_a.rpow continuousAt_const (Or.inl ha_pos.ne'))
    have hTarg_pos : 0 < T * (2 * Real.pi * ‖ξ₀‖) ^ (2 * s) :=
      mul_pos hT (Real.rpow_pos_of_pos ha_pos _)
    have hth_at : ContinuousAt theta (T * (2 * Real.pi * ‖ξ₀‖) ^ (2 * s)) :=
      continuousOn_theta_Ioi.continuousAt (isOpen_Ioi.mem_nhds hTarg_pos)
    have hcont_th : ContinuousAt (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        theta (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) ξ₀ :=
      hth_at.comp (f := fun ξ ↦ T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) hcont_arg
    have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ l2DerivIntegrand T s ξ) =
        fun ξ ↦ -2 * T * Real.log (2 * Real.pi * ‖ξ‖) *
          theta (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
      funext (l2DerivIntegrand_def T s)
    rw [heq]
    exact ((continuousAt_const.mul hcont_log).mul hcont_th)

private lemma abs_l2DerivIntegrand_le {T β s : ℝ} (hT : 0 < T) (hβ : 0 < β) (hs : β ≤ s)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    |l2DerivIntegrand T s ξ| ≤ max (T ^ 2 / (2 * β)) (1 / β) := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [l2DerivIntegrand_zero, abs_zero]
    exact le_max_of_le_left (by positivity)
  · rw [l2DerivIntegrand_def]
    set a : ℝ := 2 * Real.pi * ‖ξ‖
    have ha : 0 < a := mul_pos (by positivity) (norm_pos_iff.mpr hξ)
    have h2β_pos : 0 < 2 * β := by linarith
    by_cases ha1 : a ≤ 1
    · have htheta_eq : theta (T * a ^ (2 * s)) =
          -(T * a ^ (2 * s)) * sigmaDeriv (T * a ^ (2 * s)) :=
        theta_eq_neg_mul_sigmaDeriv _
      have hrewrite : -2 * T * Real.log a * theta (T * a ^ (2 * s)) =
          2 * T ^ 2 * (Real.log a * a ^ (2 * s)) * sigmaDeriv (T * a ^ (2 * s)) := by
        rw [htheta_eq]; ring
      rw [hrewrite, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * T ^ 2)]
      have hlog_le : |Real.log a * a ^ (2 * s)| ≤ 1 / (2 * β) := by
        have hlog_np : Real.log a ≤ 0 := Real.log_nonpos ha.le ha1
        have harpow : a ^ (2 * s) ≤ a ^ (2 * β) :=
          Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith)
        rw [abs_mul, abs_of_nonpos hlog_np, abs_of_pos (Real.rpow_pos_of_pos ha _)]
        have h1 : (-Real.log a) * a ^ (2 * s) ≤ (-Real.log a) * a ^ (2 * β) :=
          mul_le_mul_of_nonneg_left harpow (neg_nonneg.mpr hlog_np)
        have hexp : -(2 * β * Real.log a) ≤ Real.exp (-(2 * β * Real.log a)) := by
          linarith [Real.add_one_le_exp (-(2 * β * Real.log a))]
        have hrpow_exp : a ^ (2 * β) = Real.exp (2 * β * Real.log a) := by
          rw [Real.rpow_def_of_pos ha, mul_comm]
        have hmul_le : -(2 * β * Real.log a) * a ^ (2 * β) ≤ 1 := by
          rw [Real.exp_neg, ← hrpow_exp] at hexp
          have := mul_le_mul_of_nonneg_right hexp (Real.rpow_pos_of_pos ha (2 * β)).le
          rwa [inv_mul_cancel₀ (Real.rpow_pos_of_pos ha (2 * β)).ne'] at this
        have hdiv := div_le_div_of_nonneg_right hmul_le h2β_pos.le
        have heq_lhs : -(2 * β * Real.log a) * a ^ (2 * β) / (2 * β) =
            (-Real.log a) * a ^ (2 * β) := by
          field_simp [h2β_pos.ne']
        rw [heq_lhs] at hdiv
        exact h1.trans hdiv
      have hsig_bd : |sigmaDeriv (T * a ^ (2 * s))| ≤ 1 / 2 :=
        abs_sigmaDeriv_le_half (mul_pos hT (Real.rpow_pos_of_pos ha _)).le
      have hcalc : 2 * T ^ 2 * |Real.log a * a ^ (2 * s)| * |sigmaDeriv (T * a ^ (2 * s))| ≤
          T ^ 2 / (2 * β) := by
        calc 2 * T ^ 2 * |Real.log a * a ^ (2 * s)| * |sigmaDeriv (T * a ^ (2 * s))|
            ≤ 2 * T ^ 2 * (1 / (2 * β)) * (1 / 2) := by gcongr
          _ = T ^ 2 / (2 * β) := by field_simp [h2β_pos.ne']
      exact hcalc.trans (le_max_left _ _)
    · push Not at ha1
      have hlog_pos : 0 < Real.log a := Real.log_pos ha1
      have hTax_pos : 0 < T * a ^ (2 * s) := mul_pos hT (Real.rpow_pos_of_pos ha _)
      have hth_nn : 0 ≤ theta (T * a ^ (2 * s)) := theta_nonneg hTax_pos.le
      have hth_inv : theta (T * a ^ (2 * s)) ≤ (T * a ^ (2 * s))⁻¹ := theta_le_inv hTax_pos
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hT,
        abs_of_pos hlog_pos, abs_of_nonneg hth_nn]
      have harpow : a ^ (2 * β) ≤ a ^ (2 * s) :=
        Real.rpow_le_rpow_of_exponent_le ha1.le (by linarith)
      have hu_exp : 2 * β * Real.log a ≤ a ^ (2 * β) := by
        have h1 : 2 * β * Real.log a ≤ Real.exp (2 * β * Real.log a) := by
          linarith [Real.add_one_le_exp (2 * β * Real.log a)]
        rw [Real.rpow_def_of_pos ha, mul_comm (Real.log a)]
        exact h1
      have hdiv_le : 2 * Real.log a / a ^ (2 * β) ≤ 1 / β := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos ha _) hβ]
        linarith
      calc 2 * T * Real.log a * theta (T * a ^ (2 * s))
          ≤ 2 * T * Real.log a * (T * a ^ (2 * s))⁻¹ := by gcongr
        _ = 2 * Real.log a / a ^ (2 * s) := by
            field_simp [hT.ne', (Real.rpow_pos_of_pos ha (2 * s)).ne']
        _ ≤ 2 * Real.log a / a ^ (2 * β) := by gcongr
        _ ≤ 1 / β := hdiv_le
        _ ≤ max (T ^ 2 / (2 * β)) (1 / β) := le_max_right _ _

/-- **Theorem 3.5 (Continuity)**: when $n \ge 1$ and $T \ge 0$, the $L^2$ efficiency functional
$s \mapsto \mathcal{J}(s, T; p)$ is continuous on $[0, \infty)$. -/
theorem continuousOn_l2Efficiency (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ContinuousOn (fun s ↦ l2Efficiency n s T p) (Ici 0) := by
  have heq : EqOn (fun s ↦ l2Efficiency n s T p)
      (fun s ↦ T * ∫ ξ : EuclideanSpace ℝ (Fin n),
        sigma (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2) (Ici 0) :=
    fun s hs ↦ l2Efficiency_eq_integral_sigma hs hT p
  refine ContinuousOn.congr (ContinuousOn.mul continuousOn_const ?_) heq
  refine continuousOn_of_dominated (bound := fun ξ ↦ ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2)
    ?_ ?_ (integrable_norm_sq_fourier p) ?_
  · intro s hs
    have harpow : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
      ((continuous_const.mul continuous_norm).rpow_const
        fun _ ↦ Or.inr (by linarith [mem_Ici.mp hs])).measurable
    have hsig : Measurable sigma := by
      have hs_eq : sigma = fun x ↦ if x = 0 then 1 else (1 - Real.exp (-x)) / x :=
        funext sigma_def
      rw [hs_eq]
      exact Measurable.ite (measurableSet_singleton 0) measurable_const
        ((measurable_const.sub (Real.continuous_exp.comp continuous_neg).measurable).div
          measurable_id)
    exact (hsig.comp (measurable_const.mul harpow)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 p)).norm.pow 2)
  · intro s _
    refine ae_of_all _ fun ξ ↦ ?_
    have harg_nn : 0 ≤ T * (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
      mul_nonneg hT (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_of_nonneg (mul_nonneg (sigma_pos harg_nn).le (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (sigma_le_one harg_nn)
  · have hne : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 := by
      rw [ae_iff]
      simpa [not_ne_iff, Set.ofPred_eq_eq_singleton] using volume_singleton_eq_zero hn 0
    filter_upwards [hne] with ξ hξ
    have ha_pos : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ)
    have hcont_rpow : Continuous (fun s : ℝ ↦ T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
      continuous_const.mul (continuous_const.rpow (continuous_const.mul continuous_id)
        fun _ ↦ Or.inl ha_pos.ne')
    have hcont_sig : ContinuousOn (fun s : ℝ ↦
        sigma (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) (Ici 0) :=
      continuousOn_sigma_Ici.comp hcont_rpow.continuousOn fun s _ ↦
        mul_nonneg hT (Real.rpow_pos_of_pos ha_pos _).le
    exact hcont_sig.mul continuousOn_const

/-- **Theorem 3.5 (Differentiation)**: for every $T > 0$, $s \in (0, 1)$, and
$p \in L^2(\mathbb{R}^n, \mathbb{C})$, $s' \mapsto \mathcal{J}(s', T; p)$ is differentiable at
$s$ with derivative
$$\int_{\mathbb{R}^n} \mathrm{l2DerivIntegrand}(T, s, \xi)\,|\widehat{p}(\xi)|^2\,d\xi.$$ -/
theorem hasDerivAt_l2Efficiency {T s : ℝ} (hT : 0 < T) (hs : s ∈ Ioo (0 : ℝ) 1)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    HasDerivAt (fun s' ↦ l2Efficiency n s' T p)
      (∫ ξ : EuclideanSpace ℝ (Fin n),
        l2DerivIntegrand T s ξ * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2) s := by
  let β : ℝ := s / 2
  have hβ : 0 < β := by dsimp only [β]; linarith [hs.1]
  have hs_mem : s ∈ Ioo β 1 := ⟨by dsimp only [β]; linarith [hs.1], hs.2⟩
  set C : ℝ := max (T ^ 2 / (2 * β)) (1 / β)
  set F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s' ξ ↦
    T * sigma (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s')) * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2
  set F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s' ξ ↦
    l2DerivIntegrand T s' ξ * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2
  have hF_meas : ∀ᶠ s' in 𝓝 s, AEStronglyMeasurable (F s') volume := by
    filter_upwards [isOpen_Ioo.mem_nhds hs_mem] with s' hs'
    have h2s' : 0 < 2 * s' := by linarith [hs'.1]
    have hcont_arg : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        T * (2 * Real.pi * ‖ξ‖) ^ (2 * s')) :=
      continuous_const.mul ((continuous_const.mul continuous_norm).rpow_const
        fun _ ↦ Or.inr h2s'.le)
    have hcont_sig : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        sigma (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s'))) :=
      continuousOn_sigma_Ici.comp_continuous hcont_arg fun ξ ↦
        mul_nonneg hT.le (Real.rpow_nonneg (by positivity) _)
    exact (continuous_const.mul hcont_sig).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 p)).norm.pow 2)
  have hF_int : Integrable (F s) volume := by
    refine ((integrable_norm_sq_fourier p).const_mul T).mono'
      (hF_meas.self_of_nhds) (ae_of_all _ fun ξ ↦ ?_)
    have harg_nn : 0 ≤ T * (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
      mul_nonneg hT.le (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hT.le (sigma_pos harg_nn).le) (sq_nonneg _)),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg _) (sigma_le_one harg_nn)) hT.le
  have hF'_meas : AEStronglyMeasurable (F' s) volume :=
    (measurable_l2DerivIntegrand T hs.1.le).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 p)).norm.pow 2)
  have h_bound : ∀ᵐ ξ ∂volume, ∀ s' ∈ Ioo β 1,
      ‖F' s' ξ‖ ≤ C * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 := by
    refine ae_of_all _ fun ξ s' hs' ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    exact mul_le_mul_of_nonneg_right (abs_l2DerivIntegrand_le hT hβ hs'.1.le ξ) (sq_nonneg _)
  have h_diff : ∀ᵐ ξ ∂volume, ∀ s' ∈ Ioo β 1,
      HasDerivAt (fun u ↦ F u ξ) (F' s' ξ) s' := by
    refine ae_of_all _ fun ξ s' hs' ↦ ?_
    by_cases hξ : ξ = 0
    · subst hξ
      have hconst : ∀ᶠ u in 𝓝 s', F u (0 : EuclideanSpace ℝ (Fin n)) =
          T * ‖(𝓕 p : Lp ℂ 2 volume) 0‖ ^ 2 := by
        filter_upwards [isOpen_Ioo.mem_nhds hs'] with u hu
        have h2u : 2 * u ≠ 0 := by linarith [hu.1]
        simp [F, h2u]
      have h0 : F' s' (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
        simp [F']
      rw [h0]
      exact (hasDerivAt_const s' (T * ‖(𝓕 p : Lp ℂ 2 volume) 0‖ ^ 2)).congr_of_eventuallyEq hconst
    · set a : ℝ := 2 * Real.pi * ‖ξ‖
      have ha : 0 < a := mul_pos (by positivity) (norm_pos_iff.mpr hξ)
      have hpow : HasDerivAt (fun u : ℝ ↦ a ^ (2 * u)) (Real.log a * 2 * a ^ (2 * s')) s' := by
        have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s' := by
          simpa using (hasDerivAt_id s').const_mul 2
        exact h2.const_rpow ha
      have harg : HasDerivAt (fun u : ℝ ↦ T * a ^ (2 * u))
          (T * (Real.log a * 2 * a ^ (2 * s'))) s' := hpow.const_mul T
      have hTax_pos : 0 < T * a ^ (2 * s') := mul_pos hT (Real.rpow_pos_of_pos ha _)
      have hsig : HasDerivAt (fun u : ℝ ↦ sigma (T * a ^ (2 * u)))
          (sigmaDeriv (T * a ^ (2 * s')) * (T * (Real.log a * 2 * a ^ (2 * s')))) s' :=
        (hasDerivAt_sigma_of_ne_zero hTax_pos.ne').comp s' harg
      have hfull := (hsig.const_mul T).mul_const (‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2)
      refine hfull.congr_deriv ?_
      rw [show F' s' ξ = l2DerivIntegrand T s' ξ * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 from rfl,
        l2DerivIntegrand_def]
      have hth := theta_eq_neg_mul_sigmaDeriv (T * a ^ (2 * s'))
      change T * (sigmaDeriv (T * a ^ (2 * s')) * (T * (Real.log a * 2 * a ^ (2 * s')))) *
          ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 =
        -2 * T * Real.log a * theta (T * a ^ (2 * s')) * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2
      rw [hth]
      ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hs_mem)
    hF_meas hF_int hF'_meas h_bound ((integrable_norm_sq_fourier p).const_mul C) h_diff).2
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs_mem] with s' hs'
  rw [l2Efficiency_eq_integral_sigma (hβ.trans hs'.1).le hT.le p, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [F]
  ring

private lemma l2DerivIntegrand_pos_of_mem_ball {T s : ℝ} (hT : 0 < T)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ0 : ξ ≠ 0)
    (hball : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi))) :
    0 < l2DerivIntegrand T s ξ := by
  rw [l2DerivIntegrand_def]
  rw [Metric.mem_ball, dist_zero_right] at hball
  have ha_pos : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ0)
  have ha_lt : 2 * Real.pi * ‖ξ‖ < 1 := by
    calc 2 * Real.pi * ‖ξ‖ < 2 * Real.pi * (1 / (2 * Real.pi)) :=
          mul_lt_mul_of_pos_left hball (by positivity)
      _ = 1 := by field_simp
  have hlog_neg : Real.log (2 * Real.pi * ‖ξ‖) < 0 := Real.log_neg ha_pos ha_lt
  have hth_pos : 0 < theta (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
    theta_pos (mul_pos hT (Real.rpow_pos_of_pos ha_pos _))
  have hpos : 0 < 2 * T * (-Real.log (2 * Real.pi * ‖ξ‖)) *
      theta (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
    mul_pos (mul_pos (mul_pos two_pos hT) (neg_pos.mpr hlog_neg)) hth_pos
  linarith

private lemma l2DerivIntegrand_neg_of_notMem_closedBall {T s : ℝ} (hT : 0 < T)
    {ξ : EuclideanSpace ℝ (Fin n)}
    (hout : ξ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi))) :
    l2DerivIntegrand T s ξ < 0 := by
  rw [l2DerivIntegrand_def]
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hout
  have ha_gt : 1 < 2 * Real.pi * ‖ξ‖ := by
    calc 1 = 2 * Real.pi * (1 / (2 * Real.pi)) := by field_simp
      _ < 2 * Real.pi * ‖ξ‖ := mul_lt_mul_of_pos_left hout (by positivity)
  have ha_pos : 0 < 2 * Real.pi * ‖ξ‖ := zero_lt_one.trans ha_gt
  have hlog_pos : 0 < Real.log (2 * Real.pi * ‖ξ‖) := Real.log_pos ha_gt
  have hth_pos : 0 < theta (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
    theta_pos (mul_pos hT (Real.rpow_pos_of_pos ha_pos _))
  have hpos : 0 < 2 * T * Real.log (2 * Real.pi * ‖ξ‖) *
      theta (T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
    mul_pos (mul_pos (mul_pos two_pos hT) hlog_pos) hth_pos
  linarith

private lemma integrable_l2DerivIntegrand_mul_norm_sq {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      l2DerivIntegrand T s ξ * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2) volume := by
  set C : ℝ := max (T ^ 2 / (2 * s)) (1 / s)
  refine ((integrable_norm_sq_fourier p).const_mul C).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
  · exact (measurable_l2DerivIntegrand T hs.le).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 p)).norm.pow 2)
  · have hbd := abs_l2DerivIntegrand_le hT hs le_rfl ξ
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    exact mul_le_mul_of_nonneg_right hbd (sq_nonneg _)

private lemma integral_l2DerivIntegrand_pos_of_fourier_ball (hn : 0 < n) {T s : ℝ} (hT : 0 < T)
    (hs : 0 < s) {p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hp : p ≠ 0)
    (hsupp : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) →
        (𝓕 p : Lp ℂ 2 volume) ξ = 0) :
    0 < ∫ ξ : EuclideanSpace ℝ (Fin n),
      l2DerivIntegrand T s ξ * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 := by
  set G : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    l2DerivIntegrand T s ξ * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2
  have hG_int : Integrable G volume := integrable_l2DerivIntegrand_mul_norm_sq hT hs p
  have hne0 : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    simpa [not_ne_iff, Set.ofPred_eq_eq_singleton] using volume_singleton_eq_zero hn 0
  have hG_nn : 0 ≤ᵐ[volume] G := by
    filter_upwards [hne0, hsupp] with ξ hξ0 hξsupp
    by_cases hball : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi))
    · exact mul_nonneg (l2DerivIntegrand_pos_of_mem_ball hT hξ0 hball).le (sq_nonneg _)
    · simp [G, hξsupp hball]
  rw [integral_pos_iff_support_of_nonneg_ae hG_nn hG_int]
  by_contra hzero
  rw [not_lt, nonpos_iff_eq_zero] at hzero
  have hG_ae : G =ᵐ[volume] 0 := by
    rw [EventuallyEq, ae_iff]
    simpa [Function.support] using hzero
  have hfp_ae : (𝓕 p : Lp ℂ 2 volume) =ᵐ[volume] 0 := by
    filter_upwards [hne0, hsupp, hG_ae] with ξ hξ0 hξsupp hξG
    by_cases hball : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi))
    · have hpos := l2DerivIntegrand_pos_of_mem_ball (T := T) (s := s) hT hξ0 hball
      have hmul : l2DerivIntegrand T s ξ * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 = 0 := hξG
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact False.elim (hpos.ne' h1)
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    · exact hξsupp hball
  have hfp0 : 𝓕 p = 0 := Lp.ext (hfp_ae.trans (Lp.coeFn_zero ℂ 2 volume).symm)
  exact hp ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).map_eq_zero_iff.mp hfp0)

private lemma integral_l2DerivIntegrand_neg_of_fourier_compl (hn : 0 < n) {T s : ℝ} (hT : 0 < T)
    (hs : 0 < s) {p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hp : p ≠ 0)
    (hsupp : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) →
        (𝓕 p : Lp ℂ 2 volume) ξ = 0) :
    ∫ ξ : EuclideanSpace ℝ (Fin n),
      l2DerivIntegrand T s ξ * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 < 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hsphere : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume,
      ξ ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) := by
    have hsp := Measure.addHaar_sphere (μ := volume)
      (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi))
    rw [ae_iff]
    convert hsp using 2
    ext ξ
    simp
  set H : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    -(l2DerivIntegrand T s ξ * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2)
  have hH_int : Integrable H volume := (integrable_l2DerivIntegrand_mul_norm_sq hT hs p).neg
  have hH_nn : 0 ≤ᵐ[volume] H := by
    filter_upwards [hsphere, hsupp] with ξ hxs hxb
    by_cases hcb : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi))
    · have hball : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) := by
        rw [← Metric.ball_union_sphere] at hcb
        exact hcb.resolve_right hxs
      simp [H, hxb hball]
    · have hneg := l2DerivIntegrand_neg_of_notMem_closedBall (T := T) (s := s) hT hcb
      simp only [H]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _))
  have hH_pos : 0 < ∫ ξ, H ξ := by
    rw [integral_pos_iff_support_of_nonneg_ae hH_nn hH_int]
    by_contra hzero
    rw [not_lt, nonpos_iff_eq_zero] at hzero
    have hH_ae : H =ᵐ[volume] 0 := by
      rw [EventuallyEq, ae_iff]
      simpa [Function.support] using hzero
    have hfp_ae : (𝓕 p : Lp ℂ 2 volume) =ᵐ[volume] 0 := by
      filter_upwards [hsphere, hsupp, hH_ae] with ξ hxs hxb hξH
      by_cases hcb : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi))
      · have hball : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) := by
          rw [← Metric.ball_union_sphere] at hcb
          exact hcb.resolve_right hxs
        exact hxb hball
      · have hneg := l2DerivIntegrand_neg_of_notMem_closedBall (T := T) (s := s) hT hcb
        have hmul : l2DerivIntegrand T s ξ * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2 = 0 := by
          have : -(l2DerivIntegrand T s ξ * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2) = 0 := hξH
          linarith
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact False.elim (hneg.ne h1)
        · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    have hfp0 : 𝓕 p = 0 := Lp.ext (hfp_ae.trans (Lp.coeFn_zero ℂ 2 volume).symm)
    exact hp ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).map_eq_zero_iff.mp hfp0)
  rw [show (∫ ξ, H ξ) = -(∫ ξ, l2DerivIntegrand T s ξ * ‖(𝓕 p : Lp ℂ 2 volume) ξ‖ ^ 2) from
    integral_neg _] at hH_pos
  linarith

/-- **Theorem 3.5 (Part 2)**: if $n \ge 1$, $T > 0$, $p \ne 0$ in $L^2(\mathbb{R}^n)$, and
$\widehat{p}$ vanishes almost everywhere outside $B_{1/(2\pi)}$, then
$s \mapsto \mathcal{J}(s, T; p)$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_l2Efficiency_of_fourier_ball (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hp : p ≠ 0)
    (hsupp : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) →
        (𝓕 p : Lp ℂ 2 volume) ξ = 0) :
    StrictMonoOn (fun s ↦ l2Efficiency n s T p) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    ((continuousOn_l2Efficiency hn hT.le p).mono Icc_subset_Ici_self) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_l2Efficiency hT hs p).deriv]
  exact integral_l2DerivIntegrand_pos_of_fourier_ball hn hT hs.1 hp hsupp

/-- **Theorem 3.5 (Part 2, Optimality at $s = 1$)**: under the hypotheses of
`strictMonoOn_l2Efficiency_of_fourier_ball`, Gaussian dispersal $s = 1$ strictly outperforms
every $s \in [0, 1)$. -/
theorem l2Efficiency_lt_one_of_fourier_ball (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hp : p ≠ 0)
    (hsupp : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) →
        (𝓕 p : Lp ℂ 2 volume) ξ = 0)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    l2Efficiency n s T p < l2Efficiency n 1 T p :=
  strictMonoOn_l2Efficiency_of_fourier_ball hn hT hp hsupp ⟨hs.1, hs.2.le⟩
    ⟨zero_le_one, le_rfl⟩ hs.2

/-- **Theorem 3.5 (Part 3)**: if $n \ge 1$, $T > 0$, $p \ne 0$ in $L^2(\mathbb{R}^n)$, and
$\widehat{p}$ vanishes almost everywhere inside $B_{1/(2\pi)}$, then
$s \mapsto \mathcal{J}(s, T; p)$ is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_l2Efficiency_of_fourier_compl (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hp : p ≠ 0)
    (hsupp : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) →
        (𝓕 p : Lp ℂ 2 volume) ξ = 0) :
    StrictAntiOn (fun s ↦ l2Efficiency n s T p) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    ((continuousOn_l2Efficiency hn hT.le p).mono Icc_subset_Ici_self) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_l2Efficiency hT hs p).deriv]
  exact integral_l2DerivIntegrand_neg_of_fourier_compl hn hT hs.1 hp hsupp

/-- **Theorem 3.5 (Part 3, Optimality at $s = 0$)**: under the hypotheses of
`strictAntiOn_l2Efficiency_of_fourier_compl`, $s = 0$ strictly outperforms every
$s \in (0, 1]$. -/
theorem l2Efficiency_lt_zero_of_fourier_compl (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hp : p ≠ 0)
    (hsupp : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) →
        (𝓕 p : Lp ℂ 2 volume) ξ = 0)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    l2Efficiency n s T p < l2Efficiency n 0 T p :=
  strictAntiOn_l2Efficiency_of_fourier_compl hn hT hp hsupp ⟨le_rfl, zero_le_one⟩
    ⟨hs.1.le, hs.2⟩ hs.1

end L2Monotonicity

/-! ### Remark 4.1, Frequency Modulation, and Figure 1 Model Examples -/

section ModulationAndExamples

variable {n : ℕ}

private lemma continuous_coe_fourierChar_inner (w : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (𝐞 ⟪x, w⟫_ℝ : ℂ)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (𝐞 ⟪x, w⟫_ℝ : ℂ)) =
      fun x ↦ Complex.exp (↑(2 * Real.pi * ⟪x, w⟫_ℝ) * Complex.I) := by
    ext x; exact Real.fourierChar_apply ⟪x, w⟫_ℝ
  rw [heq]
  fun_prop

private lemma memLp_modulateLp (w : EuclideanSpace ℝ (Fin n))
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ 𝐞 ⟪x, w⟫_ℝ • (p : _ → ℂ) x) 2 volume := by
  refine (Lp.memLp p).mono ?_ (ae_of_all _ fun x ↦ ?_)
  · have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ 𝐞 ⟪x, w⟫_ℝ • (p : _ → ℂ) x) =
        fun x ↦ (𝐞 ⟪x, w⟫_ℝ : ℂ) * (p : _ → ℂ) x := rfl
    rw [heq]
    exact (continuous_coe_fourierChar_inner w).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable p)
  · simp [Circle.norm_smul]

/-- Modulation of $p \in L^2(\mathbb{R}^n, \mathbb{C})$ by the plane wave
$x \mapsto e^{2\pi i \langle x, w\rangle}$, shifting $\widehat{p}(\xi)$ to $\widehat{p}(\xi - w)$.
-/
def modulateLp (w : EuclideanSpace ℝ (Fin n))
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_modulateLp w p).toLp (fun x ↦ 𝐞 ⟪x, w⟫_ℝ • (p : _ → ℂ) x)

/-- Almost-everywhere representative of `modulateLp w p`. -/
theorem coeFn_modulateLp (w : EuclideanSpace ℝ (Fin n))
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (modulateLp w p : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ 𝐞 ⟪x, w⟫_ℝ • (p : _ → ℂ) x :=
  (memLp_modulateLp w p).coeFn_toLp

/-- Modulation by zero frequency is the identity on $L^2(\mathbb{R}^n, \mathbb{C})$. -/
@[simp]
theorem modulateLp_zero (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    modulateLp 0 p = p := by
  refine Lp.ext ?_
  filter_upwards [coeFn_modulateLp 0 p] with x hx
  simp [hx]

/-- Frequency modulation preserves the $L^2$ norm. -/
@[simp]
theorem norm_modulateLp (w : EuclideanSpace ℝ (Fin n))
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖modulateLp w p‖ = ‖p‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  exact le_antisymm
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
      ((coeFn_modulateLp w p).mono fun x hx ↦ by rw [hx, Circle.norm_smul]))
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
      ((coeFn_modulateLp w p).mono fun x hx ↦ by rw [hx, Circle.norm_smul]))

private lemma modulateLp_sub (w : EuclideanSpace ℝ (Fin n))
    (p q : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    modulateLp w (p - q) = modulateLp w p - modulateLp w q := by
  refine Lp.ext ?_
  filter_upwards [coeFn_modulateLp w (p - q), coeFn_modulateLp w p, coeFn_modulateLp w q,
    Lp.coeFn_sub p q, Lp.coeFn_sub (modulateLp w p) (modulateLp w q)] with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, smul_sub]

private lemma coeFn_translateLp_two {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(Measure.translateLp volume 2 w f) =ᵐ[volume] ⇑f ∘ (· + w) :=
  Measure.coeFn_translateLp w f

/-- The $L^2$ Fourier transform of `modulateLp w p` is the translation of `𝓕 p` by `-w`. -/
theorem fourier_modulateLp_eq_translateLp (w : EuclideanSpace ℝ (Fin n))
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    𝓕 (modulateLp w p) = Measure.translateLp volume 2 (-w) (𝓕 p) := by
  set Φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := fun q ↦ 𝓕 (modulateLp w q)
  set Ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    fun q ↦ Measure.translateLp volume 2 (-w) (𝓕 q)
  have hΦ_cont : Continuous Φ := by
    have hmod_cont : Continuous (modulateLp (n := n) w) := by
      refine continuous_iff_continuousAt.mpr fun q ↦ ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun {q'} hq' ↦ ?_⟩
      simpa [dist_eq_norm, ← modulateLp_sub, norm_modulateLp] using hq'
    exact (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).continuous.comp hmod_cont
  have hΨ_cont : Continuous Ψ :=
    (Measure.translateLp volume 2 (-w)).continuous.comp
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).continuous
  change Φ p = Ψ p
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) p
    (isClosed_eq hΦ_cont hΨ_cont) fun φ ↦ ?_
  generalize hq : SchwartzMap.toLpCLM ℝ ℂ 2 volume φ = q
  rw [SchwartzMap.toLpCLM_apply] at hq
  set g : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ 𝐞 ⟪x, w⟫_ℝ • φ x
  have hg_int : Integrable g := by
    refine (φ.integrable (μ := volume)).mono ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (continuous_coe_fourierChar_inner w).aestronglyMeasurable.mul
        φ.continuous.aestronglyMeasurable
    · simp [g, Circle.norm_smul]
  have hg_mem : MemLp g 2 volume := by
    refine MemLp.of_le (E := ℂ) (F := ℂ) (φ.memLp 2 volume) ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (continuous_coe_fourierChar_inner w).aestronglyMeasurable.mul
        φ.continuous.aestronglyMeasurable
    · simp [g, Circle.norm_smul]
  have hq_ae : (q : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] φ := by
    rw [← hq]
    exact φ.coeFn_toLp 2 volume
  have hmod_eq : modulateLp w q = hg_mem.toLp g := by
    refine Lp.ext ?_
    filter_upwards [coeFn_modulateLp w q, hq_ae, hg_mem.coeFn_toLp] with x h1 h2 h3
    rw [h1, h3, h2]
  have hLHS : ⇑(Φ q) =ᵐ[volume] fun ξ ↦ 𝓕 (φ : _ → ℂ) (ξ - w) := by
    dsimp only [Φ]
    rw [hmod_eq]
    refine (hg_int.coeFn_fourier_toLp hg_mem).trans (ae_of_all _ fun ξ ↦ ?_)
    exact TauCeti.fourier_fourierChar_smul (φ : _ → ℂ) w ξ
  have hFφ : ⇑(𝓕 q : Lp ℂ 2 volume) =ᵐ[volume] 𝓕 (φ : _ → ℂ) := by
    rw [← hq, SchwartzMap.toLp_fourier_eq]
    exact ((𝓕 φ).coeFn_toLp 2 volume).trans
      (ae_of_all _ fun ξ ↦ congrFun (SchwartzMap.fourier_coe φ) ξ)
  have hRHS : ⇑(Ψ q) =ᵐ[volume] fun ξ ↦ 𝓕 (φ : _ → ℂ) (ξ - w) := by
    dsimp only [Ψ]
    refine (coeFn_translateLp_two (-w) (𝓕 q : Lp ℂ 2 volume)).trans ?_
    filter_upwards [(measurePreserving_add_right volume (-w)).quasiMeasurePreserving.ae_eq_comp
      hFφ] with ξ hξ
    simpa [sub_eq_add_neg] using hξ
  exact Lp.ext (hLHS.trans hRHS.symm)

/-- Almost everywhere, the $L^2$ Fourier transform of `modulateLp w p` is `fun ξ ↦ 𝓕 p (ξ - w)`.
-/
theorem coeFn_fourier_modulateLp (w : EuclideanSpace ℝ (Fin n))
    (p : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(𝓕 (modulateLp w p) : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ ↦ (𝓕 p : Lp ℂ 2 volume) (ξ - w) := by
  rw [fourier_modulateLp_eq_translateLp]
  filter_upwards [Measure.coeFn_translateLp (-w) (𝓕 p)] with ξ hξ
  simpa [sub_eq_add_neg] using hξ

/-- **Remark 4.1**: given $n \ge 1$, $T > 0$, a unit vector $v \in S^{n-1}$, $p_0 \ne 0$ in
$L^2(\mathbb{R}^n)$ with $\widehat{p}_0$ supported in $B_{1/(2\pi)}$, and any $s_0 \in (0, 1)$,
there exists an intermediate shift $r_0 \in (0, \frac{3}{2\pi})$ such that $s_0$ is a critical
point of $s \mapsto \mathcal{J}(s, T; \mathrm{modulateLp}(r_0 v, p_0))$. -/
theorem exists_criticalPoint_l2Efficiency_modulate (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {p₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hp₀ : p₀ ≠ 0)
    (hsupp : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) →
        (𝓕 p₀ : Lp ℂ 2 volume) ξ = 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ r₀ ∈ Ioo (0 : ℝ) (3 / (2 * Real.pi)),
      HasDerivAt (fun s ↦ l2Efficiency n s T (modulateLp (r₀ • v) p₀)) 0 s₀ := by
  set g : ℝ → ℝ := fun r ↦
    ∫ ξ : EuclideanSpace ℝ (Fin n),
      l2DerivIntegrand T s₀ ξ * ‖(𝓕 (modulateLp (r • v) p₀) : Lp ℂ 2 volume) ξ‖ ^ 2
  have hg_deriv : ∀ r : ℝ,
      HasDerivAt (fun s ↦ l2Efficiency n s T (modulateLp (r • v) p₀)) (g r) s₀ := fun r ↦
    hasDerivAt_l2Efficiency hT hs₀ (modulateLp (r • v) p₀)
  have hg0 : 0 < g 0 := by
    simp only [g, zero_smul, modulateLp_zero]
    exact integral_l2DerivIntegrand_pos_of_fourier_ball hn hT hs₀.1 hp₀ hsupp
  set r₁ : ℝ := 3 / (2 * Real.pi)
  have hr₁_pos : 0 < r₁ := by positivity
  have hgr₁ : g r₁ < 0 := by
    set w : EuclideanSpace ℝ (Fin n) := r₁ • v
    have hmod_ne : modulateLp w p₀ ≠ 0 := by
      intro h0
      exact hp₀ (norm_eq_zero.mp (by rw [← norm_modulateLp w p₀, h0, norm_zero]))
    have hsupp_w : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
        ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) →
          (𝓕 (modulateLp w p₀) : Lp ℂ 2 volume) ξ = 0 := by
      have hshift_supp : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
          ξ - w ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) →
            (𝓕 p₀ : Lp ℂ 2 volume) (ξ - w) = 0 :=
        (measurePreserving_sub_right volume w).quasiMeasurePreserving.ae hsupp
      filter_upwards [coeFn_fourier_modulateLp w p₀, hshift_supp] with ξ hξ hξs hball
      rw [hξ]
      refine hξs ?_
      rw [Metric.mem_ball, dist_zero_right] at hball ⊢
      have hw_norm : ‖w‖ = 3 / (2 * Real.pi) := by
        rw [norm_smul, Real.norm_of_nonneg hr₁_pos.le, hv, mul_one]
      have htri : ‖w‖ - ‖ξ‖ ≤ ‖ξ - w‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le w ξ
      have hsub_eq : 3 / (2 * Real.pi) - 1 / (2 * Real.pi) = 2 * (1 / (2 * Real.pi)) := by ring
      have hpi_pos : 0 < 1 / (2 * Real.pi) := by positivity
      linarith
    exact integral_l2DerivIntegrand_neg_of_fourier_compl hn hT hs₀.1 hmod_ne hsupp_w
  have hg_eq : ∀ r : ℝ, g r = ∫ ξ : EuclideanSpace ℝ (Fin n),
      l2DerivIntegrand T s₀ (ξ + r • v) * ‖(𝓕 p₀ : Lp ℂ 2 volume) ξ‖ ^ 2 := fun r ↦ by
    have h1 : g r = ∫ ξ : EuclideanSpace ℝ (Fin n),
        l2DerivIntegrand T s₀ ξ * ‖(𝓕 p₀ : Lp ℂ 2 volume) (ξ - r • v)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fourier_modulateLp (r • v) p₀] with ξ hξ
      rw [hξ]
    rw [h1, ← integral_add_right_eq_self (μ := volume) (fun ξ ↦
      l2DerivIntegrand T s₀ ξ * ‖(𝓕 p₀ : Lp ℂ 2 volume) (ξ - r • v)‖ ^ 2) (r • v)]
    simp
  have hg_cont : Continuous g := by
    rw [show g = fun r ↦ ∫ ξ : EuclideanSpace ℝ (Fin n),
        l2DerivIntegrand T s₀ (ξ + r • v) * ‖(𝓕 p₀ : Lp ℂ 2 volume) ξ‖ ^ 2 from funext hg_eq]
    set C : ℝ := max (T ^ 2 / (2 * s₀)) (1 / s₀)
    refine continuous_of_dominated (bound := fun ξ ↦ C * ‖(𝓕 p₀ : Lp ℂ 2 volume) ξ‖ ^ 2)
      ?_ ?_ ((integrable_norm_sq_fourier p₀).const_mul C) ?_
    · intro r
      exact ((continuous_l2DerivIntegrand hT hs₀.1).comp
        (continuous_id.add continuous_const)).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (𝓕 p₀)).norm.pow 2)
    · intro r
      refine ae_of_all _ fun ξ ↦ ?_
      have hbd := abs_l2DerivIntegrand_le hT hs₀.1 le_rfl (ξ + r • v)
      rw [Real.norm_eq_abs, abs_mul, abs_sq]
      exact mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
    · refine ae_of_all _ fun ξ ↦ ?_
      exact ((continuous_l2DerivIntegrand hT hs₀.1).comp
        (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc' hr₁_pos.le hg_cont.continuousOn
    ⟨hgr₁.le, hg0.le⟩
  have hr₀_ne0 : r₀ ≠ 0 := fun h0 ↦ by subst h0; linarith
  have hr₀_ne1 : r₀ ≠ r₁ := fun h1 ↦ by subst h1; linarith
  refine ⟨r₀, ⟨lt_of_le_of_ne hr₀_mem.1 hr₀_ne0.symm, lt_of_le_of_ne hr₀_mem.2 hr₀_ne1⟩, ?_⟩
  simpa [hr₀_eq] using hg_deriv r₀

/-- **Section 3.3 / Figure 2**: 1D Fourier transform of the symmetric interval indicator
$\chi_{(-a, a)}$ equals $2 a\,\mathrm{sinc}(2\pi a \xi)$. -/
theorem fourier_Ioo_symm {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 ((Ioo (-a) a).indicator (fun _ ↦ (1 : ℂ))) ξ =
      ((2 * a * Real.sinc (2 * Real.pi * a * ξ) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hind : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
      (Ioo (-a) a).indicator (fun _ ↦ (1 : ℂ)) v) =
      (Ioo (-a) a).indicator (fun v ↦ Complex.exp (↑(-2 * Real.pi * ξ * v) * Complex.I)) := by
    ext v
    by_cases hv : v ∈ Ioo (-a) a
    · simp only [indicator_of_mem hv, smul_eq_mul, mul_one]
      congr 2; push_cast; ring
    · simp [indicator_of_notMem hv]
  rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, Real.sinc_zero]
    push_cast; ring
  · have hc : -2 * Real.pi * ξ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) hc (a := -a) (b := a)
    simp only [Complex.real_smul] at hsub
    have hnorm : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ξ * v) * Complex.I)) =
        fun v ↦ Complex.exp (↑((-2 * Real.pi * ξ) * v) * Complex.I) := rfl
    rw [hnorm, hsub]
    have hlim1 : (-2 * Real.pi * ξ) * (-a) = -((-2 * Real.pi * ξ) * a) := by ring
    rw [hlim1, integral_exp_mul_I_eq_sinc ((-2 * Real.pi * ξ) * a)]
    have harg : (-2 * Real.pi * ξ) * a = -(2 * Real.pi * a * ξ) := by ring
    rw [harg, Real.sinc_neg]
    have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
    have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hξc, hpic]

/-- **Section 3.3 / Equation (18)**: for $a > 0$ and $\xi \ne 0$,
$\widehat{\chi_{(-a, a)}}(\xi) = \frac{\sin(2\pi a \xi)}{\pi \xi}$. -/
theorem fourier_Ioo_symm_of_ne_zero {a ξ : ℝ} (ha : 0 < a) (hξ : ξ ≠ 0) :
    𝓕 ((Ioo (-a) a).indicator (fun _ ↦ (1 : ℂ))) ξ =
      ((Real.sin (2 * Real.pi * a * ξ) / (Real.pi * ξ) : ℝ) : ℂ) := by
  rw [fourier_Ioo_symm ha ξ]
  have hne : 2 * Real.pi * a * ξ ≠ 0 := by positivity
  rw [Real.sinc_of_ne_zero hne]
  congr 1
  field_simp [ha.ne', hξ, Real.pi_ne_zero]

/-- **Figure 1 (Complex inverse Fourier transform)**: for any $a \in \mathbb{R}$ and $x \ne 0$,
$$\mathcal{F}^{-1}[\chi_{(-1/2, 1/2)}(\cdot - a)](x) =
  e^{2\pi i a x}\frac{\sin(\pi x)}{\pi x}.$$ -/
theorem fourierInv_Ioo_half_sub (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    𝓕⁻ (fun ξ : ℝ ↦ (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (ξ - a)) x =
      Complex.exp (↑(2 * Real.pi * a * x) * Complex.I) *
        ((Real.sin (Real.pi * x) / (Real.pi * x) : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq']
  have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun ξ : ℝ ↦
    Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) •
      (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (ξ - a)) a
  rw [← hshift]
  have hfact : (fun η : ℝ ↦
      Complex.exp (↑(2 * Real.pi * ⟪η + a, x⟫_ℝ) * Complex.I) •
        (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (η + a - a)) =
      fun η : ℝ ↦ Complex.exp (↑(2 * Real.pi * a * x) * Complex.I) *
        (Complex.exp (↑(-2 * Real.pi * η * (-x)) * Complex.I) •
          (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) η) := by
    ext η
    simp only [add_sub_cancel_right, RCLike.inner_apply, conj_trivial, smul_eq_mul,
      ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfact, integral_const_mul, ← Real.fourier_real_eq_integral_exp_smul,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring,
    fourier_Ioo_symm_of_ne_zero (by norm_num : (0 : ℝ) < 1 / 2) (neg_ne_zero.mpr hx)]
  congr 2
  rw [show 2 * Real.pi * (1 / 2 : ℝ) * (-x) = -(Real.pi * x) by ring, Real.sin_neg, mul_neg,
    neg_div_neg_eq]

/-- **Figure 1 (Real part)**: for any $a \in \mathbb{R}$ and $x \ne 0$,
$$\mathrm{Re}\,\mathcal{F}^{-1}[\chi_{(-1/2, 1/2)}(\cdot - a)](x) =
  \frac{\cos(2\pi a x)\sin(\pi x)}{\pi x}.$$ -/
theorem re_fourierInv_Ioo_half_sub (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (𝓕⁻ (fun ξ : ℝ ↦ (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (ξ - a)) x).re =
      Real.cos (2 * Real.pi * a * x) * Real.sin (Real.pi * x) / (Real.pi * x) := by
  rw [fourierInv_Ioo_half_sub a hx, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    zero_mul, add_zero, mul_div_assoc]

/-- **Figure 1 (Symmetrized real wave packet)**: for any $a \in \mathbb{R}$ and $x \ne 0$, the
inverse Fourier transform of
$\frac{1}{2}(\chi_{(-1/2,1/2)}(\xi - a) + \chi_{(-1/2,1/2)}(\xi + a))$
equals $\frac{\cos(2\pi a x)\sin(\pi x)}{\pi x}$. -/
theorem fourierInv_Ioo_half_symm_avg (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    𝓕⁻ (fun ξ : ℝ ↦ ((1 / 2 : ℝ) : ℂ) *
        ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (ξ - a) +
         (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (ξ + a))) x =
      ((Real.cos (2 * Real.pi * a * x) * Real.sin (Real.pi * x) / (Real.pi * x) : ℝ) : ℂ) := by
  have hint_shift : ∀ c : ℝ, Integrable (fun ξ : ℝ ↦
      (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (ξ - c)) := fun c ↦ by
    have hbase : Integrable ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ))) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (C := (1 : ℂ)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    simpa [sub_eq_add_neg] using hbase.comp_add_right (-c)
  have heq : (fun ξ : ℝ ↦ ((1 / 2 : ℝ) : ℂ) *
      ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (ξ - a) +
       (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (ξ + a))) =
      fun ξ ↦ ((1 / 2 : ℝ) : ℂ) •
        ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (ξ - a) +
         (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (ξ - (-a))) := by
    ext ξ; simp [sub_neg_eq_add]
  rw [heq, Real.fourierInv_eq']
  have hsmul : ∫ v : ℝ, Complex.exp (↑(2 * Real.pi * ⟪v, x⟫_ℝ) * Complex.I) • (((1 / 2 : ℝ) : ℂ) •
      ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (v - a) +
       (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (v - (-a)))) =
      ((1 / 2 : ℝ) : ℂ) * ∫ v : ℝ, Complex.exp (↑(2 * Real.pi * ⟪v, x⟫_ℝ) * Complex.I) •
        ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (v - a) +
         (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (v - (-a))) := by
    simp_rw [smul_eq_mul, mul_left_comm (Complex.exp _), integral_const_mul]
  rw [hsmul]
  have hint_exp : ∀ c : ℝ, Integrable (fun v : ℝ ↦
      Complex.exp (↑(2 * Real.pi * ⟪v, x⟫_ℝ) * Complex.I) •
        (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (v - c)) := fun c ↦ by
    refine (hint_shift c).norm.mono' ?_ (ae_of_all _ fun v ↦ ?_)
    · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul
        continuous_const)).aestronglyMeasurable).smul (hint_shift c).aestronglyMeasurable
    · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [smul_add]
  rw [integral_add (hint_exp a) (hint_exp (-a)), ← Real.fourierInv_eq', ← Real.fourierInv_eq',
    fourierInv_Ioo_half_sub a hx, fourierInv_Ioo_half_sub (-a) hx]
  have hcos : Complex.exp (↑(2 * Real.pi * a * x) * Complex.I) +
      Complex.exp (↑(2 * Real.pi * (-a) * x) * Complex.I) =
      2 * (Real.cos (2 * Real.pi * a * x) : ℂ) := by
    rw [show 2 * Real.pi * (-a) * x = -(2 * Real.pi * a * x) by ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  calc ((1 / 2 : ℝ) : ℂ) * (Complex.exp (↑(2 * Real.pi * a * x) * Complex.I) *
          ((Real.sin (Real.pi * x) / (Real.pi * x) : ℝ) : ℂ) +
        Complex.exp (↑(2 * Real.pi * (-a) * x) * Complex.I) *
          ((Real.sin (Real.pi * x) / (Real.pi * x) : ℝ) : ℂ))
      = ((1 / 2 : ℝ) : ℂ) * ((Complex.exp (↑(2 * Real.pi * a * x) * Complex.I) +
          Complex.exp (↑(2 * Real.pi * (-a) * x) * Complex.I)) *
          ((Real.sin (Real.pi * x) / (Real.pi * x) : ℝ) : ℂ)) := by ring
    _ = ((1 / 2 : ℝ) : ℂ) * ((2 * (Real.cos (2 * Real.pi * a * x) : ℂ)) *
          ((Real.sin (Real.pi * x) / (Real.pi * x) : ℝ) : ℂ)) := by rw [hcos]
    _ = ((Real.cos (2 * Real.pi * a * x) * Real.sin (Real.pi * x) / (Real.pi * x) : ℝ) : ℂ) := by
        push_cast; ring

/-- **Remark 4.1 (Non-vacuity example)**: in any dimension $n \ge 1$, there exists an explicit
nonzero $p_0 \in L^2(\mathbb{R}^n, \mathbb{C})$ with $\widehat{p}_0 = \chi_{B_{1/(3\pi)}}$ a.e.,
strictly increasing $L^2$ efficiency for every $T > 0$, and an internal critical point
$r_0 \in (0, \frac{3}{2\pi})$ under modulation along any unit vector $v \in S^{n-1}$. -/
theorem example_ball_one_third_pi (hn : 0 < n) :
    ∃ p₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      p₀ ≠ 0 ∧
      (𝓕 p₀ : Lp ℂ 2 volume) =ᵐ[volume]
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (3 * Real.pi))).indicator
          (fun _ ↦ (1 : ℂ)) ∧
      (∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
        ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) →
          (𝓕 p₀ : Lp ℂ 2 volume) ξ = 0) ∧
      (∀ T > 0, StrictMonoOn (fun s ↦ l2Efficiency n s T p₀) (Icc 0 1)) ∧
      (∀ T > 0, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∀ s₀ ∈ Ioo (0 : ℝ) 1,
        ∃ r₀ ∈ Ioo (0 : ℝ) (3 / (2 * Real.pi)),
          HasDerivAt (fun s ↦ l2Efficiency n s T (modulateLp (r₀ • v) p₀)) 0 s₀) := by
  set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (1 / (3 * Real.pi))
  have hB_mem : MemLp (B.indicator (fun _ ↦ (1 : ℂ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet (1 : ℂ)
      (Or.inr measure_ball_lt_top.ne)
  set q : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hB_mem.toLp (B.indicator (fun _ ↦ (1 : ℂ)))
  set p₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).symm q
  have h𝓕p₀ : 𝓕 p₀ = q := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).apply_symm_apply q
  have hae : (𝓕 p₀ : Lp ℂ 2 volume) =ᵐ[volume] B.indicator (fun _ ↦ (1 : ℂ)) := by
    rw [h𝓕p₀]
    exact hB_mem.coeFn_toLp
  have hne : p₀ ≠ 0 := by
    intro hp0
    have hq0 : q = 0 := by
      rw [← h𝓕p₀, hp0]
      exact (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).map_zero
    have hae0 : B.indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume] 0 := by
      filter_upwards [hae] with ξ hξ
      rw [← hξ, h𝓕p₀, hq0]
      simp
    have hB_pos : 0 < volume B := Metric.measure_ball_pos volume 0 (by positivity)
    have hB_sub : B ⊆ {ξ | B.indicator (fun _ ↦ (1 : ℂ)) ξ ≠ 0} := fun ξ hξ ↦ by
      simp [hξ]
    rw [EventuallyEq, ae_iff] at hae0
    exact hB_pos.ne' (le_bot_iff.mp ((measure_mono hB_sub).trans_eq hae0))
  have hsupp : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * Real.pi)) →
        (𝓕 p₀ : Lp ℂ 2 volume) ξ = 0 := by
    filter_upwards [hae] with ξ hξ hout
    rw [hξ]
    have hnotB : ξ ∉ B := by
      intro hξB
      apply hout
      rw [Metric.mem_ball, dist_zero_right] at hξB ⊢
      have hlt : 1 / (3 * Real.pi) < 1 / (2 * Real.pi) := by
        gcongr; norm_num
      exact hξB.trans hlt
    exact indicator_of_notMem hnotB _
  refine ⟨p₀, hne, hae, hsupp, fun T hT ↦
    strictMonoOn_l2Efficiency_of_fourier_ball hn hT hne hsupp,
    fun T hT v hv s₀ hs₀ ↦
      exists_criticalPoint_l2Efficiency_modulate hn hT hv hne hsupp hs₀⟩

end ModulationAndExamples

end Papers.arxiv_2508_13487
