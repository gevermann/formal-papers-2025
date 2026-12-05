module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Calvert, Dana Randall, "Local-global
   correlations of dynamics on disordered energy landscapes", arXiv:2508.04501,
   https://arxiv.org/abs/2508.04501. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04501.Definitions

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.Moments.SubGaussianMoments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Concentration and Barrier Sample-Variance Moment Bounds

Formalizes the concentration inequalities and moment bounds in Section 4.2 of Calvert--Randall
(`arXiv:2508.04501`): the `1`-Lipschitz property of log-sum-exp with respect to the Euclidean norm,
dimension-free Gaussian concentration and central moment bounds for `1`-Lipschitz functions of
i.i.d. centered Gaussians, moment bounds comparing the empirical variance `Var(X_I)` of
identically distributed variables with the population variance and fourth central moment, and the
resulting explicit bounds `E[Var(A_I)] ≤ 4 σ_B^2` and `E[(Var(A_I))^2] ≤ 1720 σ_B^4` for separable
disordered energy landscapes on regular graphs.

## Main declarations

* `Papers.arxiv_2508_04501.lipschitzWith_one_logSumExp`: `s.logSumExp` is `1`-Lipschitz on
  `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2508_04501.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_gaussian`:
  Gaussian concentration inequality `P(|f(g) - E[f(g)]| ≥ t) ≤ 2 exp(-t^2 / (2 σ^2))`.
* `Papers.arxiv_2508_04501.centralMoment_le_of_lipschitzWith_gaussian`: `m`-th central moment
  bound `μ_m(f(g)) ≤ m Γ(m / 2) (2 σ^2)^{m / 2}`, together with specializations `m = 2` (`≤ 4 σ^2`)
  and `m = 4` (`≤ 16 σ^4`).
* `Papers.arxiv_2508_04501.expected_sampleVariance_le_variance`:
  `E[Var(X_I)] ≤ Var(X_{i₀})`.
* `Papers.arxiv_2508_04501.expected_sampleVariance_sq_le_forty_mul_centralMoment_four`:
  `E[(Var(X_I))^2] ≤ 40 μ_4(X_{i₀})`.
* `Papers.arxiv_2508_04501.expected_sampleVariance_barrierLogSum_le`:
  `E[Var(A_I(B))] ≤ 4 σ_B^2` on separable disordered energy landscapes over regular graphs.
* `Papers.arxiv_2508_04501.expected_sampleVariance_barrierLogSum_sq_le`:
  `E[(Var(A_I(B)))^2] ≤ 1720 σ_B^4` on separable disordered energy landscapes over regular graphs.

## Source correspondence

`main.tex` (`arXiv:2508.04501v1`), Section 4.2:
* Lemma 4.2 (`\label{lem:logsumexp partial bd}`): `lipschitzWith_one_logSumExp`.
* Lemma 4.3 (`\label{lem:gci}`): `measureReal_abs_sub_integral_ge_le_of_lipschitzWith_gaussian`.
* Lemma 4.4 (`\label{lem:vargci}`): `centralMoment_le_of_lipschitzWith_gaussian`,
  `variance_le_four_mul_sq_of_lipschitzWith_gaussian`,
  `centralMoment_four_le_sixteen_mul_pow_four_of_lipschitzWith_gaussian`.
* Lemma 4.5 (`\label{lem:replace_var}`): `expected_sampleVariance_le_variance`,
  `expected_sampleVariance_sq_le_forty_mul_centralMoment_four`, `memLp_two_sampleVariance`.
* Lemma 4.6 (`\label{lem: final varai bds}`): `expected_sampleVariance_barrierLogSum_le`,
  `expected_sampleVariance_barrierLogSum_sq_le`, `memLp_two_sampleVariance_barrierLogSum`.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_04501

/-! ### 1. Euclidean Lipschitz bound for log-sum-exp -/

section LogSumExpLipschitz

private lemma hasDerivAt_logSumExp_segment {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (x y : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ s.logSumExp (fun i ↦ x.ofLp i + u * (y.ofLp i - x.ofLp i)))
      (∑ i ∈ s, s.softmax (fun j ↦ x.ofLp j + t * (y.ofLp j - x.ofLp j)) i *
        (y.ofLp i - x.ofLp i))
      t := by
  let z : ℝ → ι → ℝ := fun u i ↦ x.ofLp i + u * (y.ofLp i - x.ofLp i)
  have hz_deriv : ∀ i ∈ s, HasDerivAt (fun u : ℝ ↦ z u i) (y.ofLp i - x.ofLp i) t := by
    intro i _
    simpa [z] using ((hasDerivAt_id t).mul_const (y.ofLp i - x.ofLp i)).const_add (x.ofLp i)
  have hexp_deriv : ∀ i ∈ s,
      HasDerivAt (fun u : ℝ ↦ Real.exp (z u i))
        (Real.exp (z t i) * (y.ofLp i - x.ofLp i)) t := by
    intro i hi
    simpa using (hz_deriv i hi).exp
  have hsum_deriv :
      HasDerivAt (fun u : ℝ ↦ ∑ i ∈ s, Real.exp (z u i))
        (∑ i ∈ s, Real.exp (z t i) * (y.ofLp i - x.ofLp i)) t :=
    HasDerivAt.fun_sum fun i hi ↦ hexp_deriv i hi
  have hsum_pos : 0 < ∑ i ∈ s, Real.exp (z t i) := Finset.sum_exp_pos hs (z t)
  have hlog_deriv := (Real.hasDerivAt_log hsum_pos.ne').comp t hsum_deriv
  have hrew : (fun u : ℝ ↦ s.logSumExp (z u)) =
      (Real.log ∘ fun u : ℝ ↦ ∑ i ∈ s, Real.exp (z u i)) := by
    ext u
    exact Finset.logSumExp_def s (z u)
  rw [hrew]
  convert hlog_deriv using 1
  simp only [Finset.softmax_apply, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma abs_sum_softmax_mul_le_norm {ι : Type*} [Fintype ι]
    {s : Finset ι} (hs : s.Nonempty) (w : ι → ℝ) (v : EuclideanSpace ℝ ι) :
    |∑ i ∈ s, s.softmax w i * v.ofLp i| ≤ ‖v‖ := by
  have habs : |∑ i ∈ s, s.softmax w i * v.ofLp i| ≤
      ∑ i ∈ s, s.softmax w i * |v.ofLp i| := by
    calc |∑ i ∈ s, s.softmax w i * v.ofLp i|
        ≤ ∑ i ∈ s, |s.softmax w i * v.ofLp i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, s.softmax w i * |v.ofLp i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Finset.softmax_nonneg s w i)]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (s.softmax w) (fun i ↦ |v.ofLp i|)
  have hsoft_sq : ∑ i ∈ s, (s.softmax w i) ^ 2 ≤ 1 := by
    calc ∑ i ∈ s, (s.softmax w i) ^ 2
        ≤ ∑ i ∈ s, s.softmax w i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          nlinarith [Finset.softmax_nonneg s w i, Finset.softmax_le_one w hi]
      _ = 1 := Finset.sum_softmax hs w
  have hv_sq : ∑ i ∈ s, |v.ofLp i| ^ 2 ≤ ‖v‖ ^ 2 := by
    calc ∑ i ∈ s, |v.ofLp i| ^ 2
        = ∑ i ∈ s, v.ofLp i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ sq_abs _
      _ ≤ ∑ i : ι, v.ofLp i ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _
      _ = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
  have hsqrt1 : √(∑ i ∈ s, (s.softmax w i) ^ 2) ≤ 1 := by
    calc √(∑ i ∈ s, (s.softmax w i) ^ 2) ≤ √1 := Real.sqrt_le_sqrt hsoft_sq
      _ = 1 := Real.sqrt_one
  have hsqrt2 : √(∑ i ∈ s, |v.ofLp i| ^ 2) ≤ ‖v‖ := by
    calc √(∑ i ∈ s, |v.ofLp i| ^ 2) ≤ √(‖v‖ ^ 2) := Real.sqrt_le_sqrt hv_sq
      _ = ‖v‖ := Real.sqrt_sq (norm_nonneg v)
  calc |∑ i ∈ s, s.softmax w i * v.ofLp i|
      ≤ ∑ i ∈ s, s.softmax w i * |v.ofLp i| := habs
    _ ≤ √(∑ i ∈ s, (s.softmax w i) ^ 2) * √(∑ i ∈ s, |v.ofLp i| ^ 2) := hcs
    _ ≤ 1 * ‖v‖ := mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) zero_le_one
    _ = ‖v‖ := one_mul _

/-- Log-sum-exp over any finite subset `s` is `1`-Lipschitz on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_one_logSumExp {ι : Type*} [Fintype ι] (s : Finset ι) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ ι ↦ s.logSumExp x.ofLp) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Finset.logSumExp_empty]
  · let g : ℝ → ℝ := fun u ↦ s.logSumExp (fun i ↦ x.ofLp i + u * (y.ofLp i - x.ofLp i))
    have hg0 : g 0 = s.logSumExp x.ofLp := by
      simp [g]
    have hg1 : g 1 = s.logSumExp y.ofLp := by
      simp [g]
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖∑ i ∈ s, s.softmax (fun j ↦ x.ofLp j + t * (y.ofLp j - x.ofLp j)) i *
          (y.ofLp i - x.ofLp i)‖ ≤ ‖y - x‖ := by
      intro t _
      rw [Real.norm_eq_abs]
      simpa using abs_sum_softmax_mul_le_norm hs
        (fun j ↦ x.ofLp j + t * (y.ofLp j - x.ofLp j)) (y - x)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_logSumExp_segment hs x y t).hasDerivWithinAt)
      hbound (convex_Icc (0 : ℝ) 1)
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    rw [hg1, hg0, Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at *
    simpa [norm_sub_rev] using hmv

end LogSumExpLipschitz

/-! ### 2. Gaussian concentration and central moment bounds -/

section GaussianLipschitzMoments

private noncomputable abbrev stdPiGaussian (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1

private lemma continuous_of_lipschitzWith_euclidean {ι : Type*} [Fintype ι] {K : ℝ≥0}
    {f : (ι → ℝ) → ℝ} (hf : LipschitzWith K (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp)) :
    Continuous f :=
  hf.continuous.comp (EuclideanSpace.equiv ι ℝ).symm.continuous

private lemma hasLaw_scale_stdPiGaussian {ι : Type*} [Fintype ι] (σ : ℝ) :
    ProbabilityTheory.HasLaw (fun z : ι → ℝ ↦ fun i ↦ σ * z i)
      (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
      (stdPiGaussian ι) := by
  have hindep0 : ProbabilityTheory.iIndepFun (fun i (z : ι → ℝ) ↦ z i) (stdPiGaussian ι) :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hindep : ProbabilityTheory.iIndepFun (fun i (z : ι → ℝ) ↦ σ * z i) (stdPiGaussian ι) :=
    hindep0.comp (fun _ u ↦ σ * u) (fun _ ↦ measurable_const_mul σ)
  have hcoord : ∀ i : ι, ProbabilityTheory.HasLaw (fun z : ι → ℝ ↦ σ * z i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (stdPiGaussian ι) := by
    intro i
    have hproj : ProbabilityTheory.HasLaw (fun z : ι → ℝ ↦ z i)
        (ProbabilityTheory.gaussianReal 0 1) (stdPiGaussian ι) :=
      ⟨(measurable_pi_apply i).aemeasurable,
        (MeasureTheory.measurePreserving_eval
          (fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) i).map_eq⟩
    have hmul := (ProbabilityTheory.hasLaw_map
      (measurable_const_mul σ).aemeasurable).fun_comp hproj
    rw [ProbabilityTheory.gaussianReal_map_const_mul σ, mul_zero, mul_one] at hmul
    exact hmul
  exact hindep.hasLaw_pi hcoord

private lemma lipschitzWith_scale_comp {ι : Type*} [Fintype ι] {σ : ℝ} (hσ : 0 < σ)
    {f : (ι → ℝ) → ℝ} (hf : LipschitzWith 1 (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp)) :
    LipschitzWith (NNReal.mk σ hσ.le)
      (fun x : EuclideanSpace ℝ ι ↦ (fun z : ι → ℝ ↦ f (fun i ↦ σ * z i)) x.ofLp) := by
  have hf' := lipschitzWith_iff_dist_le_mul.mp hf
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have h1 := hf' (σ • x) (σ • y)
  have hsmul : dist (σ • x) (σ • y) = σ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
  rw [NNReal.coe_mk]
  rw [hsmul, NNReal.coe_one, one_mul] at h1
  exact h1

private lemma hasLaw_comp_scale_of_gaussian {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω}
    {σ : ℝ} {f : (ι → ℝ) → ℝ}
    (hf : LipschitzWith 1 (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp))
    {g : Ω → ι → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ g ω i) P)
    (hlaw : ∀ i : ι, ProbabilityTheory.HasLaw (fun ω ↦ g ω i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ f (g ω))
      ((stdPiGaussian ι).map fun z : ι → ℝ ↦ f (fun i ↦ σ * z i)) P := by
  have hf_cont : Continuous f := continuous_of_lipschitzWith_euclidean hf
  have hg_law : ProbabilityTheory.HasLaw g
      (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P :=
    hindep.hasLaw_pi hlaw
  have hscale := hasLaw_scale_stdPiGaussian (ι := ι) σ
  have hfg_law : ProbabilityTheory.HasLaw (fun ω ↦ f (g ω))
      ((Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map f) P :=
    (ProbabilityTheory.hasLaw_map hf_cont.measurable.aemeasurable).fun_comp hg_law
  have hscale_meas : Measurable (fun z : ι → ℝ ↦ fun i ↦ σ * z i) :=
    Measurable.of_eval fun i ↦ (measurable_const_mul σ).comp (measurable_pi_apply i)
  refine ⟨hfg_law.aemeasurable, ?_⟩
  rw [hfg_law.map_eq, ← hscale.map_eq, Measure.map_map hf_cont.measurable hscale_meas]
  rfl

private lemma scaled_gaussian_lipschitz_setup
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {f : (ι → ℝ) → ℝ}
    (hf : LipschitzWith 1 (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp))
    {g : Ω → ι → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ g ω i) P)
    (hlaw : ∀ i : ι, ProbabilityTheory.HasLaw (fun ω ↦ g ω i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    LipschitzWith (NNReal.mk σ hσ.le)
      (fun x : EuclideanSpace ℝ ι ↦ (fun z : ι → ℝ ↦ f (fun i ↦ σ * z i)) x.ofLp) ∧
    ProbabilityTheory.HasLaw (fun ω ↦ f (g ω))
      ((stdPiGaussian ι).map fun z : ι → ℝ ↦ f (fun i ↦ σ * z i)) P ∧
    Measurable (fun z : ι → ℝ ↦ f (fun i ↦ σ * z i)) ∧
    ∫ ω', f (g ω') ∂P = ∫ z, f (fun i ↦ σ * z i) ∂stdPiGaussian ι := by
  have hfσ : LipschitzWith (NNReal.mk σ hσ.le)
      (fun x : EuclideanSpace ℝ ι ↦ (fun z : ι → ℝ ↦ f (fun i ↦ σ * z i)) x.ofLp) :=
    lipschitzWith_scale_comp hσ hf
  have hfg := hasLaw_comp_scale_of_gaussian hf hindep hlaw
  have hfσ_meas : Measurable (fun z : ι → ℝ ↦ f (fun i ↦ σ * z i)) :=
    (continuous_of_lipschitzWith_euclidean hfσ).measurable
  have hmean : ∫ ω', f (g ω') ∂P = ∫ z, f (fun i ↦ σ * z i) ∂stdPiGaussian ι := by
    rw [hfg.integral_eq]
    exact integral_map hfσ_meas.aemeasurable aestronglyMeasurable_id
  exact ⟨hfσ, hfg, hfσ_meas, hmean⟩

/-- Gaussian concentration inequality (`\label{lem:gci}`): for any `1`-Lipschitz `f` and
`g ~ N(0, σ^2 I)`, `P(|f(g) - E[f(g)]| ≥ t) ≤ 2 exp(-t^2 / (2 σ^2))` for all `t ≥ 0`. -/
theorem measureReal_abs_sub_integral_ge_le_of_lipschitzWith_gaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {f : (ι → ℝ) → ℝ}
    (hf : LipschitzWith 1 (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp))
    {g : Ω → ι → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ g ω i) P)
    (hlaw : ∀ i : ι, ProbabilityTheory.HasLaw (fun ω ↦ g ω i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |f (g ω) - ∫ ω', f (g ω') ∂P|} ≤ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  obtain ⟨hfσ, hfg, hfσ_meas, hmean⟩ := scaled_gaussian_lipschitz_setup hσ hf hindep hlaw
  let fσ : (ι → ℝ) → ℝ := fun z ↦ f (fun i ↦ σ * z i)
  let S : Set ℝ := {y : ℝ | t ≤ |y - ∫ z', fσ z' ∂stdPiGaussian ι|}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_id.sub measurable_const).norm
  have hprob : P.real {ω | t ≤ |f (g ω) - ∫ ω', f (g ω') ∂P|} =
      (stdPiGaussian ι).real {z | t ≤ |fσ z - ∫ z', fσ z' ∂stdPiGaussian ι|} := by
    have hpre_P : {ω | t ≤ |f (g ω) - ∫ ω', f (g ω') ∂P|} = (fun ω ↦ f (g ω)) ⁻¹' S := by
      ext ω
      simp [S, fσ, hmean]
    have hpre_std : {z : ι → ℝ | t ≤ |fσ z - ∫ z', fσ z' ∂stdPiGaussian ι|} = fσ ⁻¹' S := rfl
    rw [hpre_P, hpre_std, Measure.real, Measure.real,
      ← Measure.map_apply_of_aemeasurable hfg.aemeasurable hS_meas, hfg.map_eq,
      Measure.map_apply hfσ_meas hS_meas]
  rw [hprob]
  exact ProbabilityTheory.measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith
    (f := fσ) hfσ ht

/-- Central moment bound (`\label{lem:vargci}`): for `m ≥ 1`,
`μ_m(f(g)) ≤ m Γ(m / 2) (2 σ^2)^{m / 2}`. -/
theorem centralMoment_le_of_lipschitzWith_gaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {f : (ι → ℝ) → ℝ}
    (hf : LipschitzWith 1 (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp))
    {g : Ω → ι → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ g ω i) P)
    (hlaw : ∀ i : ι, ProbabilityTheory.HasLaw (fun ω ↦ g ω i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {m : ℕ} (hm : 1 ≤ m) :
    centralMoment m (fun ω ↦ f (g ω)) P ≤
      (m : ℝ) * Real.Gamma ((m : ℝ) / 2) * (2 * σ ^ 2) ^ ((m : ℝ) / 2) := by
  obtain ⟨hfσ, hfg, hfσ_meas, hmean⟩ := scaled_gaussian_lipschitz_setup hσ hf hindep hlaw
  let fσ : (ι → ℝ) → ℝ := fun z ↦ f (fun i ↦ σ * z i)
  have hsubg := ProbabilityTheory.hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith
    (f := fσ) hfσ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgamma_bound := hsubg.integral_abs_rpow_le_mul_gamma hm_pos
  have hmom_eq : centralMoment m (fun ω ↦ f (g ω)) P =
      ∫ z, |fσ z - ∫ z', fσ z' ∂stdPiGaussian ι| ^ (m : ℝ) ∂stdPiGaussian ι := by
    rw [centralMoment_def, hmean]
    have hae_pow : AEStronglyMeasurable
        (fun y : ℝ ↦ |y - ∫ z', fσ z' ∂stdPiGaussian ι| ^ m) ((stdPiGaussian ι).map fσ) :=
      ((continuous_abs.comp (continuous_id.sub continuous_const)).pow m).aestronglyMeasurable
    have hmap1 := integral_map (μ := P) (φ := fun ω ↦ f (g ω)) hfg.aemeasurable
      (by rwa [hfg.map_eq])
    have hmap2 := integral_map (μ := stdPiGaussian ι) (φ := fσ) hfσ_meas.aemeasurable hae_pow
    rw [← hmap1, hfg.map_eq, hmap2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    exact (Real.rpow_natCast _ m).symm
  rw [hmom_eq]
  have hhalf_ne : (m : ℝ) / 2 ≠ 0 := div_ne_zero hm_pos.ne' two_ne_zero
  have hgamma_rec : Real.Gamma ((m : ℝ) / 2 + 1) = ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2) :=
    Real.Gamma_add_one hhalf_ne
  calc ∫ z, |fσ z - ∫ z', fσ z' ∂stdPiGaussian ι| ^ (m : ℝ) ∂stdPiGaussian ι
      ≤ 2 * (2 * ((NNReal.mk σ hσ.le ^ 2 : ℝ≥0) : ℝ)) ^ ((m : ℝ) / 2) *
          Real.Gamma ((m : ℝ) / 2 + 1) := hgamma_bound
    _ = 2 * (2 * σ ^ 2) ^ ((m : ℝ) / 2) * (((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2)) := by
          rw [hgamma_rec]; rfl
    _ = (m : ℝ) * Real.Gamma ((m : ℝ) / 2) * (2 * σ ^ 2) ^ ((m : ℝ) / 2) := by ring

/-- Fourth-moment integrability (`MemLp · 4 P`) of a `1`-Lipschitz function of i.i.d. centered
Gaussians. -/
theorem memLp_four_of_lipschitzWith_gaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {f : (ι → ℝ) → ℝ}
    (hf : LipschitzWith 1 (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp))
    {g : Ω → ι → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ g ω i) P)
    (hlaw : ∀ i : ι, ProbabilityTheory.HasLaw (fun ω ↦ g ω i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    MeasureTheory.MemLp (fun ω ↦ f (g ω)) 4 P := by
  obtain ⟨hfσ, hfg, hfσ_meas, _⟩ := scaled_gaussian_lipschitz_setup hσ hf hindep hlaw
  let fσ : (ι → ℝ) → ℝ := fun z ↦ f (fun i ↦ σ * z i)
  have hsubg := ProbabilityTheory.hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith
    (f := fσ) hfσ
  have hcent4 : MeasureTheory.MemLp
      (fun z ↦ fσ z - ∫ z', fσ z' ∂stdPiGaussian ι) 4 (stdPiGaussian ι) :=
    hsubg.memLp 4
  have hfσ_lp4 : MeasureTheory.MemLp fσ 4 (stdPiGaussian ι) := by
    have h := hcent4.add (MeasureTheory.memLp_const (∫ z', fσ z' ∂stdPiGaussian ι))
    exact h.ae_eq (Filter.Eventually.of_forall fun z ↦ sub_add_cancel _ _)
  have hid_lp4 : MeasureTheory.MemLp id 4 ((stdPiGaussian ι).map fσ) :=
    (MeasureTheory.memLp_map_measure_iff aestronglyMeasurable_id
      hfσ_meas.aemeasurable).mpr hfσ_lp4
  exact hfg.memLp hid_lp4

/-- Specialization `m = 2` of `\label{lem:vargci}`: `Var(f(g)) ≤ 4 σ^2`. -/
theorem variance_le_four_mul_sq_of_lipschitzWith_gaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {f : (ι → ℝ) → ℝ}
    (hf : LipschitzWith 1 (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp))
    {g : Ω → ι → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ g ω i) P)
    (hlaw : ∀ i : ι, ProbabilityTheory.HasLaw (fun ω ↦ g ω i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ProbabilityTheory.variance (fun ω ↦ f (g ω)) P ≤ 4 * σ ^ 2 := by
  have hae :=
    (memLp_four_of_lipschitzWith_gaussian hσ hf hindep hlaw).aestronglyMeasurable.aemeasurable
  rw [← centralMoment_two_eq_variance hae]
  have h2 := centralMoment_le_of_lipschitzWith_gaussian hσ hf hindep hlaw (m := 2) (by decide)
  have hdiv : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [hdiv, Real.Gamma_one, Real.rpow_one] at h2
  norm_num at h2
  linarith

/-- Specialization `m = 4` of `\label{lem:vargci}`: `μ_4(f(g)) ≤ 16 σ^4`. -/
theorem centralMoment_four_le_sixteen_mul_pow_four_of_lipschitzWith_gaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {f : (ι → ℝ) → ℝ}
    (hf : LipschitzWith 1 (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp))
    {g : Ω → ι → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ g ω i) P)
    (hlaw : ∀ i : ι, ProbabilityTheory.HasLaw (fun ω ↦ g ω i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    centralMoment 4 (fun ω ↦ f (g ω)) P ≤ 16 * σ ^ 4 := by
  have h4 := centralMoment_le_of_lipschitzWith_gaussian hσ hf hindep hlaw (m := 4) (by decide)
  have hdiv : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
  rw [hdiv, Real.Gamma_two, Real.rpow_two] at h4
  norm_num at h4
  linarith

end GaussianLipschitzMoments

/-! ### 3. Sample variance moment bounds (`\label{lem:replace_var}`) -/

section SampleVarianceBounds

private lemma sampleVariance_add_sampleMean_sub_sq {V : Type*} [Fintype V] [Nonempty V]
    (x : V → ℝ) (μ : ℝ) :
    ProbabilityTheory.sampleVariance x + (ProbabilityTheory.sampleMean x - μ) ^ 2 =
      (∑ i : V, (x i - μ) ^ 2) / (Fintype.card V : ℝ) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def]
  have hsum_zero : ∑ i : V, (x i - ProbabilityTheory.sampleMean x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ProbabilityTheory.sampleMean_def]
    field_simp [hn]
    ring
  have hsq : ∑ i : V, (x i - μ) ^ 2 =
      (∑ i : V, (x i - ProbabilityTheory.sampleMean x) ^ 2) +
        (Fintype.card V : ℝ) * (ProbabilityTheory.sampleMean x - μ) ^ 2 := by
    calc ∑ i : V, (x i - μ) ^ 2
        = ∑ i : V, ((x i - ProbabilityTheory.sampleMean x) +
            (ProbabilityTheory.sampleMean x - μ)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ i : V, ((x i - ProbabilityTheory.sampleMean x) ^ 2 +
            2 * (x i - ProbabilityTheory.sampleMean x) * (ProbabilityTheory.sampleMean x - μ) +
            (ProbabilityTheory.sampleMean x - μ) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = (∑ i : V, (x i - ProbabilityTheory.sampleMean x) ^ 2) +
            2 * (∑ i : V, (x i - ProbabilityTheory.sampleMean x)) *
              (ProbabilityTheory.sampleMean x - μ) +
            (Fintype.card V : ℝ) * (ProbabilityTheory.sampleMean x - μ) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∑ i : V, (x i - ProbabilityTheory.sampleMean x) ^ 2) +
            (Fintype.card V : ℝ) * (ProbabilityTheory.sampleMean x - μ) ^ 2 := by
          rw [hsum_zero]
          ring
  rw [hsq, add_div, mul_div_cancel_left₀ _ hn]

private lemma add_pow_four_le_eight_mul (a b : ℝ) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a ^ 2 - b ^ 2),
    sq_nonneg ((a + b) ^ 2 - 2 * (a ^ 2 + b ^ 2))]

private lemma mul_four_le_avg_pow_four (a b c d : ℝ) :
    a * b * c * d ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2), sq_nonneg (a * b - c * d)]

private lemma sampleVariance_sq_le_avg_pow_four {V : Type*} [Fintype V] [Nonempty V]
    (x : V → ℝ) :
    (ProbabilityTheory.sampleVariance x) ^ 2 ≤
      (∑ i : V, (x i - ProbabilityTheory.sampleMean x) ^ 4) / (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def, div_pow]
  let a : V → ℝ := fun i ↦ (x i - ProbabilityTheory.sampleMean x) ^ 2
  have hsum_sq : (∑ i : V, a i) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i : V, a i ^ 2 := by
    calc (∑ i : V, a i) ^ 2
        = ∑ i : V, ∑ j : V, a i * a j := by
          rw [sq, Finset.sum_mul_sum]
      _ ≤ ∑ i : V, ∑ j : V, (a i ^ 2 + a j ^ 2) / 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          nlinarith [sq_nonneg (a i - a j)]
      _ = (Fintype.card V : ℝ) * ∑ i : V, a i ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have ha_sq : ∀ i : V, a i ^ 2 = (x i - ProbabilityTheory.sampleMean x) ^ 4 := by
    intro i
    dsimp [a]
    ring
  simp_rw [ha_sq] at hsum_sq
  rw [div_le_div_iff₀ (pow_pos hn_pos 2) hn_pos]
  calc (∑ i : V, (x i - ProbabilityTheory.sampleMean x) ^ 2) ^ 2 * (Fintype.card V : ℝ)
      ≤ ((Fintype.card V : ℝ) * ∑ i : V, (x i - ProbabilityTheory.sampleMean x) ^ 4) *
          (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_right hsum_sq hn_pos.le
    _ = (∑ i : V, (x i - ProbabilityTheory.sampleMean x) ^ 4) * (Fintype.card V : ℝ) ^ 2 := by
        ring

private lemma sampleMean_sub_pow_four_le_avg_pow_four {V : Type*} [Fintype V] [Nonempty V]
    (x : V → ℝ) (μ : ℝ) :
    (ProbabilityTheory.sampleMean x - μ) ^ 4 ≤
      (∑ i : V, (x i - μ) ^ 4) / (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
  let y : V → ℝ := fun i ↦ x i - μ
  have hmean_eq : ProbabilityTheory.sampleMean x - μ =
      (∑ i : V, y i) / (Fintype.card V : ℝ) := by
    rw [ProbabilityTheory.sampleMean_def, div_sub' hn_ne, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hmean_eq, div_pow]
  have hpow4 : (∑ i : V, y i) ^ 4 =
      ∑ i₁ : V, ∑ i₂ : V, ∑ i₃ : V, ∑ i₄ : V, y i₁ * y i₂ * y i₃ * y i₄ := by
    have h2 : (∑ i : V, y i) ^ 2 = ∑ i₁ : V, ∑ i₂ : V, y i₁ * y i₂ := by
      rw [sq, Finset.sum_mul_sum]
    calc (∑ i : V, y i) ^ 4
        = ((∑ i : V, y i) ^ 2) ^ 2 := by ring
      _ = (∑ i₁ : V, ∑ i₂ : V, y i₁ * y i₂) * (∑ i₃ : V, ∑ i₄ : V, y i₃ * y i₄) := by
          rw [h2, sq]
      _ = ∑ i₁ : V, ∑ i₂ : V, ∑ i₃ : V, ∑ i₄ : V, y i₁ * y i₂ * y i₃ * y i₄ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
            Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun i₄ _ ↦ ?_
          ring
  have hsum4 : (∑ i : V, y i) ^ 4 ≤ (Fintype.card V : ℝ) ^ 3 * ∑ i : V, y i ^ 4 := by
    rw [hpow4]
    calc ∑ i₁ : V, ∑ i₂ : V, ∑ i₃ : V, ∑ i₄ : V, y i₁ * y i₂ * y i₃ * y i₄
        ≤ ∑ i₁ : V, ∑ i₂ : V, ∑ i₃ : V, ∑ i₄ : V,
            (y i₁ ^ 4 + y i₂ ^ 4 + y i₃ ^ 4 + y i₄ ^ 4) / 4 := by
          refine Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦
            Finset.sum_le_sum fun i₃ _ ↦ Finset.sum_le_sum fun i₄ _ ↦ ?_
          exact mul_four_le_avg_pow_four _ _ _ _
      _ = (Fintype.card V : ℝ) ^ 3 * ∑ i : V, y i ^ 4 := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  rw [div_le_div_iff₀ (pow_pos hn_pos 4) hn_pos]
  calc (∑ i : V, y i) ^ 4 * (Fintype.card V : ℝ)
      ≤ ((Fintype.card V : ℝ) ^ 3 * ∑ i : V, y i ^ 4) * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_right hsum4 hn_pos.le
    _ = (∑ i : V, y i ^ 4) * (Fintype.card V : ℝ) ^ 4 := by ring

private lemma sampleVariance_sq_pointwise_bound {V : Type*} [Fintype V] [Nonempty V]
    (x : V → ℝ) (μ : ℝ) :
    (ProbabilityTheory.sampleVariance x) ^ 2 ≤
      16 * ((∑ i : V, (x i - μ) ^ 4) / (Fintype.card V : ℝ)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := sampleVariance_sq_le_avg_pow_four x
  have h2 : (∑ i : V, (x i - ProbabilityTheory.sampleMean x) ^ 4) / (Fintype.card V : ℝ) ≤
      8 * ((∑ i : V, (x i - μ) ^ 4) / (Fintype.card V : ℝ) +
        (ProbabilityTheory.sampleMean x - μ) ^ 4) := by
    have hsum : ∑ i : V, (x i - ProbabilityTheory.sampleMean x) ^ 4 ≤
        ∑ i : V, 8 * ((x i - μ) ^ 4 + (ProbabilityTheory.sampleMean x - μ) ^ 4) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hrew : x i - ProbabilityTheory.sampleMean x =
          (x i - μ) + (μ - ProbabilityTheory.sampleMean x) := by ring
      have hneg : (μ - ProbabilityTheory.sampleMean x) ^ 4 =
          (ProbabilityTheory.sampleMean x - μ) ^ 4 := by ring
      have h8 := add_pow_four_le_eight_mul (x i - μ) (μ - ProbabilityTheory.sampleMean x)
      rw [← hrew, hneg] at h8
      exact h8
    calc (∑ i : V, (x i - ProbabilityTheory.sampleMean x) ^ 4) / (Fintype.card V : ℝ)
        ≤ (∑ i : V, 8 * ((x i - μ) ^ 4 + (ProbabilityTheory.sampleMean x - μ) ^ 4)) /
            (Fintype.card V : ℝ) := div_le_div_of_nonneg_right hsum hn_pos.le
      _ = 8 * ((∑ i : V, (x i - μ) ^ 4) / (Fintype.card V : ℝ) +
            (ProbabilityTheory.sampleMean x - μ) ^ 4) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
          field_simp [hn_ne]
  have h3 := sampleMean_sub_pow_four_le_avg_pow_four x μ
  linarith

private lemma integrable_pow_four_of_memLp_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : MeasureTheory.MemLp Y 4 P) :
    MeasureTheory.Integrable (fun ω ↦ Y ω ^ 4) P := by
  have hnorm := hY.integrable_norm_pow (by norm_num)
  refine hnorm.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (Y ω), sq_nonneg (Y ω)]

private lemma integrable_pow_three_of_memLp_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : MeasureTheory.MemLp Y 4 P) :
    MeasureTheory.Integrable (fun ω ↦ Y ω ^ 3) P := by
  have hdom := (integrable_pow_four_of_memLp_four hY).add (MeasureTheory.integrable_const (1 : ℝ))
  refine hdom.mono' (hY.aestronglyMeasurable.pow 3) (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_pow]
  rcases le_total |Y ω| 1 with hle | hge
  · have h1 : |Y ω| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hle
    have h4_nonneg : 0 ≤ Y ω ^ 4 := by nlinarith [sq_nonneg (Y ω)]
    linarith
  · have h34 : |Y ω| ^ 3 ≤ |Y ω| ^ 4 := pow_le_pow_right₀ hge (by decide)
    have h4 : |Y ω| ^ 4 = Y ω ^ 4 := by
      nlinarith [sq_abs (Y ω), sq_nonneg (Y ω)]
    linarith

private lemma integrable_sq_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : MeasureTheory.MemLp Y 2 P) :
    MeasureTheory.Integrable (fun ω ↦ Y ω ^ 2) P := by
  have hnorm := hY.integrable_norm_pow (by norm_num)
  refine hnorm.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

private lemma finset_sum_pred_aux {Ω ι : Type*} (Q : (Ω → ℝ) → Prop)
    (h0 : Q 0) (hadd : ∀ f g : Ω → ℝ, Q f → Q g → Q (f + g))
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Q (f i)) :
    Q (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact h0
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact hadd _ _ h1 h2

private lemma memLp_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.MemLp (f i) p P) :
    MeasureTheory.MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P :=
  finset_sum_pred_aux (fun g ↦ MeasureTheory.MemLp g p P)
    (MeasureTheory.memLp_const 0) (fun _ _ hg hh ↦ hg.add hh) s hf

private lemma aestronglyMeasurable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) P) :
    AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
  finset_sum_pred_aux (fun g ↦ AEStronglyMeasurable g P)
    aestronglyMeasurable_const (fun _ _ hg hh ↦ hg.add hh) s hf

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
  finset_sum_pred_aux (fun g ↦ MeasureTheory.Integrable g P)
    (MeasureTheory.integrable_zero _ _ _) (fun _ _ hg hh ↦ hg.add hh) s hf

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, integral_zero]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hint2 : MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq, integral_add h1 hint2, Finset.sum_insert ha, h2]

/-- Square-integrability of `sampleVariance (X ω)` when each `X · i` lies in `L^4(P)`. -/
theorem memLp_two_sampleVariance
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → ℝ} (i₀ : V)
    (hmem : ∀ i : V, MeasureTheory.MemLp (fun ω ↦ X ω i) 4 P) :
    MeasureTheory.MemLp (fun ω ↦ ProbabilityTheory.sampleVariance (X ω)) 2 P := by
  have hae_X : ∀ i : V, AEStronglyMeasurable (fun ω ↦ X ω i) P :=
    fun i ↦ (hmem i).aestronglyMeasurable
  have hae_mean : AEStronglyMeasurable (fun ω ↦ ProbabilityTheory.sampleMean (X ω)) P := by
    have h1 : AEStronglyMeasurable
        (fun ω ↦ (∑ i : V, X ω i) * (Fintype.card V : ℝ)⁻¹) P :=
      (aestronglyMeasurable_finset_sum_aux Finset.univ fun i _ ↦ hae_X i).mul
        aestronglyMeasurable_const
    refine h1.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [ProbabilityTheory.sampleMean_def]
    ring
  have hae_var : AEStronglyMeasurable (fun ω ↦ ProbabilityTheory.sampleVariance (X ω)) P := by
    have h1 : AEStronglyMeasurable
        (fun ω ↦ (∑ i : V, (X ω i - ProbabilityTheory.sampleMean (X ω)) ^ 2) *
          (Fintype.card V : ℝ)⁻¹) P :=
      (aestronglyMeasurable_finset_sum_aux Finset.univ fun i _ ↦
        ((hae_X i).sub hae_mean).pow 2).mul aestronglyMeasurable_const
    refine h1.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def]
    ring
  rw [MeasureTheory.memLp_two_iff_integrable_sq hae_var]
  let μ : ℝ := ∫ ω, X ω i₀ ∂P
  have hint_sum : MeasureTheory.Integrable (fun ω ↦ ∑ i : V, (X ω i - μ) ^ 4) P :=
    integrable_finset_sum_aux Finset.univ fun i _ ↦
      integrable_pow_four_of_memLp_four ((hmem i).sub (MeasureTheory.memLp_const μ))
  have hint_dom : MeasureTheory.Integrable
      (fun ω ↦ 16 * ((∑ i : V, (X ω i - μ) ^ 4) / (Fintype.card V : ℝ))) P :=
    (hint_sum.div_const _).const_mul 16
  refine hint_dom.mono' (hae_var.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sampleVariance_sq_pointwise_bound (X ω) μ

/-- First bound of Lemma 4.5 (`\label{lem:replace_var}`): `E[Var(X_I)] ≤ Var(X_{i₀})`. -/
theorem expected_sampleVariance_le_variance
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → ℝ} (i₀ : V)
    (hident : ∀ i : V, ProbabilityTheory.IdentDistrib (fun ω ↦ X ω i) (fun ω ↦ X ω i₀) P P)
    (hmem : ∀ i : V, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 P) :
    ∫ ω, ProbabilityTheory.sampleVariance (X ω) ∂P ≤
      ProbabilityTheory.variance (fun ω ↦ X ω i₀) P := by
  let μ : ℝ := ∫ ω, X ω i₀ ∂P
  have hmean2 : MeasureTheory.MemLp (fun ω ↦ ProbabilityTheory.sampleMean (X ω)) 2 P := by
    have hsum2 : MeasureTheory.MemLp (fun ω ↦ ∑ i : V, X ω i) 2 P :=
      memLp_finset_sum_aux Finset.univ fun i _ ↦ hmem i
    have hdiv2 : MeasureTheory.MemLp
        (fun ω ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, X ω i) 2 P :=
      hsum2.const_mul _
    refine hdiv2.ae_eq (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [ProbabilityTheory.sampleMean_def]
    ring
  have hint_var : MeasureTheory.Integrable (fun ω ↦ ProbabilityTheory.sampleVariance (X ω)) P := by
    have hsum_int : MeasureTheory.Integrable
        (fun ω ↦ ∑ i : V, (X ω i - ProbabilityTheory.sampleMean (X ω)) ^ 2) P :=
      integrable_finset_sum_aux Finset.univ fun i _ ↦
        integrable_sq_of_memLp_two ((hmem i).sub hmean2)
    have hdiv_int : MeasureTheory.Integrable
        (fun ω ↦ (∑ i : V, (X ω i - ProbabilityTheory.sampleMean (X ω)) ^ 2) /
          (Fintype.card V : ℝ)) P :=
      hsum_int.div_const _
    refine hdiv_int.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def]
  have hint_mean_sq : MeasureTheory.Integrable
      (fun ω ↦ (ProbabilityTheory.sampleMean (X ω) - μ) ^ 2) P :=
    integrable_sq_of_memLp_two (hmean2.sub (MeasureTheory.memLp_const μ))
  have hle_sum : ∫ ω, ProbabilityTheory.sampleVariance (X ω) ∂P ≤
      ∫ ω, (ProbabilityTheory.sampleVariance (X ω) +
        (ProbabilityTheory.sampleMean (X ω) - μ) ^ 2) ∂P := by
    rw [integral_add hint_var hint_mean_sq]
    linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (ProbabilityTheory.sampleMean (X ω) - μ)]
  have hid_eq : ∫ ω, (ProbabilityTheory.sampleVariance (X ω) +
      (ProbabilityTheory.sampleMean (X ω) - μ) ^ 2) ∂P =
      ProbabilityTheory.variance (fun ω ↦ X ω i₀) P := by
    simp_rw [sampleVariance_add_sampleMean_sub_sq _ μ]
    rw [integral_div, integral_finset_sum_aux (f := fun i ω ↦ (X ω i - μ) ^ 2) Finset.univ
      fun i _ ↦ integrable_sq_of_memLp_two ((hmem i).sub (MeasureTheory.memLp_const μ))]
    have hterm : ∀ i : V, ∫ ω, (X ω i - μ) ^ 2 ∂P =
        ProbabilityTheory.variance (fun ω ↦ X ω i₀) P := by
      intro i
      have hmean_i : ∫ ω, X ω i ∂P = μ := (hident i).integral_eq
      rw [← hmean_i,
        ← ProbabilityTheory.variance_eq_integral (hmem i).aestronglyMeasurable.aemeasurable,
        (hident i).variance_eq]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact mul_div_cancel_left₀ _ hn
  exact hle_sum.trans_eq hid_eq

/-- Second bound of `\label{lem:replace_var}`: `E[(Var(X_I))^2] ≤ 40 μ_4(X_{i₀})`. -/
theorem expected_sampleVariance_sq_le_forty_mul_centralMoment_four
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → ℝ} (i₀ : V)
    (hident : ∀ i : V, ProbabilityTheory.IdentDistrib (fun ω ↦ X ω i) (fun ω ↦ X ω i₀) P P)
    (hmem : ∀ i : V, MeasureTheory.MemLp (fun ω ↦ X ω i) 4 P) :
    ∫ ω, (ProbabilityTheory.sampleVariance (X ω)) ^ 2 ∂P ≤
      40 * centralMoment 4 (fun ω ↦ X ω i₀) P := by
  let μ : ℝ := ∫ ω, X ω i₀ ∂P
  have hint_sq : MeasureTheory.Integrable
      (fun ω ↦ (ProbabilityTheory.sampleVariance (X ω)) ^ 2) P :=
    integrable_sq_of_memLp_two (memLp_two_sampleVariance i₀ hmem)
  have hint_sum : MeasureTheory.Integrable (fun ω ↦ ∑ i : V, (X ω i - μ) ^ 4) P :=
    integrable_finset_sum_aux Finset.univ fun i _ ↦
      integrable_pow_four_of_memLp_four ((hmem i).sub (MeasureTheory.memLp_const μ))
  have hint_dom : MeasureTheory.Integrable
      (fun ω ↦ 16 * ((∑ i : V, (X ω i - μ) ^ 4) / (Fintype.card V : ℝ))) P :=
    (hint_sum.div_const _).const_mul 16
  have hle16 : ∫ ω, (ProbabilityTheory.sampleVariance (X ω)) ^ 2 ∂P ≤
      16 * centralMoment 4 (fun ω ↦ X ω i₀) P := by
    calc ∫ ω, (ProbabilityTheory.sampleVariance (X ω)) ^ 2 ∂P
        ≤ ∫ ω, 16 * ((∑ i : V, (X ω i - μ) ^ 4) / (Fintype.card V : ℝ)) ∂P :=
          integral_mono hint_sq hint_dom fun ω ↦ sampleVariance_sq_pointwise_bound (X ω) μ
      _ = 16 * ((∑ i : V, ∫ ω, (X ω i - μ) ^ 4 ∂P) / (Fintype.card V : ℝ)) := by
          rw [integral_const_mul, integral_div,
            integral_finset_sum_aux (f := fun i ω ↦ (X ω i - μ) ^ 4) Finset.univ fun i _ ↦
              integrable_pow_four_of_memLp_four ((hmem i).sub (MeasureTheory.memLp_const μ))]
      _ = 16 * centralMoment 4 (fun ω ↦ X ω i₀) P := by
          have hterm : ∀ i : V, ∫ ω, (X ω i - μ) ^ 4 ∂P =
              centralMoment 4 (fun ω ↦ X ω i₀) P := by
            intro i
            have h4 : ∀ y : ℝ, y ^ 4 = |y| ^ 4 := fun y ↦ by
              nlinarith [sq_abs y, sq_nonneg y]
            have hident_sub : ProbabilityTheory.IdentDistrib
                (fun ω ↦ |X ω i - μ| ^ 4) (fun ω ↦ |X ω i₀ - μ| ^ 4) P P :=
              (hident i).comp (measurable_id.sub measurable_const |>.norm.pow_const 4)
            have heq1 : (fun ω ↦ (X ω i - μ) ^ 4) = fun ω ↦ |X ω i - μ| ^ 4 := by
              ext ω; exact h4 _
            have heq2 : (fun ω ↦ |X ω i₀ - μ| ^ 4) =
                fun ω ↦ |X ω i₀ - ∫ ω', X ω' i₀ ∂P| ^ 4 := rfl
            rw [heq1, hident_sub.integral_eq, heq2, centralMoment_def]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          rw [mul_div_cancel_left₀ _ hn]
  have hcm_nonneg : 0 ≤ centralMoment 4 (fun ω ↦ X ω i₀) P := by
    rw [centralMoment_def]
    exact integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 4
  linarith

end SampleVarianceBounds

/-! ### 4. Moment bounds for sample variance of `A_I(B)` (`\label{lem: final varai bds}`) -/

section BarrierSampleVarianceBounds

private lemma variance_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S T : Ω → ℝ}
    (hind : ProbabilityTheory.IndepFun S T P)
    (hS : MeasureTheory.MemLp S 2 P) (hT : MeasureTheory.MemLp T 2 P) :
    ProbabilityTheory.variance (S + T) P =
      ProbabilityTheory.variance S P + ProbabilityTheory.variance T P := by
  rw [ProbabilityTheory.variance_add hS hT, hind.covariance_eq_zero hS hT]
  ring

private lemma centralMoment_four_eq_integral_pow_four {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) :
    centralMoment 4 X P = ∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 4 ∂P := by
  rw [centralMoment_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  nlinarith [sq_abs (X ω - ∫ ω', X ω' ∂P), sq_nonneg (X ω - ∫ ω', X ω' ∂P)]

private lemma centralMoment_four_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S T : Ω → ℝ}
    (hind : ProbabilityTheory.IndepFun S T P)
    (hS : MeasureTheory.MemLp S 4 P) (hT : MeasureTheory.MemLp T 4 P) :
    centralMoment 4 (S + T) P =
      centralMoment 4 S P +
        6 * ProbabilityTheory.variance S P * ProbabilityTheory.variance T P +
        centralMoment 4 T P := by
  let mS : ℝ := ∫ ω, S ω ∂P
  let mT : ℝ := ∫ ω, T ω ∂P
  let S₀ : Ω → ℝ := fun ω ↦ S ω - mS
  let T₀ : Ω → ℝ := fun ω ↦ T ω - mT
  have hS_int : MeasureTheory.Integrable S P := hS.integrable (by norm_num)
  have hT_int : MeasureTheory.Integrable T P := hT.integrable (by norm_num)
  have hS2 : MeasureTheory.MemLp S 2 P := hS.mono_exponent (by norm_num)
  have hT2 : MeasureTheory.MemLp T 2 P := hT.mono_exponent (by norm_num)
  have hS₀_lp4 : MeasureTheory.MemLp S₀ 4 P := hS.sub (MeasureTheory.memLp_const mS)
  have hT₀_lp4 : MeasureTheory.MemLp T₀ 4 P := hT.sub (MeasureTheory.memLp_const mT)
  have hS₀_lp2 : MeasureTheory.MemLp S₀ 2 P := hS₀_lp4.mono_exponent (by norm_num)
  have hT₀_lp2 : MeasureTheory.MemLp T₀ 2 P := hT₀_lp4.mono_exponent (by norm_num)
  have hS₀_int : MeasureTheory.Integrable S₀ P := hS₀_lp4.integrable (by norm_num)
  have hT₀_int : MeasureTheory.Integrable T₀ P := hT₀_lp4.integrable (by norm_num)
  have hS₀_mean : ∫ ω, S₀ ω ∂P = 0 := by
    simp [S₀, mS, integral_sub hS_int (MeasureTheory.integrable_const _)]
  have hT₀_mean : ∫ ω, T₀ ω ∂P = 0 := by
    simp [T₀, mT, integral_sub hT_int (MeasureTheory.integrable_const _)]
  have hind₀ : ProbabilityTheory.IndepFun S₀ T₀ P :=
    hind.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
  have hS₀_p3 : MeasureTheory.Integrable (fun ω ↦ S₀ ω ^ 3) P :=
    integrable_pow_three_of_memLp_four hS₀_lp4
  have hT₀_p3 : MeasureTheory.Integrable (fun ω ↦ T₀ ω ^ 3) P :=
    integrable_pow_three_of_memLp_four hT₀_lp4
  have hS₀_p2 : MeasureTheory.Integrable (fun ω ↦ S₀ ω ^ 2) P :=
    integrable_sq_of_memLp_two hS₀_lp2
  have hT₀_p2 : MeasureTheory.Integrable (fun ω ↦ T₀ ω ^ 2) P :=
    integrable_sq_of_memLp_two hT₀_lp2
  have hS₀_p4 : MeasureTheory.Integrable (fun ω ↦ S₀ ω ^ 4) P :=
    integrable_pow_four_of_memLp_four hS₀_lp4
  have hT₀_p4 : MeasureTheory.Integrable (fun ω ↦ T₀ ω ^ 4) P :=
    integrable_pow_four_of_memLp_four hT₀_lp4
  have hind_31 : ProbabilityTheory.IndepFun (fun ω ↦ S₀ ω ^ 3) T₀ P :=
    hind₀.comp (measurable_id.pow_const 3) measurable_id
  have hind_22 : ProbabilityTheory.IndepFun (fun ω ↦ S₀ ω ^ 2) (fun ω ↦ T₀ ω ^ 2) P :=
    hind₀.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hind_13 : ProbabilityTheory.IndepFun S₀ (fun ω ↦ T₀ ω ^ 3) P :=
    hind₀.comp measurable_id (measurable_id.pow_const 3)
  have hint_31 : MeasureTheory.Integrable (fun ω ↦ S₀ ω ^ 3 * T₀ ω) P :=
    ProbabilityTheory.IndepFun.integrable_mul hind_31 hS₀_p3 hT₀_int
  have hint_22 : MeasureTheory.Integrable (fun ω ↦ S₀ ω ^ 2 * T₀ ω ^ 2) P :=
    ProbabilityTheory.IndepFun.integrable_mul hind_22 hS₀_p2 hT₀_p2
  have hint_13 : MeasureTheory.Integrable (fun ω ↦ S₀ ω * T₀ ω ^ 3) P :=
    ProbabilityTheory.IndepFun.integrable_mul hind_13 hS₀_int hT₀_p3
  have he_31 : ∫ ω, S₀ ω ^ 3 * T₀ ω ∂P = 0 := by
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_31
      hS₀_p3.aestronglyMeasurable hT₀_int.aestronglyMeasurable, hT₀_mean, mul_zero]
  have he_22 : ∫ ω, S₀ ω ^ 2 * T₀ ω ^ 2 ∂P =
      ProbabilityTheory.variance S P * ProbabilityTheory.variance T P := by
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_22
      hS₀_p2.aestronglyMeasurable hT₀_p2.aestronglyMeasurable,
      ← ProbabilityTheory.variance_eq_integral hS2.aestronglyMeasurable.aemeasurable,
      ← ProbabilityTheory.variance_eq_integral hT2.aestronglyMeasurable.aemeasurable]
  have he_13 : ∫ ω, S₀ ω * T₀ ω ^ 3 ∂P = 0 := by
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_13
      hS₀_int.aestronglyMeasurable hT₀_p3.aestronglyMeasurable, hS₀_mean, zero_mul]
  have hmean_sum : ∫ ω', (S + T) ω' ∂P = mS + mT := by
    simp [mS, mT, Pi.add_apply, integral_add hS_int hT_int]
  rw [centralMoment_four_eq_integral_pow_four, centralMoment_four_eq_integral_pow_four,
    centralMoment_four_eq_integral_pow_four, hmean_sum]
  have hexp : ∀ ω : Ω, ((S + T) ω - (mS + mT)) ^ 4 =
      (S₀ ω ^ 4 + 4 * (S₀ ω ^ 3 * T₀ ω)) +
        ((6 * (S₀ ω ^ 2 * T₀ ω ^ 2) + 4 * (S₀ ω * T₀ ω ^ 3)) + T₀ ω ^ 4) := by
    intro ω
    dsimp [S₀, T₀]
    ring
  simp_rw [hexp]
  have ha1 : MeasureTheory.Integrable (fun ω ↦ S₀ ω ^ 4 + 4 * (S₀ ω ^ 3 * T₀ ω)) P :=
    hS₀_p4.add (hint_31.const_mul 4)
  have ha2 : MeasureTheory.Integrable
      (fun ω ↦ 6 * (S₀ ω ^ 2 * T₀ ω ^ 2) + 4 * (S₀ ω * T₀ ω ^ 3)) P :=
    (hint_22.const_mul 6).add (hint_13.const_mul 4)
  have ha3 : MeasureTheory.Integrable
      (fun ω ↦ (6 * (S₀ ω ^ 2 * T₀ ω ^ 2) + 4 * (S₀ ω * T₀ ω ^ 3)) + T₀ ω ^ 4) P :=
    ha2.add hT₀_p4
  rw [integral_add ha1 ha3,
    integral_add hS₀_p4 (hint_31.const_mul 4),
    integral_add ha2 hT₀_p4,
    integral_add (hint_22.const_mul 6) (hint_13.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul,
    he_31, he_22, he_13]
  ring

private lemma centralMoment_four_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (X : Ω → ℝ) :
    centralMoment 4 (-X) P = centralMoment 4 X P := by
  have hmean : ∫ ω', (-X) ω' ∂P = -∫ ω', X ω' ∂P := by
    simp [integral_neg]
  rw [centralMoment_four_eq_integral_pow_four, centralMoment_four_eq_integral_pow_four, hmean]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.neg_apply]
  ring

private lemma variance_neg_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (X : Ω → ℝ) :
    ProbabilityTheory.variance (-X) P = ProbabilityTheory.variance X P := by
  have hneg : (-X : Ω → ℝ) = fun ω ↦ (-1 : ℝ) * X ω := by
    ext ω
    simp
  rw [hneg]
  simpa using ProbabilityTheory.variance_const_mul (-1 : ℝ) X P

private lemma hasLaw_gaussianReal_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 v) P) :
    MeasureTheory.MemLp X 4 P ∧
      ProbabilityTheory.variance X P = (v : ℝ) ∧
      centralMoment 4 X P = 3 * (v : ℝ) ^ 2 := by
  have hv : ProbabilityTheory.HasLaw (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 v)
      (ProbabilityTheory.gaussianReal 0 v) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hsub : ProbabilityTheory.HasSubgaussianMGF (id : ℝ → ℝ) v
      (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.HasLaw.hasSubgaussianMGF_gaussianReal_zero hv
  have hid_lp4 : MeasureTheory.MemLp id 4 (ProbabilityTheory.gaussianReal 0 v) := hsub.memLp 4
  refine ⟨hX.memLp hid_lp4, ?_, ?_⟩
  · rw [hX.variance_eq, ProbabilityTheory.variance_id_gaussianReal]
  · have hmean0 : ∫ ω', X ω' ∂P = 0 := by
      rw [hX.integral_eq, ProbabilityTheory.integral_id_gaussianReal]
    rw [centralMoment_four_eq_integral_pow_four, hmean0]
    have h4 : ∫ y : ℝ, y ^ 4 ∂ProbabilityTheory.gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
      simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
    have hmap : ∫ ω, X ω ^ 4 ∂P = ∫ y : ℝ, y ^ 4 ∂ProbabilityTheory.gaussianReal 0 v := by
      rw [← hX.map_eq, integral_map hX.aemeasurable (continuous_pow 4).aestronglyMeasurable]
    simpa using hmap.trans h4

private lemma barrierLogSum_eq_logSumExp_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {i : V} (hne : (G.neighborFinset i).Nonempty)
    (e : Fin d ≃ G.neighborSet i) (B : V → V → ℝ) (z : ℝ) :
    barrierLogSum G B i =
      (Finset.univ : Finset (Fin d)).logSumExp (fun k ↦ z - B i (e k).1) - z := by
  have hsum_eq : ∑ k : Fin d, Real.exp (z - B i (e k).1) =
      Real.exp z * ∑ j ∈ G.neighborFinset i, Real.exp (-B i j) := by
    calc ∑ k : Fin d, Real.exp (z - B i (e k).1)
        = ∑ j : G.neighborSet i, Real.exp (z - B i j.1) :=
          Equiv.sum_comp e fun j : G.neighborSet i ↦ Real.exp (z - B i j.1)
      _ = ∑ j ∈ G.neighborFinset i, Real.exp (z - B i j) := by
          rw [← Finset.sum_coe_sort (G.neighborFinset i) fun j ↦ Real.exp (z - B i j)]
          refine Finset.sum_bij (fun (j : G.neighborSet i) _ ↦
              (⟨j.1, (mem_neighborFinset G i j.1).mpr j.2⟩ : (G.neighborFinset i : Set V)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a b _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab))
            (fun b _ ↦ ⟨⟨b.1, (mem_neighborFinset G i b.1).mp b.2⟩,
              Finset.mem_univ _, Subtype.ext rfl⟩)
            (fun _ _ ↦ rfl)
      _ = Real.exp z * ∑ j ∈ G.neighborFinset i, Real.exp (-B i j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sub_eq_add_neg, Real.exp_add]
  have hpos : 0 < ∑ j ∈ G.neighborFinset i, Real.exp (-B i j) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne
  have hdec : (let _ := Classical.decRel G.Adj; G.neighborFinset i) = G.neighborFinset i := by
    ext j
    simp
  simp only [Finset.logSumExp_def, hsum_eq, Real.log_mul (Real.exp_ne_zero _) hpos.ne',
    Real.log_exp, barrierLogSum_def, hdec]
  ring

private lemma barrierLogSum_identDistrib_and_moments
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d)
    {σW σB : ℝ} {W : Ω → V → ℝ} {B : Ω → V → V → ℝ}
    (hland : IsDisorderedEnergyLandscape G σW σB W B P)
    (hsep : IsSeparableDisorderedLandscape G W B P) :
    ∃ i₀ : V,
      (∀ i : V, ProbabilityTheory.IdentDistrib
        (fun ω ↦ barrierLogSum G (B ω) i) (fun ω ↦ barrierLogSum G (B ω) i₀) P P) ∧
      MeasureTheory.MemLp (fun ω ↦ barrierLogSum G (B ω) i₀) 4 P ∧
      ProbabilityTheory.variance (fun ω ↦ barrierLogSum G (B ω) i₀) P ≤ 4 * σB ^ 2 ∧
      centralMoment 4 (fun ω ↦ barrierLogSum G (B ω) i₀) P ≤ 43 * σB ^ 4 := by
  classical
  let i₀ : V := Classical.arbitrary V
  obtain ⟨f, σ, hf_meas, hσ_pos, hsep_v⟩ := hsep
  have hcard_nb : ∀ i : V, Fintype.card (G.neighborSet i) = d := fun i ↦ by
    rw [SimpleGraph.card_neighborSet_eq_degree]
    exact hreg i
  have hne_nb : ∀ i : V, (G.neighborFinset i).Nonempty := fun i ↦ by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree, hreg i]
    exact hd
  let e : ∀ i : V, Fin d ≃ G.neighborSet i :=
    fun i ↦ (Fintype.equivFinOfCardEq (hcard_nb i)).symm
  let Z : V → Ω → ℝ := fun i ω ↦ f (W ω i)
  let b : V → Ω → Fin d → ℝ := fun i ω k ↦ f (W ω i) - B ω i (e i k).1
  let L : V → Ω → ℝ := fun i ω ↦ (Finset.univ : Finset (Fin d)).logSumExp (b i ω)
  have hA_eq : ∀ i : V, (fun ω ↦ barrierLogSum G (B ω) i) = fun ω ↦ L i ω - Z i ω := by
    intro i
    ext ω
    exact barrierLogSum_eq_logSumExp_sub (hne_nb i) (e i) (B ω) (Z i ω)
  have hb_indep : ∀ i : V, ProbabilityTheory.iIndepFun (fun (k : Fin d) ω ↦ b i ω k) P := by
    intro i
    obtain ⟨hi_indep, _, _⟩ := hsep_v i
    have h1 := hi_indep.precomp (e i).injective
    have h2 : ProbabilityTheory.iIndepFun
        (fun (k : Fin d) ω ↦ -(B ω i (e i k).1 - f (W ω i))) P :=
      h1.comp (fun _ u ↦ -u) (fun _ ↦ measurable_neg)
    refine h2.congr fun k ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp [b]
    ring
  have hb_law : ∀ (i : V) (k : Fin d), ProbabilityTheory.HasLaw (fun ω ↦ b i ω k)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    intro i k
    obtain ⟨_, hi_law, _⟩ := hsep_v i
    have h1 := (ProbabilityTheory.hasLaw_map measurable_neg.aemeasurable).fun_comp (hi_law (e i k))
    have hneg : (ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map
        Neg.neg = ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
      have hfn : (Neg.neg : ℝ → ℝ) = fun x : ℝ ↦ -x := rfl
      rw [hfn, ProbabilityTheory.gaussianReal_map_neg, neg_zero]
    have hneg' : (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map Neg.neg =
        ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := hneg
    rw [hneg'] at h1
    refine ⟨h1.aemeasurable.congr (Filter.Eventually.of_forall fun ω ↦ ?_), ?_⟩
    · dsimp [b]; ring
    · have heq : (fun ω ↦ b i ω k) = fun ω ↦ -(B ω i (e i k).1 - f (W ω i)) := by
        ext ω; dsimp [b]; ring
      rw [heq]
      exact h1.map_eq
  let μb : Measure (Fin d → ℝ) :=
    Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  let lseFn : (Fin d → ℝ) → ℝ := fun x ↦ (Finset.univ : Finset (Fin d)).logSumExp x
  have hlse_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ lseFn x.ofLp) :=
    lipschitzWith_one_logSumExp Finset.univ
  have hlse_cont : Continuous lseFn := continuous_of_lipschitzWith_euclidean hlse_lip
  have hL_law : ∀ i : V, ProbabilityTheory.HasLaw (L i) (μb.map lseFn) P := by
    intro i
    have hpi : ProbabilityTheory.HasLaw (b i) μb P := (hb_indep i).hasLaw_pi (hb_law i)
    exact (ProbabilityTheory.hasLaw_map hlse_cont.measurable.aemeasurable).fun_comp hpi
  let μZ : Measure ℝ := (ProbabilityTheory.gaussianReal 0 ⟨σW ^ 2, sq_nonneg σW⟩).map f
  have hZ_law : ∀ i : V, ProbabilityTheory.HasLaw (Z i) μZ P := by
    intro i
    exact (ProbabilityTheory.hasLaw_map hf_meas.aemeasurable).fun_comp (hland.law_W i)
  have hZL_indep : ∀ i : V, ProbabilityTheory.IndepFun (Z i) (L i) P := by
    intro i
    obtain ⟨_, _, hi_ind⟩ := hsep_v i
    let gL : ((G.neighborSet i) → ℝ) → ℝ :=
      fun u ↦ (Finset.univ : Finset (Fin d)).logSumExp (fun k ↦ -u (e i k))
    have hgL_meas : Measurable gL := by
      have hneg_cont : Continuous (fun u : (G.neighborSet i) → ℝ ↦ fun k : Fin d ↦ -u (e i k)) :=
        continuous_pi fun k ↦ (continuous_apply (e i k)).neg
      exact (hlse_cont.comp hneg_cont).measurable
    have hcomp := hi_ind.comp hf_meas hgL_meas
    have hZ_eq : (f ∘ fun ω ↦ W ω i) = Z i := rfl
    have hL_eq : (gL ∘ fun ω (j : G.neighborSet i) ↦ B ω i j.1 - f (W ω i)) = L i := by
      ext ω
      dsimp [L, gL, b]
      congr 1
      ext k
      ring
    rwa [hZ_eq, hL_eq] at hcomp
  have hident_A : ∀ i : V, ProbabilityTheory.IdentDistrib
      (fun ω ↦ barrierLogSum G (B ω) i) (fun ω ↦ barrierLogSum G (B ω) i₀) P P := by
    intro i
    rw [hA_eq i, hA_eq i₀]
    have hpair_i : ProbabilityTheory.HasLaw
        (fun ω ↦ (Z i ω, L i ω)) (μZ.prod (μb.map lseFn)) P := by
      refine ⟨(hZ_law i).aemeasurable.prodMk (hL_law i).aemeasurable, ?_⟩
      rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hZ_law i).aemeasurable (hL_law i).aemeasurable).mp (hZL_indep i),
        (hZ_law i).map_eq, (hL_law i).map_eq]
    have hpair_i0 : ProbabilityTheory.HasLaw
        (fun ω ↦ (Z i₀ ω, L i₀ ω)) (μZ.prod (μb.map lseFn)) P := by
      refine ⟨(hZ_law i₀).aemeasurable.prodMk (hL_law i₀).aemeasurable, ?_⟩
      rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hZ_law i₀).aemeasurable (hL_law i₀).aemeasurable).mp (hZL_indep i₀),
        (hZ_law i₀).map_eq, (hL_law i₀).map_eq]
    have hdiff_i := (ProbabilityTheory.hasLaw_map
      (measurable_snd.sub measurable_fst).aemeasurable).fun_comp hpair_i
    have hdiff_i0 := (ProbabilityTheory.hasLaw_map
      (measurable_snd.sub measurable_fst).aemeasurable).fun_comp hpair_i0
    exact ⟨hdiff_i.aemeasurable, hdiff_i0.aemeasurable, hdiff_i.map_eq.trans hdiff_i0.map_eq.symm⟩
  -- Bound moments of `Z i₀` and `σ` via `B ω i₀ j₀ = Z i₀ ω + (B ω i₀ j₀ - Z i₀ ω)`.
  have hk0 : 0 < d := by omega
  let k₀ : Fin d := ⟨0, hk0⟩
  let j₀ : G.neighborSet i₀ := e i₀ k₀
  let S : Ω → ℝ := Z i₀
  let T : Ω → ℝ := fun ω ↦ B ω i₀ j₀.1 - Z i₀ ω
  have hST_sum : S + T = fun ω ↦ B ω i₀ j₀.1 := by
    ext ω
    dsimp [S, T]
    ring
  have hST_indep : ProbabilityTheory.IndepFun S T P := by
    obtain ⟨_, _, hi0_ind⟩ := hsep_v i₀
    exact hi0_ind.comp hf_meas (measurable_pi_apply j₀)
  have hB_mom := hasLaw_gaussianReal_moments (hland.law_B i₀ j₀.1 j₀.2)
  have hT_law : ProbabilityTheory.HasLaw T
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    obtain ⟨_, hi0_law, _⟩ := hsep_v i₀
    exact hi0_law j₀
  have hT_mom := hasLaw_gaussianReal_moments hT_law
  have hST_lp4 : MeasureTheory.MemLp (S + T) 4 P := by
    rw [hST_sum]
    exact hB_mom.1
  have hS_lp4 : MeasureTheory.MemLp S 4 P := by
    have hsub : MeasureTheory.MemLp ((S + T) - T) 4 P := hST_lp4.sub hT_mom.1
    simpa [add_sub_cancel_right] using hsub
  have hS_lp2 : MeasureTheory.MemLp S 2 P := hS_lp4.mono_exponent (by norm_num)
  have hT_lp2 : MeasureTheory.MemLp T 2 P := hT_mom.1.mono_exponent (by norm_num)
  have hvar_sum : σB ^ 2 = ProbabilityTheory.variance S P + σ ^ 2 := by
    have hv := variance_add_of_indepFun hST_indep hS_lp2 hT_lp2
    rw [hST_sum, hB_mom.2.1, hT_mom.2.1] at hv
    exact hv
  have hvar_S_nonneg : 0 ≤ ProbabilityTheory.variance S P := ProbabilityTheory.variance_nonneg _ _
  have hσ_sq_le : σ ^ 2 ≤ σB ^ 2 := by linarith [sq_nonneg σ]
  have hvar_S_le : ProbabilityTheory.variance S P ≤ σB ^ 2 := by linarith [sq_nonneg σ]
  have hcm4_sum : 3 * σB ^ 4 =
      centralMoment 4 S P +
        6 * ProbabilityTheory.variance S P * σ ^ 2 +
        centralMoment 4 T P := by
    have hc := centralMoment_four_add_of_indepFun hST_indep hS_lp4 hT_mom.1
    rw [hST_sum, hB_mom.2.2, hT_mom.2.1] at hc
    calc 3 * σB ^ 4 = 3 * (σB ^ 2) ^ 2 := by ring
      _ = centralMoment 4 S P +
            6 * ProbabilityTheory.variance S P * σ ^ 2 + centralMoment 4 T P := hc
  have hcm4_T_nonneg : 0 ≤ centralMoment 4 T P := by
    rw [centralMoment_def]
    exact integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 4
  have hcm4_S_le : centralMoment 4 S P ≤ 3 * σB ^ 4 := by
    nlinarith [sq_nonneg σ]
  -- Bound moments of `L i₀` via Lemma 4.2 + Lemma 4.4.
  have hL_lp4 : MeasureTheory.MemLp (L i₀) 4 P :=
    memLp_four_of_lipschitzWith_gaussian hσ_pos hlse_lip (hb_indep i₀) (hb_law i₀)
  have hL_lp2 : MeasureTheory.MemLp (L i₀) 2 P := hL_lp4.mono_exponent (by norm_num)
  have hL_var_le_σ : ProbabilityTheory.variance (L i₀) P ≤ 4 * σ ^ 2 :=
    variance_le_four_mul_sq_of_lipschitzWith_gaussian hσ_pos hlse_lip (hb_indep i₀) (hb_law i₀)
  have hL_var_le : ProbabilityTheory.variance (L i₀) P ≤ 4 * σB ^ 2 := by linarith
  have hL_cm4_le_σ : centralMoment 4 (L i₀) P ≤ 16 * σ ^ 4 :=
    centralMoment_four_le_sixteen_mul_pow_four_of_lipschitzWith_gaussian
      hσ_pos hlse_lip (hb_indep i₀) (hb_law i₀)
  have hσ_pow4_le : σ ^ 4 ≤ σB ^ 4 := by
    nlinarith [sq_nonneg σ, sq_nonneg σB]
  have hL_cm4_le : centralMoment 4 (L i₀) P ≤ 16 * σB ^ 4 := by linarith
  -- Combine `L i₀` and `-Z i₀` by independence.
  have hL_negZ_indep : ProbabilityTheory.IndepFun (L i₀) (-S) P :=
    (hZL_indep i₀).symm.comp measurable_id measurable_neg
  have hnegS_lp4 : MeasureTheory.MemLp (-S) 4 P := hS_lp4.neg
  have hnegS_lp2 : MeasureTheory.MemLp (-S) 2 P := hS_lp2.neg
  have hA_i0_eq : (fun ω ↦ barrierLogSum G (B ω) i₀) = L i₀ + (-S) := by
    rw [hA_eq i₀]
    ext ω
    rfl
  have hA_lp4 : MeasureTheory.MemLp (fun ω ↦ barrierLogSum G (B ω) i₀) 4 P := by
    rw [hA_i0_eq]
    exact hL_lp4.add hnegS_lp4
  have hA_var : ProbabilityTheory.variance (fun ω ↦ barrierLogSum G (B ω) i₀) P ≤ 4 * σB ^ 2 := by
    rw [hA_i0_eq, variance_add_of_indepFun hL_negZ_indep hL_lp2 hnegS_lp2, variance_neg_eq]
    linarith
  have hL_var_nonneg : 0 ≤ ProbabilityTheory.variance (L i₀) P :=
    ProbabilityTheory.variance_nonneg _ _
  have hA_cm4 : centralMoment 4 (fun ω ↦ barrierLogSum G (B ω) i₀) P ≤ 43 * σB ^ 4 := by
    rw [hA_i0_eq, centralMoment_four_add_of_indepFun hL_negZ_indep hL_lp4 hnegS_lp4,
      variance_neg_eq, centralMoment_four_neg S]
    nlinarith [sq_nonneg σB]
  exact ⟨i₀, hident_A, hA_lp4, hA_var, hA_cm4⟩

private lemma sampleVariance_barrierLogSum_eq_zero_of_zero_deg
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 0) (B : V → V → ℝ) :
    ProbabilityTheory.sampleVariance (barrierLogSum G B) = 0 := by
  have hA0 : barrierLogSum G B = fun _ ↦ 0 := by
    ext i
    have hempty : G.neighborFinset i = ∅ := by
      rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree]
      exact hreg i
    have hdec : (let _ := Classical.decRel G.Adj; G.neighborFinset i) = G.neighborFinset i := by
      ext j
      simp
    rw [barrierLogSum_def, hdec, hempty, Finset.logSumExp_empty]
  rw [hA0, ProbabilityTheory.sampleVariance_const]

/-- Square-integrability of `sampleVariance (barrierLogSum G (B ω))` on a separable disordered
energy landscape over a regular graph. -/
theorem memLp_two_sampleVariance_barrierLogSum
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {σW σB : ℝ} {W : Ω → V → ℝ} {B : Ω → V → V → ℝ}
    (hland : IsDisorderedEnergyLandscape G σW σB W B P)
    (hsep : IsSeparableDisorderedLandscape G W B P) :
    MeasureTheory.MemLp (fun ω ↦ ProbabilityTheory.sampleVariance (barrierLogSum G (B ω))) 2 P := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp_rw [sampleVariance_barrierLogSum_eq_zero_of_zero_deg hreg]
    exact MeasureTheory.memLp_const 0
  · obtain ⟨i₀, hident, hlp4, _, _⟩ :=
      barrierLogSum_identDistrib_and_moments hd hreg hland hsep
    exact memLp_two_sampleVariance i₀ fun i ↦ (hident i).memLp_iff.mpr hlp4

/-- First moment bound of `\label{lem: final varai bds}`: `E[Var(A_I(B))] ≤ 4 σ_B^2`. -/
theorem expected_sampleVariance_barrierLogSum_le
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {σW σB : ℝ} {W : Ω → V → ℝ} {B : Ω → V → V → ℝ}
    (hland : IsDisorderedEnergyLandscape G σW σB W B P)
    (hsep : IsSeparableDisorderedLandscape G W B P) :
    ∫ ω, ProbabilityTheory.sampleVariance (barrierLogSum G (B ω)) ∂P ≤ 4 * σB ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp_rw [sampleVariance_barrierLogSum_eq_zero_of_zero_deg hreg, integral_zero]
    positivity
  · obtain ⟨i₀, hident, hlp4, hvar, _⟩ :=
      barrierLogSum_identDistrib_and_moments hd hreg hland hsep
    have hmem : ∀ i : V, MeasureTheory.MemLp (fun ω ↦ barrierLogSum G (B ω) i) 2 P :=
      fun i ↦ ((hident i).memLp_iff.mpr hlp4).mono_exponent (by norm_num)
    exact (expected_sampleVariance_le_variance i₀ hident hmem).trans hvar

/-- Second moment bound of `\label{lem: final varai bds}`: `E[(Var(A_I(B)))^2] ≤ 1720 σ_B^4`. -/
theorem expected_sampleVariance_barrierLogSum_sq_le
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {σW σB : ℝ} {W : Ω → V → ℝ} {B : Ω → V → V → ℝ}
    (hland : IsDisorderedEnergyLandscape G σW σB W B P)
    (hsep : IsSeparableDisorderedLandscape G W B P) :
    ∫ ω, (ProbabilityTheory.sampleVariance (barrierLogSum G (B ω))) ^ 2 ∂P ≤ 1720 * σB ^ 4 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp_rw [sampleVariance_barrierLogSum_eq_zero_of_zero_deg hreg, zero_pow (by decide : 2 ≠ 0),
      integral_zero]
    positivity
  · obtain ⟨i₀, hident, hlp4, _, hcm4⟩ :=
      barrierLogSum_identDistrib_and_moments hd hreg hland hsep
    have hmem : ∀ i : V, MeasureTheory.MemLp (fun ω ↦ barrierLogSum G (B ω) i) 4 P :=
      fun i ↦ (hident i).memLp_iff.mpr hlp4
    calc ∫ ω, (ProbabilityTheory.sampleVariance (barrierLogSum G (B ω))) ^ 2 ∂P
        ≤ 40 * centralMoment 4 (fun ω ↦ barrierLogSum G (B ω) i₀) P :=
          expected_sampleVariance_sq_le_forty_mul_centralMoment_four i₀ hident hmem
      _ ≤ 40 * (43 * σB ^ 4) := by linarith
      _ = 1720 * σB ^ 4 := by ring

end BarrierSampleVarianceBounds

end Papers.arxiv_2508_04501
