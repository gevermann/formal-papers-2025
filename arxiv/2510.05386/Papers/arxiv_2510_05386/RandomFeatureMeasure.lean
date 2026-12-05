module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2510_05386.Defs
public import Papers.arxiv_2510_05386.FourierSmoothness
public import Papers.arxiv_2510_05386.OptimalFeatureRep
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.Fourier.PaleyWienerHankel.BoundedSymbol
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Random Feature Parameter Probability Space, Representer, and Numerical Bounds

This module constructs the uniform probability measures on $\mathbb{S}^{n-1}$, $[-R, R]$,
single random feature pairs $(w, b) \in \mathbb{S}^{n-1} \times [-R, R]$, and $m$-tuple
parameter vectors $(\bm{w}_i, \bm{b}_i)_{i=1}^m$ for Proposition 1
(`\label{prop:generalApproximation}`) of Foss and Lamperski (`arXiv:2510.05386v1`), together with
coordinate-average sub-Gaussian concentration, numerical constant estimates, Fourier-inversion
regularity, and affine-free integral representers.

## Main declarations

- `uniformSphereMeasure`, `uniformSphereMeasure_eq_smul_hausdorff`,
  `isProbabilityMeasure_uniformSphereMeasure`, `ae_mem_sphere_uniformSphereMeasure`,
  `integral_uniformSphereMeasure`: uniform probability measure on the unit sphere
  $\mathbb{S}^{n-1}$ defined via `TauCeti.Probability.uniformSphereMeasure` and bridged to
  normalized Hausdorff measure.
- `uniformIntervalMeasure`, `isProbabilityMeasure_uniformIntervalMeasure`,
  `ae_mem_Icc_uniformIntervalMeasure`, `integral_uniformIntervalMeasure`: uniform probability
  measure on $[-R, R]$.
- `rfSingleFeatureMeasure`, `isProbabilityMeasure_rfSingleFeatureMeasure`,
  `ae_mem_sphere_Icc_rfSingleFeatureMeasure`, `integral_rfSingleFeatureMeasure`: product
  probability measure on $\mathbb{S}^{n-1} \times [-R, R]$.
- `rfParamMeasure`, `isProbabilityMeasure_rfParamMeasure`, `ae_mem_sphere_Icc_rfParamMeasure`,
  `validRFParamSet`, `measurableSet_validRFParamSet`, `rfParamMeasure_validRFParamSet_compl`,
  `rfParamMeasure_real_validRFParamSet`, `integral_eval_rfParamMeasure`,
  `hasSubgaussianMGF_avg_of_abs_le`: $m$-fold product parameter measure, full-measure valid
  coordinate locus, marginal integration, and sub-Gaussian MGF bound for empirical averages.
- `sqrt_two_mul_pi_lt_three`, `fifteen_mul_sqrt_pi_div_two_le`,
  `sixteen_mul_sqrt_pi_div_two_le`, `two_mul_R_mul_sphereArea_noAffine_le_paramBoundConst`,
  `dudley_three_beta_add_le_approxConst`, `four_mul_beta_le_approxConst`: numerical estimates
  linking density bounds to `paramBoundConst` and `approxConst`.
- `fourierInv_fourier_ofReal_spec`, `exists_noAffine_rep`,
  `closedBall_subset_closure_of_volume_sdiff_eq_zero`, `iSup_eq_toReal_iSup_ereal`: Fourier
  inversion Lipschitz/boundedness, affine-free density representer, and density helpers.

## Source correspondence

- `algorithm.tex` (`\label{prop:generalApproximation}`),
  `approximation.tex` (Section `apss:approximationPf`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set
open scoped ENNReal FourierTransform NNReal ProbabilityTheory

public section

/-! ### Uniform Probability Measure on the Unit Sphere $\mathbb{S}^{n-1}$ -/

/-- Uniform probability measure on the unit sphere $\mathbb{S}^{n-1} \subset \mathbb{R}^n$,
obtained as the ambient pushforward of `TauCeti.Probability.uniformSphereMeasure`. -/
noncomputable def uniformSphereMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map (↑)

lemma uniformSphereMeasure_def (n : ℕ) :
    uniformSphereMeasure n =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map (↑) := by
  unfold uniformSphereMeasure; rfl

/-- `uniformSphereMeasure n` equals the normalized $(n - 1)$-dimensional Euclidean Hausdorff
measure restricted to $\mathbb{S}^{n-1}$. -/
theorem uniformSphereMeasure_eq_smul_hausdorff (n : ℕ) :
    uniformSphereMeasure n =
      ENNReal.ofReal (sphereArea n)⁻¹ •
        (μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsph : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ := by
      ext x; simp [Subsingleton.elim x 0]
    have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun ⟨x, hx⟩ ↦ by simp [hsph] at hx⟩
    rw [hsph, Measure.restrict_empty, smul_zero, uniformSphereMeasure_def]
    ext s hs
    simp [Measure.map_apply measurable_subtype_coe hs, Set.eq_empty_of_isEmpty]
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    rw [uniformSphereMeasure_def, TauCeti.Probability.uniformSphereMeasure_def,
      Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      TauCeti.toSphere_volume_apply_univ (E := EuclideanSpace ℝ (Fin n)),
      finrank_euclideanSpace_fin, ← sphereArea_eq hn,
      ← ENNReal.ofReal_inv_of_pos (sphereArea_pos n)]
    congr 1
    simpa [finrank_euclideanSpace_fin] using
      (TauCeti.euclideanHausdorffMeasure_restrict_sphere
        (E := EuclideanSpace ℝ (Fin n))).symm

/-- For $n \ge 1$, `uniformSphereMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_uniformSphereMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (uniformSphereMeasure n) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [uniformSphereMeasure_def]
  exact ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

/-- Samples from `uniformSphereMeasure n` almost surely lie on $\mathbb{S}^{n-1}$. -/
theorem ae_mem_sphere_uniformSphereMeasure (n : ℕ) :
    ∀ᵐ w ∂uniformSphereMeasure n, w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [ae_iff, uniformSphereMeasure_eq_smul_hausdorff, smul_apply, smul_eq_mul,
    show {a | a ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} =
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ from rfl,
    Measure.restrict_apply Metric.isClosed_sphere.measurableSet.compl,
    compl_inter_self, measure_empty, mul_zero]

/-- Expectation with respect to `uniformSphereMeasure n` equals the normalized spherical integral
with respect to $\mu_{n-1}$. -/
theorem integral_uniformSphereMeasure {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ w, f w ∂uniformSphereMeasure n =
      (sphereArea n)⁻¹ *
        ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f w ∂μHE[n - 1] := by
  rw [uniformSphereMeasure_eq_smul_hausdorff, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sphereArea_pos n).le), smul_eq_mul]

/-- Integrability with respect to `uniformSphereMeasure n` is equivalent to `IntegrableOn` over
$\mathbb{S}^{n-1}$ with respect to $\mu_{n-1}$. -/
theorem integrable_uniformSphereMeasure_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin n) → E) :
    Integrable f (uniformSphereMeasure n) ↔
      IntegrableOn f (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) μHE[n - 1] := by
  rw [uniformSphereMeasure_eq_smul_hausdorff, integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (sphereArea_pos n))) ENNReal.ofReal_ne_top]
  rfl

/-! ### Uniform Probability Measure on $[-R, R]$ -/

/-- Uniform probability measure on $[-R, R] \subset \mathbb{R}$. -/
noncomputable def uniformIntervalMeasure (R : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2 * R)⁻¹ • (volume.restrict (Icc (-R) R))

lemma uniformIntervalMeasure_def (R : ℝ) :
    uniformIntervalMeasure R = ENNReal.ofReal (2 * R)⁻¹ • (volume.restrict (Icc (-R) R)) := by
  unfold uniformIntervalMeasure; rfl

/-- For $R > 0$, `uniformIntervalMeasure R` is a probability measure. -/
theorem isProbabilityMeasure_uniformIntervalMeasure {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (uniformIntervalMeasure R) := by
  refine ⟨?_⟩
  rw [uniformIntervalMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    Real.volume_Icc, show R - -R = 2 * R by ring,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity : 0 ≤ 2 * R)),
    inv_mul_cancel₀ (by positivity : 2 * R ≠ 0), ENNReal.ofReal_one]

/-- Samples from `uniformIntervalMeasure R` almost surely lie in $[-R, R]$. -/
theorem ae_mem_Icc_uniformIntervalMeasure (R : ℝ) :
    ∀ᵐ b ∂uniformIntervalMeasure R, b ∈ Icc (-R) R := by
  rw [ae_iff, uniformIntervalMeasure_def, smul_apply, smul_eq_mul,
    show {a | a ∉ Icc (-R) R} = (Icc (-R) R)ᶜ from rfl,
    Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty, mul_zero]

/-- Expectation with respect to `uniformIntervalMeasure R` equals $(2 R)^{-1} \int_{-R}^R f(b)\,db$
for $R > 0$. -/
theorem integral_uniformIntervalMeasure {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) :
    ∫ b, f b ∂uniformIntervalMeasure R = (2 * R)⁻¹ * ∫ b in Icc (-R) R, f b := by
  rw [uniformIntervalMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity : 0 ≤ 2 * R)), smul_eq_mul]

/-- Integrability with respect to `uniformIntervalMeasure R` is equivalent to `IntegrableOn` over
$[-R, R]$ when $R > 0$. -/
theorem integrable_uniformIntervalMeasure_iff {R : ℝ} (hR : 0 < R) {E : Type*}
    [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f (uniformIntervalMeasure R) ↔ IntegrableOn f (Icc (-R) R) volume := by
  rw [uniformIntervalMeasure_def, integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (by positivity))) ENNReal.ofReal_ne_top]
  rfl

/-! ### Single-Feature and $m$-Tuple Random Feature Parameter Measures -/

/-- Product probability measure on a single random feature pair $(w, b) \in \mathbb{R}^n \times
\mathbb{R}$, uniformly distributed on $\mathbb{S}^{n-1} \times [-R, R]$. -/
noncomputable def rfSingleFeatureMeasure (n : ℕ) (R : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × ℝ) :=
  (uniformSphereMeasure n).prod (uniformIntervalMeasure R)

lemma rfSingleFeatureMeasure_def (n : ℕ) (R : ℝ) :
    rfSingleFeatureMeasure n R = (uniformSphereMeasure n).prod (uniformIntervalMeasure R) := by
  unfold rfSingleFeatureMeasure; rfl

/-- For $n \ge 1$ and $R > 0$, `rfSingleFeatureMeasure n R` is a probability measure. -/
theorem isProbabilityMeasure_rfSingleFeatureMeasure {n : ℕ} {R : ℝ}
    (hn : 1 ≤ n) (hR : 0 < R) :
    IsProbabilityMeasure (rfSingleFeatureMeasure n R) := by
  have := isProbabilityMeasure_uniformSphereMeasure hn
  have := isProbabilityMeasure_uniformIntervalMeasure hR
  rw [rfSingleFeatureMeasure_def]
  infer_instance

/-- Samples $(w, b)$ from `rfSingleFeatureMeasure n R` almost surely satisfy
$w \in \mathbb{S}^{n-1}$ and $b \in [-R, R]$. -/
theorem ae_mem_sphere_Icc_rfSingleFeatureMeasure {n : ℕ} {R : ℝ}
    (hn : 1 ≤ n) (hR : 0 < R) :
    ∀ᵐ wb ∂rfSingleFeatureMeasure n R,
      wb.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧ wb.2 ∈ Icc (-R) R := by
  have := isProbabilityMeasure_uniformSphereMeasure hn
  have := isProbabilityMeasure_uniformIntervalMeasure hR
  rw [rfSingleFeatureMeasure_def]
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_mem_sphere_uniformSphereMeasure n)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_mem_Icc_uniformIntervalMeasure R))

/-- A measurable function bounded on $\mathbb{S}^{n-1} \times [-R, R]$ is integrable with respect
to `rfSingleFeatureMeasure n R`. -/
theorem integrable_rfSingleFeatureMeasure_of_bounded {n : ℕ} {R C : ℝ}
    (hn : 1 ≤ n) (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_bd : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ b ∈ Icc (-R) R, |f (w, b)| ≤ C) :
    Integrable f (rfSingleFeatureMeasure n R) := by
  have := isProbabilityMeasure_rfSingleFeatureMeasure hn hR
  refine Integrable.of_bound hf_meas.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_sphere_Icc_rfSingleFeatureMeasure hn hR] with wb ⟨hw, hb⟩
  exact (Real.norm_eq_abs _).trans_le (hf_bd wb.1 hw wb.2 hb)

/-- Expectation under `rfSingleFeatureMeasure n R` expressed as an iterated integral over
$\mathbb{S}^{n-1} \times [-R, R]$. -/
theorem integral_rfSingleFeatureMeasure {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hf_int : Integrable f (rfSingleFeatureMeasure n R)) :
    ∫ wb, f wb ∂rfSingleFeatureMeasure n R =
      (2 * R * sphereArea n)⁻¹ *
        ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (∫ b in Icc (-R) R, f (w, b)) ∂μHE[n - 1] := by
  have := isProbabilityMeasure_uniformSphereMeasure hn
  have := isProbabilityMeasure_uniformIntervalMeasure hR
  rw [rfSingleFeatureMeasure_def] at hf_int ⊢
  rw [integral_prod f hf_int]
  simp_rw [integral_uniformIntervalMeasure hR]
  rw [integral_const_mul, integral_uniformSphereMeasure, ← mul_assoc, ← mul_inv]

/-- Joint probability measure of $m$ i.i.d. random feature pairs
$(\bm{w}_i, \bm{b}_i)_{i=1}^m$ uniform on $\mathbb{S}^{n-1} \times [-R, R]$. -/
noncomputable def rfParamMeasure (n m : ℕ) (R : ℝ) :
    Measure (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) :=
  Measure.pi (fun _ : Fin m ↦ rfSingleFeatureMeasure n R)

lemma rfParamMeasure_def (n m : ℕ) (R : ℝ) :
    rfParamMeasure n m R = Measure.pi (fun _ : Fin m ↦ rfSingleFeatureMeasure n R) := by
  unfold rfParamMeasure; rfl

/-- For $n \ge 1$ and $R > 0$, `rfParamMeasure n m R` is a probability measure. -/
theorem isProbabilityMeasure_rfParamMeasure {n m : ℕ} {R : ℝ}
    (hn : 1 ≤ n) (hR : 0 < R) :
    IsProbabilityMeasure (rfParamMeasure n m R) := by
  have := isProbabilityMeasure_rfSingleFeatureMeasure hn hR
  rw [rfParamMeasure_def]
  infer_instance

/-- Samples from `rfParamMeasure n m R` almost surely satisfy $w_i \in \mathbb{S}^{n-1}$ and
$|b_i| \le R$ for all $i \in \mathrm{Fin}\,m$. -/
theorem ae_mem_sphere_Icc_rfParamMeasure {n m : ℕ} {R : ℝ}
    (hn : 1 ≤ n) (hR : 0 < R) :
    ∀ᵐ wb ∂rfParamMeasure n m R,
      (∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
        (∀ i, |(wb i).2| ≤ R) := by
  have := isProbabilityMeasure_rfSingleFeatureMeasure hn hR
  rw [rfParamMeasure_def]
  have hcoord : ∀ i : Fin m,
      ∀ᵐ wb ∂Measure.pi (fun _ : Fin m ↦ rfSingleFeatureMeasure n R),
        (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧ (wb i).2 ∈ Icc (-R) R :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin m ↦ rfSingleFeatureMeasure n R) i
      ).quasiMeasurePreserving.ae (ae_mem_sphere_Icc_rfSingleFeatureMeasure hn hR)
  filter_upwards [ae_all_iff.mpr hcoord] with wb hwb
  exact ⟨fun i ↦ (hwb i).1, fun i ↦ abs_le.mpr (hwb i).2⟩

/-- Marginal expectation of a single feature coordinate under `rfParamMeasure n m R`. -/
theorem integral_eval_rfParamMeasure {n m : ℕ} {R : ℝ}
    (hn : 1 ≤ n) (hR : 0 < R) (i : Fin m)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (rfSingleFeatureMeasure n R)) :
    ∫ wb, f (wb i) ∂rfParamMeasure n m R = ∫ p, f p ∂rfSingleFeatureMeasure n R := by
  have := isProbabilityMeasure_rfSingleFeatureMeasure hn hR
  rw [rfParamMeasure_def]
  have hmap : Measure.map (fun wb : Fin m → EuclideanSpace ℝ (Fin n) × ℝ ↦ wb i)
      (Measure.pi (fun _ : Fin m ↦ rfSingleFeatureMeasure n R)) =
      rfSingleFeatureMeasure n R :=
    (measurePreserving_eval (fun _ : Fin m ↦ rfSingleFeatureMeasure n R) i).map_eq
  have hf_map : AEStronglyMeasurable f
      (Measure.map (fun wb : Fin m → EuclideanSpace ℝ (Fin n) × ℝ ↦ wb i)
        (Measure.pi (fun _ : Fin m ↦ rfSingleFeatureMeasure n R))) := by
    rw [hmap]
    exact hf
  have hint := MeasureTheory.integral_map
    (μ := Measure.pi (fun _ : Fin m ↦ rfSingleFeatureMeasure n R))
    (measurable_pi_apply i).aemeasurable hf_map
  rw [hmap] at hint
  exact hint.symm

/-! ### Sub-Gaussian Concentration for Empirical Feature Averages -/

/-- If $\psi : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ is measurable, uniformly bounded
everywhere by $A \ge 0$, and zero-mean under `rfSingleFeatureMeasure n R`, then its $m$-sample
average $\frac{1}{m}\sum_{i=1}^m \psi(w_i, b_i)$ has a sub-Gaussian MGF with variance proxy
$(A / \sqrt{m})^2$. -/
theorem hasSubgaussianMGF_avg_of_abs_le {n m : ℕ} {R A : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hR : 0 < R) (hA : 0 ≤ A)
    {ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ_meas : Measurable ψ)
    (hψ_bd : ∀ p, |ψ p| ≤ A)
    (hψ_mean : ∫ p, ψ p ∂rfSingleFeatureMeasure n R = 0) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun wb : Fin m → EuclideanSpace ℝ (Fin n) × ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ψ (wb i))
      (Real.toNNReal (A / Real.sqrt m) ^ 2) (rfParamMeasure n m R) := by
  have := isProbabilityMeasure_rfSingleFeatureMeasure hn hR
  have := isProbabilityMeasure_rfParamMeasure (m := m) hn hR
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let X : Fin m → (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → ℝ :=
    fun i wb ↦ (m : ℝ)⁻¹ * ψ (wb i)
  have hX_meas : ∀ i : Fin m, Measurable (X i) := fun i ↦
    measurable_const.mul (hψ_meas.comp (measurable_pi_apply i))
  have hX_indep : ProbabilityTheory.iIndepFun X (rfParamMeasure n m R) := by
    rw [rfParamMeasure_def]
    have hind : ProbabilityTheory.iIndepFun
        (fun i (wb : Fin m → EuclideanSpace ℝ (Fin n) × ℝ) ↦ wb i)
        (Measure.pi (fun _ : Fin m ↦ rfSingleFeatureMeasure n R)) :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    exact hind.comp (fun _ p ↦ (m : ℝ)⁻¹ * ψ p) fun _ ↦ measurable_const.mul hψ_meas
  have hX_subg : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ProbabilityTheory.HasSubgaussianMGF (X i) (Real.toNNReal (A / (m : ℝ)) ^ 2)
        (rfParamMeasure n m R) := fun i _ ↦ by
    have hmean : (rfParamMeasure n m R)[X i] = 0 := by
      change ∫ wb, (m : ℝ)⁻¹ * ψ (wb i) ∂rfParamMeasure n m R = 0
      rw [integral_const_mul, integral_eval_rfParamMeasure hn hR i hψ_meas.aestronglyMeasurable,
        hψ_mean, mul_zero]
    have hmem : ∀ᵐ wb ∂rfParamMeasure n m R, X i wb ∈ Icc (-(A / (m : ℝ))) (A / (m : ℝ)) := by
      refine ae_of_all _ fun wb ↦ ?_
      rw [mem_Icc, ← abs_le]
      dsimp only [X]
      rw [abs_mul, abs_inv, abs_of_pos hm_pos, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hψ_bd (wb i)) hm_pos.le
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hX_meas i).aemeasurable hmem hmean
    have hparam : (‖A / (m : ℝ) - -(A / (m : ℝ))‖₊ / 2) ^ 2 =
        Real.toNNReal (A / (m : ℝ)) ^ 2 := by
      apply congrArg (· ^ 2)
      apply NNReal.coe_injective
      have hdiv0 : 0 ≤ A / (m : ℝ) := div_nonneg hA hm_pos.le
      simp [NNReal.coe_div, Real.nnNorm_of_nonneg, hdiv0]
    rwa [hparam] at hsg
  have hsum_subg := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hX_indep hX_subg
  have hsum_eq : (fun wb : Fin m → EuclideanSpace ℝ (Fin n) × ℝ ↦ ∑ i : Fin m, X i wb) =
      fun wb ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ψ (wb i) := by
    ext wb
    simp [X, Finset.mul_sum]
  have hproxy : ∑ _i ∈ (Finset.univ : Finset (Fin m)), Real.toNNReal (A / (m : ℝ)) ^ 2 =
      Real.toNNReal (A / Real.sqrt m) ^ 2 := by
    apply NNReal.coe_injective
    have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
      Real.coe_toNNReal _ (div_nonneg hA hm_pos.le),
      Real.coe_toNNReal _ (div_nonneg hA hsqrt_pos.le)]
    rw [div_pow, div_pow, Real.sq_sqrt hm_pos.le]
    field_simp [hm_pos.ne']
  rwa [hsum_eq, hproxy] at hsum_subg

/-! ### Numerical Constant Inequalities -/

/-- $\sqrt{2\pi} < 3$. -/
lemma sqrt_two_mul_pi_lt_three : Real.sqrt (2 * Real.pi) < 3 := by
  have hpi : 2 * Real.pi < (3 : ℝ) ^ 2 := by linarith [Real.pi_lt_d2]
  exact (Real.sqrt_lt' (by norm_num)).mpr hpi

/-- $15 \sqrt{\pi / 2} \le 19$. -/
lemma fifteen_mul_sqrt_pi_div_two_le : 15 * Real.sqrt (Real.pi / 2) ≤ 19 := by
  have hsq : (15 * Real.sqrt (Real.pi / 2)) ^ 2 ≤ (19 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg Real.pi_pos.le zero_le_two)]
    linarith [Real.pi_lt_d2]
  nlinarith [Real.sqrt_nonneg (Real.pi / 2)]

/-- $16 \sqrt{\pi / 2} \le 21$. -/
lemma sixteen_mul_sqrt_pi_div_two_le : 16 * Real.sqrt (Real.pi / 2) ≤ 21 := by
  have hsq : (16 * Real.sqrt (Real.pi / 2)) ^ 2 ≤ (21 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg Real.pi_pos.le zero_le_two)]
    linarith [Real.pi_lt_d2]
  nlinarith [Real.sqrt_nonneg (Real.pi / 2)]

/-- Bound on $2 R A_{n-1} \|\ell\|_{L^\infty(\mathbb{S}^{n-1} \times [-R, R])}$ in terms of
`paramBoundConst n R ρ`. -/
lemma two_mul_R_mul_sphereArea_noAffine_le_paramBoundConst {n : ℕ} {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ) :
    2 * R * sphereArea n *
        ((1 + 2 * (1 + R) / R ^ 2 + R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) *
          (2 / (2 * Real.pi) ^ n) * ρ) ≤
      paramBoundConst n R ρ := by
  rw [paramBoundConst_def]
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hbase_nonneg : 0 ≤ (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ := by
    have hs : 0 ≤ sphereArea n := (sphereArea_pos n).le
    positivity
  have hsqrt_eq :
      2 * Real.sqrt ((n : ℝ) * Real.pi / 2) = Real.sqrt (2 * Real.pi) * Real.sqrt n := by
    calc
      2 * Real.sqrt ((n : ℝ) * Real.pi / 2)
        = Real.sqrt 4 * Real.sqrt ((n : ℝ) * Real.pi / 2) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (4 * ((n : ℝ) * Real.pi / 2)) :=
          (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) _).symm
      _ = Real.sqrt ((2 * Real.pi) * (n : ℝ)) := by ring_nf
      _ = Real.sqrt (2 * Real.pi) * Real.sqrt n := Real.sqrt_mul (by positivity) (n : ℝ)
  have hcoeff : 2 * R * (1 + 2 * (1 + R) / R ^ 2 + R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) ≤
      2 * R + 4 + 3 * Real.sqrt n + 4 * R⁻¹ := by
    have hcalc : 2 * R * (1 + 2 * (1 + R) / R ^ 2 + R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) =
        2 * R + 4 + 2 * Real.sqrt ((n : ℝ) * Real.pi / 2) + 4 * R⁻¹ := by
      field_simp [hR.ne']
      ring
    rw [hcalc, hsqrt_eq]
    have h3 : Real.sqrt (2 * Real.pi) * Real.sqrt n ≤ 3 * Real.sqrt n :=
      mul_le_mul_of_nonneg_right sqrt_two_mul_pi_lt_three.le (Real.sqrt_nonneg n)
    linarith
  calc
    2 * R * sphereArea n *
        ((1 + 2 * (1 + R) / R ^ 2 + R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) *
          (2 / (2 * Real.pi) ^ n) * ρ)
      = (2 * R * (1 + 2 * (1 + R) / R ^ 2 + R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2))) *
          ((2 * sphereArea n / (2 * Real.pi) ^ n) * ρ) := by ring
    _ ≤ (2 * R + 4 + 3 * Real.sqrt n + 4 * R⁻¹) *
          ((2 * sphereArea n / (2 * Real.pi) ^ n) * ρ) :=
        mul_le_mul_of_nonneg_right hcoeff hbase_nonneg
    _ = (2 * R + 4 + 3 * Real.sqrt n + 4 * R⁻¹) * (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ := by
        ring

/-- Bound on the Dudley coefficient $3\beta + \frac{3}{2} R L$ in terms of `approxConst n R ρ`. -/
lemma dudley_three_beta_add_le_approxConst {n : ℕ} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) :
    let B := (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ
    let M := (1 + 2 * (1 + R) / R ^ 2 + R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) *
      (2 / (2 * Real.pi) ^ n) * ρ
    let β := 4 * R ^ 2 * sphereArea n * M + B
    let L := 2 * R * sphereArea n * M + B
    3 * β + 3 * R * L / 2 ≤ approxConst n R ρ := by
  intro B M β L
  rw [approxConst_def]
  have hbase_nonneg : 0 ≤ B := by
    have hs : 0 ≤ sphereArea n := (sphereArea_pos n).le
    dsimp [B]; positivity
  have hsqrt_eq : Real.sqrt ((n : ℝ) * Real.pi / 2) =
      Real.sqrt (Real.pi / 2) * Real.sqrt n := by
    rw [show (n : ℝ) * Real.pi / 2 = (Real.pi / 2) * n by ring,
      Real.sqrt_mul (by positivity)]
  have h15 : 15 * Real.sqrt (Real.pi / 2) * Real.sqrt n * R ≤ 21 * Real.sqrt n * R := by
    have hle := fifteen_mul_sqrt_pi_div_two_le
    have hnonneg : 0 ≤ Real.sqrt n * R := mul_nonneg (Real.sqrt_nonneg n) hR.le
    calc
      15 * Real.sqrt (Real.pi / 2) * Real.sqrt n * R
        = (15 * Real.sqrt (Real.pi / 2)) * (Real.sqrt n * R) := by ring
      _ ≤ 19 * (Real.sqrt n * R) := mul_le_mul_of_nonneg_right hle hnonneg
      _ ≤ 21 * (Real.sqrt n * R) := mul_le_mul_of_nonneg_right (by norm_num) hnonneg
      _ = 21 * Real.sqrt n * R := by ring
  have hfactor : 3 * β + 3 * R * L / 2 =
      (15 * R ^ 2 + 31.5 * R + 15 * Real.sqrt (Real.pi / 2) * Real.sqrt n * R + 33) * B := by
    dsimp [β, L, M, B]
    have hs_ne : sphereArea n ≠ 0 := (sphereArea_pos n).ne'
    rw [hsqrt_eq]
    field_simp [hR.ne', hs_ne]
    ring
  rw [hfactor]
  have hcoeff : 15 * R ^ 2 + 31.5 * R + 15 * Real.sqrt (Real.pi / 2) * Real.sqrt n * R + 33 ≤
      16 * R ^ 2 + 32 * R + 21 * Real.sqrt n * R + 36 := by
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
    linarith
  calc
    (15 * R ^ 2 + 31.5 * R + 15 * Real.sqrt (Real.pi / 2) * Real.sqrt n * R + 33) * B
      ≤ (16 * R ^ 2 + 32 * R + 21 * Real.sqrt n * R + 36) * B :=
        mul_le_mul_of_nonneg_right hcoeff hbase_nonneg
    _ = (16 * R ^ 2 + 32 * R + 21 * Real.sqrt n * R + 36) *
          (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ := by dsimp [B]; ring

/-- Bound on $4\beta$ in terms of `approxConst n R ρ`. -/
lemma four_mul_beta_le_approxConst {n : ℕ} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) :
    let B := (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ
    let M := (1 + 2 * (1 + R) / R ^ 2 + R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) *
      (2 / (2 * Real.pi) ^ n) * ρ
    let β := 4 * R ^ 2 * sphereArea n * M + B
    4 * β ≤ approxConst n R ρ := by
  intro B M β
  rw [approxConst_def]
  have hbase_nonneg : 0 ≤ B := by
    have hs : 0 ≤ sphereArea n := (sphereArea_pos n).le
    dsimp [B]; positivity
  have hsqrt_eq : Real.sqrt ((n : ℝ) * Real.pi / 2) =
      Real.sqrt (Real.pi / 2) * Real.sqrt n := by
    rw [show (n : ℝ) * Real.pi / 2 = (Real.pi / 2) * n by ring,
      Real.sqrt_mul (by positivity)]
  have h16 : 16 * Real.sqrt (Real.pi / 2) * Real.sqrt n * R ≤ 21 * Real.sqrt n * R := by
    have hle := sixteen_mul_sqrt_pi_div_two_le
    have hnonneg : 0 ≤ Real.sqrt n * R := mul_nonneg (Real.sqrt_nonneg n) hR.le
    calc
      16 * Real.sqrt (Real.pi / 2) * Real.sqrt n * R
        = (16 * Real.sqrt (Real.pi / 2)) * (Real.sqrt n * R) := by ring
      _ ≤ 21 * (Real.sqrt n * R) := mul_le_mul_of_nonneg_right hle hnonneg
      _ = 21 * Real.sqrt n * R := by ring
  have hfactor : 4 * β =
      (16 * R ^ 2 + 32 * R + 16 * Real.sqrt (Real.pi / 2) * Real.sqrt n * R + 36) * B := by
    dsimp [β, M, B]
    have hs_ne : sphereArea n ≠ 0 := (sphereArea_pos n).ne'
    rw [hsqrt_eq]
    field_simp [hR.ne', hs_ne]
    ring
  rw [hfactor]
  have hcoeff : 16 * R ^ 2 + 32 * R + 16 * Real.sqrt (Real.pi / 2) * Real.sqrt n * R + 36 ≤
      16 * R ^ 2 + 32 * R + 21 * Real.sqrt n * R + 36 := by
    linarith
  calc
    (16 * R ^ 2 + 32 * R + 16 * Real.sqrt (Real.pi / 2) * Real.sqrt n * R + 36) * B
      ≤ (16 * R ^ 2 + 32 * R + 21 * Real.sqrt n * R + 36) * B :=
        mul_le_mul_of_nonneg_right hcoeff hbase_nonneg
    _ = (16 * R ^ 2 + 32 * R + 21 * Real.sqrt n * R + 36) *
          (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ := by dsimp [B]; ring

/-! ### Valid Parameter Locus, Fourier Inversion Regularity, and Affine-Free Representer -/

/-- Valid random-feature parameter configurations $(w_i, b_i)_{i=1}^m$ satisfying
$w_i \in \mathbb{S}^{n-1}$ and $|b_i| \le R$ for every coordinate $i \in \mathrm{Fin}\,m$. -/
def validRFParamSet (n m : ℕ) (R : ℝ) : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) :=
  {wb | (∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
    (∀ i, |(wb i).2| ≤ R)}

lemma validRFParamSet_def (n m : ℕ) (R : ℝ) :
    validRFParamSet n m R =
      {wb | (∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
        (∀ i, |(wb i).2| ≤ R)} := by
  unfold validRFParamSet; rfl

/-- `validRFParamSet n m R` is measurable. -/
lemma measurableSet_validRFParamSet (n m : ℕ) (R : ℝ) :
    MeasurableSet (validRFParamSet n m R) := by
  have heq : validRFParamSet n m R =
      (⋂ i : Fin m, (fun wb : Fin m → EuclideanSpace ℝ (Fin n) × ℝ ↦ (wb i).1) ⁻¹'
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∩
      (⋂ i : Fin m, (fun wb : Fin m → EuclideanSpace ℝ (Fin n) × ℝ ↦ |(wb i).2|) ⁻¹'
        Iic R) := by
    ext wb
    simp [validRFParamSet_def]
  rw [heq]
  exact (MeasurableSet.iInter fun i ↦
    (measurable_fst.comp (measurable_pi_apply i)) Metric.isClosed_sphere.measurableSet).inter
    (MeasurableSet.iInter fun i ↦
      ((continuous_abs.measurable.comp (measurable_snd.comp (measurable_pi_apply i)))
        measurableSet_Iic))

/-- The complement of `validRFParamSet n m R` has `rfParamMeasure n m R`-measure zero. -/
lemma rfParamMeasure_validRFParamSet_compl {n m : ℕ} {R : ℝ} (hn : 1 ≤ n) (hR : 0 < R) :
    (rfParamMeasure n m R) (validRFParamSet n m R)ᶜ = 0 := by
  have hset : (validRFParamSet n m R)ᶜ =
      {wb | ¬ ((∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
        (∀ i, |(wb i).2| ≤ R))} := by
    ext wb
    simp [validRFParamSet_def]
  rw [hset, ← ae_iff]
  exact ae_mem_sphere_Icc_rfParamMeasure hn hR

/-- `validRFParamSet n m R` has probability $1$ under `rfParamMeasure n m R`. -/
lemma rfParamMeasure_real_validRFParamSet {n m : ℕ} {R : ℝ} (hn : 1 ≤ n) (hR : 0 < R) :
    (rfParamMeasure n m R).real (validRFParamSet n m R) = 1 := by
  have := isProbabilityMeasure_rfParamMeasure (m := m) hn hR
  have hcompl := MeasureTheory.probReal_compl_eq_one_sub (μ := rfParamMeasure n m R)
    (measurableSet_validRFParamSet n m R)
  rw [Measure.real, rfParamMeasure_validRFParamSet_compl hn hR, ENNReal.toReal_zero] at hcompl
  linarith

private lemma measurable_signReal : Measurable signReal := by
  have h_eq : signReal = fun t : ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) t +
        (Iio (0 : ℝ)).indicator (fun _ ↦ (-1 : ℝ)) t := by
    ext t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hnot : ¬ (0 < t) := not_lt.mpr ht.le
      simp [hnot, ht]
    · simp
    · have hnot : ¬ (t < 0) := not_lt.mpr ht.le
      simp [hnot, ht]
  rw [h_eq]
  exact (measurable_const.indicator measurableSet_Ioi).add
    (measurable_const.indicator measurableSet_Iio)

private lemma norm_cexp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  let φ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hderiv : ∀ t : ℝ, HasDerivAt φ (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact h1.cexp
  have hlip : LipschitzWith 1 φ := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
    rw [(hderiv t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_mul,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  simpa [φ, Complex.dist_eq, Real.dist_eq] using hlip.dist_le_mul a b

/-- Regularity and almost-everywhere inversion identity for the real part of the inverse Fourier
transform of `g ∈ L¹(ℝⁿ)` satisfying `‖g‖_{F^{n+3}} ≤ ρ`. -/
theorem fourierInv_fourier_ofReal_spec {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ) :
    let g_inv : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ (𝓕⁻ (𝓕 (fun y ↦ (g y : ℂ))) x).re
    let B : ℝ := (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ
    (∀ x, |g_inv x| ≤ B) ∧
      (∀ x y, |g_inv x - g_inv y| ≤ B * dist x y) ∧
      Continuous g_inv ∧
      ∀ᵐ x ∂volume, g x = g_inv x := by
  let gC : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ (g y : ℂ)
  let g_inv : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (𝓕⁻ (𝓕 gC) x).re
  let B : ℝ := (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ
  have hgC_int : Integrable gC volume := hg_int.ofReal
  have hcont_fourier : Continuous (𝓕 gC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hgC_int
  have h0_int := integrable_norm_fourier_mul_pow (i := 0) hn (by omega) hρ hg_int hg_smooth
  simp only [pow_zero, mul_one] at h0_int
  have hFgC_int : Integrable (𝓕 gC) volume :=
    h0_int.mono' hcont_fourier.aestronglyMeasurable (ae_of_all _ fun _ ↦ le_rfl)
  have hmom0 := integral_norm_fourier_mul_pow_le (i := 0) hn (by omega) hρ hg_int hg_smooth
  have hmom1 := integral_norm_fourier_mul_pow_le (i := 1) hn (by omega) hρ hg_int hg_smooth
  have hint1 := integrable_norm_fourier_mul_pow (i := 1) hn (by omega) hρ hg_int hg_smooth
  simp only [pow_zero, mul_one] at hmom0
  simp only [pow_one] at hmom1 hint1
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x ω ↦ Real.fourierChar (inner ℝ ω x) • 𝓕 gC ω
  have hφ_int : ∀ x, Integrable (φ x) volume := fun x ↦ by
    have hchar : Continuous
        (fun ω : EuclideanSpace ℝ (Fin n) ↦ (Real.fourierChar (inner ℝ ω x) : ℂ)) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
    exact hFgC_int.norm.mono'
      (hchar.stronglyMeasurable.aestronglyMeasurable.smul hFgC_int.aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ by simp [φ, Circle.smul_def])
  have hbd : ∀ x, |g_inv x| ≤ B := fun x ↦ by
    have hre : |g_inv x| ≤ ‖𝓕⁻ (𝓕 gC) x‖ := Complex.abs_re_le_norm _
    rw [Real.fourierInv_eq] at hre
    refine hre.trans ((norm_integral_le_integral_norm _).trans ?_)
    have hnorm : (fun ω ↦ ‖Real.fourierChar (inner ℝ ω x) • 𝓕 gC ω‖) =
        fun ω ↦ ‖𝓕 gC ω‖ := funext fun ω ↦ by
      simp [Circle.smul_def]
    rw [hnorm]
    exact hmom0
  have hlip : ∀ x y, |g_inv x - g_inv y| ≤ B * dist x y := fun x y ↦ by
    have hre : |g_inv x - g_inv y| ≤ ‖𝓕⁻ (𝓕 gC) x - 𝓕⁻ (𝓕 gC) y‖ := by
      simpa [g_inv, ← Complex.sub_re] using Complex.abs_re_le_norm (𝓕⁻ (𝓕 gC) x - 𝓕⁻ (𝓕 gC) y)
    rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_sub (hφ_int x) (hφ_int y)] at hre
    refine hre.trans ((norm_integral_le_integral_norm _).trans ?_)
    have hpt : ∀ ω, ‖φ x ω - φ y ω‖ ≤ (‖𝓕 gC ω‖ * (2 * Real.pi * ‖ω‖)) * dist x y := fun ω ↦ by
      have hsub : φ x ω - φ y ω =
          ((Real.fourierChar (inner ℝ ω x) : ℂ) -
            (Real.fourierChar (inner ℝ ω y) : ℂ)) • 𝓕 gC ω := by
        dsimp [φ]; simp only [Circle.smul_def, smul_eq_mul, ← sub_mul]
      rw [hsub, norm_smul, Real.fourierChar_apply, Real.fourierChar_apply]
      have hchar : ‖Complex.exp ((2 * Real.pi * inner ℝ ω x : ℝ) * Complex.I) -
            Complex.exp ((2 * Real.pi * inner ℝ ω y : ℝ) * Complex.I)‖ ≤
          (2 * Real.pi * ‖ω‖) * dist x y := by
        refine (norm_cexp_ofReal_mul_I_sub_le _ _).trans ?_
        rw [show 2 * Real.pi * inner ℝ ω x - 2 * Real.pi * inner ℝ ω y =
            2 * Real.pi * inner ℝ ω (x - y) by rw [inner_sub_right]; ring,
          abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have hin := abs_real_inner_le_norm ω (x - y)
        rw [← dist_eq_norm] at hin
        calc
          2 * Real.pi * |inner ℝ ω (x - y)|
            ≤ 2 * Real.pi * (‖ω‖ * dist x y) :=
              mul_le_mul_of_nonneg_left hin (by positivity)
          _ = (2 * Real.pi * ‖ω‖) * dist x y := by ring
      calc
        ‖Complex.exp (↑(2 * Real.pi * inner ℝ ω x) * Complex.I) -
              Complex.exp (↑(2 * Real.pi * inner ℝ ω y) * Complex.I)‖ * ‖𝓕 gC ω‖
          ≤ ((2 * Real.pi * ‖ω‖) * dist x y) * ‖𝓕 gC ω‖ :=
            mul_le_mul_of_nonneg_right hchar (norm_nonneg _)
        _ = (‖𝓕 gC ω‖ * (2 * Real.pi * ‖ω‖)) * dist x y := by ring
    calc
      ∫ ω, ‖φ x ω - φ y ω‖ ≤ ∫ ω, (‖𝓕 gC ω‖ * (2 * Real.pi * ‖ω‖)) * dist x y :=
        integral_mono ((hφ_int x).sub (hφ_int y)).norm (hint1.mul_const (dist x y)) hpt
      _ = (∫ ω, ‖𝓕 gC ω‖ * (2 * Real.pi * ‖ω‖)) * dist x y := integral_mul_const _ _
      _ ≤ B * dist x y := mul_le_mul_of_nonneg_right hmom1 dist_nonneg
  have hB0 : 0 ≤ B := by
    have hs : 0 ≤ sphereArea n := (sphereArea_pos n).le
    dsimp [B]; positivity
  have hcont : Continuous g_inv :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal B) fun x y ↦ by
      rw [Real.dist_eq, Real.coe_toNNReal B hB0]
      exact hlip x y).continuous
  have hae : ∀ᵐ x ∂volume, g x = g_inv x := by
    filter_upwards [hgC_int.ae_eq_fourierInv_fourier hFgC_int] with x hx
    have hre := congrArg Complex.re hx
    simpa [gC, g_inv] using hre
  exact ⟨hbd, hlip, hcont, hae⟩

/-- Existence of a measurable, bounded affine-free ReLU density $\ell$ representing $g$ almost
everywhere on $\overline{B}_R(0)$ (`\label{lem:integralNoAffine}`). -/
theorem exists_noAffine_rep {n : ℕ} (hn : 1 ≤ n) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ) :
    ∃ ℓ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      Measurable (Function.uncurry ℓ) ∧
      (∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ b ∈ Icc (-R) R,
        |ℓ w b| ≤
          (1 + 2 * (1 + R) / R ^ 2 + R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) *
            (2 / (2 * Real.pi) ^ n) * ρ) ∧
      ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
        (∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (∫ b in Icc (-R) R, ℓ w b * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1]) = g x := by
  obtain ⟨ξ, v, r, hξ_meas, hξ_bd, hv_bd, hr_bd, hrep⟩ :=
    exists_integral_rep_with_affine hn hR hρ hg_int hg_smooth
  let ℓ := noAffineFeatureDensity R ξ v r
  have hℓ_meas : Measurable (Function.uncurry ℓ) := by
    have hfun : Function.uncurry ℓ = fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Function.uncurry ξ p + (2 / sphereArea n) * ((r / R ^ 2) * signReal p.2) +
          R⁻¹ * ((‖v‖ / sphereHalfArea n) * signReal (inner ℝ v p.1)) := by
      ext p
      dsimp [ℓ]
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, noAffineFeatureDensity_def,
        constFeatureDensity_def, optConstSign_def, linearFeatureDensity_def, optLinearSign_def]
    rw [hfun]
    exact (hξ_meas.add (measurable_const.mul (measurable_const.mul
      (measurable_signReal.comp measurable_snd)))).add
      (measurable_const.mul (measurable_const.mul
        (measurable_signReal.comp (continuous_const.inner continuous_fst).measurable)))
  have hℓ_bd : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ b ∈ Icc (-R) R,
      |ℓ w b| ≤
        (1 + 2 * (1 + R) / R ^ 2 + R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) *
          (2 / (2 * Real.pi) ^ n) * ρ := fun w hw b hb ↦
    abs_noAffineFeatureDensity_le hn hR (hξ_bd w hw b hb) hv_bd hr_bd
  have hrelu_bd : ∀ {w x : EuclideanSpace ℝ (Fin n)} {b : ℝ},
      w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R →
      b ∈ Icc (-R) R →
      |Real.relu (inner ℝ w x + b)| ≤ 2 * R := by
    intro w x b hw hx hb
    rw [abs_of_nonneg (Real.relu_nonneg _)]
    refine (Real.relu_le_abs _).trans ((abs_add_le _ _).trans ?_)
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    have hin : |inner ℝ w x| ≤ R :=
      (abs_real_inner_le_norm w x).trans (by rw [hw1, one_mul]; exact hxR)
    linarith [abs_le.mpr hb]
  let Cξ : ℝ := (2 / (2 * Real.pi) ^ n) * ρ
  have hCξ0 : 0 ≤ Cξ := by dsimp [Cξ]; positivity
  have hξ_int : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        IntegrableOn (fun b ↦ ξ w b * Real.relu (inner ℝ w x + b)) (Icc (-R) R) volume := by
    intro x hx w hw
    have hmeas_b : Measurable (fun b : ℝ ↦ ξ w b * Real.relu (inner ℝ w x + b)) :=
      (hξ_meas.comp (measurable_const.prodMk measurable_id)).mul
        (Real.lipschitzWith_relu.continuous.measurable.comp (measurable_const.add measurable_id))
    refine Integrable.mono' (integrableOn_const (C := Cξ * (2 * R)) (hs := measure_Icc_lt_top.ne))
      hmeas_b.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hξ_bd w hw b hb) (hrelu_bd hw hx hb) (abs_nonneg _) hCξ0
  have hξ_sph : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      IntegrableOn (fun w ↦ ∫ b in Icc (-R) R, ξ w b * Real.relu (inner ℝ w x + b))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) μHE[n - 1] := by
    intro x hx
    rw [← integrable_uniformSphereMeasure_iff]
    have := isProbabilityMeasure_uniformSphereMeasure hn
    let H : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun p ↦ ξ p.1 p.2 * Real.relu (inner ℝ p.1 x + p.2)
    have hH_meas : StronglyMeasurable H :=
      (hξ_meas.mul (Real.lipschitzWith_relu.continuous.measurable.comp
        ((continuous_fst.inner continuous_const).add
          continuous_snd).measurable)).stronglyMeasurable
    have hmeas_w : StronglyMeasurable
        (fun w ↦ ∫ b in Icc (-R) R, ξ w b * Real.relu (inner ℝ w x + b)) :=
      hH_meas.integral_prod_right' (ν := volume.restrict (Icc (-R) R))
    refine Integrable.of_bound hmeas_w.aestronglyMeasurable (2 * R * (Cξ * (2 * R))) ?_
    filter_upwards [ae_mem_sphere_uniformSphereMeasure n] with w hw
    rw [Real.norm_eq_abs]
    have hb_bd : ∀ b ∈ Icc (-R) R, ‖ξ w b * Real.relu (inner ℝ w x + b)‖ ≤ Cξ * (2 * R) := by
      intro b hb
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hξ_bd w hw b hb) (hrelu_bd hw hx hb) (abs_nonneg _) hCξ0
    have hle := setIntegral_mono_on (hξ_int x hx w hw).norm
      (integrableOn_const (C := Cξ * (2 * R)) (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc hb_bd
    rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_neg_eq_add,
      show R + R = 2 * R by ring, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * R),
      smul_eq_mul] at hle
    exact ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans hle
  exact ⟨ℓ, hℓ_meas, hℓ_bd, integral_sphere_noAffineFeatureDensity_eq hn hR hξ_int hξ_sph hrep⟩

/-- Any subset $S \subseteq \overline{B}_R(0)$ with full Lebesgue measure in $\overline{B}_R(0)$
is nonempty and dense in $\overline{B}_R(0)$. -/
lemma closedBall_subset_closure_of_volume_sdiff_eq_zero {n : ℕ} {R : ℝ} (hR : 0 < R)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hnull : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ S) = 0) :
    S.Nonempty ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆ closure S := by
  have hcl : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆ closure S := by
    intro x hx
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin n)) hR.ne'] at hx
    rw [Metric.mem_closure_iff] at hx ⊢
    intro ε hε
    obtain ⟨y, hy_ball, hy_dist⟩ := hx ε hε
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      Metric.ball x ε ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
    have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hyU : y ∈ U := ⟨by simpa [Metric.mem_ball, dist_comm] using hy_dist, hy_ball⟩
    have hU_pos : 0 < volume U := IsOpen.measure_pos volume hU_open ⟨y, hyU⟩
    by_contra hnone
    push Not at hnone
    have hsub : U ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ S := fun z hz ↦
      ⟨Metric.ball_subset_closedBall hz.2, fun hzS ↦
        not_lt_of_ge (hnone z hzS) (by simpa [Metric.mem_ball, dist_comm] using hz.1)⟩
    exact hU_pos.ne' (measure_mono_null hsub hnull)
  have hS_ne : S.Nonempty := by
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure S :=
      hcl (Metric.mem_closedBall_self hR.le)
    obtain ⟨z, hzS, _⟩ := Metric.mem_closure_iff.mp h0 1 zero_lt_one
    exact ⟨z, hzS⟩
  exact ⟨hS_ne, hcl⟩

/-- Conversion between a bounded real supremum over a nonempty index type and the `.toReal` of the
corresponding `EReal` supremum. -/
lemma iSup_eq_toReal_iSup_ereal {α : Type*} [Nonempty α] {g : α → ℝ}
    (hbdd : BddAbove (Set.range g)) :
    (⨆ a, g a) = (⨆ a, ((g a : EReal))).toReal := by
  let M : ℝ := ⨆ a, g a
  have hle_M : (⨆ a, ((g a : EReal))) ≤ (M : EReal) :=
    iSup_le fun a ↦ EReal.coe_le_coe_iff.mpr (le_ciSup hbdd a)
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hge_a₀ : ((g a₀ : EReal)) ≤ (⨆ a, ((g a : EReal))) :=
    le_iSup (fun a ↦ ((g a : EReal))) a₀
  have hne_bot : (⨆ a, ((g a : EReal))) ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hge_a₀
    exact (EReal.bot_lt_coe (g a₀)).not_ge hge_a₀
  have hne_top : (⨆ a, ((g a : EReal))) ≠ ⊤ := fun htop ↦ by
    rw [htop] at hle_M
    exact (EReal.coe_lt_top M).not_ge hle_M
  refine le_antisymm (ciSup_le fun a ↦ ?_)
    (by simpa [M] using EReal.toReal_le_toReal hle_M hne_bot (EReal.coe_ne_top M))
  have h1 : ((g a : EReal)) ≤ (⨆ b, ((g b : EReal))) := le_iSup (fun b ↦ ((g b : EReal))) a
  rw [← EReal.coe_toReal hne_top hne_bot] at h1
  exact EReal.coe_le_coe_iff.mp h1

end

end Papers.arxiv_2510_05386
