module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Paddeu, Alessandro Socionovo,
   "Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain",
   arXiv:2505.11284v1, https://arxiv.org/abs/2505.11284v1, DOI: https://doi.org/10.1137/25m1793997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11284.CotangentBridge

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Sub-Riemannian Distance Properties, Geodesic–Minimizer Equivalence, and Remark 2.3

General metric and geodesic properties of rank-`2` cylinder sub-Riemannian manifolds
`(M, 𝒟, g)` (`main.tex:233–240`) and the Martinet surface characterization of **Remark 2.3**
(`\label{rem:our_martinet_surface}`, `main.tex:296–308`), proved entirely under standard Lean
axioms:

1. **Uniform coercivity, speed integrability, and affine reparametrization**:
   `Papers.«arxiv-2505.11284».exists_uniform_coercivity_on_compact`,
   `Papers.«arxiv-2505.11284».intervalIntegrable_horizSpeed`,
   `Papers.«arxiv-2505.11284».isHorizontalACCurveOn_comp_affine`,
   `Papers.«arxiv-2505.11284».subRiemannianLengthOn_comp_affine`,
   `Papers.«arxiv-2505.11284».subRiemannianEDist_le_length_on`.
2. **Sub-Riemannian distance axioms & geodesic–minimizer equivalence (`main.tex:233–240`)**:
   `Papers.«arxiv-2505.11284».subRiemannianEDist_triangle`,
   `Papers.«arxiv-2505.11284».subRiemannianEDist_eq_zero_iff`,
   `Papers.«arxiv-2505.11284».IsSubRiemannianGeodesicOn.subRiemannianLengthOn_eq`,
   `Papers.«arxiv-2505.11284».IsSubRiemannianGeodesicOn.ae_horizSpeed_eq_one`,
   `Papers.«arxiv-2505.11284».IsSubRiemannianGeodesicOn.isLengthMinimizerOn`,
   `Papers.«arxiv-2505.11284».isSubRiemannianGeodesicOn_of_isLengthMinimizerOn_unitSpeed`.
3. **Remark 2.3 (`\label{rem:our_martinet_surface}`, `main.tex:296–308`)**:
   `Papers.«arxiv-2505.11284».volumeThreeForm`,
   `Papers.«arxiv-2505.11284».martinetThreeForm_annihilatorOneForm_apply`,
   `Papers.«arxiv-2505.11284».martinetThreeForm_annihilatorOneForm_eq`,
   `Papers.«arxiv-2505.11284».mem_martinetSurface_annihilatorOneForm_iff`,
   `Papers.«arxiv-2505.11284».martinetThreeForm_eq_sq_smul_of_isAnnihilatingOneForm`,
   `Papers.«arxiv-2505.11284».mem_martinetSurface_iff_partialX1_eq_zero`,
   `Papers.«arxiv-2505.11284».isAbnormalCurveOn_iff_partialX1_eq_zero`.

## Source correspondence

- `main.tex` Section 2:
  - Distance & geodesic–minimizer equivalence (`\label{eq:def_distance}`, `main.tex:233–240`):
    `Papers.«arxiv-2505.11284».subRiemannianEDist_le_length_on`,
    `Papers.«arxiv-2505.11284».subRiemannianEDist_triangle`,
    `Papers.«arxiv-2505.11284».subRiemannianEDist_eq_zero_iff`,
    `Papers.«arxiv-2505.11284».IsSubRiemannianGeodesicOn.isLengthMinimizerOn`,
    `Papers.«arxiv-2505.11284».isSubRiemannianGeodesicOn_of_isLengthMinimizerOn_unitSpeed`.
  - Remark 2.3 (`\label{rem:our_martinet_surface}`, `main.tex:296–308`):
    `Papers.«arxiv-2505.11284».martinetThreeForm_annihilatorOneForm_eq`,
    `Papers.«arxiv-2505.11284».mem_martinetSurface_annihilatorOneForm_iff`,
    `Papers.«arxiv-2505.11284».mem_martinetSurface_iff_partialX1_eq_zero`,
    `Papers.«arxiv-2505.11284».isAbnormalCurveOn_iff_partialX1_eq_zero`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2505_11284

/-! ### Section 1: Uniform Coercivity, Speed Integrability, and Affine Reparametrization -/

section DistanceAndGeodesics

private def projX1CLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def projX2CLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def projX3CLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def baseProjCLM : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := projX1CLM.prod projX2CLM

private lemma baseProjCLM_eq_baseProj (v : ℝ × ℝ × ℝ) : baseProjCLM v = baseProj v := by
  simp [baseProjCLM, projX1CLM, projX2CLM]

private lemma bilin_expand (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (u v : ℝ × ℝ) :
    B u v = u.1 * v.1 * B (1, 0) (1, 0) + u.1 * v.2 * B (1, 0) (0, 1) +
      u.2 * v.1 * B (0, 1) (1, 0) + u.2 * v.2 * B (0, 1) (0, 1) := by
  have hu : u = u.1 • ((1, 0) : ℝ × ℝ) + u.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring

private lemma continuousOn_metric_entry {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (u v : ℝ × ℝ) : ContinuousOn (fun x ↦ g x u v) (cylinderOpens Ω) :=
  ((hg.contDiffOn.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn

private lemma continuousOn_metric_quad {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {K : Set (ℝ × ℝ × ℝ)} (hKU : K ⊆ (cylinderOpens Ω : Set (ℝ × ℝ × ℝ))) :
    ContinuousOn (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ g p.1 p.2 p.2)
      (K ×ˢ Metric.sphere (0 : ℝ × ℝ) 1) := by
  let S := K ×ˢ Metric.sphere (0 : ℝ × ℝ) 1
  have he : ∀ a b : ℝ × ℝ, ContinuousOn (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ g p.1 a b) S :=
    fun a b ↦ ((continuousOn_metric_entry hg a b).mono hKU).comp continuousOn_fst fun _ h ↦ h.1
  have hu1 : ContinuousOn (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.1) S :=
    continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _)
  have hu2 : ContinuousOn (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2) S :=
    continuousOn_snd.comp continuousOn_snd (mapsTo_univ _ _)
  refine ((((hu1.mul hu1).mul (he (1, 0) (1, 0))).add ((hu1.mul hu2).mul (he (1, 0) (0, 1)))).add
    (((hu2.mul hu1).mul (he (0, 1) (1, 0))).add ((hu2.mul hu2).mul (he (0, 1) (0, 1))))).congr
    fun p _ ↦ by simp only [Pi.add_apply, Pi.mul_apply]; linarith [bilin_expand (g p.1) p.2 p.2]

private lemma ae_differentiableAt_triple {η : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval η a b) :
    ∀ᵐ t, t ∈ uIcc a b → DifferentiableAt ℝ η t := by
  have h1 := projX1CLM.lipschitzWith.comp_absolutelyContinuousOnInterval h
  have h2 := projX2CLM.lipschitzWith.comp_absolutelyContinuousOnInterval h
  have h3 := projX3CLM.lipschitzWith.comp_absolutelyContinuousOnInterval h
  filter_upwards [h1.ae_differentiableAt, h2.ae_differentiableAt, h3.ae_differentiableAt] with
    t d1 d2 d3 ht using (d1 ht).prodMk ((d2 ht).prodMk (d3 ht))

private lemma intervalIntegrable_deriv_triple {η : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval η a b) : IntervalIntegrable (deriv η) volume a b := by
  have i1 := (projX1CLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    h).intervalIntegrable_deriv
  have i2 := (projX2CLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    h).intervalIntegrable_deriv
  have i3 := (projX3CLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    h).intervalIntegrable_deriv
  have hp : IntervalIntegrable (fun t ↦ (deriv (fun r ↦ (η r).1) t,
      deriv (fun r ↦ (η r).2.1) t, deriv (fun r ↦ (η r).2.2) t)) volume a b :=
    ⟨i1.1.prodMk (i2.1.prodMk i3.1), i1.2.prodMk (i2.2.prodMk i3.2)⟩
  refine hp.congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_differentiableAt_triple h] with t ht hmem
  have hd := (ht (uIoc_subset_uIcc hmem)).hasDerivAt
  exact Prod.ext (projX1CLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
    (Prod.ext (projX2CLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
      (projX3CLM.hasFDerivAt.comp_hasDerivAt t hd).deriv)

private lemma integral_deriv_eq_sub_triple {η : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval η a b) : ∫ t in a..b, deriv η t = η b - η a := by
  have hint := intervalIntegrable_deriv_triple h
  have hL : ∀ (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ), L (∫ t in a..b, deriv η t) = L (η b - η a) := fun L ↦ by
    rw [← L.intervalIntegral_comp_comm hint, map_sub, intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_differentiableAt_triple h] with t ht hmem
      exact (L.hasFDerivAt.comp_hasDerivAt t (ht (uIoc_subset_uIcc hmem)).hasDerivAt).deriv.symm)]
    exact (L.lipschitzWith.comp_absolutelyContinuousOnInterval h).integral_deriv_eq_sub
  exact Prod.ext (hL projX1CLM) (Prod.ext (hL projX2CLM) (hL projX3CLM))

private lemma one_zero_mem_sphere : ((1 : ℝ), (0 : ℝ)) ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, Prod.norm_def]; norm_num

private lemma unit_mem_sphere {u : ℝ × ℝ} (hu : u ≠ 0) :
    ‖u‖⁻¹ • u ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hnu), inv_mul_cancel₀ hnu.ne']

private lemma quad_rescale (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) {u : ℝ × ℝ} (hu : u ≠ 0) :
    ‖u‖ ^ 2 * B (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) = B u u := by
  simp only [map_smul, smul_apply, smul_eq_mul]; field_simp [norm_ne_zero_iff.mpr hu]

/-- A smooth horizontal metric `g` on `cylinderOpens Ω` is uniformly coercive on every compact
subset `K ⊆ cylinderOpens Ω`. -/
theorem exists_uniform_coercivity_on_compact {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ (cylinderOpens Ω : Set (ℝ × ℝ × ℝ))) :
    ∃ c > 0, ∀ x ∈ K, ∀ u : ℝ × ℝ, c * ‖u‖ ^ 2 ≤ g x u u := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ hx.elim⟩
  obtain ⟨⟨x₀, u₀⟩, hx₀u₀, hmin⟩ := (hK.prod (isCompact_sphere (0 : ℝ × ℝ) 1)).exists_isMinOn
    (hKne.prod ⟨(1, 0), one_zero_mem_sphere⟩) (continuousOn_metric_quad hg hKU)
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have h1 := hx₀u₀.2
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at h1; norm_num at h1
  refine ⟨g x₀ u₀ u₀, hg.pos (hKU hx₀u₀.1) hu₀_ne, fun x hx u ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have h1 : g x₀ u₀ u₀ ≤ g x (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) :=
      hmin (show (x, ‖u‖⁻¹ • u) ∈ K ×ˢ Metric.sphere (0 : ℝ × ℝ) 1 from ⟨hx, unit_mem_sphere hu⟩)
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖u‖), quad_rescale (g x) hu]

/-- For a smooth horizontal metric `g` and an absolutely continuous curve `η` in `cylinderOpens Ω`
on `[t₁, t₂]` (`t₁ ≤ t₂`), `horizSpeed g η` is interval-integrable on `t₁..t₂`. -/
theorem intervalIntegrable_horizSpeed {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (hmem : ∀ t ∈ Icc t₁ t₂, η t ∈ cylinderOpens Ω)
    (hac : AbsolutelyContinuousOnInterval η t₁ t₂) :
    IntervalIntegrable (horizSpeed g η) volume t₁ t₂ := by
  have hcont_η : ContinuousOn η (Icc t₁ t₂) := by simpa [uIcc_of_le hle] using hac.continuousOn
  have hKU : η '' Icc t₁ t₂ ⊆ (cylinderOpens Ω : Set (ℝ × ℝ × ℝ)) := by
    rintro _ ⟨t, ht, rfl⟩; exact hmem t ht
  obtain ⟨⟨x₀, u₀⟩, hx₀u₀, hmax⟩ := ((isCompact_Icc.image_of_continuousOn hcont_η).prod
      (isCompact_sphere (0 : ℝ × ℝ) 1)).exists_isMaxOn
    (((nonempty_Icc.mpr hle).image η).prod ⟨(1, 0), one_zero_mem_sphere⟩)
    (continuousOn_metric_quad hg hKU)
  set C : ℝ := g x₀ u₀ u₀
  have hC_nn : 0 ≤ C := hg.nonneg (hKU hx₀u₀.1) u₀
  have hC : ∀ t ∈ Icc t₁ t₂, ∀ u : ℝ × ℝ, g (η t) u u ≤ C * ‖u‖ ^ 2 := fun t ht u ↦ by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have h1 : g (η t) (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) ≤ C := hmax
        (show (η t, ‖u‖⁻¹ • u) ∈ (η '' Icc t₁ t₂) ×ˢ Metric.sphere (0 : ℝ × ℝ) 1 from
          ⟨⟨t, ht, rfl⟩, unit_mem_sphere hu⟩)
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖u‖), quad_rescale (g (η t)) hu]
  have hderiv_int := intervalIntegrable_deriv_triple hac
  have hdi_meas : AEStronglyMeasurable (deriv η) (volume.restrict (uIoc t₁ t₂)) := by
    rw [uIoc_of_le hle]; exact hderiv_int.aestronglyMeasurable
  have hme : ∀ a b : ℝ × ℝ,
      AEStronglyMeasurable (fun t ↦ g (η t) a b) (volume.restrict (uIoc t₁ t₂)) := fun a b ↦
    ((((continuousOn_metric_entry hg a b).mono hKU).comp hcont_η
      (mapsTo_image η _)).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono (by rw [uIoc_of_le hle]; exact Ioc_subset_Icc_self) le_rfl)
  have hm1 := projX1CLM.continuous.comp_aestronglyMeasurable hdi_meas
  have hm2 := projX2CLM.continuous.comp_aestronglyMeasurable hdi_meas
  have hquad_meas : AEStronglyMeasurable (fun t ↦ horizMetricEval g (η t) (deriv η t) (deriv η t))
      (volume.restrict (uIoc t₁ t₂)) :=
    (((((hm1.mul hm1).mul (hme (1, 0) (1, 0))).add ((hm1.mul hm2).mul (hme (1, 0) (0, 1)))).add
      ((hm2.mul hm1).mul (hme (0, 1) (1, 0)))).add ((hm2.mul hm2).mul (hme (0, 1) (0, 1)))).congr
    (Eventually.of_forall fun t ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, horizMetricEval_apply, projX1CLM, projX2CLM,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      exact (bilin_expand (g (η t)) ((deriv η t).1, (deriv η t).2.1)
        ((deriv η t).1, (deriv η t).2.1)).symm)
  have hmeas : AEStronglyMeasurable (horizSpeed g η) (volume.restrict (uIoc t₁ t₂)) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hquad_meas).congr
      (Eventually.of_forall fun t ↦ (horizSpeed_apply g η t).symm)
  refine (hderiv_int.norm.const_mul (Real.sqrt C)).mono_fun hmeas ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun t ht ↦ ?_
  have htIcc : t ∈ Icc t₁ t₂ := by rw [uIoc_of_le hle] at ht; exact Ioc_subset_Icc_self ht
  rw [Real.norm_of_nonneg (horizSpeed_nonneg g η t), horizSpeed_apply, horizMetricEval_apply,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  have hu_le : ‖baseProj (deriv η t)‖ ≤ ‖deriv η t‖ := by
    simp only [baseProj_apply, Prod.norm_def]
    exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hsq : g (η t) (baseProj (deriv η t)) (baseProj (deriv η t)) ≤
      (Real.sqrt C * ‖deriv η t‖) ^ 2 :=
    (hC t htIcc _).trans ((mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (baseProj (deriv η t))]) hu_le) hC_nn).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hC_nn]))
  simpa only [baseProj_apply] using (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

private lemma deriv_comp_affine_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℝ → E) {m : ℝ} (hm : m ≠ 0) (k r : ℝ) :
    deriv (fun u ↦ η (m * u + k)) r = m • deriv η (m * r + k) := by
  by_cases hd : DifferentiableAt ℝ η (m * r + k)
  · exact (hd.hasDerivAt.scomp r
      (by simpa using ((hasDerivAt_id r).const_mul m).add_const k)).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun u ↦ η (m * u + k)) r := fun hcomp ↦ by
      apply hd
      have hinv : DifferentiableAt ℝ (fun s : ℝ ↦ m⁻¹ * (s - k)) (m * r + k) :=
        (differentiableAt_id.sub_const k).const_mul m⁻¹
      exact (DifferentiableAt.comp (m * r + k)
          (by convert hcomp using 1; field_simp [hm]; ring) hinv).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by
          simp only [Function.comp_apply]; congr 1; field_simp [hm]; ring)
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, smul_zero]

private lemma quasiMeasurePreserving_affine {m : ℝ} (hm : m ≠ 0) (k : ℝ) :
    QuasiMeasurePreserving (fun r : ℝ ↦ m * r + k) volume volume := by
  refine ⟨(by fun_prop : Measurable (fun r : ℝ ↦ m * r + k)).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) hs]
  have htr : volume ((· + k) ⁻¹' s) = 0 := by
    simpa [Measure.map_apply (measurable_add_const k) hs] using
      congrArg (fun μ : Measure ℝ ↦ μ s) (measurePreserving_add_right volume k).map_eq |>.trans h0
  rw [show (fun r : ℝ ↦ m * r + k) ⁻¹' s = (fun r : ℝ ↦ m • r) ⁻¹' ((· + k) ⁻¹' s) from rfl,
    Measure.addHaar_preimage_smul volume hm, htr, mul_zero]

/-- Positive affine reparametrization preserves `IsHorizontalACCurveOn`. -/
theorem isHorizontalACCurveOn_comp_affine {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ a b m k : ℝ} (hη : IsHorizontalACCurveOn Ω ψ η t₁ t₂)
    (hab : a ≤ b) (hm : 0 < m) (ha : m * a + k = t₁) (hb : m * b + k = t₂) :
    IsHorizontalACCurveOn Ω ψ (fun r ↦ η (m * r + k)) a b := by
  rcases isHorizontalACCurveOn_iff.mp hη with ⟨ht, hmem, hac, hhor⟩
  have hmaps : MapsTo (fun r : ℝ ↦ m * r + k) (uIcc a b) (uIcc t₁ t₂) := fun r hr ↦ by
    rw [uIcc_of_le hab] at hr; rw [uIcc_of_le ht]
    exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  refine isHorizontalACCurveOn_iff.mpr ⟨hab, fun r hr ↦ hmem (m * r + k)
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩, hac.comp_affine m k hmaps, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc] at hhor ⊢
  filter_upwards [(quasiMeasurePreserving_affine hm.ne' k).ae hhor] with r hr hrm
  rw [deriv_comp_affine_vec η hm.ne' k r]
  exact Submodule.smul_mem _ m (hr ⟨by nlinarith [hrm.1], by nlinarith [hrm.2]⟩)

/-- Positive affine reparametrization preserves `subRiemannianLengthOn`. -/
theorem subRiemannianLengthOn_comp_affine
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (η : ℝ → ℝ × ℝ × ℝ)
    {a b m k : ℝ} (hm : 0 < m) :
    subRiemannianLengthOn g (fun r ↦ η (m * r + k)) a b =
      subRiemannianLengthOn g η (m * a + k) (m * b + k) := by
  rw [subRiemannianLengthOn_apply, subRiemannianLengthOn_apply]
  have hspeed : ∀ r : ℝ,
      horizSpeed g (fun u ↦ η (m * u + k)) r = m * horizSpeed g η (m * r + k) := fun r ↦ by
    rw [horizSpeed_apply, horizSpeed_apply, horizMetricEval_apply, horizMetricEval_apply,
      deriv_comp_affine_vec η hm.ne' k r]
    have hsm : ((m • deriv η (m * r + k)).1, (m • deriv η (m * r + k)).2.1) =
        m • ((deriv η (m * r + k)).1, (deriv η (m * r + k)).2.1) := by ext <;> simp
    rw [hsm, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg m), Real.sqrt_mul_self hm.le]
  simp_rw [hspeed]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (fun s ↦ horizSpeed g η s) hm.ne' k]
  simp [smul_eq_mul, mul_inv_cancel_left₀ hm.ne']

/-- Every horizontal AC curve `η` on `[t₁, t₂]` bounds `subRiemannianEDist` above by its length. -/
theorem subRiemannianEDist_le_length_on {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ}
    (hη : IsHorizontalACCurveOn Ω ψ η t₁ t₂) :
    subRiemannianEDist Ω ψ g (η t₁) (η t₂) ≤
      ENNReal.ofReal (subRiemannianLengthOn g η t₁ t₂) := by
  rcases isHorizontalACCurveOn_iff.mp hη with ⟨hle, hmem, _, _⟩
  rcases hle.eq_or_lt with rfl | hlt
  · rw [subRiemannianEDist_self Ω ψ g (hmem t₁ ⟨le_rfl, le_rfl⟩)]; exact bot_le
  · have hm : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have hreparam := isHorizontalACCurveOn_comp_affine hη (a := 0) (b := 1) (m := t₂ - t₁)
      (k := t₁) zero_le_one hm (by ring) (by ring)
    have hlen : subRiemannianLengthOn g (fun r ↦ η ((t₂ - t₁) * r + t₁)) 0 1 =
        subRiemannianLengthOn g η t₁ t₂ := by
      simpa using subRiemannianLengthOn_comp_affine (g := g) η (a := 0) (b := 1) (k := t₁) hm
    rw [← hlen]; exact subRiemannianEDist_le_length (g := g) hreparam (by simp) (by simp)

private lemma ae_ne_real (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by rw [ae_iff]; simp

/-- Triangle inequality for the extended sub-Riemannian distance `subRiemannianEDist`. -/
theorem subRiemannianEDist_triangle {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (x y z : ℝ × ℝ × ℝ) :
    subRiemannianEDist Ω ψ g x z ≤
      subRiemannianEDist Ω ψ g x y + subRiemannianEDist Ω ψ g y z := by
  let S₁ := {η : ℝ → ℝ × ℝ × ℝ | IsHorizontalACCurveOn Ω ψ η 0 1 ∧ η 0 = x ∧ η 1 = y}
  let S₂ := {η : ℝ → ℝ × ℝ × ℝ | IsHorizontalACCurveOn Ω ψ η 0 1 ∧ η 0 = y ∧ η 1 = z}
  by_cases h1 : S₁.Nonempty
  · by_cases h2 : S₂.Nonempty
    · rw [subRiemannianEDist_eq_iInf Ω ψ g x y, subRiemannianEDist_eq_iInf Ω ψ g y z]
      have hpair : ∀ η₁ ∈ S₁, ∀ η₂ ∈ S₂, subRiemannianEDist Ω ψ g x z ≤
          ENNReal.ofReal (subRiemannianLengthOn g η₁ 0 1) +
            ENNReal.ofReal (subRiemannianLengthOn g η₂ 0 1) := by
        intro η₁ ⟨hη₁, h10, h11⟩ η₂ ⟨hη₂, h20, h21⟩
        let η : ℝ → ℝ × ℝ × ℝ := fun t ↦ if t ≤ (1 / 2 : ℝ) then η₁ (2 * t) else η₂ (2 * t - 1)
        rcases isHorizontalACCurveOn_iff.mp (isHorizontalACCurveOn_comp_affine hη₁ (a := 0)
          (b := 1 / 2) (m := 2) (k := 0) (by norm_num) (by norm_num) (by ring) (by ring)) with
          ⟨_, hLm, hLac, hLh⟩
        rcases isHorizontalACCurveOn_iff.mp (isHorizontalACCurveOn_comp_affine hη₂ (a := 1 / 2)
          (b := 1) (m := 2) (k := -1) (by norm_num) (by norm_num) (by ring) (by ring)) with
          ⟨_, hRm, hRac, hRh⟩
        have hEqL : EqOn η (fun r ↦ η₁ (2 * r + 0)) (uIcc (0 : ℝ) (1 / 2)) := fun r hr ↦ by
          rw [uIcc_of_le (by norm_num)] at hr; dsimp only [η]; rw [ite_eq_left hr.2, add_zero]
        have hEqR : EqOn η (fun r ↦ η₂ (2 * r + -1)) (uIcc (1 / 2 : ℝ) 1) := fun r hr ↦ by
          rw [uIcc_of_le (by norm_num)] at hr
          rcases hr.1.eq_or_lt with rfl | hgt
          · dsimp only [η]; rw [ite_eq_left le_rfl]; norm_num; rw [h11, h20]
          · dsimp only [η]; rw [ite_eq_right (not_le.mpr hgt), sub_eq_add_neg]
        have hac : AbsolutelyContinuousOnInterval η 0 1 :=
          (hLac.congr hEqL.symm).trans (hRac.congr hEqR.symm)
        have hmem : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ cylinderOpens Ω := fun t ht ↦ by
          by_cases hle : t ≤ (1 / 2 : ℝ)
          · rw [hEqL (by rw [uIcc_of_le (by norm_num)]; exact ⟨ht.1, hle⟩)]
            exact hLm t ⟨ht.1, hle⟩
          · have hge := (not_le.mp hle).le
            rw [hEqR (by rw [uIcc_of_le (by norm_num)]; exact ⟨hge, ht.2⟩)]
            exact hRm t ⟨hge, ht.2⟩
        have hderivL : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), deriv η t = deriv (fun r ↦ η₁ (2 * r + 0)) t :=
          fun t ht ↦ Filter.EventuallyEq.deriv_eq (by
            filter_upwards [Iio_mem_nhds ht.2] with r hr
            dsimp only [η]; rw [ite_eq_left hr.le, add_zero])
        have hderivR : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, deriv η t = deriv (fun r ↦ η₂ (2 * r + -1)) t :=
          fun t ht ↦ Filter.EventuallyEq.deriv_eq (by
            filter_upwards [Ioi_mem_nhds ht.1] with r hr
            dsimp only [η]; rw [ite_eq_right (not_le.mpr hr), sub_eq_add_neg])
        have hhor : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
            deriv η t ∈ TauCeti.frameDistribution (horizFrame ψ) (η t) := by
          rw [ae_restrict_iff' measurableSet_Icc] at hLh hRh ⊢
          filter_upwards [hLh, hRh, ae_ne_real 0, ae_ne_real (1 / 2), ae_ne_real 1] with
            t htL htR h0 hh h1' ht
          rcases lt_or_gt_of_ne hh with hlt | hgt
          · rw [hderivL t ⟨lt_of_le_of_ne ht.1 h0.symm, hlt⟩,
              hEqL (by rw [uIcc_of_le (by norm_num)]; exact ⟨ht.1, hlt.le⟩)]
            exact htL ⟨ht.1, hlt.le⟩
          · rw [hderivR t ⟨hgt, lt_of_le_of_ne ht.2 h1'⟩,
              hEqR (by rw [uIcc_of_le (by norm_num)]; exact ⟨hgt.le, ht.2⟩)]
            exact htR ⟨hgt.le, ht.2⟩
        have hint := intervalIntegrable_horizSpeed hg zero_le_one hmem hac
        have hintL := hint.mono_set (by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_right (by norm_num))
        have hintR := hint.mono_set (by
          rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_left (by norm_num))
        have hlenL : subRiemannianLengthOn g η 0 (1 / 2) = subRiemannianLengthOn g η₁ 0 1 := by
          have hcg : ∫ t in (0 : ℝ)..(1 / 2), horizSpeed g η t =
              ∫ t in (0 : ℝ)..(1 / 2), horizSpeed g (fun r ↦ η₁ (2 * r + 0)) t :=
            intervalIntegral.integral_congr_ae (by
              filter_upwards [ae_ne_real (1 / 2)] with t hne ht
              rw [uIoc_of_le (by norm_num)] at ht
              simp only [horizSpeed_apply, horizMetricEval_apply,
                hderivL t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩,
                hEqL (by rw [uIcc_of_le (by norm_num)]; exact ⟨ht.1.le, ht.2⟩)])
          rw [subRiemannianLengthOn_apply, hcg, ← subRiemannianLengthOn_apply,
            subRiemannianLengthOn_comp_affine (g := g) η₁ (by norm_num)]; norm_num
        have hlenR : subRiemannianLengthOn g η (1 / 2) 1 = subRiemannianLengthOn g η₂ 0 1 := by
          have hcg : ∫ t in (1 / 2 : ℝ)..1, horizSpeed g η t =
              ∫ t in (1 / 2 : ℝ)..1, horizSpeed g (fun r ↦ η₂ (2 * r + -1)) t :=
            intervalIntegral.integral_congr_ae (by
              filter_upwards [ae_ne_real 1] with t hne ht
              rw [uIoc_of_le (by norm_num)] at ht
              simp only [horizSpeed_apply, horizMetricEval_apply,
                hderivR t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩,
                hEqR (by rw [uIcc_of_le (by norm_num)]; exact ⟨ht.1.le, ht.2⟩)])
          rw [subRiemannianLengthOn_apply, hcg, ← subRiemannianLengthOn_apply,
            subRiemannianLengthOn_comp_affine (g := g) η₂ (by norm_num)]; norm_num
        have h0x : η 0 = x := by dsimp only [η]; rw [ite_eq_left (by norm_num)]; simp [h10]
        have h1z : η 1 = z := by
          dsimp only [η]; rw [ite_eq_right (by norm_num)]; norm_num; exact h21
        have hle := subRiemannianEDist_le_length (g := g)
          (isHorizontalACCurveOn_iff.mpr ⟨zero_le_one, hmem, hac, hhor⟩) h0x h1z
        rwa [subRiemannianLengthOn_apply,
          ← intervalIntegral.integral_add_adjacent_intervals hintL hintR,
          ← subRiemannianLengthOn_apply, ← subRiemannianLengthOn_apply, hlenL, hlenR,
          ENNReal.ofReal_add (subRiemannianLengthOn_nonneg zero_le_one)
            (subRiemannianLengthOn_nonneg zero_le_one)] at hle
      have : Nonempty S₁ := h1.to_subtype
      have : Nonempty S₂ := h2.to_subtype
      simp_rw [← iInf_subtype'']; rw [ENNReal.iInf_add]
      refine le_iInf fun η₁ ↦ ?_; rw [ENNReal.add_iInf]
      exact le_iInf fun η₂ ↦ hpair η₁.1 η₁.2 η₂.1 η₂.2
    · rw [subRiemannianEDist_apply Ω ψ g y z,
        show {η : ℝ → ℝ × ℝ × ℝ | IsHorizontalACCurveOn Ω ψ η 0 1 ∧ η 0 = y ∧ η 1 = z} = ∅ from
          Set.not_nonempty_iff_eq_empty.mp h2, Set.image_empty, sInf_empty, add_top]; exact le_top
  · rw [subRiemannianEDist_apply Ω ψ g x y,
      show {η : ℝ → ℝ × ℝ × ℝ | IsHorizontalACCurveOn Ω ψ η 0 1 ∧ η 0 = x ∧ η 1 = y} = ∅ from
        Set.not_nonempty_iff_eq_empty.mp h1, Set.image_empty, sInf_empty, top_add]; exact le_top

private lemma exit_length_lower_bound {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {x₀ : ℝ × ℝ × ℝ} {r c₀ Mψ : ℝ} (hr : 0 < r) (hc₀ : 0 < c₀)
    (hψ_bd : ∀ z ∈ Metric.closedBall x₀ r, |ψ z| ≤ Mψ)
    (hg_coerc : ∀ z ∈ Metric.closedBall x₀ r, ∀ u : ℝ × ℝ, c₀ * ‖u‖ ^ 2 ≤ g z u u)
    {w : ℝ → ℝ × ℝ × ℝ} (hw : IsHorizontalACCurveOn Ω ψ w 0 1) (hw0 : w 0 = x₀)
    {t_out : ℝ} (ht_out : t_out ∈ Icc (0 : ℝ) 1) (hout : r ≤ dist (w t_out) x₀) :
    r ≤ (max 1 Mψ / Real.sqrt c₀) * subRiemannianLengthOn g w 0 1 := by
  rcases isHorizontalACCurveOn_iff.mp hw with ⟨_, hw_mem, hw_ac, hw_hor⟩
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | r ≤ dist (w t) x₀}
  have hcont_w : ContinuousOn w (Icc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one] using hw_ac.continuousOn
  have hcont_dist : ContinuousOn (fun t ↦ dist (w t) x₀) (Icc (0 : ℝ) 1) :=
    continuous_dist.comp_continuousOn (hcont_w.prodMk continuousOn_const)
  have hS_closed : IsClosed S :=
    hcont_dist.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let T : ℝ := sInf S
  have hT : T ∈ S := hS_closed.csInf_mem ⟨t_out, ht_out, hout⟩ hS_bdd
  have hball : ∀ t ∈ Icc (0 : ℝ) T, w t ∈ Metric.closedBall x₀ r := fun t ht ↦ by
    rcases ht.2.eq_or_lt with hteq | hlt
    · rw [hteq]
      by_cases hT0 : T = 0
      · rw [hT0, hw0]; exact Metric.mem_closedBall_self hr.le
      · have hTpos : 0 < T := lt_of_le_of_ne hT.1.1 (Ne.symm hT0)
        have hlim : Tendsto (fun s ↦ dist (w s) x₀) (𝓝[Ico 0 T] T) (𝓝 (dist (w T) x₀)) :=
          (hcont_dist T hT.1).mono_left (nhdsWithin_mono T fun s hs ↦ ⟨hs.1, hs.2.le.trans hT.1.2⟩)
        have : (𝓝[Ico (0 : ℝ) T] T).NeBot := right_nhdsWithin_Ico_neBot hTpos
        exact Metric.mem_closedBall.mpr (le_of_tendsto hlim (eventually_nhdsWithin_of_forall
          fun s hs ↦ not_lt.mp fun hgt ↦ not_lt.mpr (csInf_le hS_bdd
            ⟨⟨hs.1, hs.2.le.trans hT.1.2⟩, hgt.le⟩) hs.2))
    · exact Metric.mem_closedBall.mpr (not_le.mp fun hge ↦ not_lt.mpr
        (csInf_le hS_bdd ⟨⟨ht.1, hlt.le.trans hT.1.2⟩, hge⟩) hlt).le
  have hAC_T := hw_ac.mono (by
    rw [uIcc_of_le hT.1.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hT.1.2)
  have hdist_le : r ≤ ∫ t in (0 : ℝ)..T, ‖deriv w t‖ :=
    hT.2.trans ((by rw [dist_eq_norm, ← hw0, integral_deriv_eq_sub_triple hAC_T] :
      dist (w T) x₀ = ‖∫ t in (0 : ℝ)..T, deriv w t‖).le.trans
      (intervalIntegral.norm_integral_le_integral_norm hT.1.1))
  let C : ℝ := max 1 Mψ / Real.sqrt c₀
  have hC_nn : 0 ≤ C := div_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.sqrt_nonneg _)
  have hint_w := intervalIntegrable_horizSpeed hg zero_le_one hw_mem hw_ac
  have hint_T := hint_w.mono_set (by
    rw [uIcc_of_le hT.1.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hT.1.2)
  have hpt : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖deriv w t‖ ≤ C * horizSpeed g w t := by
    have hhor := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hT.1.2) hw_hor
    rw [ae_restrict_iff' measurableSet_Icc] at hhor ⊢
    filter_upwards [hhor] with t ht htIcc
    have hmemB := hball t htIcc
    have hv3 := (mem_frameDistribution_horizFrame_iff ψ (w t) (deriv w t)).mp (ht htIcc)
    let u : ℝ × ℝ := ((deriv w t).1, (deriv w t).2.1)
    have hM1 : (0 : ℝ) ≤ max 1 Mψ := le_trans zero_le_one (le_max_left _ _)
    have h1 : |(deriv w t).1| ≤ max 1 Mψ * ‖u‖ := by
      simpa using mul_le_mul (le_max_left 1 Mψ) (show |(deriv w t).1| ≤ ‖u‖ by
        simp [u, Prod.norm_def]) (abs_nonneg _) hM1
    have h2 : |(deriv w t).2.1| ≤ max 1 Mψ * ‖u‖ := by
      simpa using mul_le_mul (le_max_left 1 Mψ) (show |(deriv w t).2.1| ≤ ‖u‖ by
        simp [u, Prod.norm_def]) (abs_nonneg _) hM1
    have h3 : |(deriv w t).2.2| ≤ max 1 Mψ * ‖u‖ := by
      rw [hv3, abs_mul, mul_comm]
      exact mul_le_mul ((hψ_bd _ hmemB).trans (le_max_right _ _))
        (by simp [u, Prod.norm_def]) (abs_nonneg _) hM1
    have hnorm_v : ‖deriv w t‖ ≤ max 1 Mψ * ‖u‖ := by
      simpa only [Prod.norm_def, Real.norm_eq_abs] using max_le h1 (max_le h2 h3)
    have hu_le : ‖u‖ ≤ horizSpeed g w t / Real.sqrt c₀ := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hc₀), horizSpeed_apply, horizMetricEval_apply]
      have hsq := Real.sqrt_le_sqrt (hg_coerc (w t) hmemB u)
      rwa [Real.sqrt_mul hc₀.le, Real.sqrt_sq (norm_nonneg u), mul_comm] at hsq
    calc ‖deriv w t‖ ≤ max 1 Mψ * ‖u‖ := hnorm_v
      _ ≤ max 1 Mψ * (horizSpeed g w t / Real.sqrt c₀) := mul_le_mul_of_nonneg_left hu_le hM1
      _ = C * horizSpeed g w t := by ring
  have hle_T : ∫ t in (0 : ℝ)..T, ‖deriv w t‖ ≤ C * ∫ t in (0 : ℝ)..T, horizSpeed g w t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_ae_restrict hT.1.1
      (intervalIntegrable_deriv_triple hAC_T).norm (hint_T.const_mul C) hpt
  have hmono : ∫ t in (0 : ℝ)..T, horizSpeed g w t ≤ subRiemannianLengthOn g w 0 1 := by
    have hint_T1 := hint_w.mono_set (by
      rw [uIcc_of_le hT.1.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hT.1.1)
    rw [subRiemannianLengthOn_apply,
      ← intervalIntegral.integral_add_adjacent_intervals hint_T hint_T1]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg hT.1.2 fun t _ ↦ horizSpeed_nonneg g w t)
  exact hdist_le.trans (hle_T.trans (mul_le_mul_of_nonneg_left hmono hC_nn))

/-- Positive definiteness of `subRiemannianEDist` on `cylinderOpens Ω`: `d_e(x, y) = 0 ↔ x = y`. -/
theorem subRiemannianEDist_eq_zero_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (hψ : ContinuousOn ψ (cylinderOpens Ω)) {x y : ℝ × ℝ × ℝ} (hx : x ∈ cylinderOpens Ω) :
    subRiemannianEDist Ω ψ g x y = 0 ↔ x = y := by
  refine ⟨fun hd ↦ ?_, fun hxy ↦ hxy ▸ subRiemannianEDist_self Ω ψ g hx⟩
  by_contra hne
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp (cylinderOpens Ω).isOpen x hx
  let r : ℝ := min (r₁ / 2) (dist x y / 2)
  have hr : 0 < r := lt_min (half_pos hr₁) (half_pos (dist_pos.mpr hne))
  have hsubU : Metric.closedBall x r ⊆ (cylinderOpens Ω : Set (ℝ × ℝ × ℝ)) := fun z hz ↦
    hball₁ ((Metric.mem_closedBall.mp hz).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁)))
  obtain ⟨c₀, hc₀, hcoerc⟩ :=
    exists_uniform_coercivity_on_compact hg (isCompact_closedBall x r) hsubU
  obtain ⟨z₀, _, hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x, Metric.mem_closedBall_self hr.le⟩ (hψ.mono hsubU).norm
  let C : ℝ := max 1 |ψ z₀| / Real.sqrt c₀
  have hC_pos : 0 < C := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (Real.sqrt_pos.mpr hc₀)
  have hlb : ENNReal.ofReal (r / C) ≤ subRiemannianEDist Ω ψ g x y := by
    rw [subRiemannianEDist_eq_iInf]
    refine le_iInf fun w ↦ le_iInf fun ⟨hw, hw0, hw1⟩ ↦ ENNReal.ofReal_le_ofReal ?_
    exact (div_le_iff₀' hC_pos).mpr (exit_length_lower_bound hg hr hc₀
      (fun z hz ↦ by simpa [Real.norm_eq_abs] using hmax hz) hcoerc hw hw0
      (right_mem_Icc.mpr zero_le_one)
      (by rw [hw1, dist_comm]; exact (min_le_right _ _).trans (half_le_self dist_nonneg)))
  rw [hd] at hlb
  exact ((ENNReal.ofReal_pos.mpr (div_pos hr hC_pos)).trans_le hlb).ne rfl

private lemma bilin_cauchy_schwarz {B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hsymm : ∀ u v, B u v = B v u) (hnn : ∀ u, 0 ≤ B u u) (u v : ℝ × ℝ) :
    B u v ≤ Real.sqrt (B u u) * Real.sqrt (B v v) := by
  have hsq : (B u v) ^ 2 ≤ B u u * B v v := by
    rcases (hnn v).eq_or_lt with hv0 | hvpos
    · by_contra hgt
      rw [← hv0, mul_zero] at hgt
      have hne : B u v ≠ 0 := fun h0 ↦ by simp [h0] at hgt
      have hval := hnn (u + (-(B u u + 1) / (2 * B u v)) • v)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm v u, ← hv0] at hval
      have : B u u + -(B u u + 1) / (2 * B u v) * B u v +
          (-(B u u + 1) / (2 * B u v) * B u v +
            -(B u u + 1) / (2 * B u v) * (-(B u u + 1) / (2 * B u v) * 0)) = -1 := by
        field_simp [hne]; ring
      linarith
    · have hq := hnn (u - (B u v / B v v) • v)
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hsymm v u] at hq
      have hexp : B u u - B u v / B v v * B u v -
          (B u v / B v v * B u v - B u v / B v v * (B u v / B v v * B v v)) =
          B u u - (B u v) ^ 2 / B v v := by field_simp [hvpos.ne']; ring
      have hq' : 0 ≤ B u u - (B u v) ^ 2 / B v v := by linarith
      rwa [sub_nonneg, div_le_iff₀ hvpos] at hq'
  calc B u v ≤ Real.sqrt ((B u v) ^ 2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
    _ ≤ Real.sqrt (B u u * B v v) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (B u u) * Real.sqrt (B v v) := Real.sqrt_mul (hnn u) (B v v)

private lemma exists_ball_metric_lower_bound {Ω : Opens (ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    {x₀ : ℝ × ℝ × ℝ} (hx₀ : x₀ ∈ cylinderOpens Ω) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ δ > 0, Metric.closedBall x₀ δ ⊆ (cylinderOpens Ω : Set (ℝ × ℝ × ℝ)) ∧
      ∀ z ∈ Metric.closedBall x₀ δ, ∀ u : ℝ × ℝ, (1 - ε) * g x₀ u u ≤ g z u u := by
  obtain ⟨c₀, hc₀, hcoerc₀⟩ := hg.coercive hx₀
  have hcoerc_sq : ∀ u : ℝ × ℝ, c₀ * ‖u‖ ^ 2 ≤ g x₀ u u := fun u ↦ by
    simpa [sq, mul_assoc] using hcoerc₀ u
  have hce : ∀ a b : ℝ × ℝ, ContinuousAt (fun z ↦ g z a b) x₀ := fun a b ↦
    ((continuousOn_metric_entry hg a b) x₀ hx₀).continuousAt
      ((cylinderOpens Ω).isOpen.mem_nhds hx₀)
  have he4 : 0 < ε * c₀ / 4 := by positivity
  have hnb : ∀ a b, ∀ᶠ z in 𝓝 x₀, |g z a b - g x₀ a b| < ε * c₀ / 4 := fun a b ↦ by
    simpa [Real.dist_eq] using (hce a b).eventually (Metric.ball_mem_nhds _ he4)
  have hev : ∀ᶠ z in 𝓝 x₀, z ∈ cylinderOpens Ω ∧
      |g z (1, 0) (1, 0) - g x₀ (1, 0) (1, 0)| < ε * c₀ / 4 ∧
      |g z (1, 0) (0, 1) - g x₀ (1, 0) (0, 1)| < ε * c₀ / 4 ∧
      |g z (0, 1) (1, 0) - g x₀ (0, 1) (1, 0)| < ε * c₀ / 4 ∧
      |g z (0, 1) (0, 1) - g x₀ (0, 1) (0, 1)| < ε * c₀ / 4 := by
    filter_upwards [(cylinderOpens Ω).isOpen.mem_nhds hx₀, hnb (1, 0) (1, 0),
      hnb (1, 0) (0, 1), hnb (0, 1) (1, 0), hnb (0, 1) (0, 1)] with z h0 h1 h2 h3 h4
    exact ⟨h0, h1, h2, h3, h4⟩
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ₀ / 2, half_pos hδ₀, fun z hz ↦ (hball ((Metric.mem_closedBall.mp hz).trans_lt
      (half_lt_self hδ₀))).1, fun z hz u ↦ ?_⟩
  rcases hball ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hδ₀)) with
    ⟨_, h11, h12, h21, h22⟩
  have hu1 : |u.1| ≤ ‖u‖ := by simp [Prod.norm_def]
  have hu2 : |u.2| ≤ ‖u‖ := by simp [Prod.norm_def]
  have hb : ∀ a b d : ℝ, |a| ≤ ‖u‖ → |b| ≤ ‖u‖ → |d| ≤ ε * c₀ / 4 →
      |a * b * d| ≤ ‖u‖ ^ 2 * (ε * c₀ / 4) := fun a b d ha hb hd ↦ by
    rw [abs_mul, abs_mul, sq]
    exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)) hd (abs_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsub : |g z u u - g x₀ u u| ≤ ε * c₀ * ‖u‖ ^ 2 := by
    rw [bilin_expand (g z), bilin_expand (g x₀)]
    set t1 := u.1 * u.1 * (g z (1, 0) (1, 0) - g x₀ (1, 0) (1, 0))
    set t2 := u.1 * u.2 * (g z (1, 0) (0, 1) - g x₀ (1, 0) (0, 1))
    set t3 := u.2 * u.1 * (g z (0, 1) (1, 0) - g x₀ (0, 1) (1, 0))
    set t4 := u.2 * u.2 * (g z (0, 1) (0, 1) - g x₀ (0, 1) (0, 1))
    have heq :
        u.1 * u.1 * g z (1, 0) (1, 0) + u.1 * u.2 * g z (1, 0) (0, 1) +
        u.2 * u.1 * g z (0, 1) (1, 0) + u.2 * u.2 * g z (0, 1) (0, 1) -
        (u.1 * u.1 * g x₀ (1, 0) (1, 0) + u.1 * u.2 * g x₀ (1, 0) (0, 1) +
        u.2 * u.1 * g x₀ (0, 1) (1, 0) + u.2 * u.2 * g x₀ (0, 1) (0, 1)) = t1 + t2 + t3 + t4 := by
      simp only [t1, t2, t3, t4]; ring
    rw [heq]
    linarith [abs_add_le (t1 + t2 + t3) t4, abs_add_le (t1 + t2) t3, abs_add_le t1 t2,
      hb u.1 u.1 _ hu1 hu1 h11.le, hb u.1 u.2 _ hu1 hu2 h12.le,
      hb u.2 u.1 _ hu2 hu1 h21.le, hb u.2 u.2 _ hu2 hu2 h22.le]
  linarith [(abs_le.mp hsub).1, mul_le_mul_of_nonneg_left (hcoerc_sq u) hε0.le]

private lemma horizSpeed_le_one_at_diff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (hψ : ContinuousOn ψ (cylinderOpens Ω)) {η : ℝ → ℝ × ℝ × ℝ} {J : Set ℝ}
    (hgeo : IsSubRiemannianGeodesicOn Ω ψ g η J) {s t r : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (hr : r ∈ Ioo s t) (hdiff : DifferentiableAt ℝ η r) : horizSpeed g η r ≤ 1 := by
  rcases isSubRiemannianGeodesicOn_iff.mp hgeo with ⟨hhorI, hdist_iso⟩
  rcases isHorizontalOnInterval_iff.mp hhorI with ⟨_, hord, hmemI, _⟩
  have hIcc_J : Icc s t ⊆ J := hord.out hs ht
  let x₀ : ℝ × ℝ × ℝ := η r
  have hx₀ : x₀ ∈ cylinderOpens Ω := hmemI r (hIcc_J ⟨hr.1.le, hr.2.le⟩)
  obtain ⟨c₀, hc₀, hcoerc₀⟩ := hg.coercive hx₀
  have hcoerc_sq : ∀ u : ℝ × ℝ, c₀ * ‖u‖ ^ 2 ≤ g x₀ u u := fun u ↦ by
    simpa [sq, mul_assoc] using hcoerc₀ u
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ε < 1 → horizSpeed g η r ≤ (1 + ε) / Real.sqrt (1 - ε) := by
    intro ε hε0 hε1
    obtain ⟨δ, hδ, hsubU, hg_cmp⟩ := exists_ball_metric_lower_bound hg hx₀ hε0
    obtain ⟨z₀, _, hmax⟩ := (isCompact_closedBall x₀ δ).exists_isMaxOn
      ⟨x₀, Metric.mem_closedBall_self hδ.le⟩ (hψ.mono hsubU).norm
    let c₁ : ℝ := (1 - ε) * c₀
    have hc₁ : 0 < c₁ := mul_pos (sub_pos.mpr hε1) hc₀
    let C₁ : ℝ := max 1 |ψ z₀| / Real.sqrt c₁
    have hC₁ : 0 < C₁ := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (Real.sqrt_pos.mpr hc₁)
    have hstep : ∀ h : ℝ, 0 < h → h < t - r → h * (1 + ε) < δ / C₁ →
        Real.sqrt (g x₀ (h⁻¹ • baseProj (η (r + h) - η r))
          (h⁻¹ • baseProj (η (r + h) - η r))) ≤ (1 + ε) / Real.sqrt (1 - ε) := by
      intro h hh hht hhδ
      have hlt_inf : subRiemannianEDist Ω ψ g x₀ (η (r + h)) < ENNReal.ofReal (h * (1 + ε)) := by
        rw [show subRiemannianEDist Ω ψ g x₀ (η (r + h)) = ENNReal.ofReal h by
          simpa [x₀, abs_of_pos hh] using hdist_iso r (hIcc_J ⟨hr.1.le, hr.2.le⟩)
            (r + h) (hIcc_J ⟨by linarith [hr.1], by linarith⟩)]
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hh (by linarith))).mpr (by nlinarith)
      rw [subRiemannianEDist_eq_iInf] at hlt_inf
      obtain ⟨w, hw_lt⟩ := iInf_lt_iff.mp hlt_inf
      obtain ⟨⟨hw, hw0, hw1⟩, hw_len_lt⟩ := iInf_lt_iff.mp hw_lt
      have hlen_lt : subRiemannianLengthOn g w 0 1 < h * (1 + ε) :=
        (ENNReal.ofReal_lt_ofReal_iff (mul_pos hh (by linarith))).mp hw_len_lt
      have hw_stay : ∀ u ∈ Icc (0 : ℝ) 1, w u ∈ Metric.closedBall x₀ δ := fun u hu ↦ by
        by_contra hout
        have hcoerc_z : ∀ z ∈ Metric.closedBall x₀ δ, ∀ v : ℝ × ℝ, c₁ * ‖v‖ ^ 2 ≤ g z v v :=
          fun z hz v ↦ by
            have h1 := mul_le_mul_of_nonneg_left (hcoerc_sq v) (sub_nonneg.mpr hε1.le)
            have h2 := hg_cmp z hz v; dsimp only [c₁]; linarith
        have hlb := exit_length_lower_bound hg hδ hc₁
          (fun z hz ↦ by simpa [Real.norm_eq_abs] using hmax hz) hcoerc_z hw hw0 hu
          (not_le.mp (by simpa [Metric.mem_closedBall] using hout)).le
        rw [lt_div_iff₀' hC₁] at hhδ
        linarith [hlb.trans_lt (mul_lt_mul_of_pos_left hlen_lt hC₁)]
      rcases isHorizontalACCurveOn_iff.mp hw with ⟨_, hw_mem, hw_ac, _⟩
      let Δ : ℝ × ℝ := baseProjCLM (η (r + h) - η r)
      have hint_w' := intervalIntegrable_deriv_triple hw_ac
      have hint_base : IntervalIntegrable (fun u ↦ baseProjCLM (deriv w u)) volume 0 1 :=
        ⟨baseProjCLM.integrable_comp hint_w'.1, baseProjCLM.integrable_comp hint_w'.2⟩
      have hΔ_int : Δ = ∫ u in (0 : ℝ)..1, baseProjCLM (deriv w u) := by
        have h1 := baseProjCLM.intervalIntegral_comp_comm hint_w'
        rw [integral_deriv_eq_sub_triple hw_ac, hw0, hw1] at h1; exact h1.symm
      have hgΔ_int : g x₀ Δ Δ = ∫ u in (0 : ℝ)..1, g x₀ Δ (baseProjCLM (deriv w u)) := by
        simpa [← hΔ_int] using ((g x₀ Δ).intervalIntegral_comp_comm hint_base).symm
      have hcs_int : g x₀ Δ Δ ≤
          Real.sqrt (g x₀ Δ Δ) * ((Real.sqrt (1 - ε))⁻¹ * subRiemannianLengthOn g w 0 1) := by
        conv_lhs => rw [hgΔ_int]
        rw [subRiemannianLengthOn_apply, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on zero_le_one
          ⟨(g x₀ Δ).integrable_comp hint_base.1, (g x₀ Δ).integrable_comp hint_base.2⟩
          (((intervalIntegrable_horizSpeed hg zero_le_one hw_mem hw_ac).const_mul _).const_mul _)
          fun u hu ↦ (bilin_cauchy_schwarz (hg.symm hx₀) (hg.nonneg hx₀) Δ
            (baseProjCLM (deriv w u))).trans (mul_le_mul_of_nonneg_left (by
              rw [baseProjCLM_eq_baseProj, baseProj_apply, horizSpeed_apply, horizMetricEval_apply,
                inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hε1)), mul_comm,
                ← Real.sqrt_mul (sub_nonneg.mpr hε1.le)]
              exact Real.sqrt_le_sqrt (hg_cmp (w u) (hw_stay u hu) _)) (Real.sqrt_nonneg _))
      have hsqrt_Δ : Real.sqrt (g x₀ Δ Δ) ≤
          (Real.sqrt (1 - ε))⁻¹ * subRiemannianLengthOn g w 0 1 := by
        rcases (hg.nonneg hx₀ Δ).eq_or_lt with h0 | hpos
        · rw [← h0, Real.sqrt_zero]
          exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
            (subRiemannianLengthOn_nonneg zero_le_one)
        · nlinarith [Real.sqrt_pos.mpr hpos, Real.mul_self_sqrt hpos.le]
      have hscale : Real.sqrt (g x₀ (h⁻¹ • Δ) (h⁻¹ • Δ)) = h⁻¹ * Real.sqrt (g x₀ Δ Δ) := by
        simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc,
          Real.sqrt_mul (mul_self_nonneg h⁻¹), Real.sqrt_mul_self (inv_nonneg.mpr hh.le)]
      rw [← baseProjCLM_eq_baseProj, show baseProjCLM (η (r + h) - η r) = Δ from rfl, hscale]
      calc h⁻¹ * Real.sqrt (g x₀ Δ Δ)
          ≤ h⁻¹ * ((Real.sqrt (1 - ε))⁻¹ * (h * (1 + ε))) :=
            mul_le_mul_of_nonneg_left (hsqrt_Δ.trans (mul_le_mul_of_nonneg_left hlen_lt.le
              (inv_nonneg.mpr (Real.sqrt_nonneg _)))) (inv_nonneg.mpr hh.le)
        _ = (1 + ε) / Real.sqrt (1 - ε) := by field_simp [hh.ne']
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • baseProj (η (r + h) - η r)) (𝓝[>] (0 : ℝ))
        (𝓝 (baseProj (deriv η r))) := by
      have hshift : Tendsto (fun h : ℝ ↦ r + h) (𝓝[>] (0 : ℝ)) (𝓝[≠] r) :=
        tendsto_nhdsWithin_iff.mpr ⟨by
          simpa using ((tendsto_const_nhds (x := r)).add (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))),
          eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by change r + h ≠ r; linarith⟩
      have h1 : Tendsto (fun h : ℝ ↦ h⁻¹ • (η (r + h) - η r)) (𝓝[>] (0 : ℝ)) (𝓝 (deriv η r)) :=
        ((hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).comp hshift).congr'
          (eventually_nhdsWithin_of_forall fun h _ ↦ by simp [slope_def_module])
      have h2 := (baseProjCLM.continuous.tendsto (deriv η r)).comp h1
      rw [baseProjCLM_eq_baseProj] at h2
      exact h2.congr fun h ↦ by simp only [Function.comp_apply, map_smul, baseProjCLM_eq_baseProj]
    have hcont_q : Continuous (fun u : ℝ × ℝ ↦ Real.sqrt (g x₀ u u)) := by
      refine Real.continuous_sqrt.comp ?_
      rw [show (fun u : ℝ × ℝ ↦ g x₀ u u) = fun u ↦
          u.1 * u.1 * g x₀ (1, 0) (1, 0) + u.1 * u.2 * g x₀ (1, 0) (0, 1) +
          u.2 * u.1 * g x₀ (0, 1) (1, 0) + u.2 * u.2 * g x₀ (0, 1) (0, 1) from
        funext fun u ↦ bilin_expand (g x₀) u u]
      fun_prop
    have hη_pos : 0 < min (t - r) ((δ / C₁) / (1 + ε)) :=
      lt_min (sub_pos.mpr hr.2) (div_pos (div_pos hδ hC₁) (by linarith))
    simpa [horizSpeed_apply, horizMetricEval_apply, x₀] using
      le_of_tendsto ((hcont_q.tendsto _).comp hslope) (by
        filter_upwards [Ioo_mem_nhdsGT hη_pos] with h ⟨hh0, hhlt⟩
        exact hstep h hh0 (hhlt.trans_le (min_le_left _ _))
          ((lt_div_iff₀ (show (0 : ℝ) < 1 + ε by linarith)).mp (hhlt.trans_le (min_le_right _ _))))
  have hlim : Tendsto (fun ε : ℝ ↦ (1 + ε) / Real.sqrt (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun ε : ℝ ↦ 1 + ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h2 : Tendsto (fun ε : ℝ ↦ Real.sqrt (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hsub : Tendsto (fun ε : ℝ ↦ (1 : ℝ) - ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hsub
    simpa [Pi.div_def] using h1.div h2 one_ne_zero
  exact ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨h0, h1⟩ using hbound_eps ε h0 h1)

private lemma ae_horizSpeed_le_one_of_geodesic {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (hψ : ContinuousOn ψ (cylinderOpens Ω)) {η : ℝ → ℝ × ℝ × ℝ} {J : Set ℝ}
    (hgeo : IsSubRiemannianGeodesicOn Ω ψ g η J) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (hlt : s < t) : ∀ᵐ r ∂volume.restrict (Icc s t), horizSpeed g η r ≤ 1 := by
  have hhor := (isHorizontalOnInterval_iff.mp (isSubRiemannianGeodesicOn_iff.mp hgeo).1).2.2.2
    s hs t ht hlt.le
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ae_differentiableAt_triple (isHorizontalACCurveOn_iff.mp hhor).2.2.1,
    ae_ne_real s, ae_ne_real t] with r hr hnes hnet hrIcc
  have hrIoo : r ∈ Ioo s t := ⟨lt_of_le_of_ne hrIcc.1 hnes.symm, lt_of_le_of_ne hrIcc.2 hnet⟩
  exact horizSpeed_le_one_at_diff hg hψ hgeo hs ht hrIoo
    (hr (by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hrIoo))

/-- Along any sub-Riemannian geodesic `η` on `J`, `subRiemannianLengthOn g η s t = t - s` for all
`s ≤ t` in `J`. -/
theorem IsSubRiemannianGeodesicOn.subRiemannianLengthOn_eq {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {J : Set ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (hψ : ContinuousOn ψ (cylinderOpens Ω)) (hgeo : IsSubRiemannianGeodesicOn Ω ψ g η J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hle : s ≤ t) :
    subRiemannianLengthOn g η s t = t - s := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp [subRiemannianLengthOn_apply]
  · rcases isSubRiemannianGeodesicOn_iff.mp hgeo with ⟨hhorI, hdist⟩
    have hhor := (isHorizontalOnInterval_iff.mp hhorI).2.2.2 s hs t ht hlt.le
    rcases isHorizontalACCurveOn_iff.mp hhor with ⟨_, hmem, hac, _⟩
    have hge : t - s ≤ subRiemannianLengthOn g η s t := by
      have h1 := subRiemannianEDist_le_length_on (g := g) hhor
      rw [hdist s hs t ht, abs_of_nonpos (sub_nonpos.mpr hlt.le), neg_sub] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (subRiemannianLengthOn_nonneg hlt.le)).mp h1
    have hle' : subRiemannianLengthOn g η s t ≤ t - s := by
      rw [subRiemannianLengthOn_apply]
      calc ∫ r in s..t, horizSpeed g η r ≤ ∫ _ in s..t, (1 : ℝ) :=
            intervalIntegral.integral_mono_ae_restrict hlt.le
              (intervalIntegrable_horizSpeed hg hlt.le hmem hac) intervalIntegrable_const
              (ae_horizSpeed_le_one_of_geodesic hg hψ hgeo hs ht hlt)
        _ = t - s := by simp
    exact le_antisymm hle' hge

/-- Every sub-Riemannian geodesic has unit horizontal speed a.e. on `[s, t] ⊆ J`. -/
theorem IsSubRiemannianGeodesicOn.ae_horizSpeed_eq_one {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {J : Set ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (hψ : ContinuousOn ψ (cylinderOpens Ω)) (hgeo : IsSubRiemannianGeodesicOn Ω ψ g η J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hle : s ≤ t) :
    ∀ᵐ r ∂volume.restrict (Icc s t), horizSpeed g η r = 1 := by
  rcases hle.eq_or_lt with rfl | hlt
  · rw [Icc_self, Measure.restrict_singleton]; simp
  · have hhor := (isHorizontalOnInterval_iff.mp (isSubRiemannianGeodesicOn_iff.mp hgeo).1).2.2.2
      s hs t ht hlt.le
    rcases isHorizontalACCurveOn_iff.mp hhor with ⟨_, hmem, hac, _⟩
    have hint_sp := intervalIntegrable_horizSpeed hg hlt.le hmem hac
    have hle_Ioc : ∀ᵐ r ∂volume.restrict (Ioc s t), 0 ≤ 1 - horizSpeed g η r :=
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
        (ae_horizSpeed_le_one_of_geodesic hg hψ hgeo hs ht hlt)).mono fun _ hr ↦ sub_nonneg.mpr hr
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hle_Ioc
      (intervalIntegrable_const.sub hint_sp).1).mp (by
        rw [← intervalIntegral.integral_of_le hlt.le,
          intervalIntegral.integral_sub intervalIntegrable_const hint_sp,
          ← subRiemannianLengthOn_apply, hgeo.subRiemannianLengthOn_eq hg hψ hs ht hlt.le]; simp)
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hzero
    exact hzero.mono fun r hr ↦ by linarith [show 1 - horizSpeed g η r = 0 from hr]

/-- Every sub-Riemannian geodesic on `J` is a length-minimizer on every compact subinterval
`[s, t] ⊆ J`. -/
theorem IsSubRiemannianGeodesicOn.isLengthMinimizerOn {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {J : Set ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (hψ : ContinuousOn ψ (cylinderOpens Ω)) (hgeo : IsSubRiemannianGeodesicOn Ω ψ g η J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hle : s ≤ t) :
    IsLengthMinimizerOn Ω ψ g η s t := by
  rcases isSubRiemannianGeodesicOn_iff.mp hgeo with ⟨hhorI, hdist⟩
  refine isLengthMinimizerOn_iff.mpr
    ⟨(isHorizontalOnInterval_iff.mp hhorI).2.2.2 s hs t ht hle, ?_⟩
  rw [hgeo.subRiemannianLengthOn_eq hg hψ hs ht hle, hdist s hs t ht,
    abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]

/-- Conversely, every length-minimizer on `[t₁, t₂]` parametrized by unit arc-length is a
sub-Riemannian geodesic on `[t₁, t₂]`. -/
theorem isSubRiemannianGeodesicOn_of_isLengthMinimizerOn_unitSpeed {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {η : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ} (hg : IsSmoothHorizMetricOn Ω g)
    (hmin : IsLengthMinimizerOn Ω ψ g η t₁ t₂)
    (hunit : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), horizSpeed g η t = 1) :
    IsSubRiemannianGeodesicOn Ω ψ g η (Icc t₁ t₂) := by
  rcases isLengthMinimizerOn_iff.mp hmin with ⟨hhor, hmin_eq⟩
  have hle12 := (isHorizontalACCurveOn_iff.mp hhor).1
  have hlen_sub : ∀ {a b : ℝ}, t₁ ≤ a → a ≤ b → b ≤ t₂ →
      subRiemannianLengthOn g η a b = b - a := fun {a b} ha hab hb ↦ by
    rw [subRiemannianLengthOn_apply]
    have hae : ∀ᵐ t ∂volume.restrict (uIoc a b), horizSpeed g η t = 1 :=
      ae_restrict_of_ae_restrict_of_subset
        (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)) hunit
    rw [ae_restrict_iff' measurableSet_uIoc] at hae
    rw [intervalIntegral.integral_congr_ae hae]; simp
  refine isSubRiemannianGeodesicOn_iff.mpr ⟨(isHorizontalOnInterval_Icc_iff hle12).mpr hhor,
    fun s hs r hr ↦ ?_⟩
  have hle_case : ∀ {a b : ℝ}, a ∈ Icc t₁ t₂ → b ∈ Icc t₁ t₂ → a ≤ b →
      subRiemannianEDist Ω ψ g (η a) (η b) = ENNReal.ofReal (b - a) := fun {a b} ha hb hab ↦ by
    have hup : subRiemannianEDist Ω ψ g (η a) (η b) ≤ ENNReal.ofReal (b - a) := by
      rw [← hlen_sub ha.1 hab hb.2]
      exact subRiemannianEDist_le_length_on (hhor.mono ha.1 hab hb.2)
    have h1 : subRiemannianEDist Ω ψ g (η t₁) (η a) ≤ ENNReal.ofReal (a - t₁) := by
      rw [← hlen_sub le_rfl ha.1 ha.2]
      exact subRiemannianEDist_le_length_on (hhor.mono le_rfl ha.1 ha.2)
    have h3 : subRiemannianEDist Ω ψ g (η b) (η t₂) ≤ ENNReal.ofReal (t₂ - b) := by
      rw [← hlen_sub hb.1 hb.2 le_rfl]
      exact subRiemannianEDist_le_length_on (hhor.mono hb.1 hb.2 le_rfl)
    have htri : ENNReal.ofReal (t₂ - t₁) ≤ ENNReal.ofReal (a - t₁) +
        subRiemannianEDist Ω ψ g (η a) (η b) + ENNReal.ofReal (t₂ - b) := by
      calc ENNReal.ofReal (t₂ - t₁) = subRiemannianEDist Ω ψ g (η t₁) (η t₂) := by
            rw [← hlen_sub le_rfl hle12 le_rfl]; exact hmin_eq
        _ ≤ subRiemannianEDist Ω ψ g (η t₁) (η b) + subRiemannianEDist Ω ψ g (η b) (η t₂) :=
            subRiemannianEDist_triangle hg _ _ _
        _ ≤ (subRiemannianEDist Ω ψ g (η t₁) (η a) + subRiemannianEDist Ω ψ g (η a) (η b)) +
              subRiemannianEDist Ω ψ g (η b) (η t₂) := by
            gcongr; exact subRiemannianEDist_triangle hg _ _ _
        _ ≤ _ := by gcongr
    have hsum : ENNReal.ofReal (t₂ - t₁) =
        (ENNReal.ofReal (a - t₁) + ENNReal.ofReal (t₂ - b)) + ENNReal.ofReal (b - a) := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.2),
        ← ENNReal.ofReal_add (by linarith [ha.1, hb.2]) (sub_nonneg.mpr hab)]; congr 1; ring
    have htri' : (ENNReal.ofReal (a - t₁) + ENNReal.ofReal (t₂ - b)) + ENNReal.ofReal (b - a) ≤
        (ENNReal.ofReal (a - t₁) + ENNReal.ofReal (t₂ - b)) +
          subRiemannianEDist Ω ψ g (η a) (η b) := by
      rw [← hsum]; convert htri using 1; ac_rfl
    exact le_antisymm hup ((ENNReal.add_le_add_iff_left
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mp htri')
  rcases le_total s r with hsr | hrs
  · rw [hle_case hs hr hsr, abs_of_nonpos (sub_nonpos.mpr hsr), neg_sub]
  · rw [subRiemannianEDist_symm, hle_case hr hs hrs, abs_of_nonneg (sub_nonneg.mpr hrs)]

end DistanceAndGeodesics

/-! ### Section 2: Martinet Surface Characterization and Form Invariance -/

section MartinetSurfaceCharacterization

/-- Standard smooth coordinate volume `3`-form `dx₁ ∧ (dx₂ ∧ dx₃)` on `cylinderOpens Ω`. -/
def volumeThreeForm (Ω : Opens (ℝ × ℝ)) :
    TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ (1 + 2) :=
  TauCeti.SmoothForm.wedge (coordOneFormX1 Ω)
    (TauCeti.SmoothForm.wedge (coordOneFormX2 Ω) (coordOneFormX3 Ω))

theorem volumeThreeForm_def (Ω : Opens (ℝ × ℝ)) :
    volumeThreeForm Ω = TauCeti.SmoothForm.wedge (coordOneFormX1 Ω)
      (TauCeti.SmoothForm.wedge (coordOneFormX2 Ω) (coordOneFormX3 Ω)) := by rfl

private lemma wedge_one_two_apply {M : Type*} [TopologicalSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    (α : TauCeti.RoughForm I M ℝ 1) (β : TauCeti.RoughForm I M ℝ 2)
    (x : M) (v₀ v₁ v₂ : TangentSpace I x) :
    α.wedge β x ![v₀, v₁, v₂] =
      α x ![v₀] * β x ![v₁, v₂] - α x ![v₁] * β x ![v₀, v₂] + α x ![v₂] * β x ![v₀, v₁] := by
  rw [TauCeti.RoughForm.wedge_apply]
  have hswap : ∀ a b : TangentSpace I x, β x ![b, a] = -β x ![a, b] := fun a b ↦ by
    have h := (β x).map_swap ![a, b] (show (0 : Fin 2) ≠ 1 by decide)
    have heq : Function.update (Function.update ![a, b] 0 b) 1 a = ![b, a] := by
      ext i; fin_cases i <;> rfl
    simpa [heq] using h
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, s12, s01, s01 * s12, s02, s02 * s12} := by decide
  change (((Nat.factorial 1 : ℝ) * (Nat.factorial 2 : ℝ))⁻¹) •
      ∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ •
        (α x (fun i : Fin 1 ↦ (![v₀, v₁, v₂] : Fin 3 → TangentSpace I x) (σ (Fin.castAdd 2 i))) *
          β x (fun j : Fin 2 ↦ (![v₀, v₁, v₂] : Fin 3 → TangentSpace I x)
            (σ (Fin.natAdd 1 j)))) = _
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show ¬ (1 : Equiv.Perm (Fin 3)) = s12 by decide,
    show ¬ (1 : Equiv.Perm (Fin 3)) = s01 by decide,
    show ¬ (1 : Equiv.Perm (Fin 3)) = s01 * s12 by decide,
    show ¬ (1 : Equiv.Perm (Fin 3)) = s02 by decide,
    show ¬ (1 : Equiv.Perm (Fin 3)) = s02 * s12 by decide,
    show ¬ s12 = s01 by decide, show ¬ s12 = s01 * s12 by decide,
    show ¬ s12 = s02 by decide, show ¬ s12 = s02 * s12 by decide,
    show ¬ s01 = s01 * s12 by decide, show ¬ s01 = s02 by decide,
    show ¬ s01 = s02 * s12 by decide, show ¬ s01 * s12 = s02 by decide,
    show ¬ s01 * s12 = s02 * s12 by decide, show ¬ s02 = s02 * s12 by decide,
    or_self, not_false_eq_true, map_one, map_mul,
    show Equiv.Perm.sign s12 = -1 by decide, show Equiv.Perm.sign s01 = -1 by decide,
    show Equiv.Perm.sign s02 = -1 by decide, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, one_mul, Units.smul_def, Units.val_one, Units.val_neg, Units.val_mul,
    zsmul_eq_mul, Int.cast_one, Int.cast_neg, Int.cast_mul, smul_eq_mul]
  have hf1 : ∀ σ : Equiv.Perm (Fin 3),
      (fun i : Fin 1 ↦ ![v₀, v₁, v₂] (σ (Fin.castAdd 2 i))) = ![ ![v₀, v₁, v₂] (σ 0) ] :=
    fun _ ↦ by ext i; fin_cases i; rfl
  have hf2 : ∀ σ : Equiv.Perm (Fin 3),
      (fun j : Fin 2 ↦ ![v₀, v₁, v₂] (σ (Fin.natAdd 1 j))) =
        ![ ![v₀, v₁, v₂] (σ 1), ![v₀, v₁, v₂] (σ 2) ] :=
    fun _ ↦ by ext j; fin_cases j <;> rfl
  simp only [hf1, hf2]
  have e : (1 : Equiv.Perm (Fin 3)) 0 = 0 ∧ (1 : Equiv.Perm (Fin 3)) 1 = 1 ∧
      (1 : Equiv.Perm (Fin 3)) 2 = 2 ∧ s12 0 = 0 ∧ s12 1 = 2 ∧ s12 2 = 1 ∧
      s01 0 = 1 ∧ s01 1 = 0 ∧ s01 2 = 2 ∧ (s01 * s12) 0 = 1 ∧ (s01 * s12) 1 = 2 ∧
      (s01 * s12) 2 = 0 ∧ s02 0 = 2 ∧ s02 1 = 1 ∧ s02 2 = 0 ∧
      (s02 * s12) 0 = 2 ∧ (s02 * s12) 1 = 0 ∧ (s02 * s12) 2 = 1 := by decide
  simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hswap v₁ v₂, hswap v₀ v₂, hswap v₀ v₁]; ring

/-- Coordinate determinant evaluation of `volumeThreeForm Ω`. -/
@[simp] theorem volumeThreeForm_apply (Ω : Opens (ℝ × ℝ)) (x : cylinderOpens Ω)
    (v₀ v₁ v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    let t := fun v ↦ NormedSpace.fromTangentSpace x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v)
    (volumeThreeForm Ω).1 x ![v₀, v₁, v₂] =
      (t v₀).1 * ((t v₁).2.1 * (t v₂).2.2 - (t v₂).2.1 * (t v₁).2.2) -
      (t v₁).1 * ((t v₀).2.1 * (t v₂).2.2 - (t v₂).2.1 * (t v₀).2.2) +
      (t v₂).1 * ((t v₀).2.1 * (t v₁).2.2 - (t v₁).2.1 * (t v₀).2.2) := by
  rw [volumeThreeForm_def, TauCeti.SmoothForm.coe_wedge, TauCeti.SmoothForm.coe_wedge,
    wedge_one_two_apply]
  simp only [TauCeti.RoughForm.wedge_apply_one_one, coordOneFormX1_apply, coordOneFormX2_apply,
    coordOneFormX3_apply]

private lemma mvfderiv_comp_val_apply {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (x : cylinderOpens Ω)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y : cylinderOpens Ω ↦ ψ y.1) x v =
      fderiv ℝ ψ x.1 (NormedSpace.fromTangentSpace x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v)) := by
  have hdiff : DifferentiableAt ℝ ψ x.1 :=
    ((hψ x.1 x.2).contDiffAt ((cylinderOpens Ω).isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hsub_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (Subtype.val : cylinderOpens Ω → ℝ × ℝ × ℝ) x :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (U := cylinderOpens Ω) (n := ∞)
      x).mdifferentiableAt (by simp)
  rw [mvfderiv_apply_eq_mfderiv_apply,
    show (fun y : cylinderOpens Ω ↦ ψ y.1) = ψ ∘ (Subtype.val : cylinderOpens Ω → ℝ × ℝ × ℝ)
      from rfl, mfderiv_comp x hdiff.mdifferentiableAt hsub_md, ContinuousLinearMap.comp_apply,
    mfderiv_eq_fderiv]
  have hev : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) x
      (Subtype.val : cylinderOpens Ω → ℝ × ℝ × ℝ) =ᶠ[𝓝 x.1] id := by
    filter_upwards [(cylinderOpens Ω).isOpen.mem_nhds x.2] with y hy
    simpa [writtenInExtChartAt, extChartAt, Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_def, Opens.openPartialHomeomorphSubtypeCoe_coe] using
      ((cylinderOpens Ω).openPartialHomeomorphSubtypeCoe ⟨x⟩).right_inv
        (by rwa [Opens.openPartialHomeomorphSubtypeCoe_target])
  have hval : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (Subtype.val : cylinderOpens Ω → ℝ × ℝ × ℝ) x v =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v := by
    rw [hsub_md.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ,
      show extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) x x = x.1 by
        simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def],
      hev.fderiv_eq, fderiv_id, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl
  rw [hval]; rfl

private lemma mextDeriv_annihilatorOneForm_apply {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (x : cylinderOpens Ω)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    TauCeti.mextDeriv (annihilatorOneForm Ω ψ hψ).1 x ![v, w] =
      -(fderiv ℝ ψ x.1 (NormedSpace.fromTangentSpace x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v)) *
        (NormedSpace.fromTangentSpace x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x w)).2.1 -
        fderiv ℝ ψ x.1 (NormedSpace.fromTangentSpace x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x w)) *
        (NormedSpace.fromTangentSpace x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x v)).2.1) := by
  let g : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), cylinderOpens Ω; ℝ⟯ :=
    ⟨fun y ↦ ψ y.1, fun y ↦
      ContMDiffAt.comp (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓘(ℝ)) y
        (f := fun z : cylinderOpens Ω ↦ (z : ℝ × ℝ × ℝ)) (g := ψ)
        ((hψ y.1 y.2).contDiffAt ((cylinderOpens Ω).isOpen.mem_nhds y.2)).contMDiffAt
        (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (U := cylinderOpens Ω) y)⟩
  have hlin : TauCeti.mextDeriv (annihilatorOneForm Ω ψ hψ).1 x ![v, w] =
      TauCeti.mextDeriv (coordOneFormX3 Ω).1 x ![v, w] -
        TauCeti.mextDeriv (TauCeti.SmoothForm.funSMulₗ g (coordOneFormX2 Ω)).1 x ![v, w] := by
    let D := TauCeti.mextDerivₗ (E := ℝ × ℝ × ℝ) (H := ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (M := cylinderOpens Ω) (F := ℝ) 1
    have hdef : annihilatorOneForm Ω ψ hψ =
        coordOneFormX3 Ω - TauCeti.SmoothForm.funSMulₗ g (coordOneFormX2 Ω) :=
      annihilatorOneForm_def Ω ψ hψ
    have h1 : (D (annihilatorOneForm Ω ψ hψ)).1 x ![v, w] =
        (D (coordOneFormX3 Ω) - D (TauCeti.SmoothForm.funSMulₗ g (coordOneFormX2 Ω))).1 x
          ![v, w] := by rw [hdef, map_sub]
    simpa only [D, TauCeti.mextDerivₗ_apply, Submodule.coe_sub, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply] using h1
  have hcl3 := (TauCeti.SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero
    (coordOneFormX3 Ω)).mp (isClosed_coordOneFormX3 Ω) x
  have hcl2 := (TauCeti.SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero
    (coordOneFormX2 Ω)).mp (isClosed_coordOneFormX2 Ω) x
  have hfun : (TauCeti.SmoothForm.funSMulₗ g (coordOneFormX2 Ω)).1 =
      fun y ↦ ψ y.1 • (coordOneFormX2 Ω).1 y := by
    ext y u; rw [TauCeti.SmoothForm.coe_funSMulₗ]; rfl
  rw [hlin, hcl3, hfun, TauCeti.mextDeriv_fun_smul_apply ((g.2 x).mdifferentiableAt (by simp))
    ((coordOneFormX2 Ω).mdifferentiableAt x), hcl2]
  simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_sub, mul_zero, add_zero,
    coordOneFormX2_apply]
  rw [mvfderiv_comp_val_apply hψ x v, mvfderiv_comp_val_apply hψ x w]

/-- Explicit coordinate evaluation of `ζ ∧ dζ` for `ζ = annihilatorOneForm Ω ψ hψ`. -/
theorem martinetThreeForm_annihilatorOneForm_apply {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (x : cylinderOpens Ω)
    (v₀ v₁ v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    (martinetThreeForm (annihilatorOneForm Ω ψ hψ)).1 x ![v₀, v₁, v₂] =
      (-partialX1 ψ x.1) * (volumeThreeForm Ω).1 x ![v₀, v₁, v₂] := by
  have hdiff : DifferentiableAt ℝ ψ x.1 :=
    ((hψ x.1 x.2).contDiffAt ((cylinderOpens Ω).isOpen.mem_nhds x.2)).differentiableAt (by simp)
  rw [coe_martinetThreeForm, wedge_one_two_apply, volumeThreeForm_apply]
  simp only [annihilatorOneForm_apply, mextDeriv_annihilatorOneForm_apply hψ,
    fderiv_apply_eq_partials hdiff]; ring

/-- Pointwise `3`-form identity `(ζ ∧ dζ)_x = -(∂ψ/∂x₁)(x) (dx₁ ∧ dx₂ ∧ dx₃)_x` for
`ζ = annihilatorOneForm Ω ψ hψ`. -/
theorem martinetThreeForm_annihilatorOneForm_eq {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (x : cylinderOpens Ω) :
    (martinetThreeForm (annihilatorOneForm Ω ψ hψ)).1 x =
      (-partialX1 ψ x.1) • (volumeThreeForm Ω).1 x := by
  ext v
  rw [show v = ![v 0, v 1, v 2] by ext i; fin_cases i <;> rfl,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact martinetThreeForm_annihilatorOneForm_apply hψ x (v 0) (v 1) (v 2)

private lemma volumeThreeForm_ne_zero (Ω : Opens (ℝ × ℝ)) (x : cylinderOpens Ω) :
    (volumeThreeForm Ω).1 x ≠ 0 := by
  intro h0
  let e : (ℝ × ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x := fun u ↦
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x).symm
      ((NormedSpace.fromTangentSpace x.1).symm u)
  have heval := congrArg (fun A ↦ A ![e (1, 0, 0), e (0, 1, 0), e (0, 0, 1)]) h0
  rw [volumeThreeForm_apply] at heval
  have hc : ∀ u : ℝ × ℝ × ℝ, NormedSpace.fromTangentSpace x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x (e u)) = u := fun u ↦ by
    dsimp only [e]
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp only [hc, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at heval
  norm_num at heval

/-- Characterization of the Martinet surface for the canonical annihilating `1`-form:
`x ∈ martinetSurface (annihilatorOneForm Ω ψ hψ) ↔ partialX1 ψ x.1 = 0`. -/
theorem mem_martinetSurface_annihilatorOneForm_iff {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω)) (x : cylinderOpens Ω) :
    x ∈ martinetSurface (annihilatorOneForm Ω ψ hψ) ↔ partialX1 ψ x.1 = 0 := by
  rw [mem_martinetSurface_iff, martinetThreeForm_annihilatorOneForm_eq hψ x, smul_eq_zero]
  simp [volumeThreeForm_ne_zero Ω x]

private lemma exists_nonzero_factor_of_isAnnihilatingOneForm {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω))
    {ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1}
    (hζ : IsAnnihilatingOneForm Ω ψ ζ) :
    ∃ f : cylinderOpens Ω → ℝ, (∀ x, f x ≠ 0) ∧
      (∀ x, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) f x) ∧
      ζ.1 = fun x ↦ f x • (annihilatorOneForm Ω ψ hψ).1 x := by
  let e₃ : (x : cylinderOpens Ω) → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x := fun x ↦
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x).symm
      ((NormedSpace.fromTangentSpace x.1).symm (0, 0, 1))
  let f : cylinderOpens Ω → ℝ := fun x ↦ ζ.1 x ![e₃ x]
  refine ⟨f, fun x hf0 ↦ ?_, fun x ↦ ?_, ?_⟩
  · have hD := (isAnnihilatingOneForm_iff.mp hζ x (e₃ x)).mp
      (TauCeti.SmoothForm.mem_kerDistribution.mpr hf0)
    simp only [e₃, ContinuousLinearEquiv.apply_symm_apply,
      mem_frameDistribution_horizFrame_iff] at hD
    norm_num at hD
  · have he₃_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent
        (fun y : cylinderOpens Ω ↦ (e₃ y : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω)))
        x := by
      rw [mdifferentiableAt_section]
      refine (mdifferentiableAt_const (c := ((0 : ℝ), (0 : ℝ), (1 : ℝ)))).congr_of_eventuallyEq ?_
      filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x,
        (trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) x).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt _ _ _)] with y hy hmem
      have hsym : (trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) x).symmL ℝ y
          ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = e₃ y := by
        apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) y).injective
        rw [hy ((0 : ℝ), (0 : ℝ), (1 : ℝ)), TangentBundle.symmL_model_space]
        simp only [e₃, ContinuousLinearEquiv.apply_symm_apply]; rfl
      rw [← hsym, Trivialization.symmL_apply _ hmem]
      exact congrArg Prod.snd
        ((trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) x).apply_mk_symm hmem
          ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
    exact (ζ.mdifferentiableAt_apply_vectorField (V := fun _ y ↦ e₃ y) (x := x)
      fun _ ↦ he₃_md).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
        congrArg (ζ.1 y) (funext fun i ↦ by fin_cases i; rfl))
  · ext x v
    rw [show v = ![v 0] by ext i; fin_cases i; rfl,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    set u := v 0
    set c := NormedSpace.fromTangentSpace x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x u)
    let uH : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x).symm
        ((NormedSpace.fromTangentSpace x.1).symm (c.1, c.2.1, ψ x.1 * c.2.1))
    have hu_eq : u = uH + (c.2.2 - ψ x.1 * c.2.1) • e₃ x := by
      apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x).injective
      apply (NormedSpace.fromTangentSpace x.1).injective
      simp only [map_add, map_smul, uH, e₃, ContinuousLinearEquiv.apply_symm_apply]
      ext <;> simp [c]
    have huH_zero : ζ.1 x ![uH] = 0 := by
      refine TauCeti.SmoothForm.mem_kerDistribution.mp
        ((isAnnihilatingOneForm_iff.mp hζ x uH).mpr ?_)
      simp only [uH, ContinuousLinearEquiv.apply_symm_apply, mem_frameDistribution_horizFrame_iff]
      ring
    have hlin : ζ.1 x ![uH + (c.2.2 - ψ x.1 * c.2.1) • e₃ x] =
        ζ.1 x ![uH] + (c.2.2 - ψ x.1 * c.2.1) * ζ.1 x ![e₃ x] := by
      have h1 := (ζ.1 x).map_update_add ![(0 : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)] (0 : Fin 1)
        uH ((c.2.2 - ψ x.1 * c.2.1) • e₃ x)
      have h2 := (ζ.1 x).map_update_smul ![(0 : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)] (0 : Fin 1)
        (c.2.2 - ψ x.1 * c.2.1) (e₃ x)
      have heq : ∀ w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x,
          Function.update ![(0 : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)] (0 : Fin 1) w = ![w] :=
        fun _ ↦ by ext i; fin_cases i; rfl
      rw [h2, heq, heq, heq, smul_eq_mul] at h1; exact h1
    rw [annihilatorOneForm_apply]
    conv_lhs => rw [hu_eq]
    rw [hlin, huH_zero, zero_add]
    change (c.2.2 - ψ x.1 * c.2.1) * f x = f x * (c.2.2 - ψ x.1 * c.2.1); ring

/-- For any smooth annihilating `1`-form `ζ` of `horizFrame ψ` on `cylinderOpens Ω`,
`(ζ ∧ dζ)_x = f(x)² (ζ₀ ∧ dζ₀)_x` for a nowhere-vanishing smooth factor `f`. -/
theorem martinetThreeForm_eq_sq_smul_of_isAnnihilatingOneForm {Ω : Opens (ℝ × ℝ)}
    {ψ : (ℝ × ℝ × ℝ) → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω))
    {ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1}
    (hζ : IsAnnihilatingOneForm Ω ψ ζ) :
    ∃ f : cylinderOpens Ω → ℝ, (∀ x, f x ≠ 0) ∧
      ∀ x, (martinetThreeForm ζ).1 x =
        (f x ^ 2) • (martinetThreeForm (annihilatorOneForm Ω ψ hψ)).1 x := by
  obtain ⟨f, hf_ne, hf_md, hζ_eq⟩ := exists_nonzero_factor_of_isAnnihilatingOneForm hψ hζ
  refine ⟨f, hf_ne, fun x ↦ ?_⟩
  ext v
  rw [show v = ![v 0, v 1, v 2] by ext i; fin_cases i <;> rfl,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, coe_martinetThreeForm,
    coe_martinetThreeForm, wedge_one_two_apply, wedge_one_two_apply]
  have hd : ∀ a b : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x, TauCeti.mextDeriv ζ.1 x ![a, b] =
      mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f x a * (annihilatorOneForm Ω ψ hψ).1 x ![b] -
      mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f x b * (annihilatorOneForm Ω ψ hψ).1 x ![a] +
      f x * TauCeti.mextDeriv (annihilatorOneForm Ω ψ hψ).1 x ![a, b] := fun a b ↦ by
    rw [hζ_eq]
    exact TauCeti.mextDeriv_fun_smul_apply (hf_md x)
      ((annihilatorOneForm Ω ψ hψ).mdifferentiableAt x) a b
  have hval : ∀ a : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x,
      ζ.1 x ![a] = f x * (annihilatorOneForm Ω ψ hψ).1 x ![a] := fun a ↦ by rw [hζ_eq]; simp
  rw [hval, hval, hval, hd, hd, hd]; ring

/-- Invariance of the Martinet surface under the choice of smooth annihilating `1`-form: for any
`ζ` satisfying `IsAnnihilatingOneForm Ω ψ ζ`, `x ∈ martinetSurface ζ ↔ partialX1 ψ x.1 = 0`. -/
theorem mem_martinetSurface_iff_partialX1_eq_zero {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω))
    {ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1}
    (hζ : IsAnnihilatingOneForm Ω ψ ζ) (x : cylinderOpens Ω) :
    x ∈ martinetSurface ζ ↔ partialX1 ψ x.1 = 0 := by
  obtain ⟨f, hf_ne, hsq⟩ := martinetThreeForm_eq_sq_smul_of_isAnnihilatingOneForm hψ hζ
  rw [mem_martinetSurface_iff, hsq x, smul_eq_zero]
  simpa [pow_ne_zero 2 (hf_ne x)] using mem_martinetSurface_annihilatorOneForm_iff hψ x

/-- Coordinate characterization of abnormal curves: `η` is abnormal on `I` for any annihilating
`1`-form `ζ` if and only if `η` is horizontal on `I` and `∂ψ/∂x₁(η(t)) = 0` for all `t ∈ I`. -/
theorem isAbnormalCurveOn_iff_partialX1_eq_zero {Ω : Opens (ℝ × ℝ)} {ψ : (ℝ × ℝ × ℝ) → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (cylinderOpens Ω))
    {ζ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (cylinderOpens Ω) ℝ 1}
    (hζ : IsAnnihilatingOneForm Ω ψ ζ) {η : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsAbnormalCurveOn ψ ζ η I ↔
      IsHorizontalOnInterval Ω ψ η I ∧ ∀ t ∈ I, partialX1 ψ (η t) = 0 := by
  rw [isAbnormalCurveOn_iff]
  refine ⟨fun ⟨hhor, habn⟩ ↦ ⟨hhor, fun t ht ↦
      (mem_martinetSurface_iff_partialX1_eq_zero hψ hζ
        ⟨η t, (isHorizontalOnInterval_iff.mp hhor).2.2.1 t ht⟩).mp
        (habn t ht ((isHorizontalOnInterval_iff.mp hhor).2.2.1 t ht))⟩,
    fun ⟨hhor, hzero⟩ ↦ ⟨hhor, fun t ht hx ↦
      (mem_martinetSurface_iff_partialX1_eq_zero hψ hζ ⟨η t, hx⟩).mpr (hzero t ht)⟩⟩

end MartinetSurfaceCharacterization

end Papers.arxiv_2505_11284
