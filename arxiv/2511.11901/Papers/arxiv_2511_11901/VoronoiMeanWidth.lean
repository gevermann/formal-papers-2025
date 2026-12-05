module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko, "A
   solution to Bezdek’s conjecture", arXiv:2511.11901v2, https://arxiv.org/abs/2511.11901v2, DOI:
   https://doi.org/10.1090/proc/17860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11901.LensSupport

/-!
# Spherical Voronoi-Cell Average Inequality and Rigidity (Lemma 3.1)

Spherical Voronoi-cell polar integration, monotone radial-average comparison, and equality rigidity
for K. Drach and K. Tatarko, *A solution to Bezdek's conjecture*
(`BezdekConjecture.tex`, Section 3.1, Lemma 3.1 `\label{Claim:M}`).

## Main declarations

- `sphericalVoronoiCell_antipodalPair_eq_closedHemisphere`,
  `sphericalVoronoiCell_subset_closedHemisphere`, `measureReal_sphericalVoronoiCell_pos`.
- `integral_closedHemisphere_lensBody_div_eq`, `voronoiCell_lensBody_average_le`,
  `voronoiCell_average_support_le_lensBody`, `voronoiCell_average_support_eq_lensBody_iff`,
  `voronoiCell_antipodal_finTwo_witness`.

## Source correspondence

Source paper: `BezdekConjecture.tex`, Lemma 3.1 (`\label{Claim:M}`,
lines 434–491).

-/
public section
noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_11901

section WithDim

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-! ### Private Helpers -/

private lemma continuous_innerSupportFun_sphere (K : ConvexBody E) :
    Continuous fun u : S₁ ↦ K.innerSupportFun u.1 :=
  (K.continuous_supportFun_closedBall.comp (Continuous.subtype_mk
    ((InnerProductSpace.toDual ℝ _).continuous.comp continuous_subtype_val)
    fun u ↦ by simp [norm_eq_of_mem_sphere u])).congr
    fun u ↦ (K.innerSupportFun_eq_supportFun_toDual u.1).symm

private lemma integrable_sphere_of_continuous {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [IsFiniteMeasure μ.toSphere] {f : Metric.sphere (0 : V) 1 → ℝ}
    (hf : Continuous f) : Integrable f μ.toSphere :=
  let _ : CompactSpace (Metric.sphere (0 : V) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma inner_lt_one_of_ne_sphere {x y : S₁} (hxy : y ≠ x) : ⟪x.1, y.1⟫ < 1 :=
  lt_of_le_of_ne (by simpa only [norm_eq_of_mem_sphere, mul_one] using real_inner_le_norm x.1 y.1)
    fun heq ↦ hxy <| Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
      (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)).mp heq).symm

private def clampHalf (g : ℝ → ℝ) (t : ℝ) : ℝ := g (max 0 (min t (Real.pi / 2)))
private lemma clampHalf_mem (t : ℝ) : max 0 (min t (Real.pi / 2)) ∈ Icc 0 (Real.pi / 2) :=
  ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩
private lemma clampHalf_eq {g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 (Real.pi / 2)) :
    clampHalf g t = g t := by simp only [clampHalf, min_eq_left ht.2, max_eq_right ht.1]

private lemma abs_clampHalf_le {g : ℝ → ℝ} (hg : MonotoneOn g (Icc 0 (Real.pi / 2))) (t : ℝ) :
    |clampHalf g t| ≤ max |g 0| |g (Real.pi / 2)| := by
  dsimp only [clampHalf]; have hm := clampHalf_mem t
  have h1 := hg ⟨le_rfl, by positivity⟩ hm hm.1; have h2 := hg hm ⟨by positivity, le_rfl⟩ hm.2
  exact abs_le.mpr ⟨by linarith [neg_abs_le (g 0), le_max_left |g 0| |g (Real.pi / 2)|],
    by linarith [le_abs_self (g (Real.pi / 2)), le_max_right |g 0| |g (Real.pi / 2)|]⟩

private lemma integrableOn_clampHalf_sin_pow (k : ℕ) {g : ℝ → ℝ}
    (hg : MonotoneOn g (Icc 0 (Real.pi / 2))) {s : Set ℝ} (hs : volume s < ⊤) :
    IntegrableOn (fun t ↦ clampHalf g t * Real.sin t ^ k) s :=
  IntegrableOn.of_bound hs ((Monotone.measurable (fun _ _ hab ↦ hg (clampHalf_mem _)
    (clampHalf_mem _) (max_le_max_left 0 (min_le_min_right _ hab)))).mul
      (Real.continuous_sin.measurable.pow_const _)).aestronglyMeasurable
    (max |g 0| |g (Real.pi / 2)|) (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hsin : |Real.sin t ^ k| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
      simpa only [mul_one] using mul_le_mul (abs_clampHalf_le hg t) hsin (abs_nonneg _)
        (le_trans (abs_nonneg _) (le_max_left _ _)))

private lemma intervalIntegrable_halfPi (k : ℕ) {g : ℝ → ℝ}
    (hg : MonotoneOn g (Icc 0 (Real.pi / 2))) {a b : ℝ}
    (ha : a ∈ Icc 0 (Real.pi / 2)) (hb : b ∈ Icc 0 (Real.pi / 2)) :
    IntervalIntegrable (fun t ↦ g t * Real.sin t ^ k) volume a b :=
  (((integrableOn_clampHalf_sin_pow k hg measure_Icc_lt_top).congr_fun
    (fun _ ht ↦ by rw [clampHalf_eq ht]) measurableSet_Icc).mono_set
    (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma voronoiRadius_polar_spec {T : Finset S₁}
    (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ Metric.openHemisphere v.1) {p : S₁} (hp : p ∈ T)
    (θ : Metric.sphere (0 : (ℝ ∙ p.1)ᗮ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Real.pi) :
    (t < Metric.voronoiRadius T p θ →
        Metric.polarSphere p (θ, t) ∈ Metric.sphericalVoronoiCell T p) ∧
      (Metric.voronoiRadius T p θ < t →
        Metric.polarSphere p (θ, t) ∉ Metric.sphericalVoronoiCell T p) := by
  have hTne : T.Nonempty := ⟨p, hp⟩; have hr := Metric.voronoiRadius_mem_Icc T p θ
  have hdiff (y : S₁) : ⟪(Metric.polarSphere p (θ, t) : E), p.1⟫ -
      ⟪(Metric.polarSphere p (θ, t) : E), y.1⟫ = Real.cos t * (1 - ⟪p.1, y.1⟫) -
        Real.sin t * ⟪((θ : (ℝ ∙ p.1)ᗮ) : E), y.1⟫ := by
    rw [Metric.inner_polarSphere_self, Metric.coe_polarSphere, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]; ring
  refine ⟨fun hlt ↦ (Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hp).mpr fun y hy ↦ ?_,
    fun hgt hmem ↦ ?_⟩
  · have ht2 : t < Real.pi / 2 := lt_of_lt_of_le hlt hr.2
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht2⟩
    have hsin := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht2, Real.pi_pos])
    rw [Metric.voronoiRadius_def, dite_eq_left hTne, lt_min_iff, Finset.lt_inf'_iff] at hlt
    by_cases hyx : y = p; · subst hyx; exact le_rfl
    · by_cases hpos : 0 < ⟪((θ : (ℝ ∙ p.1)ᗮ) : E), y.1⟫
      · have hcut := hlt.2 y hy; rw [ite_eq_left hpos] at hcut
        have htan := Real.strictMonoOn_tan ⟨by linarith [ht.1, Real.pi_pos], ht2⟩
          ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hcut
        rw [Real.tan_arctan, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos hpos] at htan
        linarith [hdiff y]
      · have := not_lt.mp hpos; have := inner_lt_one_of_ne_sphere hyx; nlinarith [hdiff y]
  · have hdist : t ≤ Real.pi / 2 := by
      rw [← Metric.sphericalDist_polarSphere_self p θ ht.1.le ht.2.le,
        Metric.mem_sphericalVoronoiCell.mp hmem]
      exact Metric.sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hT _
    have hnot_le := not_le.mpr hgt
    rw [Metric.voronoiRadius_def, dite_eq_left hTne, le_min_iff, Finset.le_inf'_iff,
      not_and_or] at hnot_le
    obtain ⟨y', hy', hy'_lt⟩ : ∃ y' ∈ T, (if 0 < ⟪((θ : (ℝ ∙ p.1)ᗮ) : E), y'.1⟫ then
        Real.arctan ((1 - ⟪p.1, y'.1⟫) / ⟪((θ : (ℝ ∙ p.1)ᗮ) : E), y'.1⟫) else Real.pi / 2) < t := by
      rcases hnot_le with hpi | hex; · exact absurd hdist hpi
      · push Not at hex; exact hex
    have hpos : 0 < ⟪((θ : (ℝ ∙ p.1)ᗮ) : E), y'.1⟫ := by
      by_contra hnp; rw [ite_eq_right hnp] at hy'_lt; linarith [hdist]
    rw [ite_eq_left hpos] at hy'_lt
    rcases hdist.eq_or_lt with rfl | ht2
    · have hle := (Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hp).mp hmem y' hy'
      rw [Metric.inner_polarSphere_self, Metric.coe_polarSphere, Real.cos_pi_div_two, zero_smul,
        zero_add, Real.sin_pi_div_two, one_smul] at hle; linarith
    · have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht2⟩
      have htan := Real.strictMonoOn_tan ⟨Real.neg_pi_div_two_lt_arctan _,
        Real.arctan_lt_pi_div_two _⟩ ⟨by linarith [ht.1, Real.pi_pos], ht2⟩ hy'_lt
      rw [Real.tan_arctan, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hpos hcos] at htan
      linarith [hdiff y', (Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hp).mp hmem y' hy']

private lemma setIntegral_sphericalVoronoiCell_polar (hn : 2 ≤ n) {T : Finset S₁}
    (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ Metric.openHemisphere v.1) {p : S₁} (hp : p ∈ T)
    {g : ℝ → ℝ} (hg : MonotoneOn g (Icc 0 (Real.pi / 2))) :
    ∫ u in Metric.sphericalVoronoiCell T p, g (Metric.sphericalDist u p)
        ∂(volume : Measure E).toSphere =
      ∫ θ : Metric.sphere (0 : (ℝ ∙ p.1)ᗮ) 1,
        ∫ t in (0 : ℝ)..(Metric.voronoiRadius T p θ), g t * Real.sin t ^ (n - 2)
          ∂volume ∂(volume : Measure (ℝ ∙ p.1)ᗮ).toSphere := by
  have hd : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hn
  have hm := (Metric.isClosed_sphericalVoronoiCell T p).measurableSet
  let f : S₁ → ℝ := fun u ↦ clampHalf g (Metric.sphericalDist u p)
  have hf_int : Integrable f (volume : Measure E).toSphere := Integrable.of_bound
    (((Monotone.measurable (fun _ _ hab ↦ hg (clampHalf_mem _) (clampHalf_mem _)
      (max_le_max_left 0 (min_le_min_right _ hab)))).comp (Metric.continuous_sphericalDist.comp
        (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable)
    (max |g 0| |g (Real.pi / 2)|) (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs]; exact abs_clampHalf_le hg _)
  have hcongr : ∫ u in Metric.sphericalVoronoiCell T p, g (Metric.sphericalDist u p)
        ∂(volume : Measure E).toSphere =
      ∫ u in Metric.sphericalVoronoiCell T p, f u ∂(volume : Measure E).toSphere :=
    setIntegral_congr_fun hm fun u hu ↦ (clampHalf_eq ⟨Metric.sphericalDist_nonneg u p, by
      rw [Metric.mem_sphericalVoronoiCell.mp hu]
      exact Metric.sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hT u⟩).symm
  rw [hcongr, ← integral_indicator hm, Metric.integral_toSphere_eq_integral_polar hd p
    (hf_int.indicator hm), finrank_euclideanSpace_fin]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_); dsimp only
  set r := Metric.voronoiRadius T p θ; have hr := Metric.voronoiRadius_mem_Icc T p θ
  have hae : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) Real.pi → Real.sin t ^ (n - 2) •
      (Metric.sphericalVoronoiCell T p).indicator f (Metric.polarSphere p (θ, t)) =
      (Ioo (0 : ℝ) r).indicator (fun t ↦ g t * Real.sin t ^ (n - 2)) t := by
    filter_upwards [(measure_mono_null (fun t ht ↦ by simpa using ht)
      (Real.volume_singleton (a := r)) : ∀ᵐ t : ℝ ∂volume, t ≠ r)] with t htr ht
    rcases lt_or_gt_of_ne htr with hlt | hgt
    · rw [indicator_of_mem ((voronoiRadius_polar_spec hT hp θ ht).1 hlt),
        indicator_of_mem (⟨ht.1, hlt⟩ : t ∈ Ioo (0 : ℝ) r),
        show f (Metric.polarSphere p (θ, t)) = g t by
          dsimp only [f]; rw [Metric.sphericalDist_polarSphere_self p θ ht.1.le ht.2.le]
          exact clampHalf_eq ⟨ht.1.le, hlt.le.trans hr.2⟩, smul_eq_mul, mul_comm]
    · rw [indicator_of_notMem ((voronoiRadius_polar_spec hT hp θ ht).2 hgt),
        indicator_of_notMem (fun h : t ∈ Ioo (0 : ℝ) r ↦ not_lt.mpr h.2.le hgt), smul_zero]
  rw [setIntegral_congr_ae measurableSet_Ioo hae, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo_right (by linarith [hr.2, Real.pi_pos])),
    intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo]

private lemma sin_pow_pos (k : ℕ) {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ Real.pi / 2) :
    0 < ∫ t in a..b, Real.sin t ^ k :=
  intervalIntegral.integral_pos hab (Real.continuous_sin.pow k).continuousOn
    (fun t ht ↦ pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (ha.trans ht.1.le)
      (by linarith [ht.2, hb, Real.pi_pos])) k)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
      pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])) k⟩

private lemma integral_mul_sin_pow_mono (k : ℕ) {g : ℝ → ℝ}
    (hg : MonotoneOn g (Icc 0 (Real.pi / 2))) {a b : ℝ}
    (ha : a ∈ Icc 0 (Real.pi / 2)) (hb : b ∈ Icc 0 (Real.pi / 2)) (hab : a ≤ b) :
    g a * ∫ t in a..b, Real.sin t ^ k ≤ ∫ t in a..b, g t * Real.sin t ^ k ∧
      ∫ t in a..b, g t * Real.sin t ^ k ≤ g b * ∫ t in a..b, Real.sin t ^ k := by
  have hsn (t) (ht : t ∈ Icc a b) : 0 ≤ Real.sin t ^ k := pow_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (ha.1.trans ht.1) (by linarith [ht.2, hb.2, Real.pi_pos])) k
  have hsin :=
    (by fun_prop : Continuous fun t ↦ Real.sin t ^ k).intervalIntegrable a b (μ := volume)
  refine ⟨?_, ?_⟩ <;> rw [← intervalIntegral.integral_const_mul]
  · exact intervalIntegral.integral_mono_on hab (hsin.const_mul _)
      (intervalIntegrable_halfPi k hg ha hb) fun t ht ↦
        mul_le_mul_of_nonneg_right (hg ha ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ ht.1) (hsn t ht)
  · exact intervalIntegral.integral_mono_on hab (intervalIntegrable_halfPi k hg ha hb)
      (hsin.const_mul _) fun t ht ↦
        mul_le_mul_of_nonneg_right (hg ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ hb ht.2) (hsn t ht)

private lemma weighted_integral_le_of_monotoneOn (k : ℕ) {g : ℝ → ℝ}
    (hg : MonotoneOn g (Icc 0 (Real.pi / 2))) {a : ℝ} (ha : a ∈ Icc 0 (Real.pi / 2)) :
    (∫ t in (0 : ℝ)..a, g t * Real.sin t ^ k) * (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ k) ≤
      (∫ t in (0 : ℝ)..(Real.pi / 2), g t * Real.sin t ^ k) *
        (∫ t in (0 : ℝ)..a, Real.sin t ^ k) := by
  have hsin : Continuous fun t ↦ Real.sin t ^ k := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_halfPi k hg ⟨le_rfl, by positivity⟩ ha)
      (intervalIntegrable_halfPi k hg ha ⟨by positivity, le_rfl⟩),
    ← intervalIntegral.integral_add_adjacent_intervals (hsin.intervalIntegrable 0 a (μ := volume))
      (hsin.intervalIntegrable a (Real.pi / 2) (μ := volume))]
  have hA1 := (integral_mul_sin_pow_mono k hg ⟨le_rfl, by positivity⟩ ha ha.1).2
  have hA2 := (integral_mul_sin_pow_mono k hg ha ⟨by positivity, le_rfl⟩ ha.2).1
  have hS1 : 0 ≤ ∫ t in (0 : ℝ)..a, Real.sin t ^ k := intervalIntegral.integral_nonneg ha.1
    fun _ ht ↦ pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1
      (by linarith [ht.2, ha.2, Real.pi_pos])) k
  have hS2 : 0 ≤ ∫ t in a..(Real.pi / 2), Real.sin t ^ k := intervalIntegral.integral_nonneg ha.2
    fun _ ht ↦ pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (ha.1.trans ht.1)
      (by linarith [ht.2, Real.pi_pos])) k
  nlinarith

private lemma weighted_integral_lt_of_strictMonoOn (k : ℕ) {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Icc 0 (Real.pi / 2))) {a : ℝ} (ha0 : 0 < a) (hapi : a < Real.pi / 2) :
    (∫ t in (0 : ℝ)..a, g t * Real.sin t ^ k) * (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ k) <
      (∫ t in (0 : ℝ)..(Real.pi / 2), g t * Real.sin t ^ k) *
        (∫ t in (0 : ℝ)..a, Real.sin t ^ k) := by
  have ha : a ∈ Icc 0 (Real.pi / 2) := ⟨ha0.le, hapi.le⟩
  have ha2 : a / 2 ∈ Icc 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hm := hg.monotoneOn; have hsin : Continuous fun t ↦ Real.sin t ^ k := by fun_prop
  have hS1 := sin_pow_pos k ha0 le_rfl hapi.le; have hS2 := sin_pow_pos k hapi ha0.le le_rfl
  have hS1a := sin_pow_pos k (by linarith : 0 < a / 2) le_rfl ha2.2
  have h1 := (integral_mul_sin_pow_mono k hm ⟨le_rfl, by positivity⟩ ha2 ha2.1).2
  have h2 := (integral_mul_sin_pow_mono k hm ha2 ha (by linarith)).2
  have hA1 : ∫ t in (0 : ℝ)..a, g t * Real.sin t ^ k < g a * ∫ t in (0 : ℝ)..a, Real.sin t ^ k := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_halfPi k hm ⟨le_rfl, by positivity⟩ ha2)
        (intervalIntegrable_halfPi k hm ha2 ha),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hsin.intervalIntegrable 0 (a / 2) (μ := volume))
        (hsin.intervalIntegrable (a / 2) a (μ := volume))]
    linarith [mul_lt_mul_of_pos_right (hg ha2 ha (by linarith)) hS1a]
  have hA2 := (integral_mul_sin_pow_mono k hm ha ⟨by positivity, le_rfl⟩ ha.2).1
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_halfPi k hm ⟨le_rfl, by positivity⟩ ha)
      (intervalIntegrable_halfPi k hm ha ⟨by positivity, le_rfl⟩),
    ← intervalIntegral.integral_add_adjacent_intervals (hsin.intervalIntegrable 0 a (μ := volume))
      (hsin.intervalIntegrable a (Real.pi / 2) (μ := volume))]
  nlinarith

private lemma continuous_voronoi_radial_integral (T : Finset S₁) (p : S₁) (k : ℕ) {g : ℝ → ℝ}
    (hg : MonotoneOn g (Icc 0 (Real.pi / 2))) :
    Continuous fun θ : Metric.sphere (0 : (ℝ ∙ p.1)ᗮ) 1 ↦
      ∫ t in (0 : ℝ)..(Metric.voronoiRadius T p θ), g t * Real.sin t ^ k := by
  rw [show (fun θ : Metric.sphere (0 : (ℝ ∙ p.1)ᗮ) 1 ↦
        ∫ t in (0 : ℝ)..(Metric.voronoiRadius T p θ), g t * Real.sin t ^ k) =
      fun θ ↦ ∫ t in (0 : ℝ)..(Metric.voronoiRadius T p θ), clampHalf g t * Real.sin t ^ k from
    funext fun θ ↦ intervalIntegral.integral_congr fun t ht ↦ by
      have hr := Metric.voronoiRadius_mem_Icc T p θ
      rw [uIcc_of_le hr.1] at ht; rw [clampHalf_eq ⟨ht.1, ht.2.trans hr.2⟩]]
  exact (intervalIntegral.continuous_primitive (fun _ _ ↦
    (integrableOn_clampHalf_sin_pow k hg measure_Icc_lt_top).intervalIntegrable) 0).comp
    (Metric.continuous_voronoiRadius T p)

/-- If `y ≠ p` and `y ≠ -p` on `S^{n-1}`, some unit vector `θ ∈ (ℝ ∙ p)ᗮ` has `0 < ⟪θ, y⟫`. -/
theorem exists_orth_inner_pos {p y : S₁} (hy1 : y ≠ p) (hy2 : y ≠ -p) :
    ∃ θ : Metric.sphere (0 : (ℝ ∙ p.1)ᗮ) 1, 0 < ⟪((θ : (ℝ ∙ p.1)ᗮ) : E), y.1⟫ := by
  let v : (ℝ ∙ p.1)ᗮ := ⟨y.1 - ⟪p.1, y.1⟫ • p.1,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <| by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere p, one_pow, mul_one, sub_self]⟩
  have hv_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr fun hv0 ↦ by
    have hy_eq : y.1 = ⟪p.1, y.1⟫ • p.1 := sub_eq_zero.mp hv0
    have hnorm := norm_eq_of_mem_sphere y
    rw [hy_eq, norm_smul, norm_eq_of_mem_sphere p, mul_one, Real.norm_eq_abs] at hnorm
    rcases eq_or_eq_neg_of_abs_eq hnorm with h1 | h2
    · exact hy1 (Subtype.ext (by rw [hy_eq, h1, one_smul]))
    · exact hy2 (Subtype.ext (by rw [hy_eq, h2, neg_smul, one_smul, coe_neg_sphere]))
  have hv_in : ⟪(v : E), y.1⟫ = ‖(v : E)‖ ^ 2 := by
    conv_lhs => rw [show y.1 = ⟪p.1, y.1⟫ • p.1 + (v : E) by simp only [v, add_sub_cancel]]
    rw [inner_add_right, real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.2, mul_zero, zero_add,
      real_inner_self_eq_norm_sq]
  refine ⟨⟨‖(v : E)‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      Submodule.norm_coe, inv_mul_cancel₀ (by simpa only [Submodule.norm_coe] using hv_pos.ne')]⟩,
    ?_⟩
  change 0 < ⟪‖(v : E)‖⁻¹ • (v : E), y.1⟫
  rwa [real_inner_smul_left, hv_in, sq, ← mul_assoc, inv_mul_cancel₀ hv_pos.ne', one_mul]

/-- A hemisphere-blocking finite subset `T ⊆ {p, -p}` containing `p` equals `antipodalPair p`. -/
theorem eq_antipodalPair_of_subset {T : Finset S₁}
    (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ Metric.openHemisphere v.1) {p : S₁} (hp : p ∈ T)
    (hsub : ∀ y ∈ T, y = p ∨ y = -p) : T = Metric.antipodalPair p := by
  have hneg : -p ∈ T := by
    obtain ⟨y, hyT, hynot⟩ := Set.not_subset.mp (hT p)
    rcases hsub y (Finset.mem_coe.mp hyT) with rfl | hny
    · exact absurd (Metric.mem_openHemisphere.mpr <| by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, one_pow]; exact zero_lt_one) hynot
    · rw [hny] at hyT; exact Finset.mem_coe.mp hyT
  ext y; rw [Metric.mem_antipodalPair]
  exact ⟨hsub y, fun h ↦ h.elim (fun hy ↦ hy ▸ hp) (fun hy ↦ hy ▸ hneg)⟩

/-- Intersection of unit balls at `-(1 - r) • q` over `q ∈ antipodalPair e` equals `lensBody`. -/
theorem coe_iInter_antipodalPair {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 1) (e : S₁) :
    (⋂ q ∈ Metric.antipodalPair e, Metric.closedBall (-(1 - r) • q.1) 1) =
      (lensBody 1 0 e r zero_lt_one hr0 hr : Set E) := by
  rw [coe_lensBody]; ext x
  simp only [Set.mem_iInter, Metric.mem_antipodalPair, Metric.mem_closedBall, dist_eq_norm,
    zero_add, zero_sub, div_one, Set.mem_inter_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ q hq ↦ ?_⟩
  · have h1 := h e (Or.inl rfl); have h2 := h (-e) (Or.inr rfl); rw [coe_neg_sphere] at h2
    exact ⟨by rwa [show x - (1 - r) • e.1 = x - -(1 - r) • (-e.1) by module],
      by rwa [show x - -((1 - r) • e.1) = x - -(1 - r) • e.1 by module]⟩
  · rcases hq with hqe | hqe
    · rwa [hqe, show x - -(1 - r) • e.1 = x - -((1 - r) • e.1) by module]
    · rw [hqe, coe_neg_sphere, show x - -(1 - r) • (-e.1) = x - (1 - r) • e.1 by module]; exact h1

/-- Translation decomposition `lensBody lam o e r = o +ᵥ lensBody lam 0 e r`. -/
theorem lensBody_vadd_zero {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r) (hr : r ≤ 1 / lam)
    (o : E) (e : S₁) : lensBody lam o e r hlam hr0 hr = o +ᵥ lensBody lam 0 e r hlam hr0 hr := by
  apply SetLike.coe_injective; ext x
  rw [ConvexBody.coe_vadd, Set.mem_vadd_set, coe_lensBody, coe_lensBody]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨x - o, ⟨?_, ?_⟩, by simp⟩, fun ⟨y, ⟨h1, h2⟩, hyx⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, show x - o - (0 + (1 / lam - r) • e.1) =
      x - (o + (1 / lam - r) • e.1) by abel]; exact Metric.mem_closedBall.mp h1
  · rw [Metric.mem_closedBall, dist_eq_norm, show x - o - (0 - (1 / lam - r) • e.1) =
      x - (o - (1 / lam - r) • e.1) by abel]; exact Metric.mem_closedBall.mp h2
  · rw [← hyx, Metric.mem_closedBall, dist_eq_norm, vadd_eq_add,
      show o + y - (o + (1 / lam - r) • e.1) = y - (0 + (1 / lam - r) • e.1) by abel]
    exact Metric.mem_closedBall.mp h1
  · rw [← hyx, Metric.mem_closedBall, dist_eq_norm, vadd_eq_add,
      show o + y - (o - (1 / lam - r) • e.1) = y - (0 - (1 / lam - r) • e.1) by abel]
    exact Metric.mem_closedBall.mp h2

/-- Two $1$-convex lenses of equal inradius `r` have equal `intrinsicVolume 1`. -/
theorem intrinsicVolume_one_lensBody_eq (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 1)
    (o₁ o₂ : E) (e₁ e₂ : S₁) : (lensBody 1 o₁ e₁ r zero_lt_one hr0 hr).intrinsicVolume 1 =
      (lensBody 1 o₂ e₂ r zero_lt_one hr0 hr).intrinsicVolume 1 := by
  have hr1 : r ≤ 1 := by simpa using hr
  have hd : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hn
  rw [lensBody_vadd_zero zero_lt_one hr0 hr o₁ e₁, lensBody_vadd_zero zero_lt_one hr0 hr o₂ e₂,
    ConvexBody.intrinsicVolume_vadd, ConvexBody.intrinsicVolume_vadd,
    intrinsicVolume_one_eq_integral (by omega), intrinsicVolume_one_eq_integral (by omega)]
  congr 1; simp_rw [innerSupportFun_lensBody_zero zero_lt_one hr0 hr]
  rw [Metric.integral_antipodalDist_eq hd e₁ (monotoneOn_lensSupportProfile hr0 hr1),
    Metric.integral_antipodalDist_eq hd e₂ (monotoneOn_lensSupportProfile hr0 hr1)]

/-! ### Section 1: Voronoi-Cell Average Inequality and Rigidity (`\label{Claim:M}`) -/

/-- The spherical Voronoi cell of `p` with respect to `{p, -p}` is the closed hemisphere centered
at `p`. -/
theorem sphericalVoronoiCell_antipodalPair_eq_closedHemisphere (p : S₁) :
    Metric.sphericalVoronoiCell (Metric.antipodalPair p) p = Metric.closedHemisphere p.1 := by
  ext u; rw [Metric.mem_sphericalVoronoiCell_iff_forall_inner_le
    (Metric.mem_antipodalPair.mpr (Or.inl rfl)), Metric.mem_closedHemisphere]
  refine ⟨fun h ↦ by
      have hneg := h (-p) (Metric.mem_antipodalPair.mpr (Or.inr rfl))
      rw [coe_neg_sphere, inner_neg_right] at hneg; linarith,
    fun hu y hy ↦ by
      rcases Metric.mem_antipodalPair.mp hy with rfl | rfl
      · exact le_rfl
      · rw [coe_neg_sphere, inner_neg_right]; linarith⟩

/-- When `T` is not contained in any open hemisphere, every Voronoi cell of `p ∈ T` lies inside
the closed hemisphere centered at `p`. -/
theorem sphericalVoronoiCell_subset_closedHemisphere {T : Finset S₁}
    (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ Metric.openHemisphere v.1) (p : S₁) :
    Metric.sphericalVoronoiCell T p ⊆ Metric.closedHemisphere p.1 := fun u hu ↦ by
  rw [Metric.mem_closedHemisphere, ← Metric.sphericalDist_le_pi_div_two_iff,
    Metric.mem_sphericalVoronoiCell.mp hu]
  exact Metric.sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hT u

/-- Every spherical Voronoi cell of `p ∈ T` has strictly positive spherical measure (`1 ≤ n`). -/
theorem measureReal_sphericalVoronoiCell_pos (hn : 1 ≤ n) {T : Finset S₁} {p : S₁} (hp : p ∈ T) :
    0 < (volume : Measure E).toSphere.real (Metric.sphericalVoronoiCell T p) := by
  classical
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let σ := (volume : Measure E).toSphere
  let U : Set S₁ := ⋂ q ∈ T.filter (· ≠ p), {u : S₁ | ⟪u.1, q.1⟫ < ⟪u.1, p.1⟫}
  have hU_open : IsOpen U := isOpen_biInter_finset fun _ _ ↦
    isOpen_lt (continuous_subtype_val.inner continuous_const)
      (continuous_subtype_val.inner continuous_const)
  have hpU : p ∈ U := by
    simp only [U, Set.mem_iInter, Finset.mem_filter, Set.mem_ofPred_eq]
    intro q hq; rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
    exact inner_lt_one_of_ne_sphere hq.2
  have hU_sub : U ⊆ Metric.sphericalVoronoiCell T p := fun u hu ↦
    (Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hp).mpr fun q hq ↦ by
      by_cases hqp : q = p; · subst hqp; exact le_rfl
      · simp only [U, Set.mem_iInter, Finset.mem_filter, Set.mem_ofPred_eq] at hu
        exact (hu q ⟨hq, hqp⟩).le
  exact (ENNReal.toReal_pos (hU_open.measure_pos σ ⟨p, hpU⟩).ne' (measure_ne_top σ U)).trans_le
    (measureReal_mono hU_sub (measure_ne_top σ _))

private lemma voronoiCell_lensBody_polar (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    {T : Finset S₁} (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ Metric.openHemisphere v.1)
    {p : S₁} (hp : p ∈ T) :
    let σ := (volume : Measure E).toSphere
    let NFi := Metric.sphericalVoronoiCell T p
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
    ∫ u in NFi, L.innerSupportFun u.1 ∂σ =
        ∫ θ : Metric.sphere (0 : (ℝ ∙ p.1)ᗮ) 1,
          ∫ t in (0 : ℝ)..(Metric.voronoiRadius T p θ),
            lensSupportProfile r t * Real.sin t ^ (n - 2)
              ∂volume ∂(volume : Measure (ℝ ∙ p.1)ᗮ).toSphere ∧
      σ.real NFi =
        ∫ θ : Metric.sphere (0 : (ℝ ∙ p.1)ᗮ) 1,
          ∫ t in (0 : ℝ)..(Metric.voronoiRadius T p θ), (1 : ℝ) * Real.sin t ^ (n - 2)
            ∂volume ∂(volume : Measure (ℝ ∙ p.1)ᗮ).toSphere := by
  intro σ NFi L; dsimp only [σ]
  have hr1 : r ≤ 1 / 1 := hr.trans_eq (div_one (1 : ℝ)).symm
  have hL_on (u : S₁) (hu : u ∈ NFi) :
      L.innerSupportFun u.1 = lensSupportProfile r (Metric.sphericalDist u p) := by
    have hue : 0 ≤ ⟪u.1, p.1⟫ :=
      Metric.mem_closedHemisphere.mp (sphericalVoronoiCell_subset_closedHemisphere hT p hu)
    rw [innerSupportFun_lensBody_zero zero_lt_one hr0 hr1 p u,
      Metric.antipodalDist_eq_arccos_abs_inner, abs_of_nonneg hue, Metric.sphericalDist_def]
  refine ⟨?_, ?_⟩
  · rw [setIntegral_congr_fun (Metric.isClosed_sphericalVoronoiCell T p).measurableSet hL_on,
      setIntegral_sphericalVoronoiCell_polar hn hT hp (monotoneOn_lensSupportProfile hr0 hr)]
  · rw [show (volume : Measure E).toSphere.real NFi =
          ∫ _ in NFi, (1 : ℝ) ∂(volume : Measure E).toSphere by
        rw [setIntegral_const, smul_eq_mul, mul_one],
      setIntegral_sphericalVoronoiCell_polar hn hT hp (monotoneOn_const (c := (1 : ℝ)))]

private lemma orth_nontrivial (hn : 2 ≤ n) (p : S₁) : Nontrivial (ℝ ∙ p.1)ᗮ := by
  have hW_pos : 0 < Module.finrank ℝ (ℝ ∙ p.1)ᗮ := by
    have hsum := (ℝ ∙ p.1).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (ne_zero_of_mem_sphere one_ne_zero p),
      finrank_euclideanSpace_fin] at hsum; omega
  exact Module.nontrivial_of_finrank_pos hW_pos

private lemma lensBody_closedHemisphere_avg (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (p : S₁) :
    let σ := (volume : Measure E).toSphere
    let NF := Metric.sphericalVoronoiCell (Metric.antipodalPair p) p
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
    (∫ u in NF, L.innerSupportFun u.1 ∂σ) / σ.real NF =
        (∫ u : S₁, L.innerSupportFun u.1 ∂σ) / σ.real Set.univ ∧
      (∫ u in NF, L.innerSupportFun u.1 ∂σ) / σ.real NF =
        (∫ t in (0 : ℝ)..(Real.pi / 2), lensSupportProfile r t * Real.sin t ^ (n - 2)) /
          (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (n - 2)) := by
  intro σ NF L; dsimp only [σ]
  have hr1 : r ≤ 1 / 1 := hr.trans_eq (div_one (1 : ℝ)).symm
  have hd : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hn
  have : Nontrivial (ℝ ∙ p.1)ᗮ := orth_nontrivial hn p
  let σW := (volume : Measure (ℝ ∙ p.1)ᗮ).toSphere
  have hcW_pos : 0 < σW.real Set.univ := by
    obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ p.1)ᗮ); have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    exact ENNReal.toReal_pos (isOpen_univ.measure_pos σW ⟨⟨‖w‖⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
        inv_mul_cancel₀ hw_pos.ne']⟩, Set.mem_univ _⟩).ne' (measure_ne_top σW _)
  have hrad_ant (θ : Metric.sphere (0 : (ℝ ∙ p.1)ᗮ) 1) :
      Metric.voronoiRadius (Metric.antipodalPair p) p θ = Real.pi / 2 := by
    rw [Metric.voronoiRadius_def, dite_eq_left (Metric.antipodalPair_nonempty p)]
    refine le_antisymm (min_le_left _ _) (le_min le_rfl ?_)
    rw [Finset.le_inf'_iff]; intro y hy
    have h0 : ⟪((θ : (ℝ ∙ p.1)ᗮ) : E), y.1⟫ = 0 := by
      rcases Metric.mem_antipodalPair.mp hy with rfl | rfl
      · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp θ.1.2
      · simp [coe_neg_sphere, Submodule.mem_orthogonal_singleton_iff_inner_left.mp θ.1.2]
    simp [h0]
  obtain ⟨hL_NF, hNF_vol⟩ := voronoiCell_lensBody_polar hn hr0 hr
    (Metric.antipodalPair_not_subset_openHemisphere p) (Metric.mem_antipodalPair.mpr (Or.inl rfl))
  simp_rw [hrad_ant, one_mul, integral_const, smul_eq_mul] at hL_NF hNF_vol
  have hL_full : ∫ u : S₁, L.innerSupportFun u.1 ∂(volume : Measure E).toSphere =
      2 * TauCeti.roundSphereVolume (n - 2) *
        ∫ t in (0 : ℝ)..(Real.pi / 2), lensSupportProfile r t * Real.sin t ^ (n - 2) := by
    have hL_supp (u : S₁) :
        L.innerSupportFun u.1 = lensSupportProfile r (Metric.antipodalDist p u) :=
      innerSupportFun_lensBody_zero zero_lt_one hr0 hr1 p u
    simp_rw [hL_supp]
    simpa only [finrank_euclideanSpace_fin] using
      Metric.integral_antipodalDist_eq hd p (monotoneOn_lensSupportProfile hr0 hr)
  have hU_full : (volume : Measure E).toSphere.real Set.univ =
      2 * TauCeti.roundSphereVolume (n - 2) *
        ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (n - 2) := by
    simpa only [one_mul, integral_const, smul_eq_mul, mul_one, finrank_euclideanSpace_fin,
      Measure.real] using Metric.integral_antipodalDist_eq hd p (h := fun _ ↦ (1 : ℝ))
      monotoneOn_const
  have hS_pos := sin_pow_pos (n - 2) (by positivity) le_rfl le_rfl
  have hrsv := TauCeti.roundSphereVolume_pos (n - 2)
  have hF : (∫ u in NF, L.innerSupportFun u.1 ∂(volume : Measure E).toSphere) /
      (volume : Measure E).toSphere.real NF =
      (∫ t in (0 : ℝ)..(Real.pi / 2), lensSupportProfile r t * Real.sin t ^ (n - 2)) /
        ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (n - 2) := by
    rw [hL_NF, hNF_vol]; change (σW.real Set.univ * _) / (σW.real Set.univ * _) = _
    field_simp [hcW_pos.ne', hS_pos.ne']
  refine ⟨hF.trans ?_, hF⟩; rw [hL_full, hU_full]; field_simp [hrsv.ne', hS_pos.ne']

/-- On the closed hemisphere `N_F = sphericalVoronoiCell (antipodalPair p) p`, the average support
function of the centered $1$-convex lens `L = lensBody 1 0 p r` equals the mixed-volume ratio
`V(L, B, ..., B) / V(B, ..., B)`. -/
theorem integral_closedHemisphere_lensBody_div_eq (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ 1) (p : S₁) :
    let σ := (volume : Measure E).toSphere
    let NF := Metric.sphericalVoronoiCell (Metric.antipodalPair p) p
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
    (∫ u in NF, L.innerSupportFun u.1 ∂σ) / σ.real NF =
        L.quermassintegralMixed (n - 1) / (ConvexBody.unitBall n).quermassintegralMixed (n - 1) ∧
      (∫ u in NF, L.innerSupportFun u.1 ∂σ) / σ.real NF =
        ConvexBody.mixedVolume (fun i : Fin n ↦ if i.1 = 0 then L else ConvexBody.unitBall n) /
          ConvexBody.mixedVolume (fun _ : Fin n ↦ ConvexBody.unitBall n) := by
  intro σ NF L; dsimp only [σ]
  have hm_pos : 0 < (volume : Measure E).toSphere.real Set.univ := by
    rw [ConvexBody.toSphere_volume_real_univ n]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (ConvexBody.unitBallVol_pos n)
  have hB_int : ∫ u : S₁, (ConvexBody.unitBall n).innerSupportFun u.1
        ∂(volume : Measure E).toSphere = (volume : Measure E).toSphere.real Set.univ := by
    simp only [ConvexBody.innerSupportFun_unitBall, norm_eq_of_mem_sphere, integral_const,
      smul_eq_mul, mul_one, Measure.real]
  have hquerm : (∫ u : S₁, L.innerSupportFun u.1 ∂(volume : Measure E).toSphere) /
        (volume : Measure E).toSphere.real Set.univ =
      L.quermassintegralMixed (n - 1) / (ConvexBody.unitBall n).quermassintegralMixed (n - 1) := by
    rw [ConvexBody.quermassintegralMixed_pred_eq_integral (by omega : 1 ≤ n),
      ConvexBody.quermassintegralMixed_pred_eq_integral (by omega : 1 ≤ n), hB_int]
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), hm_pos.ne']
  have hmv_L : L.quermassintegralMixed (n - 1) =
      ConvexBody.mixedVolume (fun i : Fin n ↦ if i.1 = 0 then L else ConvexBody.unitBall n) := by
    rw [ConvexBody.quermassintegralMixed_def]; congr 1; funext i
    simp [show i.1 + (n - 1) < n ↔ i.1 = 0 by omega]
  have hmv_B : (ConvexBody.unitBall n).quermassintegralMixed (n - 1) =
      ConvexBody.mixedVolume (fun _ : Fin n ↦ ConvexBody.unitBall n) := by
    rw [ConvexBody.quermassintegralMixed_def]; congr 1; funext i; simp
  have hratio := (lensBody_closedHemisphere_avg hn hr0 hr p).1
  exact ⟨hratio.trans hquerm, hratio.trans (hquerm.trans (by rw [hmv_L, hmv_B]))⟩

/-- Voronoi-cell average inequality for the lens support function: the average of
`L.innerSupportFun` on `N_{F_i}` is at most its average on the hemisphere `N_F`, with equality
for `r < 1` iff `N_{F_i} = N_F`. -/
theorem voronoiCell_lensBody_average_le (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    {T : Finset S₁} (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ Metric.openHemisphere v.1)
    {p : S₁} (hp : p ∈ T) :
    let σ := (volume : Measure E).toSphere
    let NFi := Metric.sphericalVoronoiCell T p
    let NF := Metric.sphericalVoronoiCell (Metric.antipodalPair p) p
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
    (∫ u in NFi, L.innerSupportFun u.1 ∂σ) / σ.real NFi ≤
        (∫ u in NF, L.innerSupportFun u.1 ∂σ) / σ.real NF ∧
      ∫ u in NFi, L.innerSupportFun u.1 ∂σ ≤
        ((∫ u in NF, L.innerSupportFun u.1 ∂σ) / σ.real NF) * σ.real NFi ∧
      (r < 1 → ((∫ u in NFi, L.innerSupportFun u.1 ∂σ) / σ.real NFi =
        (∫ u in NF, L.innerSupportFun u.1 ∂σ) / σ.real NF ↔ NFi = NF)) := by
  intro σ NFi NF L; dsimp only [σ]
  have hNFi_pos : 0 < (volume : Measure E).toSphere.real NFi :=
    measureReal_sphericalVoronoiCell_pos (by omega) hp
  let Ih (θ : Metric.sphere (0 : (ℝ ∙ p.1)ᗮ) 1) :=
    ∫ t in (0 : ℝ)..(Metric.voronoiRadius T p θ), lensSupportProfile r t * Real.sin t ^ (n - 2)
  let Is (θ : Metric.sphere (0 : (ℝ ∙ p.1)ᗮ) 1) :=
    ∫ t in (0 : ℝ)..(Metric.voronoiRadius T p θ), (1 : ℝ) * Real.sin t ^ (n - 2)
  obtain ⟨hL_int, hNFi_vol⟩ := voronoiCell_lensBody_polar hn hr0 hr hT hp
  set S_half := ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (n - 2)
  have hS_pos : 0 < S_half := sin_pow_pos (n - 2) (by positivity) le_rfl le_rfl
  set F := (∫ t in (0 : ℝ)..(Real.pi / 2), lensSupportProfile r t * Real.sin t ^ (n - 2)) / S_half
  have hNF_avg : (∫ u in NF, L.innerSupportFun u.1 ∂(volume : Measure E).toSphere) /
      (volume : Measure E).toSphere.real NF = F := (lensBody_closedHemisphere_avg hn hr0 hr p).2
  have hc_h : Continuous Ih :=
    continuous_voronoi_radial_integral T p (n - 2) (monotoneOn_lensSupportProfile hr0 hr)
  have hc_s : Continuous Is :=
    continuous_voronoi_radial_integral T p (n - 2) (monotoneOn_const (c := (1 : ℝ)))
  have hundiv : ∫ u in NFi, L.innerSupportFun u.1 ∂(volume : Measure E).toSphere ≤
      ((∫ u in NF, L.innerSupportFun u.1 ∂(volume : Measure E).toSphere) /
        (volume : Measure E).toSphere.real NF) * (volume : Measure E).toSphere.real NFi := by
    rw [hNF_avg, hL_int, hNFi_vol, ← integral_const_mul]
    refine integral_mono (integrable_sphere_of_continuous hc_h)
      (integrable_sphere_of_continuous (continuous_const.mul hc_s)) fun θ ↦ ?_
    simpa only [F, Is, Ih, one_mul, div_mul_eq_mul_div] using (le_div_iff₀ hS_pos).mpr
      (weighted_integral_le_of_monotoneOn (n - 2) (monotoneOn_lensSupportProfile hr0 hr)
        (Metric.voronoiRadius_mem_Icc T p θ))
  refine ⟨(div_le_iff₀ hNFi_pos).mpr hundiv, hundiv, fun hr_lt ↦ ⟨fun heq ↦ ?_, fun hN_eq ↦ by
    rw [hN_eq]⟩⟩
  have hrad (θ₀ : Metric.sphere (0 : (ℝ ∙ p.1)ᗮ) 1) :
      Metric.voronoiRadius T p θ₀ = Real.pi / 2 := by
    by_contra hne; have : Nontrivial (ℝ ∙ p.1)ᗮ := orth_nontrivial hn p
    let σW := (volume : Measure (ℝ ∙ p.1)ᗮ).toSphere; let gap := fun θ ↦ F * Is θ - Ih θ
    have hgap_cont : Continuous gap := (continuous_const.mul hc_s).sub hc_h
    have hgap_zero : ∫ θ, gap θ ∂σW = 0 := by
      have hmul : ∫ θ, (F * Is θ) ∂σW = ∫ θ, Ih θ ∂σW := by
        rw [integral_const_mul, ← hNFi_vol, ← hL_int, ← hNF_avg, ← heq,
          div_mul_cancel₀ _ hNFi_pos.ne']
      rw [show (∫ θ, gap θ ∂σW) = (∫ θ, (F * Is θ) ∂σW) - ∫ θ, Ih θ ∂σW from
        integral_sub (integrable_sphere_of_continuous (continuous_const.mul hc_s))
          (integrable_sphere_of_continuous hc_h), hmul, sub_self]
    have hgap_pos : 0 < gap θ₀ := sub_pos.mpr <| by
      dsimp only [F, Is, Ih]
      simpa only [one_mul, div_mul_eq_mul_div] using (lt_div_iff₀ hS_pos).mpr
        (weighted_integral_lt_of_strictMonoOn (n - 2) (strictMonoOn_lensSupportProfile hr0 hr_lt)
          (Metric.voronoiRadius_pos T p θ₀)
          (lt_of_le_of_ne (Metric.voronoiRadius_mem_Icc T p θ₀).2 hne))
    have hU_open : IsOpen {θ | gap θ₀ / 2 < gap θ} := isOpen_lt continuous_const hgap_cont
    have hU_pos : 0 < σW.real {θ | gap θ₀ / 2 < gap θ} := ENNReal.toReal_pos
      (hU_open.measure_pos σW ⟨θ₀, show gap θ₀ / 2 < gap θ₀ by linarith⟩).ne' (measure_ne_top σW _)
    have hgap_nn (θ) : 0 ≤ gap θ := sub_nonneg.mpr <| by
      dsimp only [F, Is, Ih]
      simpa only [one_mul, div_mul_eq_mul_div] using (le_div_iff₀ hS_pos).mpr
        (weighted_integral_le_of_monotoneOn (n - 2) (monotoneOn_lensSupportProfile hr0 hr)
          (Metric.voronoiRadius_mem_Icc T p θ))
    have h1 : (gap θ₀ / 2) * σW.real {θ | gap θ₀ / 2 < gap θ} ≤
        ∫ θ in {θ | gap θ₀ / 2 < gap θ}, gap θ ∂σW :=
      (by rw [setIntegral_const, smul_eq_mul, mul_comm] :
        (gap θ₀ / 2) * σW.real {θ | gap θ₀ / 2 < gap θ} =
          ∫ _ in {θ | gap θ₀ / 2 < gap θ}, (gap θ₀ / 2) ∂σW).trans_le <|
        setIntegral_mono_on (integrableOn_const (measure_ne_top σW _))
          (integrable_sphere_of_continuous hgap_cont).integrableOn hU_open.measurableSet
          fun _ hθ ↦ le_of_lt hθ
    have h2 : ∫ θ in {θ | gap θ₀ / 2 < gap θ}, gap θ ∂σW ≤ ∫ θ, gap θ ∂σW :=
      setIntegral_le_integral (integrable_sphere_of_continuous
        (μ := (volume : Measure (ℝ ∙ p.1)ᗮ)) hgap_cont) (ae_of_all _ hgap_nn)
    linarith [mul_pos (half_pos hgap_pos) hU_pos]
  have hT_eq : T = Metric.antipodalPair p := eq_antipodalPair_of_subset hT hp fun y hy ↦ by
    by_contra hnot; push Not at hnot
    obtain ⟨θ, hθy⟩ := exists_orth_inner_pos hnot.1 hnot.2
    have hTne : T.Nonempty := ⟨p, hp⟩
    have hle : Real.pi / 2 ≤ Metric.voronoiRadius T p θ := (hrad θ).ge
    rw [Metric.voronoiRadius_def, dite_eq_left hTne, le_min_iff, Finset.le_inf'_iff] at hle
    have hcut := hle.2 y hy; rw [ite_eq_left hθy] at hcut
    linarith [Real.arctan_lt_pi_div_two ((1 - ⟪p.1, y.1⟫) / ⟪((θ : (ℝ ∙ p.1)ᗮ) : E), y.1⟫)]
  dsimp only [NFi, NF]; rw [hT_eq]

private lemma setIntegral_le_lensBody_of_subset_iInter {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    {T : Finset S₁} (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ Metric.openHemisphere v.1)
    {K : ConvexBody E}
    (hK : (K : Set E) ⊆ ⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1) {p : S₁} (hp : p ∈ T) :
    let σ := (volume : Measure E).toSphere
    let NFi := Metric.sphericalVoronoiCell T p
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
    ∫ u in NFi, K.innerSupportFun u.1 ∂σ ≤ ∫ u in NFi, L.innerSupportFun u.1 ∂σ := by
  intro σ NFi L
  have hr1 : r ≤ 1 / 1 := hr.trans_eq (div_one (1 : ℝ)).symm
  refine setIntegral_mono_on
    (integrable_sphere_of_continuous (continuous_innerSupportFun_sphere K)).integrableOn
    (integrable_sphere_of_continuous (continuous_innerSupportFun_sphere L)).integrableOn
    (Metric.isClosed_sphericalVoronoiCell T p).measurableSet fun u hu ↦ ?_
  have hue : 0 ≤ ⟪u.1, p.1⟫ :=
    Metric.mem_closedHemisphere.mp (sphericalVoronoiCell_subset_closedHemisphere hT p hu)
  calc K.innerSupportFun u.1
      ≤ lensSupportProfile r (Metric.sphericalDist u p) :=
        innerSupportFun_le_lensSupportProfile_of_subset_iInter hr0 hr hT hK hp hue
    _ = L.innerSupportFun u.1 := by
        rw [innerSupportFun_lensBody_zero zero_lt_one hr0 hr1 p u,
          Metric.antipodalDist_eq_arccos_abs_inner, abs_of_nonneg hue, Metric.sphericalDist_def]

/-- **Voronoi-cell average comparison**: for `2 ≤ n`, `0 < r ≤ 1`, a finite hemisphere-blocking
set `T ⊆ S^{n-1}`, `K ⊆ ⋂ q ∈ T, closedBall (-(1 - r) • q) 1`, and `p ∈ T`, the average of
`K.innerSupportFun` over `N_{F_i} = sphericalVoronoiCell T p` is at most the average of
`L.innerSupportFun` over `N_F = sphericalVoronoiCell (antipodalPair p) p` (equal to
`V(L, B, ..., B) / V(B, ..., B)`), along with the un-divided integral inequality. -/
theorem voronoiCell_average_support_le_lensBody (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    {T : Finset S₁} (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ Metric.openHemisphere v.1)
    {K : ConvexBody E}
    (hK : (K : Set E) ⊆ ⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1) {p : S₁} (hp : p ∈ T) :
    let σ := (volume : Measure E).toSphere
    let NFi := Metric.sphericalVoronoiCell T p
    let NF := Metric.sphericalVoronoiCell (Metric.antipodalPair p) p
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
    0 < σ.real NFi ∧ 0 < σ.real NF ∧
      (∫ u in NFi, K.innerSupportFun u.1 ∂σ) / σ.real NFi ≤
        (∫ u in NF, L.innerSupportFun u.1 ∂σ) / σ.real NF ∧
      (∫ u in NF, L.innerSupportFun u.1 ∂σ) / σ.real NF =
        L.quermassintegralMixed (n - 1) / (ConvexBody.unitBall n).quermassintegralMixed (n - 1) ∧
      (∫ u in NF, L.innerSupportFun u.1 ∂σ) / σ.real NF =
        ConvexBody.mixedVolume (fun i : Fin n ↦ if i.1 = 0 then L else ConvexBody.unitBall n) /
          ConvexBody.mixedVolume (fun _ : Fin n ↦ ConvexBody.unitBall n) ∧
      ∫ u in NFi, K.innerSupportFun u.1 ∂σ ≤
        (L.quermassintegralMixed (n - 1) / (ConvexBody.unitBall n).quermassintegralMixed (n - 1)) *
          σ.real NFi := by
  intro σ NFi NF L
  have hNFi_pos : 0 < σ.real NFi := measureReal_sphericalVoronoiCell_pos (by omega) hp
  have hNF_pos : 0 < σ.real NF :=
    measureReal_sphericalVoronoiCell_pos (by omega) (Metric.mem_antipodalPair.mpr (Or.inl rfl))
  have hK_le_L := setIntegral_le_lensBody_of_subset_iInter hr0 hr hT hK hp
  obtain ⟨hM2_div, hM2_undiv, _⟩ := voronoiCell_lensBody_average_le hn hr0 hr hT hp
  obtain ⟨h_querm, h_mv⟩ := integral_closedHemisphere_lensBody_div_eq hn hr0 hr p
  exact ⟨hNFi_pos, hNF_pos, (div_le_div_iff_of_pos_right hNFi_pos).mpr hK_le_L |>.trans hM2_div,
    h_querm, h_mv, h_querm ▸ (hK_le_L.trans hM2_undiv)⟩

/-- **Equality rigidity in Voronoi-cell average comparison**: when `0 < r < 1` and
`K = ⋂ q ∈ T, closedBall (-(1 - r) • q) 1`, equality holds iff `N_{F_i} = N_F`. -/
theorem voronoiCell_average_support_eq_lensBody_iff (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {T : Finset S₁}
    (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ Metric.openHemisphere v.1) {K : ConvexBody E}
    (hK_eq : (K : Set E) = ⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1)
    {p : S₁} (hp : p ∈ T) :
    let σ := (volume : Measure E).toSphere
    let NFi := Metric.sphericalVoronoiCell T p
    let NF := Metric.sphericalVoronoiCell (Metric.antipodalPair p) p
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr1.le.trans_eq (div_one (1 : ℝ)).symm)
    (∫ u in NFi, K.innerSupportFun u.1 ∂σ) / σ.real NFi =
      (∫ u in NF, L.innerSupportFun u.1 ∂σ) / σ.real NF ↔ NFi = NF := by
  intro σ NFi NF L
  have hr : r ≤ 1 := hr1.le; have hr_div1 : r ≤ 1 / 1 := hr.trans_eq (div_one (1 : ℝ)).symm
  have hNFi_pos : 0 < σ.real NFi := measureReal_sphericalVoronoiCell_pos (by omega) hp
  obtain ⟨hM2_div, _, hM2_iff⟩ := voronoiCell_lensBody_average_le hn hr0 hr hT hp
  have hK_le_L := setIntegral_le_lensBody_of_subset_iInter hr0 hr hT hK_eq.subset hp
  constructor
  · intro heq
    exact (hM2_iff hr1).mp (le_antisymm hM2_div
      (heq ▸ (div_le_div_iff_of_pos_right hNFi_pos).mpr hK_le_L))
  · intro hN_eq
    have hT_eq : T = Metric.antipodalPair p := eq_antipodalPair_of_subset hT hp fun y hy ↦ by
      by_contra hnot; push Not at hnot
      obtain ⟨θ, hθy⟩ := exists_orth_inner_pos hnot.1 hnot.2
      let u : S₁ := ⟨((θ : (ℝ ∙ p.1)ᗮ) : E), by
        rw [mem_sphere_zero_iff_norm, Submodule.norm_coe]; exact norm_eq_of_mem_sphere θ⟩
      have hup : ⟪u.1, p.1⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp θ.1.2
      have hu_nf : u ∈ NF := by
        rw [show NF = Metric.closedHemisphere p.1 from
            sphericalVoronoiCell_antipodalPair_eq_closedHemisphere p,
          Metric.mem_closedHemisphere, hup]
      have huy := (Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hp).mp (hN_eq ▸ hu_nf) y hy
      linarith
    have hKL : K = L :=
      SetLike.coe_injective (hK_eq.trans (hT_eq ▸ coe_iInter_antipodalPair hr0 hr_div1 p))
    rw [hKL, hN_eq]


end WithDim

/-! ### Section 2: Non-Vacuity Witness in $\mathbb{R}^2$ -/

section Witnesses

/-- Non-vacuity witness in `ℝ²`: positive spherical measure and exact hemisphere equality for
`antipodalPair e₀` on `lensBody 1 0 e₀ (1 / 2)`. -/
theorem voronoiCell_antipodal_finTwo_witness :
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real
      (Metric.sphericalVoronoiCell (Metric.antipodalPair e₀) e₀) ∧
      Metric.sphericalVoronoiCell (Metric.antipodalPair e₀) e₀ = Metric.closedHemisphere e₀.1 := by
  intro e₀
  exact ⟨measureReal_sphericalVoronoiCell_pos (by decide)
      (Metric.mem_antipodalPair.mpr (Or.inl rfl)),
    sphericalVoronoiCell_antipodalPair_eq_closedHemisphere e₀⟩

end Witnesses
end Papers.arxiv_2511_11901
end
