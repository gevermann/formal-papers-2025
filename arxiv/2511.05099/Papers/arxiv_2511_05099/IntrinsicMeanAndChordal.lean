module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Optimal
   Quantization on Spherical Surfaces: Continuous and Discrete Models -- A Beginner-Friendly
   Expository Study", arXiv:2511.05099, https://arxiv.org/abs/2511.05099. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05099.MeasureScalingAndDirac
public import Papers.arxiv_2511_05099.OneDimQuantization
public import PaperLib.Geometry.Sphere.SlerpDeriv
public import PaperLib.Geometry.Sphere.ProjectiveDistance

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intrinsic Fréchet Means, First-Order Stationarity, and Chordal Comparison

Formalization of Section 1.8.2 part 2, Section 1.12 (`\eqref{eq:intrinsic-stationarity}`, lines
782–826), Remark 7.2.1 (lines 1219–1221), and Section 11 (lines 1405–1406) of Mrinal Kanti
Roychowdhury, *Optimal Quantization on Spherical Surfaces: Continuous and Discrete Models -- A
Beginner-Friendly Expository Study* (`arXiv:2511.05099`, staged TeX dated 2025-12-24), verified
with standard Lean axioms.

## Main declarations

* **Isometry equivariance & continuous triangle boundary (Section 1.8.2)**:
  `frechetSqFun_map_isometryEquiv`, `isFrechetMean_map_isometryEquiv`,
  `isFrechetMean_iff_of_map_eq`, `isFrechetMean_fixed_of_symmetry`, `cyclicCoordIsometry`,
  `octantTriangleBoundaryMeasure`, `isProbabilityMeasure_octantTriangleBoundaryMeasure`,
  `example_spherical_triangle_boundary`.
* **Intrinsic first-order stationarity, small-ball uniqueness, & coincidence/non-coincidence
  (Section 1.8.2 & Section 1.12)**: `intrinsic_stationarity_of_localMin`,
  `intrinsic_stationarity_of_min`, `intrinsic_stationarity_of_closedSphericalCap`,
  `isOptimalNMeans_voronoiCell_intrinsic_stationarity`, `intrinsic_stationarity_of_min_at`,
  `symmetric_arc_extrinsic_eq_intrinsic`, `extrinsic_ne_intrinsic_two_point`,
  `frechetSqFun_geodesic_midpoint_lt_of_mem_ball`, `frechetSqFun_strictly_better_in_closedBall`,
  `isFrechetMean_unique_of_closedBall`, `existsUnique_isFrechetMean_of_closedBall`,
  `erratum_small_ball_extrinsic_ne_intrinsic`.
* **Chordal vs. geodesic distance & optimal set shift (Remark 7.2.1 & Section 11)**:
  `chordalDist_eq_two_mul_radius_mul_sin`, `chordalDist_le_sphericalDist`,
  `chordalDist_lt_sphericalDist`, `chordal_sphericalDist_sub_le`,
  `chordal_sphericalDist_second_order`, `chordal_vs_geodesic_distinct_optimal_mean`.

## Source correspondence

* **Example 1.8.2 (Spherical triangle boundary)**: `cyclicCoordIsometry`,
  `octantTriangleBoundaryMeasure`, `example_spherical_triangle_boundary`.
* **Section 1.8 & Section 1.12 (`\eqref{eq:intrinsic-stationarity}`, small-ball convexity &
  coincidence/non-coincidence)**: `intrinsic_stationarity_of_localMin`,
  `intrinsic_stationarity_of_min`, `intrinsic_stationarity_of_closedSphericalCap`,
  `isOptimalNMeans_voronoiCell_intrinsic_stationarity`, `intrinsic_stationarity_of_min_at`,
  `frechetSqFun_geodesic_midpoint_lt_of_mem_ball`, `frechetSqFun_strictly_better_in_closedBall`,
  `isFrechetMean_unique_of_closedBall`, `existsUnique_isFrechetMean_of_closedBall`,
  `symmetric_arc_extrinsic_eq_intrinsic`, `extrinsic_ne_intrinsic_two_point`,
  `erratum_small_ball_extrinsic_ne_intrinsic`.
* **Remark 7.2.1 & Section 11**: `chordalDist_eq_two_mul_radius_mul_sin`,
  `chordalDist_le_sphericalDist`, `chordalDist_lt_sphericalDist`, `chordal_sphericalDist_sub_le`,
  `chordal_sphericalDist_second_order`, `chordal_vs_geodesic_distinct_optimal_mean`.

## Formalization Notes

* **Section 1.12 Bullet 1 (`erratum_small_ball_extrinsic_ne_intrinsic`, lines 807–811)**: Bullet 1
  claims that extrinsic and intrinsic centroids coincide when the conditional support over a
  Voronoi cell lies in a sufficiently small geodesic ball (due to strict convexity of the
  intrinsic Fréchet functional). While strict midpoint convexity and uniqueness of the intrinsic
  Fréchet mean hold on balls of radius `< π / 4` (`isFrechetMean_unique_of_closedBall`), the
  two-point distribution `(3 / 4) δ_{(1, 0, 0)} + (1 / 4) δ_{geoS2 0 ε}` with `ε = min δ (π / 4)`
  lies inside `Metric.ball (geoS2 0 (ε / 2)) δ` for any `δ > 0` (`n = 1` Voronoi cell `univ`),
  yet `q_ext ≠ q_int` (`erratum_small_ball_extrinsic_ne_intrinsic`).
-/

public section
noncomputable section

namespace Papers.arxiv_2511_05099

open Filter Metric MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace Real Papers.arxiv_2511_05099

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := GeodesicUnitSphere E3

private lemma arccos_cos_abs {t : ℝ} (ht : t ∈ Icc (-π) π) : Real.arccos (Real.cos t) = |t| := by
  rcases le_total 0 t with h | h <;> [rw [abs_of_nonneg h, Real.arccos_cos h ht.2];
    rw [abs_of_nonpos h, ← Real.cos_neg t, Real.arccos_cos (by linarith) (by linarith [ht.1])]]
private lemma dist_geoS2_eq_abs {α β : ℝ} (h : α - β ∈ Icc (-π) π) :
    dist (geoS2 0 α) (geoS2 0 β) = |α - β| := by rw [dist_geoS2]; simpa using arccos_cos_abs h
private lemma sum_sq_toVec_eq_one (a : S2) : a.toVec 0 ^ 2 + a.toVec 1 ^ 2 + a.toVec 2 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq a.toVec
  rw [GeodesicUnitSphere.norm_toVec, Fin.sum_univ_three] at h; simpa using h.symm
private lemma sum_toVec_le_sqrt_three (a : S2) : a.toVec 0 + a.toVec 1 + a.toVec 2 ≤ √3 :=
  Real.le_sqrt_of_sq_le <| by
    have hnorm := sum_sq_toVec_eq_one a; nlinarith [sq_nonneg (a.toVec 0 - a.toVec 1),
      sq_nonneg (a.toVec 1 - a.toVec 2), sq_nonneg (a.toVec 2 - a.toVec 0)]
private lemma geodesicUnitSphere_ext_toVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : GeodesicUnitSphere E} (h : a.toVec = b.toVec) : a = b :=
  GeodesicUnitSphere.ext <| Subtype.ext <| by simpa [GeodesicUnitSphere.toVec_def] using h
private lemma val_eq_neg_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : GeodesicUnitSphere E} : a.val = -b.val ↔ b = -a :=
  ⟨fun h ↦ GeodesicUnitSphere.ext ((neg_neg b.val).symm.trans (congrArg (-·) h.symm)),
   fun h ↦ by rw [h, GeodesicUnitSphere.val_neg, neg_neg]⟩
private lemma aesm_dist_sq {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (a : M) : AEStronglyMeasurable (fun x : M ↦ dist x a ^ 2) μ :=
  ((continuous_id.dist continuous_const).pow 2).measurable.aestronglyMeasurable
private lemma inner_toVec_eq_cos_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : GeodesicUnitSphere E) : ⟪x.toVec, y.toVec⟫_ℝ = Real.cos (dist x y) := by
  rw [dist_geodesicUnitSphere_eq_arccos, Real.cos_arccos (inner_geodesicUnitSphere_mem_Icc x y).1
    (inner_geodesicUnitSphere_mem_Icc x y).2]
private lemma continuous_toVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Continuous (fun x : GeodesicUnitSphere E ↦ x.toVec) := Metric.continuous_iff.2 fun x ε hε ↦
  ⟨ε, hε, fun y hy ↦ ((sq_le_sq₀ dist_nonneg dist_nonneg).1 <| by
    have h2 := Real.cos_two_mul' (dist y x / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h2
    rw [dist_eq_norm, norm_sub_sq_real, y.norm_toVec, x.norm_toVec, inner_toVec_eq_cos_dist, h2]
    nlinarith [Real.sin_sq_add_cos_sq (dist y x / 2),
      sq_le_sq.2 (Real.abs_sin_le_abs (x := dist y x / 2))]).trans_lt hy⟩
private lemma integrable_dist_sq_geo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure (GeodesicUnitSphere E)) [IsFiniteMeasure μ] (a : GeodesicUnitSphere E) :
    Integrable (fun x : GeodesicUnitSphere E ↦ dist x a ^ 2) μ := Integrable.of_bound
  (aesm_dist_sq μ a) (π ^ 2) (ae_of_all _ fun x ↦ by
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using
      pow_le_pow_left₀ dist_nonneg (dist_geodesicUnitSphere_le_pi x a) 2)
private lemma continuous_geoS2_of {φ θ : ℝ → ℝ} (hφ : Continuous φ) (hθ : Continuous θ) :
    Continuous (fun t : ℝ ↦ geoS2 (φ t) (θ t)) := continuous_iff_continuousAt.2 fun t₀ ↦
  Metric.continuousAt_iff.2 fun ε hε ↦ by
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 ((by fun_prop : Continuous fun t ↦ Real.arccos
      (Real.sin (φ t) * Real.sin (φ t₀) + Real.cos (φ t) * Real.cos (φ t₀) *
      Real.cos (θ t - θ t₀))).continuousAt) ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩; have hbt := hb ht
    simp only [sub_self, Real.cos_zero, mul_one, ← sq, Real.sin_sq_add_cos_sq, Real.arccos_one,
      Real.dist_eq, sub_zero, abs_of_nonneg (Real.arccos_nonneg _)] at hbt
    simpa [dist_geoS2] using hbt
private lemma continuous_nonneg_eq_zero_left {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hf : Continuous f)
    (hnn : ∀ t ∈ Icc 0 b, 0 ≤ f t) (hint : ∫ t in (0 : ℝ)..b, f t = 0) : f 0 = 0 :=
  Measure.eqOn_Icc_of_ae_eq (μ := volume) hb.ne ((Measure.restrict_congr_set
    (Ioc_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := b))).symm ▸
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hb.le
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hnn t ⟨ht.1.le, ht.2⟩)
      (hf.intervalIntegrable 0 b)).1 hint) hf.continuousOn continuousOn_const ⟨le_rfl, hb.le⟩
private lemma frechetSqFun_two_dirac {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [MeasurableSingletonClass M] {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (x₀ x₁ a : M) :
    frechetSqFun (ENNReal.ofReal w₀ • .dirac x₀ + ENNReal.ofReal w₁ • .dirac x₁) a =
      w₀ * dist x₀ a ^ 2 + w₁ * dist x₁ a ^ 2 := by
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ ![w₀, w₁] i := fun i _ ↦ by
    fin_cases i <;> assumption
  simpa [Fin.sum_univ_two] using frechetSqFun_finset_dirac Finset.univ ![w₀, w₁] hw ![x₀, x₁] a
private lemma quantizationError_one_eq_of_min {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (q₀ : M)
    (hmin : ∀ a : M, frechetSqFun μ q₀ ≤ frechetSqFun μ a)
    (huniq : ∀ a : M, frechetSqFun μ a ≤ frechetSqFun μ q₀ → a = q₀) :
    quantizationError 1 μ = frechetSqFun μ q₀ ∧
      ∀ α : Finset M, IsOptimalNMeans 1 μ α ↔ α = {q₀} := by
  have : Nonempty M := ⟨q₀⟩
  have hdist (a : M) : distortionError μ {a} = frechetSqFun μ a :=
    (distortionError_singleton μ a).trans (frechetSqFun_eq_integral_dist_sq μ a).symm
  have hc1 {α : Finset M} (hα : α.Nonempty) (hc : α.card ≤ 1) : ∃ a, α = {a} :=
    Finset.card_eq_one.1 (le_antisymm hc (Finset.one_le_card.2 hα))
  have hq : quantizationError 1 μ = frechetSqFun μ q₀ := le_antisymm
    ((quantizationError_le_distortionError ⟨q₀, by simp⟩ (by simp)).trans_eq (hdist q₀)) <| by
      rw [← quantErrorOrder_two_eq_quantizationError]; refine (le_quantErrorOrder_iff le_rfl).2
        fun α hα hc ↦ ?_; obtain ⟨a, rfl⟩ := hc1 hα hc
      rw [distortionOrder_two_eq_distortionError, hdist]; exact hmin a
  exact ⟨hq, fun α ↦ by rw [isOptimalNMeans_iff_distortionError_eq_quantizationError]; exact
    ⟨fun ⟨hα, hc, he⟩ ↦ by obtain ⟨a, rfl⟩ := hc1 hα hc; rw [hdist, hq] at he; rw [huniq a he.le],
     fun h ↦ h ▸ ⟨⟨q₀, by simp⟩, by simp, (hdist q₀).trans hq.symm⟩⟩⟩
private lemma two_point_weighted_radial_vec :
    ‖(WithLp.toLp 2 ![3 / 4, 1 / 4, 0] : E3)‖ = √10 / 4 ∧
      (1 / ‖(WithLp.toLp 2 ![3 / 4, 1 / 4, 0] : E3)‖) •
        (WithLp.toLp 2 ![3 / 4, 1 / 4, 0] : E3) = WithLp.toLp 2 ![3 / √10, 1 / √10, 0] := by
  have hn : ‖(WithLp.toLp 2 ![3 / 4, 1 / 4, 0] : E3)‖ = √10 / 4 := (sq_eq_sq₀ (norm_nonneg _)
    (by positivity)).1 <| by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
  have hs10 : √10 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  exact ⟨hn, by rw [hn]; ext i; fin_cases i <;> simp; field_simp⟩

/-! ### 1. Symmetry of Fréchet Means and Continuous Spherical Triangle Boundary -/
section FrechetSymmetry
variable {M N : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N]

/-- Pushing forward a measure along `e : M ≃ᵢ N` preserves `frechetSqFun`. -/
theorem frechetSqFun_map_isometryEquiv (e : M ≃ᵢ N) (P : Measure M) (q : M) :
    frechetSqFun (P.map e) (e q) = frechetSqFun P q := by
  rw [frechetSqFun_eq_integral_dist_sq, frechetSqFun_eq_integral_dist_sq,
    integral_map e.continuous.measurable.aemeasurable (aesm_dist_sq (P.map e) (e q))]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [e.dist_eq])

/-- Isometry equivariance: `IsFrechetMean (P.map e) (e q) ↔ IsFrechetMean P q`. -/
theorem isFrechetMean_map_isometryEquiv (e : M ≃ᵢ N) (P : Measure M) (q : M) :
    IsFrechetMean (P.map e) (e q) ↔ IsFrechetMean P q := by
  simp_rw [isFrechetMean_iff]
  refine ⟨fun h q' ↦ by simpa [frechetSqFun_map_isometryEquiv] using h (e q'), fun h y ↦ ?_⟩
  rw [← e.apply_symm_apply y, frechetSqFun_map_isometryEquiv, frechetSqFun_map_isometryEquiv]
  exact h (e.symm y)

/-- If `P.map e = P`, then `IsFrechetMean P (e q) ↔ IsFrechetMean P q`. -/
theorem isFrechetMean_iff_of_map_eq (e : M ≃ᵢ M) {P : Measure M} (heP : P.map e = P) (q : M) :
    IsFrechetMean P (e q) ↔ IsFrechetMean P q := by
  rw [← isFrechetMean_map_isometryEquiv e P q, heP]

/-- If `P.map e = P` and `frechetMeanSet P = {q₀}`, then `e q₀ = q₀`. -/
theorem isFrechetMean_fixed_of_symmetry (e : M ≃ᵢ M) {P : Measure M} (heP : P.map e = P)
    {q₀ : M} (huniq : frechetMeanSet P = {q₀}) : e q₀ = q₀ :=
  mem_singleton_iff.1 (huniq ▸ isFrechetMean_iff_mem_frechetMeanSet.1
    ((isFrechetMean_iff_of_map_eq e heP q₀).2
      (isFrechetMean_iff_mem_frechetMeanSet.2 (huniq ▸ mem_singleton q₀))))
end FrechetSymmetry

private def cycLinearE3 : E3 ≃ₗᵢ[ℝ] E3 where
  toFun v := WithLp.toLp 2 ![v 1, v 2, v 0]; invFun v := WithLp.toLp 2 ![v 2, v 0, v 1]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg x)).1 <| by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change x 1 ^ 2 + x 2 ^ 2 + x 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2; ring

/-- Cyclic coordinate rotation `(x₀, x₁, x₂) ↦ (x₁, x₂, x₀)` on `GeodesicUnitSphere E3`. -/
def cyclicCoordIsometry : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)) ≃ᵢ
    GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)) where
  toFun x := ⟨cycLinearE3.sphereEquiv 1 x.val⟩
  invFun x := ⟨(cycLinearE3.sphereEquiv 1).symm x.val⟩
  left_inv x := GeodesicUnitSphere.ext ((cycLinearE3.sphereEquiv 1).symm_apply_apply x.val)
  right_inv x := GeodesicUnitSphere.ext ((cycLinearE3.sphereEquiv 1).apply_symm_apply x.val)
  isometry_toFun := isometry_iff_dist_eq.2 fun _ _ ↦ sphericalDist_sphereEquiv cycLinearE3 1 _ _

@[simp, grind =]
theorem cyclicCoordIsometry_toVec (x : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :
    (cyclicCoordIsometry x).toVec = WithLp.toLp 2 ![x.toVec 1, x.toVec 2, x.toVec 0] := by
  rw [GeodesicUnitSphere.toVec_def]; change (cycLinearE3.sphereEquiv 1 x.val : E3) = _
  rw [LinearIsometryEquiv.coe_sphereEquiv_apply, GeodesicUnitSphere.toVec_def]; rfl

/-- Uniform arc-length probability measure on the first-octant spherical triangle boundary. -/
def octantTriangleBoundaryMeasure : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
  ENNReal.ofReal (1 / 3 : ℝ) • ((uniformArcMeasure (π / 2)).map (fun t ↦ geoS2 0 t) +
    (uniformArcMeasure (π / 2)).map (fun t ↦ geoS2 t (π / 2)) +
    (uniformArcMeasure (π / 2)).map (fun t ↦ geoS2 (π / 2 - t) 0))

theorem octantTriangleBoundaryMeasure_def : octantTriangleBoundaryMeasure =
    ENNReal.ofReal (1 / 3 : ℝ) • ((uniformArcMeasure (π / 2)).map (fun t ↦ geoS2 0 t) +
      (uniformArcMeasure (π / 2)).map (fun t ↦ geoS2 t (π / 2)) +
      (uniformArcMeasure (π / 2)).map (fun t ↦ geoS2 (π / 2 - t) 0)) := (rfl)

private lemma continuous_octant_arcs : Continuous (fun t : ℝ ↦ geoS2 0 t) ∧
    Continuous (fun t : ℝ ↦ geoS2 t (π / 2)) ∧ Continuous (fun t : ℝ ↦ geoS2 (π / 2 - t) 0) :=
  ⟨continuous_geoS2_of continuous_const continuous_id, continuous_geoS2_of continuous_id
    continuous_const, continuous_geoS2_of (continuous_const.sub continuous_id) continuous_const⟩

/-- `octantTriangleBoundaryMeasure` is a probability measure on `GeodesicUnitSphere E3`. -/
theorem isProbabilityMeasure_octantTriangleBoundaryMeasure :
    IsProbabilityMeasure octantTriangleBoundaryMeasure where
  measure_univ := by
    have hp := isProbabilityMeasure_uniformArcMeasure (by positivity : (0 : ℝ) < π / 2)
    obtain ⟨h0, h1, h2⟩ := continuous_octant_arcs
    simp only [octantTriangleBoundaryMeasure_def, smul_apply, add_apply, Measure.map_apply
      h0.measurable .univ, Measure.map_apply h1.measurable .univ, Measure.map_apply h2.measurable
      .univ, preimage_univ, hp.measure_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 + 1 = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

private lemma arccosSq_strictConvexOn :
    StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ Real.arccos x ^ 2) := by
  have hsqrt x (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2))
      (-x / √(1 - x ^ 2)) x := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).sqrt
    (by dsimp; nlinarith [hx.1, hx.2])).congr_deriv (by simp; ring)
  have hnum_pos x (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < √(1 - x ^ 2) - x * Real.arccos x := by
    let N : ℝ → ℝ := fun t ↦ √(1 - t ^ 2) - t * Real.arccos t
    have hanti : StrictAntiOn N (Icc (-1 : ℝ) 1) := strictAntiOn_of_deriv_neg (convex_Icc (-1) 1)
      (by fun_prop) fun y hy ↦ by
        rw [interior_Icc] at hy; have hd : HasDerivAt N (-Real.arccos y) y :=
          ((hsqrt y hy).sub ((hasDerivAt_id y).mul (Real.hasDerivAt_arccos hy.1.ne'
            hy.2.ne))).congr_deriv (by simp only [id_eq]; field_simp; ring)
        rw [hd.deriv]; linarith [Real.arccos_pos.2 hy.2]
    linarith [hanti ⟨hx.1.le, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2, show N 1 = 0 by simp [N]]
  exact strictConvexOn_of_deriv2_pos (convex_Icc (-1) 1)
    (Real.continuous_arccos.pow 2).continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hs : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 hpos
      have hd2 : HasDerivAt (fun t ↦ -2 * Real.arccos t / √(1 - t ^ 2))
          (2 * (√(1 - x ^ 2) - x * Real.arccos x) / ((1 - x ^ 2) * √(1 - x ^ 2))) x :=
        (((Real.hasDerivAt_arccos hx.1.ne' hx.2.ne).const_mul (-2)).div (hsqrt x hx)
          hs.ne').congr_deriv (by field_simp; rw [Real.sq_sqrt hpos.le])
      have hev : deriv (fun t : ℝ ↦ Real.arccos t ^ 2) =ᶠ[𝓝 x]
          fun t ↦ -2 * Real.arccos t / √(1 - t ^ 2) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
          (((Real.hasDerivAt_arccos hy.1.ne' hy.2.ne).pow 2).congr_deriv (by simp; ring)).deriv
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hev.deriv_eq, hd2.deriv]
      exact div_pos (mul_pos two_pos (hnum_pos x hx)) (mul_pos hpos hs)

private lemma arccosSq_three_jensen {a₀ a₁ a₂ : ℝ} (ha₀ : a₀ ∈ Icc (-1 : ℝ) 1)
    (ha₁ : a₁ ∈ Icc (-1 : ℝ) 1) (ha₂ : a₂ ∈ Icc (-1 : ℝ) 1) :
    Real.arccos ((a₀ + a₁ + a₂) / 3) ^ 2 ≤
        (1 / 3 : ℝ) * (Real.arccos a₀ ^ 2 + Real.arccos a₁ ^ 2 + Real.arccos a₂ ^ 2) ∧
      ((1 / 3 : ℝ) * (Real.arccos a₀ ^ 2 + Real.arccos a₁ ^ 2 + Real.arccos a₂ ^ 2) =
          Real.arccos ((a₀ + a₁ + a₂) / 3) ^ 2 → a₀ = a₁ ∧ a₁ = a₂) := by
  let f : ℝ → ℝ := fun x ↦ Real.arccos x ^ 2
  have hsc : StrictConvexOn ℝ (Icc (-1 : ℝ) 1) f := arccosSq_strictConvexOn
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin 3)), (![a₀, a₁, a₂] i) ∈ Icc (-1 : ℝ) 1 :=
    fun i _ ↦ by fin_cases i <;> assumption
  have hsum (g : ℝ → ℝ) :
      (∑ i : Fin 3, (1 / 3 : ℝ) • g (![a₀, a₁, a₂] i)) = (g a₀ + g a₁ + g a₂) / 3 := by
    simp [Fin.sum_univ_three]; ring
  have hle := hsc.convexOn.map_sum_le (w := fun _ ↦ 1 / 3) (fun _ _ ↦ by norm_num) (by simp) hp
  rw [hsum (fun x ↦ x), hsum f] at hle; refine ⟨by linarith, fun heq ↦ ?_⟩; by_contra hnot
  have hlt := hsc.map_sum_lt (w := fun _ ↦ 1 / 3) (fun _ _ ↦ by norm_num) (by simp) hp <| by
    by_cases h01 : a₀ = a₁ <;> [exact ⟨1, by simp, 2, by simp, fun h ↦ hnot ⟨h01, h⟩⟩;
      exact ⟨0, by simp, 1, by simp, h01⟩]
  rw [hsum (fun x ↦ x), hsum f] at hlt; linarith

private lemma integral_uniformArc_map_dist_sq {γ : ℝ → S2} (hγ : Continuous γ) (a : S2) :
    Integrable (fun x ↦ dist x a ^ 2) ((uniformArcMeasure (π / 2)).map γ) ∧
      ∫ x, dist x a ^ 2 ∂((uniformArcMeasure (π / 2)).map γ) =
        (π / 2)⁻¹ * ∫ t in (0 : ℝ)..(π / 2), dist (γ t) a ^ 2 := by
  have hpi2 : (0 : ℝ) < π / 2 := by positivity
  have : IsFiniteMeasure ((uniformArcMeasure (π / 2)).map γ) := ⟨by
    rw [Measure.map_apply hγ.measurable .univ, preimage_univ,
      (isProbabilityMeasure_uniformArcMeasure hpi2).measure_univ]; exact ENNReal.one_lt_top⟩
  exact ⟨integrable_dist_sq_geo _ a, by
    rw [integral_map hγ.measurable.aemeasurable (aesm_dist_sq _ a),
      integral_uniformArcMeasure hpi2]⟩

/-- **Continuous spherical triangle boundary**:
`octantTriangleBoundaryMeasure` is a probability measure invariant under `cyclicCoordIsometry`,
and `aStar = (1 / √3, 1 / √3, 1 / √3)` is its symmetry-fixed unique global Fréchet mean. -/
theorem example_spherical_triangle_boundary :
    let P := octantTriangleBoundaryMeasure
    IsProbabilityMeasure P ∧ P.map cyclicCoordIsometry = P ∧
    ∃ aStar : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)),
      aStar.toVec = WithLp.toLp 2 ![1 / √3, 1 / √3, 1 / √3] ∧
      cyclicCoordIsometry aStar = aStar ∧ IsFrechetMean P aStar ∧
      (∀ a : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)), IsFrechetMean P a → a = aStar) ∧
      frechetMeanSet P = {aStar} := by
  intro P; have hprob := isProbabilityMeasure_octantTriangleBoundaryMeasure
  obtain ⟨h0, h1, h2⟩ := continuous_octant_arcs
  have hmap : P.map cyclicCoordIsometry = P := by
    have hmc := cyclicCoordIsometry.continuous.measurable
    have hc (t : ℝ) : cyclicCoordIsometry (geoS2 0 t) = geoS2 (π / 2 - t) 0 ∧
        cyclicCoordIsometry (geoS2 t (π / 2)) = geoS2 0 t ∧
        cyclicCoordIsometry (geoS2 (π / 2 - t) 0) = geoS2 t (π / 2) := by
      refine ⟨?_, ?_, ?_⟩ <;> apply geodesicUnitSphere_ext_toVec <;> ext i <;> fin_cases i <;>
        simp [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    dsimp [P]; rw [octantTriangleBoundaryMeasure_def, Measure.map_smul _ hmc.aemeasurable,
      Measure.map_add _ _ hmc, Measure.map_add _ _ hmc, Measure.map_map hmc h0.measurable,
      Measure.map_map hmc h1.measurable, Measure.map_map hmc h2.measurable]
    simp_rw [Function.comp_def, fun t ↦ (hc t).1, fun t ↦ (hc t).2.1, fun t ↦ (hc t).2.2]
    congr 1; ac_rfl
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : √3 / 3 = 1 / √3 := by field_simp; rw [hsq3]
  let aStar : S2 := ⟨⟨WithLp.toLp 2 ![1 / √3, 1 / √3, 1 / √3], mem_sphere_zero_iff_norm.2 <|
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [hsq3]; norm_num⟩⟩
  have haStar_vec : aStar.toVec = WithLp.toLp 2 ![1 / √3, 1 / √3, 1 / √3] := aStar.toVec_def
  have haStar_fix : cyclicCoordIsometry aStar = aStar :=
    geodesicUnitSphere_ext_toVec (by ext i; fin_cases i <;> simp [haStar_vec])
  have hpi2 : (0 : ℝ) < π / 2 := by positivity
  let p : S2 → ℝ → ℝ := fun a t ↦ (1 / 3 : ℝ) *
    (Real.arccos (a.toVec 0 * Real.cos t + a.toVec 1 * Real.sin t) ^ 2 +
     Real.arccos (a.toVec 1 * Real.cos t + a.toVec 2 * Real.sin t) ^ 2 +
     Real.arccos (a.toVec 2 * Real.cos t + a.toVec 0 * Real.sin t) ^ 2)
  have hp_cont (a : S2) : Continuous (p a) := by dsimp [p]; fun_prop
  have hF_formula (a : S2) : frechetSqFun P a = (π / 2)⁻¹ * ∫ t in (0 : ℝ)..(π / 2), p a t := by
    have hm {γ : ℝ → S2} (hγ : Continuous γ) := integral_uniformArc_map_dist_sq hγ a
    have hi {γ : ℝ → S2} (hγ : Continuous γ) : IntervalIntegrable (fun t ↦ dist (γ t) a ^ 2)
        volume 0 (π / 2) := ((hγ.dist continuous_const).pow 2).intervalIntegrable 0 _
    dsimp [P]; rw [frechetSqFun_eq_integral_dist_sq, octantTriangleBoundaryMeasure_def,
      integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
      integral_add_measure ((hm h0).1.add_measure (hm h1).1) (hm h2).1, integral_add_measure
      (hm h0).1 (hm h1).1, (hm h0).2, (hm h1).2, (hm h2).2, ← mul_add, ← mul_add,
      ← intervalIntegral.integral_add (hi h0) (hi h1), ← intervalIntegral.integral_add
      ((hi h0).add (hi h1)) (hi h2), mul_left_comm, ← intervalIntegral.integral_const_mul]
    exact congrArg _ (intervalIntegral.integral_congr fun t _ ↦ by
      simp [p, dist_geodesicUnitSphere_eq_arccos, PiLp.inner_apply, Fin.sum_univ_three,
        Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, mul_comm, add_comm])
  have hp_star (t : ℝ) : p aStar t = Real.arccos ((Real.cos t + Real.sin t) / √3) ^ 2 := by
    dsimp [p]; simp only [haStar_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf
  have hg_nn (a : S2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (π / 2)) : 0 ≤ p a t - p aStar t := by
    let d₀ : ℝ := ⟪(geoS2 0 t).toVec, a.toVec⟫_ℝ
    let d₁ : ℝ := ⟪(geoS2 t (π / 2)).toVec, a.toVec⟫_ℝ
    let d₂ : ℝ := ⟪(geoS2 (π / 2 - t) 0).toVec, a.toVec⟫_ℝ
    have hcs : 0 ≤ Real.cos t + Real.sin t := add_nonneg
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ht.1, Real.pi_pos], ht.2⟩)
      (Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith only [ht.2, Real.pi_pos]⟩)
    have havg : (d₀ + d₁ + d₂) / 3 ≤ (Real.cos t + Real.sin t) / √3 := by
      rw [show d₀ + d₁ + d₂ = (a.toVec 0 + a.toVec 1 + a.toVec 2) * (Real.cos t + Real.sin t) by
          simp [d₀, d₁, d₂, PiLp.inner_apply, Fin.sum_univ_three, Real.cos_pi_div_two_sub,
            Real.sin_pi_div_two_sub]; ring,
        show (Real.cos t + Real.sin t) / √3 = (√3 / 3) * (Real.cos t + Real.sin t) by rw [h3]; ring]
      linarith only [mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (sum_toVec_le_sqrt_three a) (by norm_num : (0 : ℝ) ≤ 3)) hcs]
    have hsq := pow_le_pow_left₀ (Real.arccos_nonneg _) (Real.arccos_le_arccos havg) 2
    have hjen := (arccosSq_three_jensen (inner_geodesicUnitSphere_mem_Icc (geoS2 0 t) a)
      (inner_geodesicUnitSphere_mem_Icc (geoS2 t (π / 2)) a)
      (inner_geodesicUnitSphere_mem_Icc (geoS2 (π / 2 - t) 0) a)).1
    rw [show p a t = (1 / 3 : ℝ) * (Real.arccos d₀ ^ 2 + Real.arccos d₁ ^ 2 + Real.arccos d₂ ^ 2)
      by simp [p, d₀, d₁, d₂, PiLp.inner_apply, Fin.sum_univ_three, Real.cos_pi_div_two_sub,
        Real.sin_pi_div_two_sub, mul_comm, add_comm], hp_star]
    dsimp only [d₀, d₁, d₂] at hsq; linarith only [hsq, hjen]
  have hF_sub (a : S2) : frechetSqFun P a - frechetSqFun P aStar =
      (π / 2)⁻¹ * ∫ t in (0 : ℝ)..(π / 2), (p a t - p aStar t) := by
    rw [hF_formula a, hF_formula aStar, ← mul_sub, ← intervalIntegral.integral_sub
      ((hp_cont a).intervalIntegrable 0 (π / 2)) ((hp_cont aStar).intervalIntegrable 0 (π / 2))]
  have hmStar : IsFrechetMean P aStar := isFrechetMean_iff.2 fun a ↦ sub_nonneg.1 <|
    (hF_sub a).symm ▸ mul_nonneg (inv_nonneg.2 hpi2.le)
      (intervalIntegral.integral_nonneg hpi2.le fun t ht ↦ hg_nn a t ht)
  have huniq (a : S2) (ha : IsFrechetMean P a) : a = aStar := by
    have hint0 : ∫ t in (0 : ℝ)..(π / 2), (p a t - p aStar t) = 0 := (mul_eq_zero.1
      ((hF_sub a).symm.trans (sub_eq_zero.2 (le_antisymm (isFrechetMean_iff.1 ha aStar)
        (isFrechetMean_iff.1 hmStar a))))).resolve_left (inv_ne_zero hpi2.ne')
    have hg0 := continuous_nonneg_eq_zero_left hpi2 ((hp_cont a).sub (hp_cont aStar))
      (hg_nn a) hint0
    have ha_mem (i : Fin 3) : a.toVec i ∈ Icc (-1 : ℝ) 1 :=
      mem_Icc.2 (abs_le.1 ((PiLp.norm_apply_le a.toVec i).trans_eq a.norm_toVec))
    have hjen0 := arccosSq_three_jensen (ha_mem 0) (ha_mem 1) (ha_mem 2)
    have harc_sq := pow_le_pow_left₀ (Real.arccos_nonneg _) (Real.arccos_le_arccos
      ((div_le_div_of_nonneg_right (sum_toVec_le_sqrt_three a)
        (by norm_num : (0 : ℝ) ≤ 3)).trans_eq h3)) 2
    have hg0_eq : (1 / 3 : ℝ) * (Real.arccos (a.toVec 0) ^ 2 + Real.arccos (a.toVec 1) ^ 2 +
        Real.arccos (a.toVec 2) ^ 2) = Real.arccos (1 / √3) ^ 2 := by
      dsimp only [Pi.sub_apply] at hg0; rw [hp_star] at hg0; dsimp only [p] at hg0
      simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero] at hg0
      linarith only [hg0]
    obtain ⟨h01, h12⟩ := hjen0.2 (le_antisymm (hg0_eq.le.trans harc_sq) hjen0.1)
    have ha0_eq : a.toVec 0 = 1 / √3 := (Real.arccos_inj (ha_mem 0).1 (ha_mem 0).2
      (by linarith only [show (0 : ℝ) ≤ 1 / √3 by positivity])
      ((div_le_one (Real.sqrt_pos.2 (by norm_num))).2 (Real.le_sqrt_of_sq_le (by norm_num)))).1
      ((sq_eq_sq₀ (Real.arccos_nonneg _) (Real.arccos_nonneg _)).1 (by
        rw [← h12, ← h01] at hg0_eq; linarith only [hg0_eq]))
    rw [one_div] at ha0_eq; apply geodesicUnitSphere_ext_toVec; rw [haStar_vec]
    ext i; fin_cases i <;> simp <;> linarith only [h01, h12, ha0_eq]
  exact ⟨hprob, hmap, aStar, haStar_vec, haStar_fix, hmStar, huniq, by
    ext q; rw [← isFrechetMean_iff_mem_frechetMeanSet, mem_singleton_iff]
    exact ⟨huniq q, fun h ↦ h ▸ hmStar⟩⟩

/-! ### 2. Intrinsic First-Order Stationarity, Coincidence, and Non-Coincidence -/
section IntrinsicStationarity
section SphereCurve
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def geoCurve (a : GeodesicUnitSphere E) {u : E} (hu : ‖u‖ = 1) (hau : ⟪a.toVec, u⟫_ℝ = 0)
    (t : ℝ) : GeodesicUnitSphere E :=
  ⟨⟨Real.cos t • a.toVec + Real.sin t • u, mem_sphere_zero_iff_norm.2
    (norm_cos_smul_add_sin_smul_of_norm_eq zero_le_one a.norm_toVec hu hau t)⟩⟩
private lemma dist_geoCurve {a : GeodesicUnitSphere E} {u : E} (hu : ‖u‖ = 1)
    (hau : ⟪a.toVec, u⟫_ℝ = 0) {t : ℝ} (ht : t ∈ Icc (-π) π) :
    dist (geoCurve a hu hau t) a = |t| := by
  rw [dist_geodesicUnitSphere_eq_arccos, GeodesicUnitSphere.toVec_def]
  change Real.arccos ⟪Real.cos t • a.toVec + Real.sin t • u, a.toVec⟫_ℝ = |t|
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    a.norm_toVec, real_inner_comm, hau]; simpa using arccos_cos_abs ht
private lemma hasDerivAt_dist_sq_geoCurve {a x : GeodesicUnitSphere E} {u : E} (hu : ‖u‖ = 1)
    (hau : ⟪a.toVec, u⟫_ℝ = 0) (hx : x ≠ -a) : HasDerivAt
    (fun t ↦ dist x (geoCurve a hu hau t) ^ 2) (-2 * ⟪sphereLog a.val x.val, u⟫_ℝ) 0 := by
  have hγ t : (geoCurve a hu hau t).toVec = Real.cos t • a.toVec + Real.sin t • u :=
    GeodesicUnitSphere.toVec_def _
  rcases eq_or_ne x a with rfl | hne
  · rw [sphereLog_self, inner_zero_left, mul_zero]
    exact ((hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by simp)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩] with t ht
      rw [dist_comm, dist_geoCurve hu hau ⟨ht.1.le, ht.2.le⟩, sq_abs])
  · let f : ℝ → ℝ := fun t ↦ ⟪x.toVec, (geoCurve a hu hau t).toVec⟫_ℝ
    have hf0 : f 0 = ⟪x.toVec, a.toVec⟫_ℝ := by simp [f, hγ]
    have hf_ne1 : f 0 ≠ 1 := fun h1 ↦ hne <| GeodesicUnitSphere.ext <|
      (inner_unitSphere_eq_one_iff x.val a.val).1 (by simpa [f, hγ, x.toVec_def, a.toVec_def]
        using h1)
    have hf_nem1 : f 0 ≠ -1 := fun hm1 ↦ hx <| GeodesicUnitSphere.ext <|
      (inner_unitSphere_eq_neg_one_iff x.val a.val).1 (by simpa [f, hγ, x.toVec_def, a.toVec_def]
        using hm1)
    have hf_d : HasDerivAt f ⟪x.toVec, u⟫_ℝ 0 := by
      rw [show f = fun t ↦ Real.cos t * ⟪x.toVec, a.toVec⟫_ℝ + Real.sin t * ⟪x.toVec, u⟫_ℝ from
        funext fun t ↦ by simp [f, hγ, inner_add_right, real_inner_smul_right]]
      exact (((Real.hasDerivAt_cos 0).mul_const _).add
        ((Real.hasDerivAt_sin 0).mul_const _)).congr_deriv (by simp)
    have hsq_d : HasDerivAt (fun t ↦ Real.arccos (f t) ^ 2)
        (2 * Real.arccos (f 0) * (-(1 / √(1 - f 0 ^ 2)) * ⟪x.toVec, u⟫_ℝ)) 0 :=
      (((Real.hasDerivAt_arccos hf_nem1 hf_ne1).comp 0 hf_d).pow 2).congr_deriv (by simp)
    rw [show -2 * ⟪sphereLog a.val x.val, u⟫_ℝ = 2 * Real.arccos (f 0) *
        (-(1 / √(1 - f 0 ^ 2)) * ⟪x.toVec, u⟫_ℝ) by
      rw [sphereLog_of_ne_of_ne_neg (fun h ↦ hne (GeodesicUnitSphere.ext h.symm))
        (fun h ↦ hx (val_eq_neg_iff.1 h)), real_inner_smul_left, inner_sub_left,
        real_inner_smul_left, ← x.toVec_def, ← a.toVec_def, show Real.arccos ⟪a.toVec, x.toVec⟫_ℝ
        = Real.arccos (f 0) by rw [hf0, real_inner_comm], hau, mul_zero, sub_zero,
        Real.sin_arccos]; ring]
    simpa [f, dist_geodesicUnitSphere_eq_arccos] using hsq_d
end SphereCurve

section SphereLogInt
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
private lemma measurable_sphereLog (a : GeodesicUnitSphere E) :
    Measurable (fun x : GeodesicUnitSphere E ↦ sphereLog a.val x.val) := by
  let _ := Classical.decEq (GeodesicUnitSphere E)
  have h_in : Continuous (fun x : GeodesicUnitSphere E ↦ ⟪a.toVec, x.toVec⟫_ℝ) :=
    continuous_const.inner continuous_toVec
  rw [show (fun x : GeodesicUnitSphere E ↦ sphereLog a.val x.val) = fun x ↦ if x = -a then 0 else
      (1 / Real.sinc (Real.arccos ⟪a.toVec, x.toVec⟫_ℝ)) • (x.toVec - ⟪a.toVec, x.toVec⟫_ℝ •
      a.toVec) from funext fun x ↦ by by_cases h : x = -a <;> [simp [h, sphereLog_def,
      GeodesicUnitSphere.val_neg]; simp [h, sphereLog_of_ne_neg (mt val_eq_neg_iff.1 h),
      GeodesicUnitSphere.toVec_def]]]
  exact Measurable.ite isClosed_singleton.measurableSet measurable_const ((measurable_const.div
    (Real.continuous_sinc.comp (Real.continuous_arccos.comp h_in)).measurable).smul
    (continuous_toVec.measurable.sub (h_in.measurable.smul_const _)))
private lemma integrable_sphereLog (P : Measure (GeodesicUnitSphere E)) [IsFiniteMeasure P]
    (a : GeodesicUnitSphere E) :
    Integrable (fun x : GeodesicUnitSphere E ↦ sphereLog a.val x.val) P :=
  Integrable.of_bound (measurable_sphereLog a).aestronglyMeasurable π (ae_of_all _ fun x ↦ by
    by_cases h : a.val = -x.val <;> [simp [sphereLog_def, h, Real.pi_pos.le];
      exact (norm_sphereLog h).le.trans (Real.arccos_le_pi _)])
end SphereLogInt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Intrinsic first-order stationarity (local minimizer)**: if `a` is a local minimizer of
`b ↦ ∫ x in R, dist x b ^ 2 ∂P` and `∀ x ∈ R, x ≠ -a`, then `∫ x in R, sphereLog a x ∂P = 0`. -/
theorem intrinsic_stationarity_of_localMin {P : Measure (GeodesicUnitSphere E)}
    [IsFiniteMeasure P] {R : Set (GeodesicUnitSphere E)} {a : GeodesicUnitSphere E}
    (hmin : IsLocalMin (fun b : GeodesicUnitSphere E ↦ ∫ x in R, dist x b ^ 2 ∂P) a)
    (hne : ∀ x ∈ R, x ≠ -a) : ∫ x in R, Metric.sphereLog a.val x.val ∂P = 0 := by
  let glog : GeodesicUnitSphere E → E := fun x ↦ sphereLog a.val x.val
  have hint_log : Integrable glog (P.restrict R) := integrable_sphereLog (P.restrict R) a
  have horth_int (u : E) (hu : ‖u‖ = 1) (hau : ⟪a.toVec, u⟫_ℝ = 0) :
      ⟪∫ x in R, glog x ∂P, u⟫_ℝ = 0 := by
    let γ := geoCurve a hu hau
    have hγ0 : γ 0 = a := geodesicUnitSphere_ext_toVec (by simp [γ, geoCurve, a.toVec_def])
    have hγ_tend : Tendsto γ (𝓝 0) (𝓝 a) := Metric.tendsto_nhds_nhds.2 fun ε hε ↦ ⟨min ε π,
      lt_min hε Real.pi_pos, fun t ht ↦ by
        rw [Real.dist_eq, sub_zero, lt_min_iff] at ht
        rw [dist_geoCurve hu hau (abs_le.1 ht.2.le)]; exact ht.1⟩
    let F : ℝ → GeodesicUnitSphere E → ℝ := fun t x ↦ (dist x (γ t) ^ 2 - dist x a ^ 2) / t
    have hF_meas : ∀ᶠ t in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (F t) (P.restrict R) :=
      Eventually.of_forall fun t ↦ (by fun_prop : Continuous fun x : GeodesicUnitSphere E ↦
        (dist x (γ t) ^ 2 - dist x a ^ 2) / t).measurable.aestronglyMeasurable
    have hF_bound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂(P.restrict R), ‖F t x‖ ≤ 2 * π := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 Real.pi_pos,
        Real.pi_pos⟩), self_mem_nhdsWithin] with t ht ht0
      refine ae_of_all _ fun x ↦ ?_; rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 ht0),
        sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      refine mul_le_mul (by linarith [dist_geodesicUnitSphere_le_pi x (γ t),
        dist_geodesicUnitSphere_le_pi x a]) ?_ (abs_nonneg _) (by positivity)
      simpa only [dist_comm x] using (abs_dist_sub_le (γ t) a x).trans_eq
        (dist_geoCurve hu hau ⟨ht.1.le, ht.2.le⟩)
    have h_ae_ne : ∀ᵐ x ∂(P.restrict R), x ≠ -a := by rw [ae_iff, show {x : GeodesicUnitSphere E |
      ¬ x ≠ -a} = {-a} by ext; simp, Measure.restrict_apply (.singleton (-a)), show ({-a} ∩ R :
      Set (GeodesicUnitSphere E)) = ∅ from eq_empty_of_forall_notMem fun x ⟨hx, hRx⟩ ↦
      hne x hRx hx, measure_empty]
    have hF_lim : ∀ᵐ x ∂(P.restrict R),
        Tendsto (fun t ↦ F t x) (𝓝[≠] 0) (𝓝 (-2 * ⟪glog x, u⟫_ℝ)) := by
      filter_upwards [h_ae_ne] with x hx
      refine (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_dist_sq_geoCurve hu hau hx)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _; dsimp only [F]
      rw [slope_def_field, sub_zero, show geoCurve a hu hau 0 = a from hγ0]
    have htend := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * π) hF_meas
      hF_bound (integrable_const (2 * π)) hF_lim
    have hslope : (fun t ↦ slope (fun s ↦ ∫ x in R, dist x (γ s) ^ 2 ∂P) 0 t) =ᶠ[𝓝[≠] 0]
        fun t ↦ ∫ x in R, F t x ∂P := by
      filter_upwards [self_mem_nhdsWithin] with t _; rw [slope_def_field, hγ0, sub_zero]
      dsimp only [F]; rw [integral_div, integral_sub (integrable_dist_sq_geo _ (γ t))
        (integrable_dist_sq_geo _ a)]
    have h0_eq := IsLocalMin.hasDerivAt_eq_zero ((by rwa [hγ0] : IsMinFilter (fun b ↦ ∫ x in R,
        dist x b ^ 2 ∂P) (𝓝 a) (γ 0)).comp_of_tendsto hγ_tend)
      (hasDerivAt_iff_tendsto_slope.2 (htend.congr' hslope.symm))
    rw [show (fun x : GeodesicUnitSphere E ↦ -2 * ⟪glog x, u⟫_ℝ) = fun x ↦ -2 * (innerSL ℝ u)
      (glog x) from funext fun x ↦ by change _ = -2 * ⟪u, glog x⟫_ℝ; rw [real_inner_comm],
      integral_const_mul, (innerSL ℝ u).integral_comp_comm hint_log] at h0_eq
    change -2 * ⟪u, ∫ x in R, glog x ∂P⟫_ℝ = 0 at h0_eq; rw [real_inner_comm] at h0_eq; linarith
  set v : E := ∫ x in R, glog x ∂P
  have hav : ⟪a.toVec, v⟫_ℝ = 0 := by
    change (innerSL ℝ a.toVec) v = 0
    rw [← (innerSL ℝ a.toVec).integral_comp_comm hint_log, GeodesicUnitSphere.toVec_def]
    exact integral_eq_zero_of_ae (ae_of_all _ fun x ↦ inner_sphereLog_self a.val x.val)
  by_contra hv0; have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hvv := horth_int (‖v‖⁻¹ • v) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le),
    inv_mul_cancel₀ hv_pos.ne']) (by rw [real_inner_smul_right, hav, mul_zero])
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
    mul_div_cancel_left₀ _ hv_pos.ne'] at hvv; exact hv_pos.ne' hvv

/-- **Intrinsic first-order stationarity (global minimizer)**. -/
theorem intrinsic_stationarity_of_min {P : Measure (GeodesicUnitSphere E)} [IsFiniteMeasure P]
    {R : Set (GeodesicUnitSphere E)} {a : GeodesicUnitSphere E}
    (hmin : ∀ b : GeodesicUnitSphere E, ∫ x in R, dist x a ^ 2 ∂P ≤ ∫ x in R, dist x b ^ 2 ∂P)
    (hne : ∀ x ∈ R, x ≠ -a) : ∫ x in R, Metric.sphereLog a.val x.val ∂P = 0 :=
  intrinsic_stationarity_of_localMin (Eventually.of_forall hmin) hne

/-- Stationarity on a spherical cap `closedSphericalCap a c` (`-1 < c`). -/
theorem intrinsic_stationarity_of_closedSphericalCap {P : Measure (GeodesicUnitSphere E)}
    [IsFiniteMeasure P] {R : Set (GeodesicUnitSphere E)} {a : GeodesicUnitSphere E} {c : ℝ}
    (hc : -1 < c)
    (hcap : R ⊆ {x : GeodesicUnitSphere E | x.val ∈ Metric.closedSphericalCap a.val.val c})
    (hmin : ∀ b : GeodesicUnitSphere E, ∫ x in R, dist x a ^ 2 ∂P ≤ ∫ x in R, dist x b ^ 2 ∂P) :
    ∫ x in R, Metric.sphereLog a.val x.val ∂P = 0 :=
  intrinsic_stationarity_of_min hmin fun x hx hneg ↦ by
    have hmem := mem_closedSphericalCap.1 (hcap hx)
    rw [show x.val = -a.val from congrArg GeodesicUnitSphere.val hneg, coe_neg_sphere,
      inner_neg_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 a.val.2,
      one_pow] at hmem; linarith

/-- Optimal `n`-means Voronoi-cell intrinsic first-order stationarity. -/
theorem isOptimalNMeans_voronoiCell_intrinsic_stationarity {P : Measure (GeodesicUnitSphere E)}
    [IsFiniteMeasure P] {n : ℕ} {α : Finset (GeodesicUnitSphere E)} (hopt : IsOptimalNMeans n P α)
    {R : GeodesicUnitSphere E → Set (GeodesicUnitSphere E)} (hR : IsVoronoiPartition α R)
    {a : GeodesicUnitSphere E} (ha : a ∈ α) (hne : ∀ x ∈ R a, x ≠ -a) :
    ∫ x in R a, Metric.sphereLog a.val x.val ∂P = 0 :=
  intrinsic_stationarity_of_min
    (isOptimalNMeans_voronoiCell_min ⟨a, integrable_dist_sq_geo P a⟩ hopt hR ha) hne

/-- Radius-`ρ` (`0 < ρ`) scaled intrinsic stationarity on `GeodesicSphereAt E hρ`. -/
theorem intrinsic_stationarity_of_min_at {ρ : ℝ} (hρ : 0 < ρ)
    {P : Measure (GeodesicSphereAt E hρ)} [IsFiniteMeasure P] {R : Set (GeodesicSphereAt E hρ)}
    {a : GeodesicSphereAt E hρ}
    (hmin : ∀ b : GeodesicSphereAt E hρ, ∫ x in R, dist x a ^ 2 ∂P ≤ ∫ x in R, dist x b ^ 2 ∂P)
    (hne : ∀ x ∈ R, x.val ≠ -a.val) : ∫ x in R, ρ • Metric.sphereLog
      ((unitSphereScalingEquiv hρ).symm a).val ((unitSphereScalingEquiv hρ).symm x).val ∂P = 0 := by
  let f := unitSphereScalingEquiv (E := E) hρ; let u := f.symm
  have hu_dist (x y : GeodesicSphereAt E hρ) : dist (u x) (u y) = ρ⁻¹ * dist x y := by
    have h := dist_unitSphereScalingEquiv hρ (u x) (u y)
    simp only [u, f, Equiv.apply_symm_apply] at h; rw [h, inv_mul_cancel_left₀ hρ.ne']
  have hu_cont : Continuous u := Metric.continuous_iff.2 fun x ε hε ↦ ⟨ρ * ε, mul_pos hρ hε,
    fun y hy ↦ by rw [hu_dist]; exact (inv_mul_lt_iff₀ hρ).2 (mul_comm ε ρ ▸ hy)⟩
  let Q : Measure (GeodesicUnitSphere E) := (P.restrict R).map u
  let a₁ := u a; let S : Set (GeodesicUnitSphere E) := {-a₁}ᶜ
  have : IsFiniteMeasure Q := ⟨by
    rw [Measure.map_apply hu_cont.measurable .univ, preimage_univ]; exact measure_lt_top _ _⟩
  have hu_neg x (hx : u x = -a₁) : x.val = -a.val := by
    have hdx := dist_unitSphereScalingEquiv hρ (u x) a₁
    simp only [u, f, a₁, Equiv.apply_symm_apply, hx, dist_geodesicUnitSphere_neg_left, dist_self,
      sub_zero] at hdx
    have hxa : x = (unitSphereScalingEquiv hρ) (-(unitSphereScalingEquiv hρ).symm a) := by
      change x = f (-a₁); rw [← hx]; exact (f.apply_symm_apply x).symm
    have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (x.val : E) (a.val : E)
    rw [← sphericalDist_div_eq_angle hρ x.val a.val, show sphericalDist ρ x.val a.val = dist x a
      from rfl, hxa, hdx, mul_div_cancel_left₀ _ hρ.ne', Real.cos_pi] at hcos
    rw [← hxa, mem_sphere_zero_iff_norm.1 x.val.2, mem_sphere_zero_iff_norm.1 a.val.2] at hcos
    exact Subtype.ext (add_eq_zero_iff_eq_neg.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 <| by
      rw [norm_add_sq_real, mem_sphere_zero_iff_norm.1 x.val.2,
        mem_sphere_zero_iff_norm.1 a.val.2]; linarith)))
  have hQ : Q.restrict S = Q := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff, show {a :
    GeodesicUnitSphere E | a ∉ S} = {-a₁} by ext; simp [S], Measure.map_apply hu_cont.measurable
    (.singleton _), Measure.restrict_apply (hu_cont.measurable (.singleton _)), show u ⁻¹' {-a₁}
    ∩ R = ∅ from eq_empty_of_forall_notMem fun x ⟨hx, hRx⟩ ↦ hne x hRx (hu_neg x hx),
    measure_empty])
  have hmin_Q (b : GeodesicUnitSphere E) :
      ∫ y in S, dist y a₁ ^ 2 ∂Q ≤ ∫ y in S, dist y b ^ 2 ∂Q := by
    have hm (c : GeodesicUnitSphere E) :
        ∫ y in S, dist y c ^ 2 ∂Q = ρ⁻¹ ^ 2 * ∫ x in R, dist x (f c) ^ 2 ∂P := by
      rw [hQ]; dsimp only [Q]
      rw [integral_map hu_cont.measurable.aemeasurable (aesm_dist_sq Q c), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [show c = u (f c) from
        (f.symm_apply_apply c).symm, hu_dist, f.symm_apply_apply, mul_pow])
    rw [hm a₁, hm b, show f a₁ = a from f.apply_symm_apply a]
    exact mul_le_mul_of_nonneg_left (hmin (f b)) (sq_nonneg _)
  have hst := intrinsic_stationarity_of_min hmin_Q (fun y hy ↦ hy)
  rw [hQ] at hst; dsimp only [Q] at hst
  rw [integral_map hu_cont.measurable.aemeasurable (measurable_sphereLog a₁).aestronglyMeasurable]
    at hst
  rw [integral_smul, show ∫ x in R, sphereLog a₁.val (u x).val ∂P = 0 from hst, smul_zero]

end IntrinsicStationarity

/-- **Coincidence and uniqueness on symmetric geodesic arcs**: for `0 < L ≤ π`, the uniform measure
`P_arc` on `t ↦ geoS2 0 t` (`t ∈ [-L / 2, L / 2]`) has extrinsic radial projection `geoS2 0 0` equal
to its **unique** intrinsic Fréchet mean on `GeodesicUnitSphere E3`, with
`frechetMeanSet P_arc = {geoS2 0 0}` and value `L ^ 2 / 12`. -/
theorem symmetric_arc_extrinsic_eq_intrinsic {L : ℝ} (hL0 : 0 < L) (hLπ : L ≤ π) :
    let P_arc : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
      ((ENNReal.ofReal L)⁻¹ • volume.restrict (Set.Icc (-L / 2) (L / 2))).map
        (fun t : ℝ ↦ geoS2 0 t)
    let m : EuclideanSpace ℝ (Fin 3) := ∫ x, x.toVec ∂P_arc
    IsProbabilityMeasure P_arc ∧ m = (2 * Real.sin (L / 2) / L) • (geoS2 0 0).toVec ∧
    ∃ hm : m ≠ 0, geodesicRadialProj hm = geoS2 0 0 ∧ IsFrechetMean P_arc (geoS2 0 0) ∧
      (∀ a : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)),
        IsFrechetMean P_arc a → a = geoS2 0 0) ∧
      frechetMeanSet P_arc = {geoS2 0 0} ∧ frechetSqFun P_arc (geoS2 0 0) = L ^ 2 / 12 := by
  intro P_arc m; let γ : ℝ → S2 := geoS2 0
  have hγ_cont : Continuous γ := continuous_geoS2_of continuous_const continuous_id
  have hprob : IsProbabilityMeasure P_arc := ⟨by dsimp [P_arc]; rw [Measure.map_apply
    hγ_cont.measurable .univ, preimage_univ, smul_apply, Measure.restrict_apply_univ,
    Real.volume_Icc, show L / 2 - -L / 2 = L by ring, smul_eq_mul,
    ENNReal.inv_mul_cancel (by simp [hL0]) ENNReal.ofReal_ne_top]⟩
  have hm_eq : m = (2 * Real.sin (L / 2) / L) • (γ 0).toVec := by
    dsimp [m, P_arc]; rw [integral_map hγ_cont.measurable.aemeasurable
      continuous_toVec.measurable.aestronglyMeasurable, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hL0.le, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (by linarith : -L / 2 ≤ L / 2), show (fun t : ℝ ↦ (γ t).toVec) = fun t ↦ Real.cos t •
      (γ 0).toVec + Real.sin t • (γ (π / 2)).toVec from funext fun t ↦ by ext i; fin_cases i <;>
      simp [γ], intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const, integral_cos, integral_sin, neg_div, Real.sin_neg,
      Real.cos_neg]; simp only [sub_neg_eq_add, sub_self, zero_smul, add_zero, smul_smul]
    congr 1; ring
  have hc_pos : 0 < 2 * Real.sin (L / 2) / L := div_pos (mul_pos two_pos
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))) hL0
  have hm_ne : m ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm h0; rw [hm_eq, norm_smul, Real.norm_of_nonneg hc_pos.le,
      GeodesicUnitSphere.norm_toVec, mul_one, norm_zero] at hn; linarith
  have hproj : geodesicRadialProj hm_ne = γ 0 := geodesicUnitSphere_ext_toVec <| by
    rw [geodesicRadialProj_toVec, hm_eq, norm_smul, Real.norm_of_nonneg hc_pos.le,
      GeodesicUnitSphere.norm_toVec, mul_one, smul_smul, one_div_mul_cancel hc_pos.ne', one_smul]
  have hF_eq z : frechetSqFun P_arc z = L⁻¹ * ∫ t in (-L / 2)..(L / 2), dist (γ t) z ^ 2 := by
    dsimp [P_arc]; rw [frechetSqFun_eq_integral_dist_sq, integral_map
      hγ_cont.measurable.aemeasurable (aesm_dist_sq _ z), integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hL0.le, smul_eq_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  have hval0 : frechetSqFun P_arc (γ 0) = L ^ 2 / 12 := by
    rw [hF_eq, intervalIntegral.integral_congr (g := fun t : ℝ ↦ t ^ 2) fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      rw [dist_geoS2_eq_abs ⟨by linarith [ht.1], by linarith [ht.2]⟩, sub_zero, sq_abs],
      integral_pow]; have hLne := hL0.ne'; field_simp; ring
  have hc_q' (q' : S2) : Continuous (fun t : ℝ ↦ dist (γ t) q' ^ 2) :=
    (hγ_cont.dist continuous_const).pow 2
  have hc_neg (q' : S2) : Continuous (fun t : ℝ ↦ dist (γ (-t)) q' ^ 2) :=
    ((hγ_cont.comp continuous_neg).dist continuous_const).pow 2
  have hsum_int (q' : S2) : ∫ t in (-L / 2)..(L / 2), dist (γ t) q' ^ 2 =
      ∫ t in (0 : ℝ)..(L / 2), (dist (γ (-t)) q' ^ 2 + dist (γ t) q' ^ 2) := by
    have hrefl : ∫ t in (-L / 2)..0, dist (γ t) q' ^ 2 =
        ∫ t in (0 : ℝ)..(L / 2), dist (γ (-t)) q' ^ 2 := by
      simpa [neg_zero, neg_div, neg_neg] using intervalIntegral.integral_comp_neg
        (fun t : ℝ ↦ dist (γ (-t)) q' ^ 2) (a := -L / 2) (b := 0)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hc_q' q').intervalIntegrable (-L / 2) 0)
      ((hc_q' q').intervalIntegrable 0 (L / 2)), hrefl, ← intervalIntegral.integral_add
      ((hc_neg q').intervalIntegrable 0 (L / 2)) ((hc_q' q').intervalIntegrable 0 (L / 2))]
  have hpt (q' : S2) : ∀ t ∈ Icc (0 : ℝ) (L / 2),
      2 * t ^ 2 ≤ dist (γ (-t)) q' ^ 2 + dist (γ t) q' ^ 2 := fun t ht ↦ by
    have h2t := dist_geoS2_eq_abs (α := t) (β := -t)
      ⟨by linarith only [ht.1, Real.pi_pos], by linarith only [ht.2, hLπ]⟩
    rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith only [ht.1])] at h2t
    have htr := dist_triangle (γ t) q' (γ (-t)); rw [h2t, dist_comm q' (γ (-t))] at htr
    nlinarith only [pow_le_pow_left₀ (by linarith only [ht.1])
      (by linarith only [htr] : 2 * t ≤ dist (γ (-t)) q' + dist (γ t) q') 2,
      sq_nonneg (dist (γ (-t)) q' - dist (γ t) q')]
  have hmono_int (q' : S2) : ∫ t in (0 : ℝ)..(L / 2), 2 * t ^ 2 ≤
      ∫ t in (0 : ℝ)..(L / 2), (dist (γ (-t)) q' ^ 2 + dist (γ t) q' ^ 2) :=
    intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ L / 2)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 (L / 2))
      (((hc_neg q').add (hc_q' q')).intervalIntegrable 0 (L / 2)) (hpt q')
  have hquad : ∫ t in (0 : ℝ)..(L / 2), 2 * t ^ 2 = L ^ 3 / 12 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have hmean0 : IsFrechetMean P_arc (γ 0) := isFrechetMean_iff.2 fun q' ↦ by
    rw [hval0, hF_eq q', hsum_int q']
    have hmul := mul_le_mul_of_nonneg_left (hquad ▸ hmono_int q' : L ^ 3 / 12 ≤ _)
      (inv_nonneg.2 hL0.le)
    have hLne := hL0.ne'; have hrhs : L⁻¹ * (L ^ 3 / 12) = L ^ 2 / 12 := by field_simp
    linarith only [hmul, hrhs]
  have huniq : ∀ a : S2, IsFrechetMean P_arc a → a = γ 0 := fun a ha ↦ by
    have hle_a := (isFrechetMean_iff.1 ha) (γ 0)
    rw [hval0, hF_eq a, hsum_int a] at hle_a
    have hle_int : ∫ t in (0 : ℝ)..(L / 2), (dist (γ (-t)) a ^ 2 + dist (γ t) a ^ 2) ≤
        L ^ 3 / 12 := by
      have hm := mul_le_mul_of_nonneg_left hle_a hL0.le
      have hLne := hL0.ne'
      have hlhs : L * (L⁻¹ * ∫ t in (0 : ℝ)..(L / 2),
          (dist (γ (-t)) a ^ 2 + dist (γ t) a ^ 2)) =
          ∫ t in (0 : ℝ)..(L / 2), (dist (γ (-t)) a ^ 2 + dist (γ t) a ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hLne, one_mul]
      have hrhs : L * (L ^ 2 / 12) = L ^ 3 / 12 := by ring
      linarith
    let g : ℝ → ℝ := fun t ↦ dist (γ (-t)) a ^ 2 + dist (γ t) a ^ 2 - 2 * t ^ 2
    have hg_cont : Continuous g :=
      ((hc_neg a).add (hc_q' a)).sub (continuous_const.mul (continuous_id.pow 2))
    have hg_nn : ∀ t ∈ Icc (0 : ℝ) (L / 2), 0 ≤ g t := fun t ht ↦ sub_nonneg.2 (hpt a t ht)
    have hg_int0 : ∫ t in (0 : ℝ)..(L / 2), g t = 0 := by
      dsimp only [g]
      rw [intervalIntegral.integral_sub
        (f := fun t : ℝ ↦ dist (γ (-t)) a ^ 2 + dist (γ t) a ^ 2) (g := fun t : ℝ ↦ 2 * t ^ 2)
        (((hc_neg a).add (hc_q' a)).intervalIntegrable 0 (L / 2))
        ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 (L / 2)), hquad]
      exact le_antisymm (sub_nonpos.2 hle_int) (sub_nonneg.2 (hquad ▸ hmono_int a))
    have hg0 := continuous_nonneg_eq_zero_left (by linarith : 0 < L / 2) hg_cont hg_nn hg_int0
    have hd0 : dist (γ 0) a ^ 2 = 0 := by
      dsimp [g] at hg0; simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sub_zero] at hg0; linarith
    exact (dist_eq_zero.1 (sq_eq_zero_iff.1 hd0)).symm
  refine ⟨hprob, hm_eq, hm_ne, hproj, hmean0, huniq, ?_, hval0⟩
  ext x; rw [← isFrechetMean_iff_mem_frechetMeanSet, mem_singleton_iff]
  exact ⟨huniq x, fun hx ↦ hx ▸ hmean0⟩

private lemma two_point_hlb_uniq (a : S2) :
    3 * π ^ 2 / 64 ≤
        (3 / 4 : ℝ) * dist (geoS2 0 0) a ^ 2 + (1 / 4 : ℝ) * dist (geoS2 0 (π / 2)) a ^ 2 ∧
      ((3 / 4 : ℝ) * dist (geoS2 0 0) a ^ 2 + (1 / 4 : ℝ) * dist (geoS2 0 (π / 2)) a ^ 2 ≤
        3 * π ^ 2 / 64 → a = geoS2 0 (π / 8)) := by
  let p₀ := geoS2 0 0; let p₁ := geoS2 0 (π / 2); set d₀ := dist p₀ a; set d₁ := dist p₁ a
  have htri : π / 2 ≤ d₀ + d₁ := by
    have hp := dist_geoS2_eq_abs (α := 0) (β := π / 2) ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩; rw [zero_sub, abs_neg, abs_of_pos (by positivity)] at hp
    have h := dist_triangle p₀ a p₁; rwa [hp, dist_comm a p₁] at h
  have hid : (3 / 4 : ℝ) * d₀ ^ 2 + (1 / 4 : ℝ) * d₁ ^ 2 =
      (3 / 16 : ℝ) * (d₀ + d₁) ^ 2 + (1 / 16 : ℝ) * (3 * d₀ - d₁) ^ 2 := by ring
  have hsq_ge := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ π / 2) htri 2
  refine ⟨by rw [hid]; nlinarith only [hsq_ge, sq_nonneg (3 * d₀ - d₁)], fun hle ↦ ?_⟩
  rw [hid] at hle
  have hsq_eq : (d₀ + d₁) ^ 2 = (π / 2) ^ 2 :=
    le_antisymm (by linarith only [hle, sq_nonneg (3 * d₀ - d₁)]) hsq_ge
  have hdiff0 : 3 * d₀ - d₁ = 0 :=
    sq_eq_zero_iff.1 (le_antisymm (by linarith only [hle, hsq_ge]) (sq_nonneg _))
  have hsum_eq : d₀ + d₁ = π / 2 := (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq_eq
  have hd0 : dist p₀ a = π / 8 := by change d₀ = π / 8; linarith only [hsum_eq, hdiff0]
  have hd1 : dist p₁ a = 3 * π / 8 := by change d₁ = 3 * π / 8; linarith only [hsum_eq, hdiff0]
  have ha0 : a.toVec 0 = Real.cos (π / 8) := by
    have h := inner_toVec_eq_cos_dist p₀ a; rw [hd0] at h
    simpa [p₀, PiLp.inner_apply, Fin.sum_univ_three] using h
  have ha1 : a.toVec 1 = Real.sin (π / 8) := by
    have h := inner_toVec_eq_cos_dist p₁ a; rw [hd1, show 3 * π / 8 = π / 2 - π / 8 by ring,
      Real.cos_pi_div_two_sub] at h; simpa [p₁, PiLp.inner_apply, Fin.sum_univ_three] using h
  have ha2 : a.toVec 2 = 0 := by
    have hnorm := sum_sq_toVec_eq_one a; rw [ha0, ha1] at hnorm
    exact sq_eq_zero_iff.1 (by linarith only [hnorm, Real.cos_sq_add_sin_sq (π / 8)])
  apply geodesicUnitSphere_ext_toVec; ext i; fin_cases i <;> simp [ha0, ha1, ha2]

/-- **Strict non-coincidence of extrinsic and intrinsic means**: on
`P = (3 / 4) δ_{(1, 0, 0)} + (1 / 4) δ_{(0, 1, 0)}`, `q_int = geoS2 0 (π / 8)` is the unique
global intrinsic Fréchet mean whereas `q_ext = (3 / √10, 1 / √10, 0)` is strictly suboptimal. -/
theorem extrinsic_ne_intrinsic_two_point :
    let P : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac (geoS2 0 0) +
        ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (geoS2 0 (π / 2))
    let q_int := geoS2 0 (π / 8)
    let m : EuclideanSpace ℝ (Fin 3) := ∫ x, x.toVec ∂P
    m = WithLp.toLp 2 ![3 / 4, 1 / 4, 0] ∧ IsFrechetMean P q_int ∧
    (∀ a : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)), IsFrechetMean P a → a = q_int) ∧
    frechetSqFun P q_int = 3 * π ^ 2 / 64 ∧
    ∃ hm : m ≠ 0, let q_ext := geodesicRadialProj hm
      q_ext.toVec = WithLp.toLp 2 ![3 / √10, 1 / √10, 0] ∧
      q_ext.toVec 0 ^ 2 = 9 / 10 ∧ q_int.toVec 0 ^ 2 = (2 + √2) / 4 ∧
      q_ext ≠ q_int ∧ ¬ IsFrechetMean P q_ext ∧ frechetSqFun P q_int < frechetSqFun P q_ext := by
  intro P q_int m
  have hm_coords : m = WithLp.toLp 2 ![3 / 4, 1 / 4, 0] := by
    have hdir w x : Integrable (fun y : S2 ↦ y.toVec) (ENNReal.ofReal w • Measure.dirac x) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    dsimp [m, P]; rw [integral_add_measure (hdir _ _) (hdir _ _), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]; ext i; fin_cases i <;> simp
  have hF_eval (a : S2) : frechetSqFun P a = (3 / 4 : ℝ) * dist (geoS2 0 0) a ^ 2 +
      (1 / 4 : ℝ) * dist (geoS2 0 (π / 2)) a ^ 2 := frechetSqFun_two_dirac (by norm_num)
    (by norm_num) _ _ a
  have hd_qint₀ : dist (geoS2 0 0) q_int = π / 8 := by rw [dist_geoS2_eq_abs ⟨by linarith
    [Real.pi_pos], by linarith [Real.pi_pos]⟩, zero_sub, abs_neg, abs_of_pos (by positivity)]
  have hd_qint₁ : dist (geoS2 0 (π / 2)) q_int = 3 * π / 8 := by
    rw [dist_geoS2_eq_abs ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      show π / 2 - π / 8 = 3 * π / 8 by ring, abs_of_pos (by positivity)]
  have hF_qint : frechetSqFun P q_int = 3 * π ^ 2 / 64 := by rw [hF_eval, hd_qint₀, hd_qint₁]; ring
  have hm_int : IsFrechetMean P q_int := isFrechetMean_iff.2 fun b ↦ by
    rw [hF_qint, hF_eval]; exact (two_point_hlb_uniq b).1
  have huniq (a : S2) (ha : IsFrechetMean P a) : a = q_int :=
    (two_point_hlb_uniq a).2 (by rw [← hF_eval, ← hF_qint]; exact (isFrechetMean_iff.1 ha) q_int)
  have hm_ne : m ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : E3 ↦ v 0) h0; simp [hm_coords] at h
  let q_ext := geodesicRadialProj hm_ne
  have hq_ext_vec : q_ext.toVec = WithLp.toLp 2 ![3 / √10, 1 / √10, 0] := by
    rw [geodesicRadialProj_toVec, hm_coords, two_point_weighted_radial_vec.2]
  have hq_ext0 : q_ext.toVec 0 ^ 2 = 9 / 10 := by
    rw [hq_ext_vec]; simp [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
  have hq_int0 : q_int.toVec 0 ^ 2 = (2 + √2) / 4 := by
    dsimp [q_int]; simp only [geoS2_toVec, geographicalCoordVec_apply_zero, Real.cos_zero, mul_one,
      one_mul]; rw [Real.cos_sq (π / 8), show 2 * (π / 8) = π / 4 by ring, Real.cos_pi_div_four]
    ring
  have hne : q_ext ≠ q_int := fun heq ↦ by
    have h0 := congrArg (fun z : S2 ↦ z.toVec 0 ^ 2) heq; rw [hq_ext0, hq_int0] at h0
    nlinarith only [congrArg (· ^ 2) (show 5 * √2 = 8 by linarith only [h0]),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hlt_val : frechetSqFun P q_int < frechetSqFun P q_ext := lt_of_le_of_ne
    (isFrechetMean_iff.1 hm_int q_ext) fun heq ↦
      hne ((two_point_hlb_uniq q_ext).2 (by rw [← hF_eval, ← heq, hF_qint]))
  exact ⟨hm_coords, hm_int, huniq, hF_qint, hm_ne, hq_ext_vec, hq_ext0, hq_int0, hne,
    fun h ↦ hne (huniq q_ext h), hlt_val⟩

section SmallBallUniqueness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma frechetSqFun_strict_lt_of_ae_ball {P : Measure (GeodesicUnitSphere E)}
    (hP0 : P ≠ 0) {s : Set (GeodesicUnitSphere E)} (hs : MeasurableSet s)
    (hsupp : P sᶜ = 0) {f g : GeodesicUnitSphere E → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hpt : ∀ x ∈ s, f x < g x) : ∫ x, f x ∂P < ∫ x, g x ∂P := by
  have hs_pos : 0 < P s := by
    have hu : 0 < P Set.univ := Measure.measure_univ_pos.2 hP0
    rwa [← measure_add_measure_compl hs, hsupp, add_zero] at hu
  have hsub_pos : ∀ x ∈ s, 0 < g x - f x := fun x hx ↦ sub_pos.2 (hpt x hx)
  have hnull_sub : {x | ¬ (0 : ℝ) ≤ g x - f x} ⊆ sᶜ :=
    fun x hx hmem ↦ hx (hsub_pos x hmem).le
  have hae : ∀ᵐ x ∂P, 0 ≤ g x - f x := ae_iff.2 (measure_mono_null hnull_sub hsupp)
  have hsub_supp : s ⊆ Function.support (fun x ↦ g x - f x) := fun x hx ↦ (hsub_pos x hx).ne'
  have hint := (integral_pos_iff_support_of_nonneg_ae hae (hg.sub hf)).2
    (hs_pos.trans_le (measure_mono hsub_supp))
  rw [integral_sub hg hf] at hint
  linarith

/-- **Strict midpoint convexity on small geodesic balls**: if `P ≠ 0` is a finite measure on
`GeodesicUnitSphere E` supported in `Metric.ball p (π / 4)` (`P (Metric.ball p (π / 4))ᶜ = 0`),
then for any distinct `a, b ∈ Metric.ball p (π / 4)`, `a.toVec + b.toVec ≠ 0`, the geodesic
midpoint `m := geodesicRadialProj hne` lies in `Metric.ball p (π / 4)`, and
`frechetSqFun P m < (frechetSqFun P a + frechetSqFun P b) / 2`. -/
theorem frechetSqFun_geodesic_midpoint_lt_of_mem_ball {P : Measure (GeodesicUnitSphere E)}
    [IsFiniteMeasure P] (hP0 : P ≠ 0) {p a b : GeodesicUnitSphere E}
    (hsupp : P (Metric.ball p (π / 4))ᶜ = 0)
    (ha : a ∈ Metric.ball p (π / 4)) (hb : b ∈ Metric.ball p (π / 4)) (hab : a ≠ b) :
    ∃ hne : a.toVec + b.toVec ≠ 0,
      let m := geodesicRadialProj hne
      m ∈ Metric.ball p (π / 4) ∧
      frechetSqFun P m < (frechetSqFun P a + frechetSqFun P b) / 2 := by
  have hd_ab_lt : dist a b < π / 2 := by
    have htr := dist_triangle a p b; rw [dist_comm p b] at htr
    linarith [mem_ball.1 ha, mem_ball.1 hb]
  have hd_ab_pos : 0 < dist a b := dist_pos.2 hab
  have hc_ab_pos : 0 < Real.cos (dist a b / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc_ab_lt1 : Real.cos (dist a b / 2) < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos
    ⟨le_rfl, Real.pi_pos.le⟩ ⟨(div_pos hd_ab_pos two_pos).le, by linarith⟩
    (div_pos hd_ab_pos two_pos)
  have hsum_norm : ‖a.toVec + b.toVec‖ = 2 * Real.cos (dist a b / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 <| by
      have h2 := Real.cos_two_mul' (dist a b / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h2
      rw [norm_add_sq_real, a.norm_toVec, b.norm_toVec, inner_toVec_eq_cos_dist, h2]
      linarith [Real.sin_sq_add_cos_sq (dist a b / 2)]
  have hne : a.toVec + b.toVec ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsum_norm; linarith
  let m := geodesicRadialProj hne
  have hm_vec : m.toVec = (1 / (2 * Real.cos (dist a b / 2))) • (a.toVec + b.toVec) := by
    rw [geodesicRadialProj_toVec, hsum_norm]
  have hm_proj (x : GeodesicUnitSphere E) (hx_a : 0 < ⟪x.toVec, a.toVec⟫_ℝ)
      (hx_b : 0 < ⟪x.toVec, b.toVec⟫_ℝ) :
      (⟪x.toVec, a.toVec⟫_ℝ + ⟪x.toVec, b.toVec⟫_ℝ) / 2 < ⟪x.toVec, m.toVec⟫_ℝ := by
    have hsum_pos : 0 < ⟪x.toVec, a.toVec⟫_ℝ + ⟪x.toVec, b.toVec⟫_ℝ := add_pos hx_a hx_b
    rw [hm_vec, real_inner_smul_right, inner_add_right, one_div_mul_eq_div]
    exact (div_lt_div_iff_of_pos_left hsum_pos two_pos (by positivity)).2 (by linarith)
  have hinner_pos (x y : GeodesicUnitSphere E) (hx : x ∈ Metric.ball p (π / 4))
      (hy : y ∈ Metric.ball p (π / 4)) : 0 < ⟪x.toVec, y.toVec⟫_ℝ := by
    have hxy : dist x y < π / 2 := by
      have htr := dist_triangle x p y; rw [dist_comm p y] at htr
      linarith [mem_ball.1 hx, mem_ball.1 hy]
    rw [inner_toVec_eq_cos_dist]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, dist_nonneg (x := x) (y := y)], hxy⟩
  have hm_ball : m ∈ Metric.ball p (π / 4) := by
    have hcos_pi4 : 0 < Real.cos (π / 4) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hpa : Real.cos (π / 4) < ⟪p.toVec, a.toVec⟫_ℝ := by
      rw [inner_toVec_eq_cos_dist, dist_comm]
      exact Real.strictAntiOn_cos ⟨dist_nonneg, by linarith [Real.pi_pos, mem_ball.1 ha]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (mem_ball.1 ha)
    have hpb : Real.cos (π / 4) < ⟪p.toVec, b.toVec⟫_ℝ := by
      rw [inner_toVec_eq_cos_dist, dist_comm]
      exact Real.strictAntiOn_cos ⟨dist_nonneg, by linarith [Real.pi_pos, mem_ball.1 hb]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (mem_ball.1 hb)
    have hp_m : Real.cos (π / 4) < ⟪p.toVec, m.toVec⟫_ℝ :=
      lt_trans (by linarith) (hm_proj p (hcos_pi4.trans hpa) (hcos_pi4.trans hpb))
    rw [mem_ball, dist_comm, dist_geodesicUnitSphere_eq_arccos]
    have harc := Real.arccos_lt_arccos (by linarith) hp_m (inner_geodesicUnitSphere_mem_Icc p m).2
    rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at harc
  refine ⟨hne, hm_ball, ?_⟩
  have hlt := frechetSqFun_strict_lt_of_ae_ball hP0 measurableSet_ball hsupp
    (integrable_dist_sq_geo P m)
    (((integrable_dist_sq_geo P a).add (integrable_dist_sq_geo P b)).div_const 2) fun x hx ↦ by
      have hxm : (⟪x.toVec, a.toVec⟫_ℝ + ⟪x.toVec, b.toVec⟫_ℝ) / 2 < ⟪x.toVec, m.toVec⟫_ℝ :=
        hm_proj x (hinner_pos x a hx ha) (hinner_pos x b hx hb)
      have ha_mem := inner_geodesicUnitSphere_mem_Icc x a
      have hb_mem := inner_geodesicUnitSphere_mem_Icc x b
      have hm_mem := inner_geodesicUnitSphere_mem_Icc x m
      have havg_ge : -1 ≤ (⟪x.toVec, a.toVec⟫_ℝ + ⟪x.toVec, b.toVec⟫_ℝ) / 2 := by
        linarith [ha_mem.1, hb_mem.1]
      have harc_lt := Real.arccos_lt_arccos havg_ge hxm hm_mem.2
      have hsq_lt := pow_lt_pow_left₀ harc_lt (Real.arccos_nonneg _) two_ne_zero
      have hconv := arccosSq_strictConvexOn.convexOn.2 ha_mem hb_mem
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      rw [show (1 / 2 : ℝ) * ⟪x.toVec, a.toVec⟫_ℝ + 1 / 2 * ⟪x.toVec, b.toVec⟫_ℝ =
        (⟪x.toVec, a.toVec⟫_ℝ + ⟪x.toVec, b.toVec⟫_ℝ) / 2 by ring] at hconv
      change dist x m ^ 2 < (dist x a ^ 2 + dist x b ^ 2) / 2
      rw [dist_geodesicUnitSphere_eq_arccos, dist_geodesicUnitSphere_eq_arccos,
        dist_geodesicUnitSphere_eq_arccos]
      linarith
  simp only [Pi.add_apply] at hlt
  rw [frechetSqFun_eq_integral_dist_sq, frechetSqFun_eq_integral_dist_sq,
    frechetSqFun_eq_integral_dist_sq]
  rw [integral_div, integral_add (integrable_dist_sq_geo P a) (integrable_dist_sq_geo P b)] at hlt
  exact hlt

/-- **Radial localization onto small closed balls (`r < π / 4`)**: if `P ≠ 0` is a finite measure
supported in `Metric.closedBall p r` with `0 ≤ r < π / 4`, every point `q ∉ Metric.closedBall p r`
is strictly outperformed in `frechetSqFun P` by some `q' ∈ Metric.closedBall p r`. -/
theorem frechetSqFun_strictly_better_in_closedBall {P : Measure (GeodesicUnitSphere E)}
    [IsFiniteMeasure P] (hP0 : P ≠ 0) {p q : GeodesicUnitSphere E} {r : ℝ} (hr0 : 0 ≤ r)
    (hr4 : r < π / 4) (hsupp : P (Metric.closedBall p r)ᶜ = 0)
    (hq : q ∉ Metric.closedBall p r) :
    ∃ q' ∈ Metric.closedBall p r, frechetSqFun P q' < frechetSqFun P q := by
  have hdist_gt : r < dist p q := lt_of_not_ge (fun h ↦ hq (mem_closedBall'.2 h))
  rcases le_or_gt (π / 2) (dist p q) with hpi2 | hpi2
  · refine ⟨p, mem_closedBall_self hr0, ?_⟩
    rw [frechetSqFun_eq_integral_dist_sq, frechetSqFun_eq_integral_dist_sq]
    exact frechetSqFun_strict_lt_of_ae_ball hP0 measurableSet_closedBall hsupp
      (integrable_dist_sq_geo P p) (integrable_dist_sq_geo P q) fun x hx ↦ by
        have hxp : dist x p ≤ r := mem_closedBall.1 hx
        have htr := dist_triangle p x q; rw [dist_comm p x] at htr
        have hlt : dist x p < dist x q := by linarith
        exact pow_lt_pow_left₀ hlt dist_nonneg two_ne_zero
  · set α := dist p q
    have hα_pos : 0 < α := hr0.trans_lt hdist_gt
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
    let w : E := q.toVec - ⟪p.toVec, q.toVec⟫_ℝ • p.toVec
    have hpw : ⟪p.toVec, w⟫_ℝ = 0 := by
      dsimp [w]; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        p.norm_toVec]; ring
    have hw_norm : ‖w‖ = Real.sin α := (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).1 <| by
      dsimp [w]; rw [norm_sub_sq_real, q.norm_toVec, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, p.norm_toVec, one_pow, mul_one, real_inner_smul_right, real_inner_comm,
        inner_toVec_eq_cos_dist, dist_comm q p]
      nlinarith [Real.sin_sq_add_cos_sq α]
    let u : E := (Real.sin α)⁻¹ • w
    have hu : ‖u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsin_pos.le),
      hw_norm, inv_mul_cancel₀ hsin_pos.ne']
    have hpu : ⟪p.toVec, u⟫_ℝ = 0 := by rw [real_inner_smul_right, hpw, mul_zero]
    have hq_vec : q.toVec = Real.cos α • p.toVec + Real.sin α • u := by
      rw [← inner_toVec_eq_cos_dist p q]
      dsimp [u, w]; rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, add_sub_cancel]
    let q' := geoCurve p hu hpu r
    have hq'_vec : q'.toVec = Real.cos r • p.toVec + Real.sin r • u :=
      GeodesicUnitSphere.toVec_def _
    have hq'_ball : q' ∈ Metric.closedBall p r := by
      rw [mem_closedBall, dist_geoCurve hu hpu ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩, abs_of_nonneg hr0]
    refine ⟨q', hq'_ball, ?_⟩
    rw [frechetSqFun_eq_integral_dist_sq, frechetSqFun_eq_integral_dist_sq]
    refine frechetSqFun_strict_lt_of_ae_ball hP0 measurableSet_closedBall hsupp
      (integrable_dist_sq_geo P q') (integrable_dist_sq_geo P q) fun x hx ↦ ?_
    set φ := dist p x
    have hφ_nn : 0 ≤ φ := dist_nonneg
    have hφ_le : φ ≤ r := mem_closedBall'.1 hx
    have hsinφ_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ_nn
      (by linarith [Real.pi_pos])
    let v : E := x.toVec - ⟪p.toVec, x.toVec⟫_ℝ • p.toVec
    have hpv : ⟪p.toVec, v⟫_ℝ = 0 := by
      dsimp [v]; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        p.norm_toVec]; ring
    have hvp : ⟪v, p.toVec⟫_ℝ = 0 := by rw [real_inner_comm, hpv]
    have hv_norm : ‖v‖ = Real.sin φ := (sq_eq_sq₀ (norm_nonneg _) hsinφ_nn).1 <| by
      dsimp [v]; rw [norm_sub_sq_real, x.norm_toVec, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, p.norm_toVec, one_pow, mul_one, real_inner_smul_right, real_inner_comm,
        inner_toVec_eq_cos_dist, dist_comm x p]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    have hx_vec : x.toVec = Real.cos φ • p.toVec + v := by
      rw [← inner_toVec_eq_cos_dist p x]; dsimp [v]; rw [add_sub_cancel]
    have hvu_le : ⟪v, u⟫_ℝ ≤ Real.sin φ := by
      simpa [hv_norm, hu] using real_inner_le_norm v u
    have hsin_lt : Real.sin r < Real.sin α := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hpi2.le⟩ hdist_gt
    have hin_q' : ⟪x.toVec, q'.toVec⟫_ℝ = Real.cos φ * Real.cos r + Real.sin r * ⟪v, u⟫_ℝ := by
      rw [hx_vec, hq'_vec]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, p.norm_toVec, one_pow, mul_one, hpu, hvp, mul_zero,
        add_zero, zero_add]; ring
    have hin_q : ⟪x.toVec, q.toVec⟫_ℝ = Real.cos φ * Real.cos α + Real.sin α * ⟪v, u⟫_ℝ := by
      rw [hx_vec, hq_vec]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, p.norm_toVec, one_pow, mul_one, hpu, hvp, mul_zero,
        add_zero, zero_add]; ring
    have hcos_lt : Real.cos (α - φ) < Real.cos (r - φ) := Real.strictAntiOn_cos
      ⟨sub_nonneg.2 hφ_le, by linarith [Real.pi_pos]⟩
      ⟨sub_nonneg.2 (hφ_le.trans hdist_gt.le), by linarith [Real.pi_pos]⟩ (by linarith)
    have hvu_neg : Real.sin φ * (Real.sin r - Real.sin α) ≤ ⟪v, u⟫_ℝ * (Real.sin r - Real.sin α) :=
      mul_le_mul_of_nonpos_right hvu_le (sub_nonpos.2 hsin_lt.le)
    have hin_lt : ⟪x.toVec, q.toVec⟫_ℝ < ⟪x.toVec, q'.toVec⟫_ℝ := by
      rw [hin_q', hin_q]
      rw [Real.cos_sub r φ, Real.cos_sub α φ] at hcos_lt
      linarith
    have hd_lt : dist x q' < dist x q := by
      rw [dist_geodesicUnitSphere_eq_arccos, dist_geodesicUnitSphere_eq_arccos]
      exact Real.arccos_lt_arccos (inner_geodesicUnitSphere_mem_Icc x q).1 hin_lt
        (inner_geodesicUnitSphere_mem_Icc x q').2
    exact pow_lt_pow_left₀ hd_lt dist_nonneg two_ne_zero

/-- **Small-ball localization and uniqueness of intrinsic Fréchet means**: if `P ≠ 0` is a
finite measure supported in `Metric.closedBall p r` with `0 ≤ r < π / 4`, then every intrinsic
Fréchet mean lies in `Metric.closedBall p r` and any two intrinsic Fréchet means are equal. -/
theorem isFrechetMean_unique_of_closedBall {P : Measure (GeodesicUnitSphere E)}
    [IsFiniteMeasure P] (hP0 : P ≠ 0) {p : GeodesicUnitSphere E} {r : ℝ} (hr0 : 0 ≤ r)
    (hr4 : r < π / 4) (hsupp : P (Metric.closedBall p r)ᶜ = 0) :
    (∀ a : GeodesicUnitSphere E, IsFrechetMean P a → a ∈ Metric.closedBall p r) ∧
      ∀ a b : GeodesicUnitSphere E, IsFrechetMean P a → IsFrechetMean P b → a = b := by
  have hmem : ∀ a : GeodesicUnitSphere E, IsFrechetMean P a → a ∈ Metric.closedBall p r := by
    intro a ha; by_contra hna
    obtain ⟨q', _, hlt⟩ := frechetSqFun_strictly_better_in_closedBall hP0 hr0 hr4 hsupp hna
    linarith [(isFrechetMean_iff.1 ha) q']
  have hball_supp : P (Metric.ball p (π / 4))ᶜ = 0 := measure_mono_null
    (compl_subset_compl.2 (closedBall_subset_ball hr4)) hsupp
  refine ⟨hmem, fun a b ha hb ↦ ?_⟩; by_contra hab
  have ha_ball := closedBall_subset_ball hr4 (hmem a ha)
  have hb_ball := closedBall_subset_ball hr4 (hmem b hb)
  obtain ⟨hne, _, hlt⟩ := frechetSqFun_geodesic_midpoint_lt_of_mem_ball hP0 hball_supp
    ha_ball hb_ball hab
  linarith [(isFrechetMean_iff.1 ha) (geodesicRadialProj hne),
    (isFrechetMean_iff.1 hb) (geodesicRadialProj hne)]

/-- **Existence and uniqueness of the intrinsic Fréchet mean on small balls**: when
`[FiniteDimensional ℝ E]`, any finite nonzero measure supported in `Metric.closedBall p r`
(`0 ≤ r < π / 4`) admits a unique global intrinsic Fréchet mean `aStar ∈ Metric.closedBall p r`
with `frechetMeanSet P = {aStar}`. -/
theorem existsUnique_isFrechetMean_of_closedBall [FiniteDimensional ℝ E]
    {P : Measure (GeodesicUnitSphere E)} [IsFiniteMeasure P] (hP0 : P ≠ 0)
    {p : GeodesicUnitSphere E} {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r < π / 4)
    (hsupp : P (Metric.closedBall p r)ᶜ = 0) :
    ∃! aStar : GeodesicUnitSphere E, IsFrechetMean P aStar ∧
      aStar ∈ Metric.closedBall p r ∧ frechetMeanSet P = {aStar} := by
  have hcont : Continuous (frechetSqFun P) := continuous_iff_continuousAt.2 fun q₀ ↦
    Metric.continuousAt_iff.2 fun ε hε ↦ by
      have hC_pos : 0 < 2 * π * (P Set.univ).toReal + 1 := by positivity
      refine ⟨ε / (2 * π * (P Set.univ).toReal + 1), div_pos hε hC_pos, fun q hq ↦ ?_⟩
      rw [Real.dist_eq, frechetSqFun_eq_integral_dist_sq, frechetSqFun_eq_integral_dist_sq,
        ← integral_sub (integrable_dist_sq_geo P q) (integrable_dist_sq_geo P q₀)]
      have hbd : ∀ x : GeodesicUnitSphere E, ‖dist x q ^ 2 - dist x q₀ ^ 2‖ ≤
          2 * π * dist q q₀ := fun x ↦ by
        rw [Real.norm_eq_abs, sq_sub_sq, abs_mul,
          abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
        have h1 : dist x q + dist x q₀ ≤ 2 * π := by
          linarith [dist_geodesicUnitSphere_le_pi x q, dist_geodesicUnitSphere_le_pi x q₀]
        have h2 : |dist x q - dist x q₀| ≤ dist q q₀ := by
          simpa only [dist_comm x] using abs_dist_sub_le q q₀ x
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      have hint_le : ‖∫ x : GeodesicUnitSphere E, (dist x q ^ 2 - dist x q₀ ^ 2) ∂P‖ ≤
          ∫ _ : GeodesicUnitSphere E, 2 * π * dist q q₀ ∂P :=
        (norm_integral_le_integral_norm _).trans <|
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const (2 * π * dist q q₀)) (ae_of_all _ hbd)
      rw [Real.norm_eq_abs, integral_const, smul_eq_mul, Measure.real_def] at hint_le
      have hmul : (P Set.univ).toReal * (2 * π * dist q q₀) =
          (2 * π * (P Set.univ).toReal) * dist q q₀ := by ring
      rw [hmul] at hint_le
      have hlt_ε : (2 * π * (P Set.univ).toReal + 1) * dist q q₀ < ε :=
        (lt_div_iff₀' hC_pos).1 hq
      nlinarith [dist_nonneg (x := q) (y := q₀)]
  obtain ⟨aStar, -, haMin⟩ := isCompact_univ.exists_isMinOn ⟨p, mem_univ p⟩ hcont.continuousOn
  have hm : IsFrechetMean P aStar := isFrechetMean_iff.2 fun b ↦ haMin (mem_univ b)
  obtain ⟨hmem, huniq⟩ := isFrechetMean_unique_of_closedBall hP0 hr0 hr4 hsupp
  refine ⟨aStar, ⟨hm, hmem aStar hm, ?_⟩, fun b ⟨hb, _⟩ ↦ huniq b aStar hb hm⟩
  ext x; rw [← isFrechetMean_iff_mem_frechetMeanSet, mem_singleton_iff]
  exact ⟨fun hx ↦ huniq x aStar hx hm, fun hx ↦ hx ▸ hm⟩

end SmallBallUniqueness

/-- **Erratum counterexample for Section 1.12 Bullet 1 (`lines 807–811`)**:
for every radius `δ > 0`, taking `ε := min δ (π / 4)` and
`P := (3 / 4) δ_{geoS2 0 0} + (1 / 4) δ_{geoS2 0 ε}` yields a probability measure supported in
`Metric.ball (geoS2 0 (ε / 2)) δ` (and in `Metric.closedBall (geoS2 0 (ε / 2)) (π / 8)`), so
`{q_int}` (`q_int := geoS2 0 (ε / 4)`) is the unique optimal `1`-mean with Voronoi cell
`voronoiRegion {q_int} q_int = Set.univ` (hence conditional distribution `P` itself, on which
`frechetSqFun P` is strictly convex), yet the extrinsic radial centroid `q_ext` satisfies
`q_ext ≠ q_int` and `frechetSqFun P q_int < frechetSqFun P q_ext`. -/
theorem erratum_small_ball_extrinsic_ne_intrinsic {δ : ℝ} (hδ : 0 < δ) :
    let _ := Classical.decEq (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)))
    let ε : ℝ := min δ (π / 4)
    let c : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)) := geoS2 0 (ε / 2)
    let P : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac (geoS2 0 0) +
        ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (geoS2 0 ε)
    let q_int : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)) := geoS2 0 (ε / 4)
    let m : EuclideanSpace ℝ (Fin 3) := ∫ x, x.toVec ∂P
    IsProbabilityMeasure P ∧
    P (Metric.ball c δ)ᶜ = 0 ∧
    P (Metric.closedBall c (π / 8))ᶜ = 0 ∧
    IsOptimalNMeans 1 P {q_int} ∧
    voronoiRegion ({q_int} : Finset (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)))) q_int =
      Set.univ ∧
    IsFrechetMean P q_int ∧
    (∀ a : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)), IsFrechetMean P a → a = q_int) ∧
    frechetSqFun P q_int = 3 * ε ^ 2 / 16 ∧
    ∃ hm : m ≠ 0,
      let q_ext := geodesicRadialProj hm
      q_ext ≠ q_int ∧ ¬ IsFrechetMean P q_ext ∧ frechetSqFun P q_int < frechetSqFun P q_ext := by
  classical
  intro _ ε c P q_int m
  have hε_pos : 0 < ε := lt_min hδ (by positivity)
  have hε_δ : ε ≤ δ := min_le_left _ _
  have hε_pi4 : ε ≤ π / 4 := min_le_right _ _
  have hprob : IsProbabilityMeasure P := ⟨by
    dsimp [P]; simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hdc0 : dist (geoS2 0 0) c = ε / 2 := by
    rw [dist_geoS2_eq_abs ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      zero_sub, abs_neg, abs_of_pos (by positivity)]
  have hdcε : dist (geoS2 0 ε) c = ε / 2 := by
    rw [dist_geoS2_eq_abs ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      show ε - ε / 2 = ε / 2 by ring, abs_of_pos (by positivity)]
  have hdir_null (s : Set S2) (hs : MeasurableSet s) (h0 : geoS2 0 0 ∉ s) (h1 : geoS2 0 ε ∉ s) :
      P s = 0 := by
    dsimp [P]; simp [Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0,
      Set.indicator_of_notMem h1]
  have hsupp_δ : P (Metric.ball c δ)ᶜ = 0 := hdir_null _ measurableSet_ball.compl
    (by simp [mem_ball, hdc0]; linarith) (by simp [mem_ball, hdcε]; linarith)
  have hsupp_pi8 : P (Metric.closedBall c (π / 8))ᶜ = 0 := hdir_null _
    measurableSet_closedBall.compl (by simp [mem_closedBall, hdc0]; linarith)
    (by simp [mem_closedBall, hdcε]; linarith)
  have hF_eval (a : S2) : frechetSqFun P a = (3 / 4 : ℝ) * dist (geoS2 0 0) a ^ 2 +
      (1 / 4 : ℝ) * dist (geoS2 0 ε) a ^ 2 := frechetSqFun_two_dirac (by norm_num)
    (by norm_num) _ _ a
  have hlb (a : S2) : 3 * ε ^ 2 / 16 ≤ frechetSqFun P a ∧
      (frechetSqFun P a ≤ 3 * ε ^ 2 / 16 → a = q_int) := by
    set d₀ := dist (geoS2 0 0) a; set d₁ := dist (geoS2 0 ε) a
    have htri : ε ≤ d₀ + d₁ := by
      have hp := dist_geoS2_eq_abs (α := 0) (β := ε) ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩; rw [zero_sub, abs_neg, abs_of_pos hε_pos] at hp
      have h := dist_triangle (geoS2 0 0) a (geoS2 0 ε); rwa [hp, dist_comm a] at h
    have hid : (3 / 4 : ℝ) * d₀ ^ 2 + (1 / 4 : ℝ) * d₁ ^ 2 =
        (3 / 16 : ℝ) * (d₀ + d₁) ^ 2 + (1 / 16 : ℝ) * (3 * d₀ - d₁) ^ 2 := by ring
    have hsq_ge := pow_le_pow_left₀ hε_pos.le htri 2
    rw [hF_eval]
    refine ⟨by rw [hid]; nlinarith only [hsq_ge, sq_nonneg (3 * d₀ - d₁)], fun hle ↦ ?_⟩
    rw [hid] at hle
    have hsq_eq : (d₀ + d₁) ^ 2 = ε ^ 2 :=
      le_antisymm (by linarith only [hle, sq_nonneg (3 * d₀ - d₁)]) hsq_ge
    have hdiff0 : 3 * d₀ - d₁ = 0 :=
      sq_eq_zero_iff.1 (le_antisymm (by linarith only [hle, hsq_ge]) (sq_nonneg _))
    have hsum_eq : d₀ + d₁ = ε := (sq_eq_sq₀ (by positivity) hε_pos.le).1 hsq_eq
    have hd0 : dist (geoS2 0 0) a = ε / 4 := by change d₀ = ε / 4; linarith only [hsum_eq, hdiff0]
    have hd1 : dist (geoS2 0 ε) a = 3 * ε / 4 := by
      change d₁ = 3 * ε / 4; linarith only [hsum_eq, hdiff0]
    have ha0 : a.toVec 0 = Real.cos (ε / 4) := by
      have h := inner_toVec_eq_cos_dist (geoS2 0 0) a; rw [hd0] at h
      simpa [PiLp.inner_apply, Fin.sum_univ_three] using h
    have ha1_eq : Real.cos ε * Real.cos (ε / 4) + Real.sin ε * a.toVec 1 =
        Real.cos (ε - ε / 4) := by
      have h := inner_toVec_eq_cos_dist (geoS2 0 ε) a
      rw [hd1, show 3 * ε / 4 = ε - ε / 4 by ring] at h
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h
      simpa [ha0, Real.cos_zero, Real.sin_zero, mul_comm, add_comm] using h
    have hsin_pos : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi hε_pos (by linarith [Real.pi_pos])
    have ha1 : a.toVec 1 = Real.sin (ε / 4) := by
      rw [Real.cos_sub] at ha1_eq
      exact mul_left_cancel₀ hsin_pos.ne' (by linarith only [ha1_eq])
    have ha2 : a.toVec 2 = 0 := by
      have hnorm := sum_sq_toVec_eq_one a; rw [ha0, ha1] at hnorm
      exact sq_eq_zero_iff.1 (by linarith only [hnorm, Real.cos_sq_add_sin_sq (ε / 4)])
    apply geodesicUnitSphere_ext_toVec; ext i; fin_cases i <;> simp [q_int, ha0, ha1, ha2]
  have hd_q0 : dist (geoS2 0 0) q_int = ε / 4 := by
    rw [dist_geoS2_eq_abs ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      zero_sub, abs_neg, abs_of_pos (by positivity)]
  have hd_qε : dist (geoS2 0 ε) q_int = 3 * ε / 4 := by
    rw [dist_geoS2_eq_abs ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      show ε - ε / 4 = 3 * ε / 4 by ring, abs_of_pos (by positivity)]
  have hF_qint : frechetSqFun P q_int = 3 * ε ^ 2 / 16 := by rw [hF_eval, hd_q0, hd_qε]; ring
  have hm_int : IsFrechetMean P q_int := isFrechetMean_iff.2 fun b ↦ by
    rw [hF_qint]; exact (hlb b).1
  have huniq (a : S2) (ha : IsFrechetMean P a) : a = q_int :=
    (hlb a).2 (hF_qint ▸ (isFrechetMean_iff.1 ha) q_int)
  have hopt1 : IsOptimalNMeans 1 P {q_int} := (quantizationError_one_eq_of_min P q_int
    (isFrechetMean_iff.1 hm_int) fun a ha ↦ (hlb a).2 (hF_qint ▸ ha)).2 {q_int} |>.2 rfl
  have hvor : voronoiRegion ({q_int} : Finset S2) q_int = Set.univ := by
    ext x; simp [ProbabilityTheory.voronoiRegion_def, MeasureTheory.voronoiCellIn_def]
  have hm_eq : m = (3 / 4 : ℝ) • (geoS2 0 0).toVec + (1 / 4 : ℝ) • (geoS2 0 ε).toVec := by
    have hdir w x : Integrable (fun y : S2 ↦ y.toVec) (ENNReal.ofReal w • Measure.dirac x) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    dsimp [m, P]; rw [integral_add_measure (hdir _ _) (hdir _ _), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
  have hm0 : m 0 = (3 + Real.cos ε) / 4 := by rw [hm_eq]; simp; ring
  have hm1 : m 1 = Real.sin ε / 4 := by rw [hm_eq]; simp; ring
  have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hm_ne : m ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : E3 ↦ v 0) h0; rw [hm0] at h; simp only [PiLp.zero_apply] at h
    linarith
  let q_ext := geodesicRadialProj hm_ne
  have hne_ext : q_ext ≠ q_int := fun heq ↦ by
    have h0 := congrArg (fun z : S2 ↦ z.toVec 0) heq
    have h1 := congrArg (fun z : S2 ↦ z.toVec 1) heq
    rw [geodesicRadialProj_toVec] at h0 h1
    simp only [PiLp.smul_apply, smul_eq_mul, one_div, hm0, hm1] at h0 h1
    have hq0 : q_int.toVec 0 = Real.cos (ε / 4) := by simp [q_int]
    have hq1 : q_int.toVec 1 = Real.sin (ε / 4) := by simp [q_int]
    rw [hq0] at h0; rw [hq1] at h1
    set t := ε / 4
    have ht_sin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by dsimp [t]; linarith [Real.pi_pos])
    have hcross : 4 * (‖m‖⁻¹ * ((3 + Real.cos ε) / 4) * Real.sin t -
        ‖m‖⁻¹ * (Real.sin ε / 4) * Real.cos t) = 0 := by rw [h0, h1]; ring
    have htrig : 3 * Real.sin t - 4 * Real.sin t ^ 3 =
        Real.sin (4 * t) * Real.cos t - Real.cos (4 * t) * Real.sin t := by
      have h := Real.sin_sub (4 * t) t; rw [show 4 * t - t = 3 * t by ring, Real.sin_three_mul] at h
      exact h
    have hid : 4 * (‖m‖⁻¹ * ((3 + Real.cos (4 * t)) / 4) * Real.sin t -
        ‖m‖⁻¹ * (Real.sin (4 * t) / 4) * Real.cos t) = ‖m‖⁻¹ * (4 * Real.sin t ^ 3) := by
      linear_combination ‖m‖⁻¹ * htrig
    rw [show ε = 4 * t by dsimp [t]; ring, hid] at hcross
    rcases mul_eq_zero.1 hcross with hinv | hcub
    · exact norm_ne_zero_iff.2 hm_ne (inv_eq_zero.1 hinv)
    · linarith [pow_pos ht_sin 3]
  have hlt_val : frechetSqFun P q_int < frechetSqFun P q_ext := lt_of_le_of_ne
    (isFrechetMean_iff.1 hm_int q_ext) fun heq ↦ hne_ext (huniq q_ext (isFrechetMean_iff.2 fun b ↦
      by rw [← heq]; exact isFrechetMean_iff.1 hm_int b))
  exact ⟨hprob, hsupp_δ, hsupp_pi8, hopt1, hvor, hm_int, huniq, hF_qint, hm_ne, hne_ext,
    fun h ↦ hne_ext (huniq q_ext h), hlt_val⟩

/-! ### 3. Chordal vs. Geodesic Distance Comparison & Optimal Set Shift -/
section ChordalComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exact chord-arc formula**: `dist x y = 2 * ρ * Real.sin (sphericalDist ρ x y / (2 * ρ))`. -/
theorem chordalDist_eq_two_mul_radius_mul_sin {ρ : ℝ} (hρ : 0 < ρ)
    (x y : Metric.sphere (0 : E) ρ) :
    dist x y = 2 * ρ * Real.sin (Metric.sphericalDist ρ x y / (2 * ρ)) := by
  let θ := sphericalDist ρ x y / ρ
  have hθ_pi : θ ≤ π := (div_le_iff₀ hρ).2
    (by simpa [mul_comm] using sphericalDist_le_mul_pi hρ.le x y)
  have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg
    (div_nonneg (sphericalDist_nonneg hρ.le x y) hρ.le) two_pos.le) (by linarith [Real.pi_pos])
  rw [show sphericalDist ρ x y / (2 * ρ) = θ / 2 by dsimp [θ]; ring]
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
  have hcos : ⟪(x : E), (y : E)⟫_ℝ = ρ ^ 2 * Real.cos θ := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (x : E) (y : E)
    rw [← sphericalDist_div_eq_angle hρ x y, mem_sphere_zero_iff_norm.1 x.2,
      mem_sphere_zero_iff_norm.1 y.2] at h; linear_combination -h
  have htwo := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at htwo
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, mem_sphere_zero_iff_norm.1 x.2,
    mem_sphere_zero_iff_norm.1 y.2, hcos, htwo]
  linear_combination -2 * ρ ^ 2 * Real.sin_sq_add_cos_sq (θ / 2)

/-- On `Metric.sphere (0 : E) ρ` (`0 < ρ`), `dist x y ≤ Metric.sphericalDist ρ x y`. -/
theorem chordalDist_le_sphericalDist {ρ : ℝ} (hρ : 0 < ρ) (x y : Metric.sphere (0 : E) ρ) :
    dist x y ≤ Metric.sphericalDist ρ x y := by
  rw [chordalDist_eq_two_mul_radius_mul_sin hρ]
  exact (mul_le_mul_of_nonneg_left (Real.sin_le (div_nonneg (sphericalDist_nonneg hρ.le x y)
    (by positivity))) (by positivity)).trans_eq (by field_simp [hρ.ne'])

/-- On `Metric.sphere (0 : E) ρ` (`0 < ρ`), `x ≠ y → dist x y < Metric.sphericalDist ρ x y`. -/
theorem chordalDist_lt_sphericalDist {ρ : ℝ} (hρ : 0 < ρ) {x y : Metric.sphere (0 : E) ρ}
    (hxy : x ≠ y) : dist x y < Metric.sphericalDist ρ x y := by
  rw [chordalDist_eq_two_mul_radius_mul_sin hρ]
  exact (mul_lt_mul_of_pos_left (Real.sin_lt (div_pos ((sphericalDist_nonneg hρ.le x y).lt_of_ne'
    (mt (sphericalDist_eq_zero_iff hρ x y).1 hxy)) (by positivity))) (by positivity)).trans_eq
    (by field_simp [hρ.ne'])

/-- **Non-asymptotic cubic chordal-geodesic agreement**:
`0 ≤ sphericalDist ρ x y - dist x y ≤ sphericalDist ρ x y ^ 3 / (24 * ρ ^ 2)`. -/
theorem chordal_sphericalDist_sub_le {ρ : ℝ} (hρ : 0 < ρ) (x y : Metric.sphere (0 : E) ρ) :
    0 ≤ Metric.sphericalDist ρ x y - dist x y ∧
      Metric.sphericalDist ρ x y - dist x y ≤ Metric.sphericalDist ρ x y ^ 3 / (24 * ρ ^ 2) := by
  refine ⟨sub_nonneg.2 (chordalDist_le_sphericalDist hρ x y), ?_⟩
  rw [chordalDist_eq_two_mul_radius_mul_sin hρ]; let u := sphericalDist ρ x y / (2 * ρ)
  have hu_nn : 0 ≤ u := div_nonneg (sphericalDist_nonneg hρ.le x y) (by positivity)
  have hd : sphericalDist ρ x y = 2 * ρ * u := by dsimp [u]; field_simp [hρ.ne']
  rw [show sphericalDist ρ x y - 2 * ρ * Real.sin u = 2 * ρ * (u - Real.sin u) by rw [hd]; ring,
    show sphericalDist ρ x y ^ 3 / (24 * ρ ^ 2) = 2 * ρ * (u ^ 3 / 6) by
      rw [hd]; have h := hρ.ne'; field_simp; ring]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.sin_ge_sub_cube hu_nn]) (by positivity)

/-- **Second-order agreement of chordal and geodesic distances**: non-asymptotic cubic error
bound `O(d³ / ρ²)` and diagonal ratio limit `dist p.1 p.2 / sphericalDist 1 p.1 p.2 → 1`. -/
theorem chordal_sphericalDist_second_order (hdim : 2 ≤ Module.finrank ℝ E)
    (u : Metric.sphere (0 : E) 1) :
    (∀ {ρ : ℝ}, 0 < ρ → ∀ x y : Metric.sphere (0 : E) ρ,
      0 ≤ Metric.sphericalDist ρ x y - dist x y ∧
        Metric.sphericalDist ρ x y - dist x y ≤ Metric.sphericalDist ρ x y ^ 3 / (24 * ρ ^ 2)) ∧
    (nhdsWithin (u, u)
      {p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 | p.1 ≠ p.2}).NeBot ∧
    Filter.Tendsto
      (fun p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
        dist p.1 p.2 / Metric.sphericalDist 1 p.1 p.2)
      (nhdsWithin (u, u) {p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 | p.1 ≠ p.2})
      (nhds 1) := by
  refine ⟨fun hρ x y ↦ chordal_sphericalDist_sub_le hρ x y, ?_, ?_⟩
  · refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
    obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.1 (mem_closure_iff_nhdsWithin_neBot.2
      (nhdsWithin_sphereOffAntipodalPairs_neBot hdim u.2)) ε hε
    obtain ⟨hq1, hq2, hqne, _⟩ := mem_sphereOffAntipodalPairs.1 hq
    exact ⟨(⟨q.1, hq1⟩, ⟨q.2, hq2⟩), fun heq ↦ hqne (congrArg Subtype.val heq),
      by simpa [Prod.dist_eq, Subtype.dist_eq] using hdist⟩
  · let coePair : sphere (0 : E) 1 × sphere (0 : E) 1 → E × E := fun p ↦ ((p.1 : E), (p.2 : E))
    have hopen : IsOpen {p : sphere (0 : E) 1 × sphere (0 : E) 1 | 0 < ⟪(p.1 : E), (p.2 : E)⟫_ℝ} :=
      isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd))
    have hpos : {p : sphere (0 : E) 1 × sphere (0 : E) 1 | 0 < ⟪(p.1 : E), (p.2 : E)⟫_ℝ} ∈
        nhdsWithin (u, u) {p | p.1 ≠ p.2} := nhdsWithin_le_nhds (hopen.mem_nhds (by
      change 0 < ⟪(u : E), (u : E)⟫_ℝ
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 u.2, one_pow]; norm_num))
    have hev : ∀ᶠ p in nhdsWithin (u, u) {p | p.1 ≠ p.2},
        coePair p ∈ sphereOffAntipodalPairs E := by
      filter_upwards [self_mem_nhdsWithin, hpos] with p hne hp
      refine mem_sphereOffAntipodalPairs.2 ⟨p.1.2, p.2.2, fun h ↦ hne (Subtype.ext h), fun hn ↦ ?_⟩
      dsimp only [coePair] at hn
      have h1 : ⟪(p.1 : E), (p.2 : E)⟫_ℝ = -1 := by
        rw [hn, inner_neg_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 p.2.2]; ring
      linarith
    have ht_coe := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within coePair
      (((continuous_subtype_val.prodMap continuous_subtype_val).continuousAt
        (x := (u, u))).tendsto.mono_left nhdsWithin_le_nhds) hev
    refine ((tendsto_norm_sub_div_projSphereDist u.2).comp ht_coe).congr' ?_
    filter_upwards [hpos] with p hp; dsimp only [Function.comp_apply, coePair]
    rw [Subtype.dist_eq, dist_eq_norm, projSphereDist_eq_sphericalDist_of_inner_nonneg hp.le]
end ChordalComparison

/-- **Distinct optimal 1-means and strict quantization error gap**:
on `(3 / 4) δ_{(1, 0, 0)} + (1 / 4) δ_{(0, 1, 0)}`, the chordal optimal `1`-mean
`a_chord = (3 / √10, 1 / √10, 0)` and geodesic optimal `1`-mean `q_int = geoS2 0 (π / 8)` are
distinct on `Metric.sphere (0 : E3) 1`, with strictly smaller chordal quantization error. -/
theorem chordal_vs_geodesic_distinct_optimal_mean :
    let _ := Classical.decEq (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)))
    let _ := Classical.decEq (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let P_geo : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac (geoS2 0 0) +
        ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (geoS2 0 (π / 2))
    let P_chord : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac (geographicalCoord zero_le_one 0 0) +
        ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (geographicalCoord zero_le_one 0 (π / 2))
    let q_int := geoS2 0 (π / 8)
    quantizationError 1 P_chord < quantizationError 1 P_geo ∧
    (∀ α : Finset (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))),
      IsOptimalNMeans 1 P_geo α ↔ α = {q_int}) ∧
    ∃ a_chord : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (a_chord : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![3 / √10, 1 / √10, 0] ∧
      (∀ α : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        IsOptimalNMeans 1 P_chord α ↔ α = {a_chord}) ∧
      a_chord ≠ q_int.val := by
  classical
  intro _ _ P_geo P_chord q_int
  let c₀ := geographicalCoord zero_le_one 0 0; let c₁ := geographicalCoord zero_le_one 0 (π / 2)
  let x_c : Fin 2 → sphere (0 : E3) 1 := ![c₀, c₁]; let p_c : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have hgeo := extrinsic_ne_intrinsic_two_point
  obtain ⟨hm_ne, hq_ext_vec, _, hq_int0, hq_ext_ne, _, _⟩ := hgeo.2.2.2.2
  obtain ⟨hq_geo, hopt_geo⟩ := quantizationError_one_eq_of_min P_geo q_int
    (isFrechetMean_iff.1 hgeo.2.1) fun a ha ↦ hgeo.2.2.1 a
    (isFrechetMean_iff.2 fun b ↦ ha.trans (isFrechetMean_iff.1 hgeo.2.1 b))
  have hF_c (a : sphere (0 : E3) 1) : frechetSqFun P_chord a =
      ∑ i : Fin 2, p_c i * ‖(x_c i : E3) - (a : E3)‖ ^ 2 := by
    rw [frechetSqFun_two_dirac (by norm_num) (by norm_num), Fin.sum_univ_two]
    simp only [p_c, x_c, c₀, c₁, Matrix.cons_val_zero, Matrix.cons_val_one, Subtype.dist_eq,
      dist_eq_norm]
  have heq_m : (∑ i : Fin 2, p_c i • (x_c i : E3)) = WithLp.toLp 2 ![3 / 4, 1 / 4, 0] := by
    rw [Fin.sum_univ_two]; ext k; fin_cases k <;> simp [p_c, x_c, c₀, c₁]
  have hm_c : (∑ i : Fin 2, p_c i • (x_c i : E3)) ≠ 0 := by rw [heq_m, ← hgeo.1]; exact hm_ne
  let a_chord : sphere (0 : E3) 1 := sphereRadialProj zero_lt_one hm_c
  have ha_c : (a_chord : E3) = WithLp.toLp 2 ![3 / √10, 1 / √10, 0] := by
    dsimp [a_chord]; rw [coe_sphereRadialProj, heq_m, two_point_weighted_radial_vec.2]
  have hc_min (a) := extrinsicDiscreteSphereCentroid_min Finset.univ p_c zero_lt_one x_c hm_c a
  obtain ⟨hq_c, hopt_c⟩ := quantizationError_one_eq_of_min P_chord a_chord
    (fun a ↦ by rw [hF_c a_chord, hF_c a]; exact (hc_min a).1) fun a ha ↦ (hc_min a).2.1
    (le_antisymm (by rw [← hF_c a, ← hF_c a_chord]; exact ha) (hc_min a).1)
  have hne_geo : a_chord ≠ q_int.val := fun heq ↦ hq_ext_ne <| geodesicUnitSphere_ext_toVec
    (by rw [hq_ext_vec, ← ha_c, GeodesicUnitSphere.toVec_def, congrArg Subtype.val heq])
  have hlt_err : quantizationError 1 P_chord < quantizationError 1 P_geo := by
    rw [hq_c, hq_geo]
    have hle_q : frechetSqFun P_chord a_chord ≤ frechetSqFun P_chord q_int.val := by
      rw [hF_c a_chord, hF_c q_int.val]; exact (hc_min q_int.val).1
    have hne0 : c₀ ≠ q_int.val := fun h ↦ by
      have h0 := congrArg (fun v : sphere (0 : E3) 1 ↦ (v : E3) 0 ^ 2) h
      rw [← q_int.toVec_def, hq_int0] at h0; simp [c₀] at h0
      nlinarith only [h0, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hne1 : c₁ ≠ q_int.val := fun h ↦ by
      have h0 := congrArg (fun v : sphere (0 : E3) 1 ↦ (v : E3) 0 ^ 2) h
      rw [← q_int.toVec_def, hq_int0] at h0; simp [c₁] at h0; linarith only [h0, Real.sqrt_nonneg 2]
    have hc_q : frechetSqFun P_chord q_int.val = (3 / 4 : ℝ) * dist c₀ q_int.val ^ 2 +
        (1 / 4 : ℝ) * dist c₁ q_int.val ^ 2 :=
      frechetSqFun_two_dirac (by norm_num) (by norm_num) _ _ _
    have hg_q : frechetSqFun P_geo q_int = (3 / 4 : ℝ) * sphericalDist 1 c₀ q_int.val ^ 2 +
        (1 / 4 : ℝ) * sphericalDist 1 c₁ q_int.val ^ 2 := by
      rw [frechetSqFun_two_dirac (by norm_num) (by norm_num), dist_geodesicUnitSphere_eq_arccos,
        dist_geodesicUnitSphere_eq_arccos, sphericalDist_one_eq_arccos, sphericalDist_one_eq_arccos]
      simp [c₀, c₁, GeodesicUnitSphere.toVec_def, congrArg GeodesicUnitSphere.val (geoS2_def _ _)]
    linarith only [hle_q, hc_q, hg_q,
      pow_lt_pow_left₀ (chordalDist_lt_sphericalDist zero_lt_one hne0) dist_nonneg two_ne_zero,
      pow_lt_pow_left₀ (chordalDist_lt_sphericalDist zero_lt_one hne1) dist_nonneg two_ne_zero]
  exact ⟨hlt_err, hopt_geo, a_chord, ha_c, hopt_c, hne_geo⟩

end Papers.arxiv_2511_05099
end
