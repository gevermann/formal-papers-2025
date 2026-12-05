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
public import Papers.arxiv_2511_05099.DiscreteArcQuantization
public import Papers.arxiv_2511_05099.OneDimQuantization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!
# Uniform Quantization on Spherical Curves and Unifying Reduction (Sections 4–7 & 9–10)

Formalization of Theorem 1.0.1 / Proposition 7.1.1 (`thm_closed_curve_reduction`,
`thm_arc_curve_reduction`), Section 4 equator (`thm_equator_structure`, `thm_equator_Vn`,
`thm_equator_ambient_oneMean`), Section 5 small circles (`thm_small_circle`,
`remark_small_circle_latitude`, `sphericalDist_le_smallCircleArcDist`), Section 6 great arcs
(`thm_greatArc_continuous`, `thm_greatArc_discrete`, `thm_greatArcIntrinsic_continuous`,
`remark_arc_to_circle`), `table1_summary`, and Section 9.2 (`exchange_strict_decrease`) from
Roychowdhury (`arXiv:2511.05099`), with standard Lean axioms.

## Main declarations

* **Interval lift & unifying curve reduction (Theorem 1.0.1 & Proposition 7.1.1)**:
  `uniformArcIccMeasure`, `uniformArcIccMidpoints`, `thm_arcIcc_continuous`,
  `voronoiRegion_map_isometryEquiv`, `thm_closed_curve_reduction`, `thm_arc_curve_reduction`.
* **Equator quantization (Section 4)**: `GeodesicEquator`, `equatorIsometryEquiv`,
  `equatorPoint`, `uniformEquatorMeasure`, `thm_equator_structure`, `thm_equator_Vn`,
  `thm_equator_ambient_oneMean`, `thm_equator_ambient_oneMean_scaling`.
* **Small circles (Section 5 & Sections 9.3, 10.3)**: `SmallCircleArc`, `smallCircleAngle`,
  `smallCircleIsometryEquiv`, `smallCirclePoint`, `dist_smallCirclePoint_eq_curveArcLength`,
  `uniformSmallCircleMeasure`, `thm_small_circle`, `remark_small_circle_latitude`,
  `sphericalDist_le_smallCircleArcDist`, `smallCircleToEquatorEquiv`,
  `dist_smallCircleToEquatorEquiv`, `example_smallCircle_discrete_sphere_scaling`.
* **Great circular arcs (Section 6)**: `GeodesicGreatArc`, `greatArcIsometryEquiv`,
  `uniformGreatArcMeasure`, `thm_greatArc_continuous`, `discreteGreatArcIccMeasure`,
  `discreteGreatArcMeasure`, `thm_greatArc_discrete`, `GreatArcIntrinsic`,
  `greatArcIntrinsicIsometryEquiv`, `uniformGreatArcIntrinsicMeasure`,
  `thm_greatArcIntrinsic_continuous`, `remark_arc_to_circle`.
* **Summary table & exchange argument (Sections 7.2 & 9.2)**: `table1_summary`,
  `exchange_strict_decrease`.

## Source correspondence

* **Theorem 1.0.1 & Proposition 7.1.1**: `thm_closed_curve_reduction`,
  `thm_arc_curve_reduction`.
* **Section 4**:
  `GeodesicEquator`, `equatorIsometryEquiv`, `thm_equator_structure`, `thm_equator_Vn`,
  `thm_equator_ambient_oneMean`.
* **Section 5 (`\label{thm:small-circle}`, Remark 5.1.2)**: `SmallCircleArc`,
  `smallCircleIsometryEquiv`, `thm_small_circle`, `remark_small_circle_latitude`,
  `sphericalDist_le_smallCircleArcDist`.
* **Section 6 (`\label{thm:arc-continuous}`, Remark 6.1.2)**:
  `thm_greatArc_continuous`, `thm_greatArc_discrete`, `thm_greatArcIntrinsic_continuous`,
  `remark_arc_to_circle`.
* **Table 1 & Section 9.2**: `table1_summary`, `exchange_strict_decrease`.

## Formalization Notes

None (Section 6.2 discrepancies are in `WorkedExamples.lean` and `DiscreteArcQuantization.lean`).
-/
public section
noncomputable section
namespace Papers.arxiv_2511_05099

open Filter Metric MeasureTheory ProbabilityTheory Set
open EuclideanGeometry (curveArcLength)
open scoped ENNReal NNReal Topology Real BigOperators InnerProductSpace
open scoped Papers.arxiv_2511_05099
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Circle and Arc Uniform Quantization Reduction (Theorem 1.0.1 & Proposition 7.1.1) -/
section Reduction
/-- Uniform probability measure on `Icc (0 : ℝ) L` via `Measure.comap Subtype.val`. -/
def uniformArcIccMeasure (L : ℝ) : Measure (Icc (0 : ℝ) L) :=
  Measure.comap (Subtype.val : Icc (0 : ℝ) L → ℝ) (uniformArcMeasure L)
theorem uniformArcIccMeasure_def (L : ℝ) : uniformArcIccMeasure L =
    Measure.comap (Subtype.val : Icc (0 : ℝ) L → ℝ) (uniformArcMeasure L) := (rfl)
/-- Pushing `uniformArcIccMeasure L` along `Subtype.val` recovers `uniformArcMeasure L`. -/
theorem map_subtypeVal_uniformArcIccMeasure (L : ℝ) :
    (uniformArcIccMeasure L).map Subtype.val = uniformArcMeasure L := by
  rw [uniformArcIccMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap,
    Subtype.range_coe_subtype, ofPred_mem_eq, uniformArcMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict_of_subset le_rfl]
/-- For `0 < L`, `uniformArcIccMeasure L` is a probability measure on `Icc (0 : ℝ) L`. -/
theorem isProbabilityMeasure_uniformArcIccMeasure {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (uniformArcIccMeasure L) := ⟨by
  have h := (isProbabilityMeasure_uniformArcMeasure hL).measure_univ
  rwa [← map_subtypeVal_uniformArcIccMeasure L,
    Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at h⟩
/-- Each midpoint `(2 * k + 1) * L / (2 * n)` lies in `Icc (0 : ℝ) L` when `0 ≤ L`. -/
theorem uniformArcMidpoint_mem_Icc {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (k : Fin n) :
    (2 * (k : ℝ) + 1) * L / (2 * (n : ℝ)) ∈ Icc (0 : ℝ) L := by
  have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.zero_lt_of_lt k.2)
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by nlinarith)⟩
/-- The `n` equally spaced sub-interval midpoints in `Icc (0 : ℝ) L`. -/
def uniformArcIccMidpoints {L : ℝ} (hL : 0 ≤ L) (n : ℕ) : Finset (Icc (0 : ℝ) L) :=
  Finset.univ.image fun k : Fin n ↦
    ⟨(2 * (k : ℝ) + 1) * L / (2 * (n : ℝ)), uniformArcMidpoint_mem_Icc hL k⟩
theorem uniformArcIccMidpoints_def {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    uniformArcIccMidpoints hL n = Finset.univ.image fun k : Fin n ↦
      ⟨(2 * (k : ℝ) + 1) * L / (2 * (n : ℝ)), uniformArcMidpoint_mem_Icc hL k⟩ := (rfl)
/-- Mapping `uniformArcIccMidpoints hL n` to `ℝ` gives `uniformArcMidpoints L n`. -/
@[simp] theorem image_subtypeVal_uniformArcIccMidpoints {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    (uniformArcIccMidpoints hL n).image Subtype.val = uniformArcMidpoints L n := by
  ext x; simp only [uniformArcIccMidpoints_def, uniformArcMidpoints_def, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨_, ⟨k, rfl⟩, h⟩⟩
private lemma finset_image_isometryEquiv {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] [DecidableEq N] (e : M ≃ᵢ N) (s : Finset M) :
    s.image e = s.map e.toEquiv.toEmbedding := by ext; rw [Finset.mem_image, Finset.mem_map]; rfl
private lemma distortionError_map_Icc {L : ℝ} (P : Measure (Icc (0 : ℝ) L))
    {α : Finset (Icc (0 : ℝ) L)} (hα : α.Nonempty) :
    distortionError (P.map Subtype.val) (α.image Subtype.val) = distortionError P α := by
  rw [← distortionOrder_two_eq_distortionError _ _ (hα.image _),
    ← distortionOrder_two_eq_distortionError _ α hα, distortionOrder_def, distortionOrder_def,
    integral_map continuous_subtype_val.measurable.aemeasurable
      ((continuous_pointSetDist (hα.image _)).measurable.pow_const 2).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [Real.rpow_two, pointSetDist_def, Finset.inf'_image]; congr 1)
private lemma lift_Icc_optimal {L : ℝ} (hL : 0 ≤ L) {μ : Measure (Icc (0 : ℝ) L)} {ν : Measure ℝ}
    (hmap : μ.map Subtype.val = ν) {n : ℕ} (hn : 1 ≤ n) {α : Finset (Icc (0 : ℝ) L)}
    (hα_ne : α.Nonempty) (hα_card : α.card ≤ n)
    (hopt : IsOptimalNMeans n ν (α.image Subtype.val)) :
    quantizationError n μ = quantizationError n ν ∧ IsOptimalNMeans n μ α := by
  let _ : Nonempty (Icc (0 : ℝ) L) := ⟨⟨0, le_rfl, hL⟩⟩
  have hd {γ : Finset (Icc (0 : ℝ) L)} (hγ : γ.Nonempty) :
      distortionError μ γ = distortionError ν (γ.image Subtype.val) :=
    hmap ▸ (distortionError_map_Icc μ hγ).symm
  have hq : quantizationError n μ = quantizationError n ν := le_antisymm
    (hopt.distortionError_eq_quantizationError ▸ hd hα_ne ▸
      quantizationError_le_distortionError hα_ne hα_card)
    (le_quantizationError hn fun _ hγ hc ↦ hd hγ ▸
      quantizationError_le_distortionError (hγ.image _) (Finset.card_image_le.trans hc))
  exact ⟨hq, isOptimalNMeans_iff_distortionError_eq_quantizationError.2
    ⟨hα_ne, hα_card, by rw [hd hα_ne, hopt.distortionError_eq_quantizationError, hq]⟩⟩
/-- Continuous uniform interval quantization lifted to `Icc (0 : ℝ) L`. -/
theorem thm_arcIcc_continuous {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    IsOptimalNMeans n (uniformArcIccMeasure L) (uniformArcIccMidpoints hL.le n) ∧
      (∀ α : Finset (Icc (0 : ℝ) L),
        IsOptimalNMeans n (uniformArcIccMeasure L) α → α = uniformArcIccMidpoints hL.le n) ∧
      quantizationError n (uniformArcIccMeasure L) = L ^ 2 / (12 * (n : ℝ) ^ 2) := by
  have hthm := thm_arc_continuous hL hn
  have hne : (uniformArcIccMidpoints hL.le n).Nonempty :=
    ⟨_, Finset.mem_image.2 ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨hq, hopt⟩ := lift_Icc_optimal hL.le (map_subtypeVal_uniformArcIccMeasure L) hn hne
    (Finset.card_image_le.trans (by simp))
    (by rw [image_subtypeVal_uniformArcIccMidpoints]; exact hthm.1)
  refine ⟨hopt, fun α hα ↦ ?_, hq.trans hthm.2.2⟩
  have hα_img : IsOptimalNMeans n (uniformArcMeasure L) (α.image Subtype.val) :=
    isOptimalNMeans_iff_distortionError_eq_quantizationError.2
      ⟨hα.nonempty.image _, Finset.card_image_le.trans hα.card_le, by
        conv_lhs => rw [← map_subtypeVal_uniformArcIccMeasure L]
        rw [distortionError_map_Icc _ hα.nonempty, hα.distortionError_eq_quantizationError, hq]⟩
  ext x; have hx := congrArg ((x : ℝ) ∈ ·)
    ((hthm.2.1 _ hα_img).trans (image_subtypeVal_uniformArcIccMidpoints hL.le n).symm)
  simp only [Finset.mem_image, Subtype.coe_inj, exists_eq_right] at hx; exact iff_of_eq hx
/-- Transport of closed Voronoi regions along an isometric equivalence `e : M ≃ᵢ N`. -/
theorem voronoiRegion_map_isometryEquiv {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]
    (e : M ≃ᵢ N) (α : Finset M) (a : M) :
    voronoiRegion (α.map e.toEquiv.toEmbedding) (e a) = e '' voronoiRegion α a := by
  ext y; rw [← e.apply_symm_apply y, mem_voronoiRegion_iff]
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, IsometryEquiv.coe_toEquiv,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, e.dist_eq, mem_image,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right, mem_voronoiRegion_iff]
private lemma norm_addCircle_coe_eq_abs {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : |x| ≤ p / 2) :
    ‖(x : AddCircle p)‖ = |x| := by
  have h0 {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ p / 2) : ‖(y : AddCircle p)‖ = y := by
    rw [← dist_zero_right (y : AddCircle p), ← AddCircle.coe_zero,
      addCircle_dist_coe_eq_ite hp ⟨hy0, hy.trans_lt (half_lt_self hp)⟩ ⟨le_rfl, hp⟩,
      sub_zero, abs_of_nonneg hy0, ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢; exact h0 hx0 hx
  · rw [abs_of_nonpos hx0] at hx ⊢; rw [← norm_neg, ← AddCircle.coe_neg]; exact h0 (by linarith) hx
private lemma addCircle_coe_eq_of_sub {L a b : ℝ} (k : ℤ) (h : a - b = (k : ℝ) * L) :
    (a : AddCircle L) = (b : AddCircle L) :=
  QuotientAddGroup.eq.2 <| AddSubgroup.mem_zmultiples_iff.2
    ⟨-k, by rw [zsmul_eq_mul, Int.cast_neg]; linarith⟩
private lemma addCircle_voronoiRegion_zero {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    let α₀ : Finset (AddCircle L) :=
      Finset.univ.image fun m : Fin n ↦ (((m : ℝ) * L / (n : ℝ) : ℝ) : AddCircle L)
    voronoiRegion α₀ 0 =
      (fun t : ℝ ↦ (t : AddCircle L)) '' {u : ℝ | |u| ≤ L / (2 * (n : ℝ))} := by
  have : Fact (0 < L) := ⟨hL⟩; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; intro α₀; ext w
  simp only [mem_voronoiRegion_iff, α₀, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, mem_image, mem_ofPred_eq, dist_zero_right]
  refine ⟨fun hw ↦ ?_, fun ⟨u, hu, huw⟩ m ↦ ?_⟩
  · let u : ℝ := (AddCircle.equivIoc L (-L / 2) w : ℝ)
    have hu_coe : (u : AddCircle L) = w := AddCircle.coe_equivIoc
    have hm := (AddCircle.equivIoc L (-L / 2) w).2; simp only [mem_Ioc] at hm
    have hm2 : |u| ≤ L / 2 := abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hw_norm : ‖w‖ = |u| := hu_coe ▸ norm_addCircle_coe_eq_abs hL hm2
    have hdist (v : ℝ) : dist w (v : AddCircle L) ≤ |u - v| := by
      rw [dist_eq_norm, ← hu_coe, ← AddCircle.coe_sub, AddCircle.norm_eq' L hL]
      have h0 := mul_le_mul_of_nonneg_left (round_le (L⁻¹ * (u - v)) 0) hL.le
      simp only [Int.cast_zero, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hL)] at h0
      rwa [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at h0
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact ⟨u, by simpa using hm2, hu_coe⟩
    · have hLn : 0 < L / n := div_pos hL hn_pos
      have hm1 := hw ⟨n - 1, by omega⟩
      rw [addCircle_coe_eq_of_sub 1 (a := ((n - 1 : ℕ) : ℝ) * L / n) (b := -(L / n))
        (by rw [Nat.cast_sub hn, Nat.cast_one]; field_simp; ring)] at hm1
      have hw1 := hw ⟨1, hn2⟩
      simp only [Nat.cast_one, one_mul] at hw1
      have h1 : |u| ≤ |u - L / n| := by simpa [hw_norm] using hw1.trans (hdist (L / n))
      have h2 : |u| ≤ |u + L / n| := by
        simpa [hw_norm, sub_neg_eq_add] using hm1.trans (hdist (-(L / n)))
      have hsq1 : u ^ 2 ≤ (u - L / n) ^ 2 := sq_le_sq.2 h1
      have hsq2 : u ^ 2 ≤ (u + L / n) ^ 2 := sq_le_sq.2 h2
      have hr := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (L / n) * (L / n - 2 * u)) hLn
      have hl := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (L / n) * (L / n + 2 * u)) hLn
      rw [show L / (2 * (n : ℝ)) = (L / n) / 2 by ring]
      exact ⟨u, abs_le.2 ⟨by linarith, by linarith⟩, hu_coe⟩
  · rw [← huw]; have hu2 : |u| ≤ L / 2 := hu.trans
      (div_le_div_of_nonneg_left hL.le zero_lt_two (by exact_mod_cast (by omega : 2 ≤ 2 * n)))
    rcases Nat.eq_zero_or_pos m.1 with hm0 | hm_pos
    · rw [(Fin.ext hm0 : m = ⟨0, hn⟩)]; simp [norm_addCircle_coe_eq_abs hL hu2]
    · set d : ℝ := (m : ℝ) * L / n - u
      have hm1 : L / n ≤ (m : ℝ) * L / n := div_le_div_of_nonneg_right
        (le_mul_of_one_le_left hL.le (by exact_mod_cast hm_pos)) hn_pos.le
      have hmn : (m : ℝ) * L / n ≤ L - L / n := by
        have : (m : ℝ) + 1 ≤ n := by exact_mod_cast m.2
        rw [show L - L / n = ((n : ℝ) - 1) * L / n by field_simp]; gcongr; linarith
      have hu' := abs_le.1 hu; have hp2 : 0 < L / (2 * n) := by positivity
      have h2n : L / (n : ℝ) = 2 * (L / (2 * n)) := by ring
      have hd_lb : L / (2 * n) ≤ d := by linarith [hu'.2, hm1, h2n]
      have hd_ub : L / (2 * n) ≤ L - d := by linarith [hu'.1, hmn, h2n]
      have hd0 : 0 ≤ d := hp2.le.trans hd_lb
      rw [norm_addCircle_coe_eq_abs hL hu2, dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
      refine (hu.trans (le_min hd_lb hd_ub)).trans_eq ?_
      change min d (L - d) = ‖((d : ℝ) : AddCircle L)‖
      rw [← dist_zero_right ((d : ℝ) : AddCircle L), ← AddCircle.coe_zero,
        addCircle_dist_coe_eq_min hL ⟨hd0, by linarith [hp2, hd_ub]⟩ ⟨le_rfl, hL⟩, sub_zero,
        abs_of_nonneg hd0]
private lemma addCircle_voronoiRegion_eq {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n)
    (θ₀ : ℝ) (k : Fin n) :
    let α : Finset (AddCircle L) :=
      Finset.univ.image fun j : Fin n ↦ ((θ₀ + (j : ℝ) * L / (n : ℝ) : ℝ) : AddCircle L)
    voronoiRegion α ((θ₀ + (k : ℝ) * L / (n : ℝ) : ℝ) : AddCircle L) =
      (fun t : ℝ ↦ (t : AddCircle L)) ''
        {t : ℝ | |t - (θ₀ + (k : ℝ) * L / (n : ℝ))| ≤ L / (2 * (n : ℝ))} := by
  intro α; have : NeZero n := ⟨by omega⟩; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let c : AddCircle L := ((θ₀ + (k : ℝ) * L / n : ℝ) : AddCircle L)
  let sh := isometryEquiv_addCircle_shift L c
  let α₀ : Finset (AddCircle L) :=
    Finset.univ.image fun m : Fin n ↦ (((m : ℝ) * L / n : ℝ) : AddCircle L)
  have hstep (m : Fin n) : sh (((m : ℝ) * L / n : ℝ) : AddCircle L) =
      ((θ₀ + ((k + m : Fin n) : ℝ) * L / n : ℝ) : AddCircle L) := by
    simp only [sh, c, isometryEquiv_addCircle_shift_apply, ← AddCircle.coe_add]
    refine addCircle_coe_eq_of_sub (((k.1 + m.1) / n : ℕ) : ℤ) ?_
    have hd : (k.1 : ℝ) + m.1 = n * (((k.1 + m.1) / n : ℕ) : ℝ) + ((k + m : Fin n).1 : ℕ) := by
      exact_mod_cast (Nat.div_add_mod (k.1 + m.1) n).symm
    rw [Int.cast_natCast]; field_simp; linear_combination L * hd
  have hmap_α : α₀.map sh.toEquiv.toEmbedding = α := by
    ext z; simp only [α₀, α, Finset.mem_map, Function.Embedding.coeFn_mk,
      IsometryEquiv.coe_toEquiv, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨k + m, (hstep m).symm.trans hm⟩,
      fun ⟨j, hj⟩ ↦ ⟨j - k, (hstep (j - k)).trans (by rw [add_sub_cancel]; exact hj)⟩⟩
  change voronoiRegion α c = _
  rw [← hmap_α, ← (by simp [sh, c] : sh 0 = c), voronoiRegion_map_isometryEquiv sh α₀ 0,
    addCircle_voronoiRegion_zero hL hn]
  ext z; simp only [mem_image, mem_ofPred_eq]; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u + (θ₀ + (k : ℝ) * L / n), by simpa using hu, ?_⟩
    simp only [sh, c, isometryEquiv_addCircle_shift_apply, ← AddCircle.coe_add]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨((t - (θ₀ + (k : ℝ) * L / n) : ℝ) : AddCircle L), ⟨_, ht, rfl⟩, ?_⟩
    simp only [sh, c, isometryEquiv_addCircle_shift_apply, ← AddCircle.coe_add]; congr 1; ring
private lemma voronoiRegion_icc_midpoints {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    voronoiRegion (uniformArcIccMidpoints hL.le n)
        ⟨(2 * (k : ℝ) + 1) * L / (2 * (n : ℝ)), uniformArcMidpoint_mem_Icc hL.le k⟩ =
      {s : Icc (0 : ℝ) L |
        (s : ℝ) ∈ Icc ((k : ℝ) * L / (n : ℝ)) (((k : ℝ) + 1) * L / (n : ℝ))} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; have hLn : 0 < L / n := div_pos hL hn_pos
  have hdiff (x : ℝ) (j : Fin n) :
      (x - (2 * (k : ℝ) + 1) * L / (2 * n)) ^ 2 - (x - (2 * (j : ℝ) + 1) * L / (2 * n)) ^ 2 =
        ((j : ℝ) - k) * (L / n) * (2 * x - ((k : ℝ) + j + 1) * (L / n)) := by ring
  ext s; rw [mem_voronoiRegion_iff]; simp only [uniformArcIccMidpoints_def, Finset.mem_image,
    Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, Subtype.dist_eq,
    Real.dist_eq, mem_ofPred_eq, mem_Icc]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hsL, hsR⟩ j ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
    · rw [hk0, Nat.cast_zero, zero_mul, zero_div]; exact s.2.1
    · have h1 := sub_nonpos.2 (sq_le_sq.2 (h ⟨k.1 - 1, by omega⟩))
      rw [hdiff _ ⟨k.1 - 1, by omega⟩, Fin.val_mk, Nat.cast_sub hk_pos, Nat.cast_one] at h1
      have := nonneg_of_mul_nonpos_right h1 (by rw [show (k : ℝ) - 1 - k = -1 by ring]; nlinarith)
      linarith [show ((k : ℝ) + ((k : ℝ) - 1) + 1) * (L / n) = 2 * ((k : ℝ) * L / n) by ring]
  · by_cases hkn : k.1 + 1 < n
    · have h1 := sub_nonpos.2 (sq_le_sq.2 (h ⟨k.1 + 1, hkn⟩))
      rw [hdiff _ ⟨k.1 + 1, hkn⟩, Fin.val_mk, Nat.cast_add, Nat.cast_one] at h1
      have := nonpos_of_mul_nonpos_right h1 (by rw [show (k : ℝ) + 1 - k = 1 by ring]; positivity)
      linarith [show ((k : ℝ) + ((k : ℝ) + 1) + 1) * (L / n) = 2 * (((k : ℝ) + 1) * L / n) by ring]
    · rw [show (k : ℝ) + 1 = n by exact_mod_cast (by omega : k.1 + 1 = n),
        mul_comm (n : ℝ) L, mul_div_cancel_right₀ _ hn_pos.ne']; exact s.2.2
  · apply sq_le_sq.1; rw [← sub_nonpos, hdiff _ j]
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast (hjk : j.1 + 1 ≤ k.1)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hLn.le)
        (by nlinarith [show (k : ℝ) * L / n = k * (L / n) by ring])
    · simp
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast (hkj : k.1 + 1 ≤ j.1)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hLn.le)
        (by nlinarith [show ((k : ℝ) + 1) * L / n = (k + 1) * (L / n) by ring])
private lemma hasQuantizationDim_and_coeff_of_quantError {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {P : Measure M} {C : ℝ} (hC : 0 < C)
    (hval : ∀ m : ℕ, 1 ≤ m → quantizationError m P = C / (m : ℝ) ^ 2) :
    HasQuantizationDimension P 1 ∧ HasQuantizationCoeff 2 1 P C :=
  let h1 := hasQuantizationDim_and_coeff_of_exact (P := P) zero_lt_two zero_lt_one hC
    fun m hm ↦ by rw [quantErrorOrder_two_eq_quantizationError, hval m hm]; simp
  ⟨hasQuantizationDim_two_iff_hasQuantizationDimension.1 h1.1, h1.2⟩
/-- **Theorem 1.0.1 & Proposition 7.1.1 (closed curve)**: quantization on `AddCircle L ≃ᵢ C`. -/
theorem thm_closed_curve_reduction {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
    {L : ℝ} (hL : 0 < L) [Fact (0 < L)] (e : AddCircle L ≃ᵢ C) {n : ℕ} (hn : 1 ≤ n) :
    let P : Measure C := AddCircle.haarAddCircle.map e
    quantizationError n P = L ^ 2 / (12 * (n : ℝ) ^ 2) ∧
    (let _ := Classical.decEq C
    ∀ α : Finset C, IsOptimalNMeans n P α ↔ ∃ θ₀ : ℝ, α = Finset.univ.image
      fun k : Fin n ↦ e ((θ₀ + (k : ℝ) * L / (n : ℝ) : ℝ) : AddCircle L)) ∧
    (let _ := Classical.decEq C
    ∀ θ₀ : ℝ, ∀ k : Fin n,
      let α : Finset C := Finset.univ.image
        fun j : Fin n ↦ e ((θ₀ + (j : ℝ) * L / (n : ℝ) : ℝ) : AddCircle L)
      voronoiRegion α (e ((θ₀ + (k : ℝ) * L / (n : ℝ) : ℝ) : AddCircle L)) =
        e '' ((fun t : ℝ ↦ (t : AddCircle L)) ''
          {t : ℝ | |t - (θ₀ + (k : ℝ) * L / (n : ℝ))| ≤ L / (2 * (n : ℝ))})) ∧
    (HasQuantizationDimension P 1 ∧ HasQuantizationCoeff 2 1 P (L ^ 2 / 12)) := by
  classical
  intro P
  have hval (m : ℕ) (hm : 1 ≤ m) : quantizationError m P = L ^ 2 / (12 * (m : ℝ) ^ 2) := by
    rw [quantizationError_map_isometryEquiv e m, (quantError_haarAddCircle hL hm).1]
  refine ⟨hval n hn, fun α ↦ ?_, fun θ₀ k ↦ ?_,
    hasQuantizationDim_and_coeff_of_quantError (by positivity) (fun m hm ↦ by rw [hval m hm]; ring)⟩
  · have hpull : α = (α.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding := by ext; simp
    have h1 := isOptimalNMeans_map_isometryEquiv e n AddCircle.haarAddCircle
      (α.map e.symm.toEquiv.toEmbedding)
    rw [← hpull] at h1; rw [h1, (quantError_haarAddCircle hL hn).2]
    exact ⟨fun ⟨θ₀, hβ⟩ ↦ ⟨θ₀, by rw [hpull, hβ]; ext y; simp [e.eq_symm_apply]⟩,
      fun ⟨θ₀, hα⟩ ↦ ⟨θ₀, by rw [hα]; ext y; simp⟩⟩
  · let α₀ : Finset (AddCircle L) :=
      Finset.univ.image fun j : Fin n ↦ ((θ₀ + (j : ℝ) * L / n : ℝ) : AddCircle L)
    have hmap : (Finset.univ.image fun j : Fin n ↦
        e ((θ₀ + (j : ℝ) * L / n : ℝ) : AddCircle L)) = α₀.map e.toEquiv.toEmbedding := by
      rw [← finset_image_isometryEquiv]; dsimp only [α₀]; rw [Finset.image_image]; rfl
    dsimp only; rw [hmap, voronoiRegion_map_isometryEquiv, addCircle_voronoiRegion_eq hL hn θ₀ k]
/-- **Proposition 7.1.1 (arc)**: quantization lifted along `Icc (0 : ℝ) L ≃ᵢ C`. -/
theorem thm_arc_curve_reduction {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
    {L : ℝ} (hL : 0 < L) (e : Icc (0 : ℝ) L ≃ᵢ C) {n : ℕ} (hn : 1 ≤ n) :
    let P : Measure C := (uniformArcIccMeasure L).map e
    quantizationError n P = L ^ 2 / (12 * (n : ℝ) ^ 2) ∧
    (let _ := Classical.decEq C
    let αOpt : Finset C := (uniformArcIccMidpoints hL.le n).image e
    IsOptimalNMeans n P αOpt ∧ (∀ α : Finset C, IsOptimalNMeans n P α → α = αOpt) ∧
    (∀ k : Fin n,
      let m_k : Icc (0 : ℝ) L :=
        ⟨(2 * (k : ℝ) + 1) * L / (2 * (n : ℝ)), uniformArcMidpoint_mem_Icc hL.le k⟩
      voronoiRegion αOpt (e m_k) = e '' {s : Icc (0 : ℝ) L |
        (s : ℝ) ∈ Icc ((k : ℝ) * L / (n : ℝ)) (((k : ℝ) + 1) * L / (n : ℝ))})) ∧
    (HasQuantizationDimension P 1 ∧ HasQuantizationCoeff 2 1 P (L ^ 2 / 12)) := by
  intro P
  have hval (m : ℕ) (hm : 1 ≤ m) : quantizationError m P = L ^ 2 / (12 * (m : ℝ) ^ 2) := by
    rw [quantizationError_map_isometryEquiv e m, (thm_arcIcc_continuous hL hm).2.2]
  refine ⟨hval n hn, ?_, hasQuantizationDim_and_coeff_of_quantError (by positivity)
    (fun m hm ↦ by rw [hval m hm]; ring)⟩
  dsimp only; let _ := Classical.decEq C
  have hαOpt_map := finset_image_isometryEquiv e (uniformArcIccMidpoints hL.le n)
  refine ⟨by rw [hαOpt_map, isOptimalNMeans_map_isometryEquiv e]
             exact (thm_arcIcc_continuous hL hn).1,
    fun α hα ↦ ?_, fun k ↦ by
      rw [hαOpt_map, voronoiRegion_map_isometryEquiv e, voronoiRegion_icc_midpoints hL hn k]⟩
  have hpull : α = (α.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding := by ext; simp
  rw [hpull, isOptimalNMeans_map_isometryEquiv e] at hα
  rw [(thm_arcIcc_continuous hL hn).2.1 _ hα] at hpull; rw [hpull, hαOpt_map]
end Reduction

/-! ### 2. Equator on Actual Sphere Carrier (`Section 4`) -/
section Equator
private lemma mul_cos_pos {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    0 < ρ * Real.cos lam := mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1], hlam.2⟩)
private lemma mul_cos_sin_atan2 {r x₀ x₁ : ℝ} (hr : 0 < r) (hsq : x₀ ^ 2 + x₁ ^ 2 = r ^ 2) :
    r * Real.cos (atan2 x₁ x₀) = x₀ ∧ r * Real.sin (atan2 x₁ x₀) = x₁ := by
  have hne : x₀ ≠ 0 ∨ x₁ ≠ 0 := by
    by_contra h0; push Not at h0; rw [h0.1, h0.2] at hsq; nlinarith [sq_pos_of_pos hr]
  have hsqrt : √(x₀ ^ 2 + x₁ ^ 2) = r := by rw [hsq, Real.sqrt_sq hr.le]
  exact ⟨by rw [cos_atan2 hne, hsqrt, mul_div_cancel₀ _ hr.ne'],
    by rw [sin_atan2, hsqrt, mul_div_cancel₀ _ hr.ne']⟩
private lemma cos_sub_div_eq_cos_dist_div {L r : ℝ} [Fact (0 < L)] (hr : 0 < r)
    (hL : L = 2 * π * r) (a b : AddCircle L) :
    Real.cos ((AddCircle.equivIco L 0 a : ℝ) / r - (AddCircle.equivIco L 0 b : ℝ) / r) =
        Real.cos (dist a b / r) ∧ dist a b / r ≤ π := by
  let s₁ := (AddCircle.equivIco L 0 a : ℝ); let s₂ := (AddCircle.equivIco L 0 b : ℝ)
  have hdist : dist a b = min |s₁ - s₂| (L - |s₁ - s₂|) := by
    conv_lhs => rw [← AddCircle.coe_equivIco (p := L) (a := 0) (y := a),
      ← AddCircle.coe_equivIco (p := L) (a := 0) (y := b)]
    exact addCircle_dist_coe_eq_min Fact.out
      (by simpa [s₁, zero_add] using (AddCircle.equivIco L 0 a).2)
      (by simpa [s₂, zero_add] using (AddCircle.equivIco L 0 b).2)
  change Real.cos (s₁ / r - s₂ / r) = _ ∧ _
  rw [show s₁ / r - s₂ / r = (s₁ - s₂) / r by ring, ← Real.cos_abs ((s₁ - s₂) / r),
    abs_div, abs_of_pos hr, hdist]
  rcases le_or_gt |s₁ - s₂| (π * r) with h | h
  · rw [min_eq_left (by linarith [hL])]; exact ⟨rfl, (div_le_iff₀ hr).2 h⟩
  · rw [min_eq_right (by linarith [hL])]
    have hle : (L - |s₁ - s₂|) / r ≤ π := (div_le_iff₀ hr).2 (by linarith [hL])
    rw [show (L - |s₁ - s₂|) / r = 2 * π - |s₁ - s₂| / r by rw [hL]; field_simp] at *
    rw [Real.cos_two_pi_sub]; exact ⟨rfl, hle⟩
private def latSphereEquiv {L ρ φ r : ℝ} (hL : L = 2 * π * r) (hρ : 0 < ρ)
    (hφ : φ ∈ Ioo (-π / 2) (π / 2)) (hr : r = ρ * Real.cos φ) :
    AddCircle L ≃ {x : Metric.sphere (0 : E3) ρ // (x : E3) 2 = ρ * Real.sin φ} where
  toFun s := Quotient.liftOn' s (fun t : ℝ ↦ ⟨geographicalCoord hρ.le φ (t / r), by simp⟩)
    fun s₁ s₂ hrel ↦ by
      have hrp := hr ▸ mul_cos_pos hρ hφ
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.leftRel_apply.1 hrel)
      have hs₂ : s₂ / r = s₁ / r + (k : ℝ) * (2 * π) := by
        rw [zsmul_eq_mul, hL] at hk
        rw [show s₂ = s₁ + (k : ℝ) * (2 * π * r) by linarith, add_div]; field_simp [hrp.ne']
      apply Subtype.ext; apply Subtype.ext; ext i
      fin_cases i <;> simp [hs₂, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  invFun x := ((r * atan2 ((x.1 : E3) 1) ((x.1 : E3) 0) : ℝ) : AddCircle L)
  left_inv s := by
    have hrp := hr ▸ mul_cos_pos hρ hφ; have : Fact (0 < L) := ⟨by rw [hL]; positivity⟩
    let t := (AddCircle.equivIoc L (-L / 2) s : ℝ)
    have ht := (AddCircle.equivIoc L (-L / 2) s).2
    change t ∈ Ioc (-L / 2) (-L / 2 + L) at ht; rw [mem_Ioc, hL] at ht
    have ht_Ioc : t / r ∈ Ioc (-π) π :=
      ⟨(lt_div_iff₀ hrp).2 (by linarith [ht.1]), (div_le_iff₀ hrp).2 (by linarith [ht.2])⟩
    have hcoe : (t : AddCircle L) = s := AddCircle.coe_equivIoc
    rw [← hcoe]; change ((r * atan2 ((geographicalCoord hρ.le φ (t / r) : E3) 1)
      ((geographicalCoord hρ.le φ (t / r) : E3) 0) : ℝ) : AddCircle L) = (t : AddCircle L)
    rw [coe_geographicalCoord, atan2_geographicalCoordVec hρ hφ ht_Ioc, mul_div_cancel₀ _ hrp.ne']
  right_inv x := by
    have hcos := hr ▸ mul_cos_pos hρ hφ; have hnorm := EuclideanSpace.norm_sq_eq (x.1 : E3)
    rw [mem_sphere_zero_iff_norm.1 x.1.2, Fin.sum_univ_three] at hnorm
    have hsq : ((x.1 : E3) 0) ^ 2 + ((x.1 : E3) 1) ^ 2 = r ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs, x.2] at hnorm
      rw [hr]; linear_combination -hnorm - ρ ^ 2 * Real.sin_sq_add_cos_sq φ
    obtain ⟨hc, hs⟩ := mul_cos_sin_atan2 hcos hsq
    apply Subtype.ext; apply Subtype.ext
    change (geographicalCoord hρ.le φ (r * atan2 _ _ / r) : E3) = _
    rw [coe_geographicalCoord, mul_div_cancel_left₀ _ hcos.ne']; ext i; dsimp only
    fin_cases i <;> simp [geographicalCoordVec_apply_zero, geographicalCoordVec_apply_one,
      geographicalCoordVec_apply_two, ← hr, hc, hs, x.2]
/-- The equator on `GeodesicSphereAt (EuclideanSpace ℝ (Fin 3)) hρ`. -/
abbrev GeodesicEquator (ρ : ℝ) (hρ : 0 < ρ) : Type :=
  {x : GeodesicSphereAt (EuclideanSpace ℝ (Fin 3)) hρ // x.val ∈ equatorSet ρ}
/-- Intrinsic arc-length isometry `AddCircle (2 * π * ρ) ≃ᵢ GeodesicEquator ρ hρ`. -/
def equatorIsometryEquiv {ρ : ℝ} (hρ : 0 < ρ) : AddCircle (2 * π * ρ) ≃ᵢ GeodesicEquator ρ hρ :=
  let h0 : (0 : ℝ) ∈ Ioo (-π / 2) (π / 2) := ⟨by linarith [Real.pi_pos], by positivity⟩
  let e := latSphereEquiv (rfl : 2 * π * ρ = 2 * π * ρ) hρ h0 (by simp)
  { toFun := fun s ↦ ⟨⟨(e s).1⟩, mem_equatorSet_iff.2 (by simpa using (e s).2)⟩
    invFun := fun x ↦ e.symm ⟨x.1.val, by simpa using mem_equatorSet_iff.1 x.2⟩
    left_inv := fun s ↦ e.left_inv s
    right_inv := fun x ↦ Subtype.ext <| GeodesicSphereAt.ext <|
      congrArg (fun p ↦ p.1) <| e.right_inv ⟨x.1.val, by simpa using mem_equatorSet_iff.1 x.2⟩
    isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
      have : Fact (0 < 2 * π * ρ) := ⟨by positivity⟩
      conv_lhs => rw [← AddCircle.coe_equivIco (p := 2 * π * ρ) (a := 0) (y := a),
        ← AddCircle.coe_equivIco (p := 2 * π * ρ) (a := 0) (y := b)]
      change Metric.sphericalDist ρ
          (geographicalCoord hρ.le 0 ((AddCircle.equivIco (2 * π * ρ) 0 a : ℝ) / ρ))
          (geographicalCoord hρ.le 0 ((AddCircle.equivIco (2 * π * ρ) 0 b : ℝ) / ρ)) = dist a b
      obtain ⟨hcos, hle⟩ := cos_sub_div_eq_cos_dist_div hρ rfl a b
      rw [sphericalDist_geographicalCoord hρ]; simp only [Real.sin_zero, zero_mul, Real.cos_zero,
        one_mul, zero_add, hcos, Real.arccos_cos (by positivity) hle, mul_div_cancel₀ _ hρ.ne'] }
@[simp] theorem equatorIsometryEquiv_apply_coe {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    (equatorIsometryEquiv hρ (s : AddCircle (2 * π * ρ))).1.val =
      geographicalCoord hρ.le 0 (s / ρ) := (rfl)
/-- Point on `GeodesicEquator ρ hρ` at longitude `θ`. -/
def equatorPoint {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) : GeodesicEquator ρ hρ :=
  equatorIsometryEquiv hρ ((ρ * θ : ℝ) : AddCircle (2 * π * ρ))
theorem equatorPoint_def {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    equatorPoint hρ θ = equatorIsometryEquiv hρ ((ρ * θ : ℝ) : AddCircle (2 * π * ρ)) := (rfl)
@[simp] theorem equatorPoint_val {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    (equatorPoint hρ θ).1.val = geographicalCoord hρ.le 0 θ := by
  rw [equatorPoint_def, equatorIsometryEquiv_apply_coe, mul_div_cancel_left₀ _ hρ.ne']
/-- Uniform arc-length probability measure on `GeodesicEquator ρ hρ`. -/
def uniformEquatorMeasure {ρ : ℝ} (hρ : 0 < ρ) : Measure (GeodesicEquator ρ hρ) :=
  let _ : Fact (0 < 2 * π * ρ) := ⟨by positivity⟩
  AddCircle.haarAddCircle.map (equatorIsometryEquiv hρ)
theorem uniformEquatorMeasure_def {ρ : ℝ} (hρ : 0 < ρ) : uniformEquatorMeasure hρ =
    let _ : Fact (0 < 2 * π * ρ) := ⟨by positivity⟩
    AddCircle.haarAddCircle.map (equatorIsometryEquiv hρ) := (rfl)
scoped instance isProbabilityMeasure_uniformEquatorMeasure {ρ : ℝ} (hρ : 0 < ρ) :
    IsProbabilityMeasure (uniformEquatorMeasure hρ) := by
  let _ : Fact (0 < 2 * π * ρ) := ⟨by positivity⟩; rw [uniformEquatorMeasure_def]; infer_instance
/-- **Theorem 4.2.1 (`thm:equator-structure`)**: optimal `n`-means and Voronoi arcs. -/
theorem thm_equator_structure {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 1 ≤ n) :
    (let _ := Classical.decEq (GeodesicEquator ρ hρ)
    ∀ α : Finset (GeodesicEquator ρ hρ), IsOptimalNMeans n (uniformEquatorMeasure hρ) α ↔
      ∃ θ₀ : ℝ, α = Finset.univ.image fun k : Fin n ↦ equatorIsometryEquiv hρ
        ((θ₀ + (k : ℝ) * (2 * π * ρ) / (n : ℝ) : ℝ) : AddCircle (2 * π * ρ))) ∧
    (let _ := Classical.decEq (GeodesicEquator ρ hρ)
    ∀ θ₀ : ℝ, ∀ k : Fin n,
      let α : Finset (GeodesicEquator ρ hρ) := Finset.univ.image fun j : Fin n ↦
        equatorIsometryEquiv hρ ((θ₀ + (j : ℝ) * (2 * π * ρ) / (n : ℝ) : ℝ) : AddCircle (2 * π * ρ))
      voronoiRegion α (equatorIsometryEquiv hρ
          ((θ₀ + (k : ℝ) * (2 * π * ρ) / (n : ℝ) : ℝ) : AddCircle (2 * π * ρ))) =
        equatorIsometryEquiv hρ '' ((fun t : ℝ ↦ (t : AddCircle (2 * π * ρ))) ''
          {t : ℝ | |t - (θ₀ + (k : ℝ) * (2 * π * ρ) / (n : ℝ))| ≤ π * ρ / (n : ℝ)})) := by
  let _ : Fact (0 < 2 * π * ρ) := ⟨by positivity⟩
  have hred := thm_closed_curve_reduction (by positivity) (equatorIsometryEquiv hρ) hn
  rw [← uniformEquatorMeasure_def] at hred
  exact ⟨hred.2.1, fun θ₀ k ↦ by
    simpa only [show 2 * π * ρ / (2 * (n : ℝ)) = π * ρ / n by ring] using hred.2.2.1 θ₀ k⟩
/-- **Theorem 4.3.1 (`thm:equator-Vn`)**: quantization error, dimension `1`, and coefficient. -/
theorem thm_equator_Vn {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 1 ≤ n) :
    quantizationError n (uniformEquatorMeasure hρ) = π ^ 2 * ρ ^ 2 / (3 * (n : ℝ) ^ 2) ∧
      quantizationError n (uniformEquatorMeasure one_pos) = π ^ 2 / (3 * (n : ℝ) ^ 2) ∧
      HasQuantizationDimension (uniformEquatorMeasure hρ) 1 ∧
      HasQuantizationCoeff 2 1 (uniformEquatorMeasure hρ) (π ^ 2 * ρ ^ 2 / 3) := by
  let _ : Fact (0 < 2 * π * ρ) := ⟨by positivity⟩
  let _ : Fact (0 < 2 * π * (1 : ℝ)) := ⟨by positivity⟩
  have hred := thm_closed_curve_reduction (by positivity) (equatorIsometryEquiv hρ) hn
  have hred1 := thm_closed_curve_reduction (by positivity) (equatorIsometryEquiv one_pos) hn
  rw [← uniformEquatorMeasure_def] at hred hred1
  refine ⟨hred.1.trans (by ring), hred1.1.trans (by ring), hred.2.2.2.1, ?_⟩
  simpa [show (2 * π * ρ) ^ 2 / 12 = π ^ 2 * ρ ^ 2 / 3 by ring] using hred.2.2.2.2
/-- **Intrinsic vs. Ambient 1-mean on `GeodesicUnitSphere`**: `V_1 = π ^ 2 / 4 < π ^ 2 / 3`. -/
theorem thm_equator_ambient_oneMean :
    let P_amb : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
      (uniformEquatorMeasure one_pos).map fun x ↦ ⟨x.1.val⟩
    IsProbabilityMeasure P_amb ∧ quantizationError 1 P_amb = π ^ 2 / 4 ∧
      (let _ := Classical.decEq (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)))
      IsOptimalNMeans 1 P_amb {geoS2 (π / 2) 0} ∧ IsOptimalNMeans 1 P_amb {geoS2 (-π / 2) 0}) ∧
      quantizationError 1 P_amb < quantizationError 1 (uniformEquatorMeasure one_pos) := by
  intro P_amb; let f : GeodesicEquator 1 one_pos → GeodesicUnitSphere E3 := fun x ↦ ⟨x.1.val⟩
  have hf_cont : Continuous f := (Isometry.of_dist_eq (fun _ _ ↦ rfl) : Isometry f).continuous
  have hneg_cont : Continuous (fun x : GeodesicUnitSphere E3 ↦ -x) :=
    (Isometry.of_dist_eq fun x y ↦ by rw [dist_geodesicUnitSphere_neg_left, dist_comm,
      dist_geodesicUnitSphere_neg_left, dist_comm]; ring).continuous
  have hneg_map : P_amb.map (-·) = P_amb := by
    let _ : Fact (0 < 2 * π * 1) := ⟨by positivity⟩
    let sh := isometryEquiv_addCircle_shift (2 * π * 1) ((π : ℝ) : AddCircle (2 * π * 1))
    have hcomp : (-·) ∘ (f ∘ equatorIsometryEquiv one_pos) =
        (f ∘ equatorIsometryEquiv one_pos) ∘ sh := by
      funext s; induction s using QuotientAddGroup.induction_on with | H t =>
      dsimp only [Function.comp_def]; rw [isometryEquiv_addCircle_shift_apply, ← AddCircle.coe_add]
      apply GeodesicUnitSphere.ext; apply Subtype.ext; ext j
      simp only [f, equatorIsometryEquiv_apply_coe, coe_geographicalCoord, div_one]
      fin_cases j <;> simp [Real.cos_add_pi, Real.sin_add_pi]
    have hcf := (hf_cont.comp (equatorIsometryEquiv one_pos).continuous).measurable
    dsimp only [P_amb]; rw [uniformEquatorMeasure_def, Measure.map_map hf_cont.measurable
        (equatorIsometryEquiv one_pos).continuous.measurable,
      Measure.map_map hneg_cont.measurable hcf, hcomp,
      ← Measure.map_map hcf sh.continuous.measurable,
      (measurePreserving_isometryEquiv_addCircle_shift ((π : ℝ) : AddCircle (2 * π * 1))).map_eq]
  have hdist_pole (sgn : ℝ) (hsgn : |sgn| = 1) :
      distortionError P_amb {geoS2 (sgn * (π / 2)) 0} = π ^ 2 / 4 := by
    rw [distortionError_singleton]
    change ∫ x, dist x (geoS2 (sgn * (π / 2)) 0) ^ 2 ∂((uniformEquatorMeasure one_pos).map f) = _
    rw [integral_map hf_cont.measurable.aemeasurable
      (by fun_prop : Continuous fun x : GeodesicUnitSphere E3 ↦
        dist x (geoS2 (sgn * (π / 2)) 0) ^ 2).measurable.aestronglyMeasurable]
    have hconst (x : GeodesicEquator 1 one_pos) :
        dist (f x) (geoS2 (sgn * (π / 2)) 0) ^ 2 = π ^ 2 / 4 := by
      have h2 : (f x).toVec 2 = 0 := by
        rw [GeodesicUnitSphere.toVec_def]; exact mem_equatorSet_iff.1 x.2
      have hcos : Real.cos (sgn * (π / 2)) = 0 := by
        rcases abs_eq zero_le_one |>.1 hsgn with rfl | rfl <;> simp
      have hin : ⟪(f x).toVec, (geoS2 (sgn * (π / 2)) 0).toVec⟫_ℝ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [hcos, h2]
      rw [dist_geodesicUnitSphere_eq_arccos, hin, Real.arccos_zero]; ring
    simp_rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hlb (q : GeodesicUnitSphere E3) : π ^ 2 / 4 ≤ distortionError P_amb {q} := by
    have hm : Continuous (fun x : GeodesicUnitSphere E3 ↦ dist x q ^ 2) :=
      (continuous_id.dist continuous_const).pow 2
    have hint := hm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := P_amb)
    have hint_neg : Integrable (fun x : GeodesicUnitSphere E3 ↦ dist (-x) q ^ 2) P_amb :=
      (hneg_map.symm ▸ hint).comp_measurable hneg_cont.measurable
    have hneg_int : ∫ x, dist (-x) q ^ 2 ∂P_amb = ∫ x, dist x q ^ 2 ∂P_amb := by
      conv_rhs => rw [← hneg_map]
      exact (integral_map hneg_cont.measurable.aemeasurable hm.measurable.aestronglyMeasurable).symm
    have hle := integral_mono (integrable_const (π ^ 2 / 2)) (hint.add hint_neg) fun x ↦ by
      change π ^ 2 / 2 ≤ dist x q ^ 2 + dist (-x) q ^ 2
      have hid : 2 * (dist x q ^ 2 + dist (-x) q ^ 2) = π ^ 2 + (dist x q - dist (-x) q) ^ 2 := by
        rw [← dist_geodesicUnitSphere_add_neg_left x q]; ring
      linarith [sq_nonneg (dist x q - dist (-x) q)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    change π ^ 2 / 2 ≤ ∫ x, (dist x q ^ 2 + dist (-x) q ^ 2) ∂P_amb at hle
    rw [integral_add hint hint_neg, hneg_int] at hle; rw [distortionError_singleton]; linarith
  let _ : Nonempty (GeodesicUnitSphere E3) := ⟨geoS2 0 0⟩
  have hq : quantizationError 1 P_amb = π ^ 2 / 4 := le_antisymm
    (by rw [← hdist_pole 1 (by simp), one_mul]
        exact quantizationError_le_distortionError (Finset.singleton_nonempty _) (by simp))
    (le_quantizationError le_rfl fun _ hβ hcard ↦ by
      obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hcard hβ.card_pos); exact hlb q)
  have hopt (sgn : ℝ) (hsgn : |sgn| = 1) : IsOptimalNMeans 1 P_amb {geoS2 (sgn * (π / 2)) 0} :=
    isOptimalNMeans_iff_distortionError_eq_quantizationError.2
      ⟨Finset.singleton_nonempty _, by simp, (hdist_pole sgn hsgn).trans hq.symm⟩
  exact ⟨inferInstance, hq, ⟨by simpa using hopt 1 (by simp),
    by rw [show (-π / 2 : ℝ) = -1 * (π / 2) by ring]; exact hopt (-1) (by simp)⟩,
    by rw [hq, (thm_equator_Vn one_pos le_rfl).2.1]; nlinarith [sq_pos_of_pos Real.pi_pos]⟩
/-- Companion to `thm_equator_ambient_oneMean` via `(unitSphereScalingEquiv one_pos).symm`. -/
theorem thm_equator_ambient_oneMean_scaling :
    let P_amb : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
      (uniformEquatorMeasure one_pos).map fun x ↦ (unitSphereScalingEquiv one_pos).symm x.1
    IsProbabilityMeasure P_amb ∧ quantizationError 1 P_amb = π ^ 2 / 4 ∧
      (let _ := Classical.decEq (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)))
      IsOptimalNMeans 1 P_amb
          {(unitSphereScalingEquiv one_pos).symm ⟨geographicalCoord zero_le_one (π / 2) 0⟩} ∧
        IsOptimalNMeans 1 P_amb
          {(unitSphereScalingEquiv one_pos).symm ⟨geographicalCoord zero_le_one (-π / 2) 0⟩}) ∧
      quantizationError 1 P_amb < quantizationError 1 (uniformEquatorMeasure one_pos) := by
  intro P_amb
  let φ : GeodesicUnitSphere E3 ≃ᵢ GeodesicUnitSphere E3 :=
    { toFun := fun u ↦ (unitSphereScalingEquiv one_pos).symm ⟨u.val⟩
      invFun := fun v ↦ ⟨(unitSphereScalingEquiv one_pos v).val⟩
      left_inv := fun u ↦ GeodesicUnitSphere.ext <|
        congrArg GeodesicSphereAt.val ((unitSphereScalingEquiv one_pos).apply_symm_apply ⟨u.val⟩)
      right_inv := (unitSphereScalingEquiv one_pos).symm_apply_apply
      isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
        have h := dist_unitSphereScalingEquiv one_pos
          ((unitSphereScalingEquiv one_pos).symm ⟨u.val⟩)
          ((unitSphereScalingEquiv one_pos).symm ⟨v.val⟩)
        rw [(unitSphereScalingEquiv one_pos).apply_symm_apply,
          (unitSphereScalingEquiv one_pos).apply_symm_apply, one_mul] at h; exact h.symm }
  let P₀ : Measure (GeodesicUnitSphere E3) := (uniformEquatorMeasure one_pos).map fun x ↦ ⟨x.1.val⟩
  have hmap : P_amb = P₀.map φ := by
    dsimp only [P_amb, P₀]
    rw [Measure.map_map φ.continuous.measurable
      (Isometry.of_dist_eq (fun _ _ ↦ rfl) : Isometry (fun x : GeodesicEquator 1 one_pos ↦
        (⟨x.1.val⟩ : GeodesicUnitSphere E3))).continuous.measurable]; rfl
  obtain ⟨_, hq0, ⟨hn0, hs0⟩, _⟩ := thm_equator_ambient_oneMean
  have hq : quantizationError 1 P_amb = π ^ 2 / 4 := by
    rw [hmap, quantizationError_map_isometryEquiv φ 1 P₀, hq0]
  have hopt (lat : ℝ) (h : IsOptimalNMeans 1 P₀ {geoS2 lat 0}) : IsOptimalNMeans 1 P_amb
      {(unitSphereScalingEquiv one_pos).symm ⟨geographicalCoord zero_le_one lat 0⟩} := by
    have hs : ({(unitSphereScalingEquiv one_pos).symm ⟨geographicalCoord zero_le_one lat 0⟩} :
        Finset (GeodesicUnitSphere E3)) = ({geoS2 lat 0} : Finset _).map φ.toEquiv.toEmbedding := by
      ext y; simp [φ, geoS2_def]
    rw [hmap, hs, isOptimalNMeans_map_isometryEquiv φ]; exact h
  exact ⟨inferInstance, hq, ⟨hopt _ hn0, hopt _ hs0⟩, by rwa [hq, ← hq0]⟩
end Equator

/-! ### 3. Small Circles (`Section 5`) -/
section SmallCircle
private lemma circleLat_fact {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    Fact (0 < 2 * π * ρ * Real.cos lam) :=
  ⟨by rw [mul_assoc]; exact mul_pos (by positivity) (mul_cos_pos hρ hlam)⟩
/-- Small circle on `Metric.sphere (0 : E3) ρ` at `lam ∈ (-π/2, π/2)` with intrinsic metric. -/
@[ext] structure SmallCircleArc {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : lam ∈ Ioo (-π / 2) (π / 2)) where
  /-- Underlying point on `smallCircleLat ρ lam`. -/
  val : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ // x ∈ smallCircleLat ρ lam}
/-- Intrinsic arc-length angle `(ρ * cos lam * atan2 y x : AddCircle (2 * π * ρ * cos lam))`. -/
def smallCircleAngle {ρ lam : ℝ} (_hρ : 0 < ρ) (_hlam : lam ∈ Ioo (-π / 2) (π / 2))
    (x : SmallCircleArc _hρ _hlam) : AddCircle (2 * π * ρ * Real.cos lam) :=
  ((ρ * Real.cos lam * atan2 ((x.val.1 : EuclideanSpace ℝ (Fin 3)) 1)
    ((x.val.1 : EuclideanSpace ℝ (Fin 3)) 0) : ℝ) : AddCircle (2 * π * ρ * Real.cos lam))
/-- Injectivity of `smallCircleAngle` on `SmallCircleArc`. -/
theorem smallCircleAngle_injective {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    Function.Injective (smallCircleAngle hρ hlam) := fun x y hxy ↦ by
  let e := latSphereEquiv (mul_assoc (2 * π) ρ (Real.cos lam)) hρ hlam rfl
  have h1 : e.symm ⟨x.val.1, (mem_smallCircleLat_iff_coord_two hρ hlam).1 x.val.2⟩ =
      e.symm ⟨y.val.1, (mem_smallCircleLat_iff_coord_two hρ hlam).1 y.val.2⟩ := hxy
  exact SmallCircleArc.ext <| Subtype.ext <| congrArg (fun p ↦ p.1) (e.symm.injective h1)
/-- Intrinsic arc-length `MetricSpace` instance on `SmallCircleArc`. -/
scoped instance instMetricSpaceSmallCircleArc {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    MetricSpace (SmallCircleArc hρ hlam) :=
  MetricSpace.induced (smallCircleAngle hρ hlam) (smallCircleAngle_injective hρ hlam) inferInstance
/-- Borel `MeasurableSpace` instance on `SmallCircleArc`. -/
scoped instance instMeasurableSpaceSmallCircleArc {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    MeasurableSpace (SmallCircleArc hρ hlam) := borel _
scoped instance instBorelSpaceSmallCircleArc {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    BorelSpace (SmallCircleArc hρ hlam) := ⟨rfl⟩
/-- Intrinsic arc-length isometry `AddCircle (2 * π * ρ * Real.cos lam) ≃ᵢ SmallCircleArc`. -/
def smallCircleIsometryEquiv {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    AddCircle (2 * π * ρ * Real.cos lam) ≃ᵢ SmallCircleArc hρ hlam :=
  let e := latSphereEquiv (mul_assoc (2 * π) ρ (Real.cos lam)) hρ hlam rfl
  { toFun := fun s ↦ ⟨⟨(e s).1, (mem_smallCircleLat_iff_coord_two hρ hlam).2 (e s).2⟩⟩
    invFun := smallCircleAngle hρ hlam
    left_inv := fun s ↦ by dsimp only [smallCircleAngle]; exact e.left_inv s
    right_inv := fun x ↦ SmallCircleArc.ext <| Subtype.ext <| by
      dsimp only [smallCircleAngle]
      exact congrArg (fun p ↦ p.1)
        (e.right_inv ⟨x.val.1, (mem_smallCircleLat_iff_coord_two hρ hlam).1 x.val.2⟩)
    isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
      change dist (e.symm (e a)) (e.symm (e b)) = dist a b; simp }
@[simp] theorem smallCircleIsometryEquiv_apply_coe {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) (s : ℝ) :
    ((smallCircleIsometryEquiv hρ hlam (s : AddCircle (2 * π * ρ * Real.cos lam))).val.1 :
      EuclideanSpace ℝ (Fin 3)) = geographicalCoordVec ρ lam (s / (ρ * Real.cos lam)) := by
  change (geographicalCoord hρ.le lam (s / (ρ * Real.cos lam)) : E3) = _
  rw [coe_geographicalCoord]
scoped instance instCompactSpaceSmallCircleArc {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    CompactSpace (SmallCircleArc hρ hlam) :=
  let _ := circleLat_fact hρ hlam; (smallCircleIsometryEquiv hρ hlam).toHomeomorph.compactSpace
scoped instance instSecondCountableTopologySmallCircleArc {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    SecondCountableTopology (SmallCircleArc hρ hlam) :=
  let _ := circleLat_fact hρ hlam
  (smallCircleIsometryEquiv hρ hlam).symm.toHomeomorph.secondCountableTopology
/-- Point on `SmallCircleArc hρ hlam` at longitude `θ`. -/
def smallCirclePoint {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : lam ∈ Ioo (-π / 2) (π / 2))
    (θ : ℝ) : SmallCircleArc hρ hlam :=
  smallCircleIsometryEquiv hρ hlam
    ((ρ * Real.cos lam * θ : ℝ) : AddCircle (2 * π * ρ * Real.cos lam))
theorem smallCirclePoint_def {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : lam ∈ Ioo (-π / 2) (π / 2))
    (θ : ℝ) : smallCirclePoint hρ hlam θ = smallCircleIsometryEquiv hρ hlam
      ((ρ * Real.cos lam * θ : ℝ) : AddCircle (2 * π * ρ * Real.cos lam)) := (rfl)
@[simp] theorem smallCirclePoint_val {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : lam ∈ Ioo (-π / 2) (π / 2))
    (θ : ℝ) :
    ((smallCirclePoint hρ hlam θ).val.1 : EuclideanSpace ℝ (Fin 3)) =
      geographicalCoordVec ρ lam θ := by
  have hcos : ρ * Real.cos lam ≠ 0 := (mul_cos_pos hρ hlam).ne'
  rw [smallCirclePoint_def, smallCircleIsometryEquiv_apply_coe, mul_div_cancel_left₀ _ hcos]
/-- Shorter-arc `SmallCircleArc` distance equals `curveArcLength` along `geographicalCoordVec`. -/
theorem dist_smallCirclePoint_eq_curveArcLength {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) {θ₁ θ₂ : ℝ} (hθ₁₂ : θ₁ ≤ θ₂) (hle : θ₂ - θ₁ ≤ π) :
    dist (smallCirclePoint hρ hlam θ₁) (smallCirclePoint hρ hlam θ₂) =
      curveArcLength (fun θ ↦ geographicalCoordVec ρ lam θ) θ₁ θ₂ := by
  have hr := mul_cos_pos hρ hlam
  have habs : |ρ * Real.cos lam * θ₁ - ρ * Real.cos lam * θ₂| ≤
      (2 * π * ρ * Real.cos lam) / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hr, abs_of_nonpos (sub_nonpos.2 hθ₁₂), neg_sub]
    nlinarith [hr]
  rw [smallCirclePoint_def, smallCirclePoint_def, (smallCircleIsometryEquiv hρ hlam).dist_eq,
    dist_eq_norm, ← AddCircle.coe_sub, norm_addCircle_coe_eq_abs (circleLat_fact hρ hlam).out habs,
    ← mul_sub, abs_mul, abs_of_pos hr, abs_of_nonpos (sub_nonpos.2 hθ₁₂), neg_sub,
    curveArcLength_of_norm_deriv_eq (norm_deriv_geographicalCoordVec_lon hρ.le
      ⟨hlam.1.le, hlam.2.le⟩)]
  ring
/-- Uniform arc-length probability measure on `SmallCircleArc hρ hlam`. -/
def uniformSmallCircleMeasure {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    Measure (SmallCircleArc hρ hlam) :=
  let _ : Fact (0 < 2 * π * ρ * Real.cos lam) :=
    ⟨by have := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1], hlam.2⟩; positivity⟩
  AddCircle.haarAddCircle.map (smallCircleIsometryEquiv hρ hlam)
theorem uniformSmallCircleMeasure_def {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    uniformSmallCircleMeasure hρ hlam =
      let _ : Fact (0 < 2 * π * ρ * Real.cos lam) :=
        ⟨by have := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1], hlam.2⟩; positivity⟩
      AddCircle.haarAddCircle.map (smallCircleIsometryEquiv hρ hlam) := (rfl)
scoped instance isProbabilityMeasure_uniformSmallCircleMeasure {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    IsProbabilityMeasure (uniformSmallCircleMeasure hρ hlam) := by
  let _ := circleLat_fact hρ hlam; rw [uniformSmallCircleMeasure_def]; infer_instance
/-- **Theorem 5.1.1 (`thm:small-circle`)**: optimal `n`-means, Voronoi cells, `V_n`, dim, coeff. -/
theorem thm_small_circle {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : lam ∈ Ioo (-π / 2) (π / 2))
    {n : ℕ} (hn : 1 ≤ n) :
    let L_lam : ℝ := 2 * π * ρ * Real.cos lam
    (let _ := Classical.decEq (SmallCircleArc hρ hlam)
    ∀ α : Finset (SmallCircleArc hρ hlam),
      IsOptimalNMeans n (uniformSmallCircleMeasure hρ hlam) α ↔ ∃ θ₀ : ℝ, α = Finset.univ.image
        fun k : Fin n ↦ smallCircleIsometryEquiv hρ hlam
          ((θ₀ + (k : ℝ) * L_lam / (n : ℝ) : ℝ) : AddCircle L_lam)) ∧
    (let _ := Classical.decEq (SmallCircleArc hρ hlam)
    ∀ θ₀ : ℝ, ∀ k : Fin n,
      let α : Finset (SmallCircleArc hρ hlam) := Finset.univ.image fun j : Fin n ↦
        smallCircleIsometryEquiv hρ hlam ((θ₀ + (j : ℝ) * L_lam / (n : ℝ) : ℝ) : AddCircle L_lam)
      voronoiRegion α (smallCircleIsometryEquiv hρ hlam
          ((θ₀ + (k : ℝ) * L_lam / (n : ℝ) : ℝ) : AddCircle L_lam)) =
        smallCircleIsometryEquiv hρ hlam '' ((fun t : ℝ ↦ (t : AddCircle L_lam)) ''
          {t : ℝ | |t - (θ₀ + (k : ℝ) * L_lam / (n : ℝ))| ≤ L_lam / (2 * (n : ℝ))})) ∧
    quantizationError n (uniformSmallCircleMeasure hρ hlam) =
      π ^ 2 * ρ ^ 2 * Real.cos lam ^ 2 / (3 * (n : ℝ) ^ 2) ∧
    HasQuantizationDimension (uniformSmallCircleMeasure hρ hlam) 1 ∧
    HasQuantizationCoeff 2 1 (uniformSmallCircleMeasure hρ hlam)
      (π ^ 2 * ρ ^ 2 * Real.cos lam ^ 2 / 3) := by
  let _ := circleLat_fact hρ hlam
  have hred := thm_closed_curve_reduction Fact.out (smallCircleIsometryEquiv hρ hlam) hn
  rw [← uniformSmallCircleMeasure_def] at hred
  refine ⟨hred.2.1, hred.2.2.1, hred.1.trans (by ring), hred.2.2.2.1, ?_⟩
  simpa [show (2 * π * ρ * Real.cos lam) ^ 2 / 12 = π ^ 2 * ρ ^ 2 * Real.cos lam ^ 2 / 3 by
    ring] using hred.2.2.2.2
private lemma cos_eq_one_of_mem_Ioo {lam : ℝ} (hlam : lam ∈ Ioo (-π / 2) (π / 2))
    (h : Real.cos lam = 1) : lam = 0 :=
  abs_eq_zero.1 <| Real.injOn_cos ⟨abs_nonneg _,
    (abs_lt.2 ⟨by linarith [hlam.1], hlam.2⟩).le.trans (half_le_self Real.pi_pos.le)⟩
    ⟨le_rfl, Real.pi_pos.le⟩ (by simp [Real.cos_abs, h])
/-- **Remark 5.1.2 (Latitude effect)**: unique max at `0`, monotonicity, limit `0` at `±π/2`. -/
theorem remark_small_circle_latitude {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 1 ≤ n) :
    let V : ℝ → ℝ := fun lam ↦ π ^ 2 * ρ ^ 2 * Real.cos lam ^ 2 / (3 * (n : ℝ) ^ 2)
    (∀ lam ∈ Ioo (-π / 2) (π / 2), V lam ≤ V 0 ∧ (V lam = V 0 ↔ lam = 0)) ∧
      StrictAntiOn V (Ico 0 (π / 2)) ∧ StrictMonoOn V (Ioc (-π / 2) 0) ∧
      Tendsto V (𝓝[<] (π / 2)) (𝓝 0) ∧ Tendsto V (𝓝[>] (-π / 2)) (𝓝 0) := by
  intro V; have hC : 0 < π ^ 2 * ρ ^ 2 / (3 * (n : ℝ) ^ 2) := by positivity
  have hV (lam : ℝ) : V lam = (π ^ 2 * ρ ^ 2 / (3 * (n : ℝ) ^ 2)) * Real.cos lam ^ 2 := by
    dsimp [V]; ring
  have hcont : Continuous V :=
    ((Real.continuous_cos.pow 2).const_mul (π ^ 2 * ρ ^ 2)).div_const (3 * (n : ℝ) ^ 2)
  have hsq (a b : ℝ) (ha : a ∈ Ico 0 (π / 2)) (hb : b ∈ Ico 0 (π / 2)) (hab : a < b) :
      Real.cos b ^ 2 < Real.cos a ^ 2 := by
    have hca := Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
    have hcb := Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1, Real.pi_pos], hb.2⟩
    nlinarith [Real.strictAntiOn_cos ⟨ha.1, by linarith [ha.2, Real.pi_pos]⟩
      ⟨hb.1, by linarith [hb.2, Real.pi_pos]⟩ hab]
  have hlim_l : V (-π / 2) = 0 := by
    dsimp [V]; rw [show (-π / 2 : ℝ) = -(π / 2) by ring, Real.cos_neg]; simp
  refine ⟨fun lam hlam ↦ ?_, fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_,
    (by simp [V] : V (π / 2) = 0) ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    hlim_l ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  · have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1], hlam.2⟩
    rw [hV, hV, Real.cos_zero, one_pow, mul_one]
    refine ⟨mul_le_of_le_one_right hC.le (Real.cos_sq_le_one lam),
      ⟨fun heq ↦ cos_eq_one_of_mem_Ioo hlam ?_, fun h ↦ by subst h; simp⟩⟩
    nlinarith [mul_left_cancel₀ hC.ne' (heq.trans (mul_one _).symm)]
  · rw [hV, hV]; exact mul_lt_mul_of_pos_left (hsq a b ha hb hab) hC
  · rw [hV, hV, ← Real.cos_neg a, ← Real.cos_neg b]
    exact mul_lt_mul_of_pos_left (hsq (-b) (-a) ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)) hC
private lemma cos_mul_lt_smallCircle_chord {c δ : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hδ0 : 0 < δ) (hδπ : δ ≤ π) : Real.cos (c * δ) < 1 - c ^ 2 + c ^ 2 * Real.cos δ := by
  let g : ℝ → ℝ := fun t ↦ Real.sin (c * t) - c * Real.sin t
  have hg_mono : StrictMonoOn g (Icc 0 π) := strictMonoOn_of_deriv_pos (convex_Icc 0 π)
    (by fun_prop) fun t ht ↦ by
      have hd : HasDerivAt g (c * (Real.cos (c * t) - Real.cos t)) t :=
        (((hasDerivAt_id t).const_mul c).sin.sub ((Real.hasDerivAt_sin t).const_mul c)).congr_deriv
          (by simp; ring)
      rw [interior_Icc] at ht; rw [hd.deriv]
      exact mul_pos hc0 (sub_pos.2 (Real.strictAntiOn_cos
        ⟨mul_nonneg hc0.le ht.1.le, by nlinarith [ht.1, ht.2]⟩
        ⟨ht.1.le, ht.2.le⟩ (by nlinarith [ht.1])))
  let f : ℝ → ℝ := fun t ↦ 1 - c ^ 2 + c ^ 2 * Real.cos t - Real.cos (c * t)
  have hf_mono : StrictMonoOn f (Icc 0 π) := strictMonoOn_of_deriv_pos (convex_Icc 0 π)
    (by fun_prop) fun t ht ↦ by
      have hd : HasDerivAt f (c * g t) t :=
        ((((Real.hasDerivAt_cos t).const_mul (c ^ 2)).const_add (1 - c ^ 2)).sub
          ((hasDerivAt_id t).const_mul c).cos).congr_deriv (by simp [g]; ring)
      rw [interior_Icc] at ht; rw [hd.deriv]
      exact mul_pos hc0 ((by simp [g] : g 0 = 0) ▸ hg_mono ⟨le_rfl, Real.pi_pos.le⟩
        ⟨ht.1.le, ht.2.le⟩ ht.1)
  have hpos := (by simp [f] : f 0 = 0) ▸ hf_mono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ0.le, hδπ⟩ hδ0
  dsimp [f] at hpos; linarith
/-- **Section 9.3 / 10.3**: ambient geodesic distance ≤ small-circle arc distance. -/
theorem sphericalDist_le_smallCircleArcDist {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) (x y : SmallCircleArc hρ hlam) :
    Metric.sphericalDist ρ x.val.1 y.val.1 ≤ dist x y ∧
      (lam ≠ 0 → x ≠ y → Metric.sphericalDist ρ x.val.1 y.val.1 < dist x y) := by
  have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1], hlam.2⟩
  have hr_pos : 0 < ρ * Real.cos lam := mul_cos_pos hρ hlam
  let _ := circleLat_fact hρ hlam
  set e := smallCircleIsometryEquiv hρ hlam; set a := e.symm x; set b := e.symm y
  have hdist_xy : dist x y = dist a b := by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, e.dist_eq]
  obtain ⟨hcos, hδ_le_pi⟩ :=
    cos_sub_div_eq_cos_dist_div hr_pos (by ring : 2 * π * ρ * Real.cos lam = 2 * π * _) a b
  set δ : ℝ := dist x y / (ρ * Real.cos lam)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ_pi : δ ≤ π := by dsimp only [δ]; rwa [hdist_xy]
  have hsdist : Metric.sphericalDist ρ x.val.1 y.val.1 =
      ρ * Real.arccos (Real.sin lam ^ 2 + Real.cos lam ^ 2 * Real.cos δ) := by
    have hvec (w : SmallCircleArc hρ hlam) : w.val.1 = geographicalCoord hρ.le lam
        ((AddCircle.equivIco (2 * π * ρ * Real.cos lam) 0 (e.symm w) : ℝ) /
          (ρ * Real.cos lam)) := by
      apply Subtype.ext; conv_lhs => rw [← e.apply_symm_apply w,
        ← AddCircle.coe_equivIco (p := 2 * π * ρ * Real.cos lam) (a := 0) (y := e.symm w)]
      rw [smallCircleIsometryEquiv_apply_coe, coe_geographicalCoord]
    rw [hvec x, hvec y, sphericalDist_geographicalCoord hρ, hcos, ← hdist_xy]
    dsimp only [δ]; simp only [← sq]
  have hcos_le1 := Real.cos_le_one lam
  have hcδ : 0 ≤ Real.cos lam * δ ∧ Real.cos lam * δ ≤ π :=
    ⟨mul_nonneg hcos_pos.le hδ0, (mul_le_of_le_one_left hδ0 hcos_le1).trans hδ_pi⟩
  have hdist_eq : dist x y = ρ * (Real.cos lam * δ) := by dsimp [δ]; field_simp
  refine ⟨?_, fun hlam0 hxy ↦ ?_⟩
  · have hcos_b : Real.cos (Real.cos lam * δ) ≤
        Real.sin lam ^ 2 + Real.cos lam ^ 2 * Real.cos δ := by
      rcases eq_or_lt_of_le hcos_le1 with h1 | hc1
      · rw [h1, one_mul, one_pow, one_mul]
        linarith [show Real.sin lam ^ 2 = 0 by nlinarith [Real.sin_sq_add_cos_sq lam]]
      · rcases eq_or_lt_of_le hδ0 with h0 | hδ_pos
        · simp [← h0, Real.sin_sq_add_cos_sq lam]
        · linarith [cos_mul_lt_smallCircle_chord hcos_pos hc1 hδ_pos hδ_pi,
            Real.sin_sq_add_cos_sq lam]
    rw [hsdist, hdist_eq, mul_le_mul_iff_right₀ hρ, ← Real.arccos_cos hcδ.1 hcδ.2]
    exact Real.arccos_le_arccos hcos_b
  · have hc1 : Real.cos lam < 1 :=
      lt_of_le_of_ne hcos_le1 fun heq ↦ hlam0 (cos_eq_one_of_mem_Ioo hlam heq)
    have hlt' : Real.cos (Real.cos lam * δ) < Real.sin lam ^ 2 + Real.cos lam ^ 2 * Real.cos δ := by
      linarith [cos_mul_lt_smallCircle_chord hcos_pos hc1 (div_pos (dist_pos.2 hxy) hr_pos) hδ_pi,
        Real.sin_sq_add_cos_sq lam]
    have hub : Real.sin lam ^ 2 + Real.cos lam ^ 2 * Real.cos δ ≤ 1 := by
      nlinarith [Real.cos_le_one δ, sq_nonneg (Real.cos lam), Real.sin_sq_add_cos_sq lam]
    rw [hsdist, hdist_eq, mul_lt_mul_iff_right₀ hρ, ← Real.arccos_cos hcδ.1 hcδ.2]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hlt' hub
/-- Longitude-preserving scaling equivalence `GeodesicEquator ρ hρ ≃ SmallCircleArc hρ hlam`
sending longitude `θ` on the equator to longitude `θ` on the latitude-`lam` small circle. -/
def smallCircleToEquatorEquiv {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : lam ∈ Ioo (-π / 2) (π / 2)) :
    GeodesicEquator ρ hρ ≃ SmallCircleArc hρ hlam :=
  have hcos : Real.cos lam ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1], hlam.2⟩).ne'
  (equatorIsometryEquiv hρ).symm.toEquiv.trans
    ((addCircleScaleEquiv (L := 2 * π * ρ) hcos).trans
      (smallCircleIsometryEquiv hρ hlam).toEquiv)
@[simp] theorem smallCircleToEquatorEquiv_equatorPoint {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) (θ : ℝ) :
    smallCircleToEquatorEquiv hρ hlam (equatorPoint hρ θ) = smallCirclePoint hρ hlam θ := by
  have hcos : Real.cos lam ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1], hlam.2⟩).ne'
  dsimp only [smallCircleToEquatorEquiv, Equiv.trans_apply, IsometryEquiv.coe_toEquiv]
  rw [equatorPoint_def, (equatorIsometryEquiv hρ).symm_apply_apply, addCircleScaleEquiv_coe]
  simp only [smallCirclePoint_def]
  congr 1; ring_nf
/-- `smallCircleToEquatorEquiv` scales intrinsic curve distance by `Real.cos lam`. -/
theorem dist_smallCircleToEquatorEquiv {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) (x y : GeodesicEquator ρ hρ) :
    dist (smallCircleToEquatorEquiv hρ hlam x) (smallCircleToEquatorEquiv hρ hlam y) =
      Real.cos lam * dist x y := by
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1], hlam.2⟩
  dsimp only [smallCircleToEquatorEquiv, Equiv.trans_apply, IsometryEquiv.coe_toEquiv]
  rw [(smallCircleIsometryEquiv hρ hlam).dist_eq]
  convert dist_addCircleScaleEquiv (by positivity : 0 < 2 * π * ρ) hcos
    ((equatorIsometryEquiv hρ).symm x) ((equatorIsometryEquiv hρ).symm y) using 2
  exact ((equatorIsometryEquiv hρ).symm.dist_eq x y).symm
/-- **Example 8.9 on actual sphere curves (`SmallCircleArc` vs `GeodesicEquator`)**:
discrete-uniform distributions at longitudes `θ_k = 2πk/m` have `P_0.map e = P_lam` under
longitude-preserving `e := smallCircleToEquatorEquiv one_pos hlam`, preserve optimal
configurations (`IsOptimalNMeans n P_lam (α.map e.toEmbedding) ↔ IsOptimalNMeans n P_0 α`),
and satisfy `quantizationError n P_lam = Real.cos lam ^ 2 * quantizationError n P_0`. -/
theorem example_smallCircle_discrete_sphere_scaling {lam : ℝ}
    (hlam : lam ∈ Ioo (-π / 2) (π / 2)) (m n : ℕ) :
    let e := smallCircleToEquatorEquiv one_pos hlam
    let x_0 : Fin m → GeodesicEquator 1 one_pos :=
      fun k ↦ equatorPoint one_pos (2 * π * (k : ℝ) / (m : ℝ))
    let x_lam : Fin m → SmallCircleArc one_pos hlam :=
      fun k ↦ smallCirclePoint one_pos hlam (2 * π * (k : ℝ) / (m : ℝ))
    let P_0 : Measure (GeodesicEquator 1 one_pos) :=
      ∑ k : Fin m, ENNReal.ofReal (1 / (m : ℝ)) • Measure.dirac (x_0 k)
    let P_lam : Measure (SmallCircleArc one_pos hlam) :=
      ∑ k : Fin m, ENNReal.ofReal (1 / (m : ℝ)) • Measure.dirac (x_lam k)
    (∀ k : Fin m, ((x_lam k).val.1 : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2
        ![Real.cos lam * Real.cos (2 * π * (k : ℝ) / (m : ℝ)),
          Real.cos lam * Real.sin (2 * π * (k : ℝ) / (m : ℝ)), Real.sin lam]) ∧
      P_0.map e = P_lam ∧
      (∀ α : Finset (GeodesicEquator 1 one_pos),
        IsOptimalNMeans n P_lam (α.map e.toEmbedding) ↔ IsOptimalNMeans n P_0 α) ∧
      quantizationError n P_lam = Real.cos lam ^ 2 * quantizationError n P_0 := by
  intro e x_0 x_lam P_0 P_lam
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1], hlam.2⟩
  have he : ∀ x y : GeodesicEquator 1 one_pos, dist (e x) (e y) = Real.cos lam * dist x y :=
    dist_smallCircleToEquatorEquiv one_pos hlam
  have he_cont : Continuous e := Metric.continuous_iff.2 fun x ε hε ↦
    ⟨ε / Real.cos lam, div_pos hε hcos, fun y hy ↦ by
      rw [he, mul_comm]; exact (lt_div_iff₀ hcos).1 hy⟩
  have hmap : P_0.map e = P_lam := by
    dsimp [P_0, P_lam]
    have hsum : ∀ (s : Finset (Fin m)) (μ : Fin m → Measure (GeodesicEquator 1 one_pos)),
        Measure.map e (∑ k ∈ s, μ k) = ∑ k ∈ s, Measure.map e (μ k) := fun s μ ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Measure.map_add _ _ he_cont.measurable, ih, Finset.sum_insert ha]
    rw [hsum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Measure.map_smul _ he_cont.aemeasurable, Measure.map_dirac,
      show e (x_0 k) = x_lam k from smallCircleToEquatorEquiv_equatorPoint one_pos hlam _]
  refine ⟨fun k ↦ by
      rw [smallCirclePoint_val]
      ext i; fin_cases i <;> simp,
    hmap, fun α ↦ ?_, ?_⟩
  · rw [← hmap]; exact isOptimalNMeans_map_scaling e hcos he n P_0 α
  · rw [← hmap]; exact quantizationError_map_scaling e hcos he n P_0
end SmallCircle

/-! ### 4. Great Circular Arcs (`Section 6`) -/
section GreatArc
/-- Great circular arc of length `0 < L ≤ π` on `GeodesicUnitSphere E3`. -/
abbrev GeodesicGreatArc {L : ℝ} (_hL0 : 0 < L) (_hLπ : L ≤ π) : Type :=
  {x : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)) // ∃ s ∈ Icc 0 L, x = geoS2 0 s}
private lemma arccos_cos_abs_sub {a b L : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (hLπ : L ≤ π) :
    Real.arccos (Real.cos (a - b)) = |a - b| :=
  (Real.cos_abs (a - b)).symm ▸ Real.arccos_cos (abs_nonneg _)
    (abs_sub_le_iff.2 ⟨by linarith [ha.2, hb.1, hLπ], by linarith [hb.2, ha.1, hLπ]⟩)
/-- Isometric equivalence `Icc (0 : ℝ) L ≃ᵢ GeodesicGreatArc hL0 hLπ` for `0 < L ≤ π`. -/
def greatArcIsometryEquiv {L : ℝ} (hL0 : 0 < L) (hLπ : L ≤ π) :
    Icc (0 : ℝ) L ≃ᵢ GeodesicGreatArc hL0 hLπ where
  toFun s := ⟨geoS2 0 s.1, ⟨s.1, s.2, rfl⟩⟩
  invFun x := ⟨Real.arccos (x.1.toVec 0), by
    obtain ⟨s, hs, hx⟩ := x.2
    simpa [hx, geoS2_toVec, geographicalCoordVec_apply_zero,
      Real.arccos_cos hs.1 (hs.2.trans hLπ)] using hs⟩
  left_inv s := by ext; simp [Real.arccos_cos s.2.1 (s.2.2.trans hLπ)]
  right_inv x := by
    obtain ⟨s, hs, hx⟩ := x.2; apply Subtype.ext
    simp [hx, geoS2_toVec, geographicalCoordVec_apply_zero, Real.arccos_cos hs.1 (hs.2.trans hLπ)]
  isometry_toFun := Isometry.of_dist_eq fun s₁ s₂ ↦ by
    change dist (geoS2 0 s₁.1) (geoS2 0 s₂.1) = dist s₁ s₂
    rw [dist_geoS2, Subtype.dist_eq, Real.dist_eq]; simp [arccos_cos_abs_sub s₁.2 s₂.2 hLπ]
@[simp] theorem greatArcIsometryEquiv_apply {L : ℝ} (hL0 : 0 < L) (hLπ : L ≤ π)
    (s : Icc (0 : ℝ) L) : (greatArcIsometryEquiv hL0 hLπ s).1 = geoS2 0 s.1 := (rfl)
/-- Uniform arc-length probability measure on `GeodesicGreatArc hL0 hLπ`. -/
def uniformGreatArcMeasure {L : ℝ} (hL0 : 0 < L) (hLπ : L ≤ π) :
    Measure (GeodesicGreatArc hL0 hLπ) :=
  (uniformArcIccMeasure L).map (greatArcIsometryEquiv hL0 hLπ)
theorem uniformGreatArcMeasure_def {L : ℝ} (hL0 : 0 < L) (hLπ : L ≤ π) :
    uniformGreatArcMeasure hL0 hLπ = (uniformArcIccMeasure L).map (greatArcIsometryEquiv hL0 hLπ) :=
  (rfl)
scoped instance isProbabilityMeasure_uniformGreatArcMeasure {L : ℝ} (hL0 : 0 < L)
    (hLπ : L ≤ π) : IsProbabilityMeasure (uniformGreatArcMeasure hL0 hLπ) := by
  let _ := isProbabilityMeasure_uniformArcIccMeasure hL0
  rw [uniformGreatArcMeasure_def]; infer_instance
/-- **Theorem 6.1.1 on `GeodesicGreatArc` (`thm:arc-continuous`)**. -/
theorem thm_greatArc_continuous {L : ℝ} (hL0 : 0 < L) (hLπ : L ≤ π) {n : ℕ} (hn : 1 ≤ n) :
    let P := uniformGreatArcMeasure hL0 hLπ
    quantizationError n P = L ^ 2 / (12 * (n : ℝ) ^ 2) ∧
    (let _ := Classical.decEq (GeodesicGreatArc hL0 hLπ)
    let αOpt : Finset _ := (uniformArcIccMidpoints hL0.le n).image (greatArcIsometryEquiv hL0 hLπ)
    IsOptimalNMeans n P αOpt ∧ (∀ α, IsOptimalNMeans n P α → α = αOpt) ∧ (∀ k : Fin n,
      let m_k : Icc (0 : ℝ) L :=
        ⟨(2 * (k : ℝ) + 1) * L / (2 * (n : ℝ)), uniformArcMidpoint_mem_Icc hL0.le k⟩
      voronoiRegion αOpt (greatArcIsometryEquiv hL0 hLπ m_k) = greatArcIsometryEquiv hL0 hLπ ''
        {s : Icc (0 : ℝ) L | (s : ℝ) ∈ Icc ((k : ℝ) * L / n) (((k : ℝ) + 1) * L / n)})) ∧
    (HasQuantizationDimension P 1 ∧ HasQuantizationCoeff 2 1 P (L ^ 2 / 12)) :=
  thm_arc_curve_reduction hL0 (greatArcIsometryEquiv hL0 hLπ) hn
/-- Each balanced discrete codebook point lies in `Icc (0 : ℝ) L` for `2 ≤ m`, `1 ≤ n ≤ m`. -/
theorem balancedArcCodebook_mem_Icc {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hnm : n ≤ m)
    {L : ℝ} (hL : 0 < L) (k : Fin n) :
    (((canonicalBalancedPartition m n k : ℝ) +
        (canonicalBalancedPartition m n ((k : ℕ) + 1) : ℝ) - 1) / 2) * (L / ((m : ℝ) - 1)) ∈
      Icc (0 : ℝ) L := by
  have hb := isContiguousPartition_canonicalBalancedPartition m hn
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hk_lt : canonicalBalancedPartition m n k < canonicalBalancedPartition m n (k.1 + 1) := by
    rcases canonicalBalancedPartition_block_size m k.2 with h | h <;>
      have : 1 ≤ m / n := Nat.div_pos hnm hn <;> omega
  have hb_le : canonicalBalancedPartition m n (k.1 + 1) ≤ m := hb.le_total (Nat.succ_le_of_lt k.2)
  have hb1 : (1 : ℝ) ≤ canonicalBalancedPartition m n ((k : ℕ) + 1) := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hk_lt)
  have hbR : (canonicalBalancedPartition m n ((k : ℕ) + 1) : ℝ) ≤ m := by exact_mod_cast hb_le
  have hkR : (canonicalBalancedPartition m n k : ℝ) ≤ (m : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
    exact_mod_cast (by omega : canonicalBalancedPartition m n k ≤ m - 1)
  have h0k : (0 : ℝ) ≤ canonicalBalancedPartition m n k := Nat.cast_nonneg _
  exact ⟨mul_nonneg (div_nonneg (by linarith) zero_le_two) (div_nonneg hL.le hm1.le),
    by rw [mul_div_assoc', div_le_iff₀ hm1]; nlinarith⟩
/-- Discrete-uniform measure on `m` equally spaced points in `Icc (0 : ℝ) L`. -/
def discreteGreatArcIccMeasure (m : ℕ) (L : ℝ) : Measure (Icc (0 : ℝ) L) :=
  Measure.comap (Subtype.val : Icc (0 : ℝ) L → ℝ) (discreteUniformArc m L)
theorem discreteGreatArcIccMeasure_def (m : ℕ) (L : ℝ) : discreteGreatArcIccMeasure m L =
    Measure.comap (Subtype.val : Icc (0 : ℝ) L → ℝ) (discreteUniformArc m L) := (rfl)
private lemma map_subtypeVal_discreteGreatArcIccMeasure {m : ℕ} (hm : 2 ≤ m) {L : ℝ} (hL : 0 < L) :
    (discreteGreatArcIccMeasure m L).map Subtype.val = discreteUniformArc m L := by
  rw [discreteGreatArcIccMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap,
    Subtype.range_coe_subtype, ofPred_mem_eq, discreteUniformArc_def, Measure.restrict_smul,
    ← Measure.sum_fintype, Measure.restrict_sum _ measurableSet_Icc]
  congr 2; ext1 i; rw [restrict_dirac]; refine ite_eq_left_iff.mpr fun h ↦ absurd ?_ h
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hi1 : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.2
  exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hL.le) (by linarith),
    (div_le_iff₀ (by linarith)).2 (by nlinarith)⟩
/-- Discrete-uniform measure on `m` equally spaced points along `GeodesicGreatArc hL0 hLπ`. -/
def discreteGreatArcMeasure (m : ℕ) {L : ℝ} (hL0 : 0 < L) (hLπ : L ≤ π) :
    Measure (GeodesicGreatArc hL0 hLπ) :=
  (discreteGreatArcIccMeasure m L).map (greatArcIsometryEquiv hL0 hLπ)
theorem discreteGreatArcMeasure_def (m : ℕ) {L : ℝ} (hL0 : 0 < L) (hLπ : L ≤ π) :
    discreteGreatArcMeasure m hL0 hLπ =
      (discreteGreatArcIccMeasure m L).map (greatArcIsometryEquiv hL0 hLπ) := (rfl)
/-- **Theorem 6.2.3 on `GeodesicGreatArc` (`thm:discrete-arc`)**. -/
theorem thm_greatArc_discrete {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hnm : n ≤ m)
    {L : ℝ} (hL0 : 0 < L) (hLπ : L ≤ π) :
    let Δ : ℝ := L / ((m : ℝ) - 1)
    0 < Δ ∧
    (let _ := Classical.decEq (GeodesicGreatArc hL0 hLπ)
    let α : Finset (GeodesicGreatArc hL0 hLπ) := Finset.univ.image fun k : Fin n ↦
      greatArcIsometryEquiv hL0 hLπ
        ⟨(((canonicalBalancedPartition m n k : ℝ) +
            (canonicalBalancedPartition m n ((k : ℕ) + 1) : ℝ) - 1) / 2) * Δ,
          balancedArcCodebook_mem_Icc hm hn hnm hL0 k⟩
    IsOptimalNMeans n (discreteGreatArcMeasure m hL0 hLπ) α) ∧
      quantizationError n (discreteGreatArcMeasure m hL0 hLπ) =
        Δ ^ 2 * (((n - m % n : ℕ) : ℝ) * discreteCubicCost (m / n) +
          ((m % n : ℕ) : ℝ) * discreteCubicCost (m / n + 1)) / (12 * (m : ℝ)) := by
  intro Δ; have hthm := thm_discrete_arc hm hn hnm hL0
  let pt : Fin n → Icc (0 : ℝ) L := fun k ↦
    ⟨(((canonicalBalancedPartition m n k : ℝ) +
        (canonicalBalancedPartition m n ((k : ℕ) + 1) : ℝ) - 1) / 2) * Δ,
      balancedArcCodebook_mem_Icc hm hn hnm hL0 k⟩
  let αIcc : Finset (Icc (0 : ℝ) L) := Finset.univ.image pt
  have hαIcc_img : αIcc.image Subtype.val = balancedArcCodebook m n Δ := by
    ext x; simp only [αIcc, pt, balancedArcCodebook_def, Δ, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨_, ⟨k, rfl⟩, h⟩⟩
  have hne : αIcc.Nonempty := ⟨_, Finset.mem_image.2 ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨hq, hopt⟩ := lift_Icc_optimal hL0.le (map_subtypeVal_discreteGreatArcIccMeasure hm hL0)
    hn hne (Finset.card_image_le.trans (by simp)) (hαIcc_img.symm ▸ hthm.2.1)
  let _ := Classical.decEq (GeodesicGreatArc hL0 hLπ)
  have hα_map : (Finset.univ.image fun k : Fin n ↦ greatArcIsometryEquiv hL0 hLπ (pt k)) =
      αIcc.map (greatArcIsometryEquiv hL0 hLπ).toEquiv.toEmbedding := by
    rw [← finset_image_isometryEquiv]; dsimp only [αIcc]; rw [Finset.image_image]; rfl
  exact ⟨hthm.1, by dsimp only; rw [discreteGreatArcMeasure_def, hα_map,
      isOptimalNMeans_map_isometryEquiv]; exact hopt,
    by rw [discreteGreatArcMeasure_def, quantizationError_map_isometryEquiv, hq, hthm.2.2]⟩
/-- Great circular arc of length `0 < L ≤ 2 * π` parameterized by arc length `s ∈ [0, L]`. -/
@[ext] structure GreatArcIntrinsic (L : ℝ) (_hL0 : 0 < L) (_hL2π : L ≤ 2 * π) where
  /-- Arc-length coordinate `s ∈ [0, L]`. -/
  param : Icc (0 : ℝ) L
/-- Sphere point on `GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))` corresponding to `x`. -/
def GreatArcIntrinsic.point {L : ℝ} {hL0 : 0 < L} {hL2π : L ≤ 2 * π}
    (x : GreatArcIntrinsic L hL0 hL2π) : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)) :=
  geoS2 0 x.param.1
theorem GreatArcIntrinsic.point_def {L : ℝ} {hL0 : 0 < L} {hL2π : L ≤ 2 * π}
    (x : GreatArcIntrinsic L hL0 hL2π) : x.point = geoS2 0 x.param.1 := (rfl)
/-- Intrinsic arc-length `MetricSpace` instance on `GreatArcIntrinsic`. -/
scoped instance instMetricSpaceGreatArcIntrinsic {L : ℝ} (hL0 : 0 < L) (hL2π : L ≤ 2 * π) :
    MetricSpace (GreatArcIntrinsic L hL0 hL2π) :=
  MetricSpace.induced GreatArcIntrinsic.param (fun _ _ h ↦ GreatArcIntrinsic.ext h) inferInstance
/-- Borel `MeasurableSpace` instance on `GreatArcIntrinsic`. -/
scoped instance instMeasurableSpaceGreatArcIntrinsic {L : ℝ} (hL0 : 0 < L) (hL2π : L ≤ 2 * π) :
    MeasurableSpace (GreatArcIntrinsic L hL0 hL2π) := borel _
scoped instance instBorelSpaceGreatArcIntrinsic {L : ℝ} (hL0 : 0 < L) (hL2π : L ≤ 2 * π) :
    BorelSpace (GreatArcIntrinsic L hL0 hL2π) := ⟨rfl⟩
/-- Isometric equivalence `Icc (0 : ℝ) L ≃ᵢ GreatArcIntrinsic L hL0 hL2π`. -/
def greatArcIntrinsicIsometryEquiv (L : ℝ) (hL0 : 0 < L) (hL2π : L ≤ 2 * π) :
    Icc (0 : ℝ) L ≃ᵢ GreatArcIntrinsic L hL0 hL2π where
  toFun s := ⟨s⟩; invFun x := x.param; left_inv _ := rfl; right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl
@[simp] theorem greatArcIntrinsicIsometryEquiv_apply (L : ℝ) (hL0 : 0 < L) (hL2π : L ≤ 2 * π)
    (s : Icc (0 : ℝ) L) : (greatArcIntrinsicIsometryEquiv L hL0 hL2π s).param = s := (rfl)
scoped instance instCompactSpaceGreatArcIntrinsic {L : ℝ} (hL0 : 0 < L) (hL2π : L ≤ 2 * π) :
    CompactSpace (GreatArcIntrinsic L hL0 hL2π) :=
  (greatArcIntrinsicIsometryEquiv L hL0 hL2π).toHomeomorph.compactSpace
scoped instance instSecondCountableTopologyGreatArcIntrinsic {L : ℝ} (hL0 : 0 < L)
    (hL2π : L ≤ 2 * π) :
    SecondCountableTopology (GreatArcIntrinsic L hL0 hL2π) :=
  (greatArcIntrinsicIsometryEquiv L hL0 hL2π).symm.toHomeomorph.secondCountableTopology
/-- On `GreatArcIntrinsic`, distance equals `curveArcLength` along `geographicalCoordVec 1 0`. -/
theorem dist_greatArcIntrinsic_eq_curveArcLength {L : ℝ} {hL0 : 0 < L} {hL2π : L ≤ 2 * π}
    (x y : GreatArcIntrinsic L hL0 hL2π) :
    dist x y = curveArcLength (fun θ ↦ geographicalCoordVec 1 0 θ)
      (min x.param.1 y.param.1) (max x.param.1 y.param.1) := by
  have h0 : (0 : ℝ) ∈ Icc (-π / 2) (π / 2) := ⟨by linarith [Real.pi_pos], by positivity⟩
  rw [curveArcLength_of_norm_deriv_eq (fun t ↦ by
    simpa using norm_deriv_geographicalCoordVec_lon zero_le_one h0 t), mul_one]
  change dist x.param y.param = _; rw [Subtype.dist_eq, Real.dist_eq]
  rcases le_total x.param.1 y.param.1 with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.2 hxy), neg_sub, min_eq_left hxy, max_eq_right hxy]
  · rw [abs_of_nonneg (sub_nonneg.2 hyx), min_eq_right hyx, max_eq_left hyx]
/-- For all `0 < L ≤ 2 * π`, ambient geodesic distance is at most `GreatArcIntrinsic` distance. -/
theorem dist_point_le_greatArcIntrinsic {L : ℝ} {hL0 : 0 < L} {hL2π : L ≤ 2 * π}
    (x y : GreatArcIntrinsic L hL0 hL2π) : dist x.point y.point ≤ dist x y := by
  rw [GreatArcIntrinsic.point_def, GreatArcIntrinsic.point_def, dist_geoS2]
  simp only [Real.sin_zero, zero_mul, Real.cos_zero, one_mul, zero_add]
  change Real.arccos (Real.cos (x.param.1 - y.param.1)) ≤ dist x.param y.param
  rw [Subtype.dist_eq, Real.dist_eq, ← Real.cos_abs (x.param.1 - y.param.1)]
  rcases le_or_gt |x.param.1 - y.param.1| π with hle | hgt
  · rw [Real.arccos_cos (abs_nonneg _) hle]
  · exact (Real.arccos_le_pi _).trans hgt.le
/-- When `L ≤ π`, `GreatArcIntrinsic` distance equals ambient geodesic distance. -/
theorem dist_greatArcIntrinsic_eq_point {L : ℝ} {hL0 : 0 < L} {hL2π : L ≤ 2 * π}
    (hLπ : L ≤ π) (x y : GreatArcIntrinsic L hL0 hL2π) : dist x y = dist x.point y.point := by
  rw [GreatArcIntrinsic.point_def, GreatArcIntrinsic.point_def, dist_geoS2]
  simp only [Real.sin_zero, zero_mul, Real.cos_zero, one_mul, zero_add]
  change dist x.param y.param = Real.arccos (Real.cos (x.param.1 - y.param.1))
  rw [Subtype.dist_eq, Real.dist_eq, arccos_cos_abs_sub x.param.2 y.param.2 hLπ]
/-- Uniform arc-length probability measure on `GreatArcIntrinsic L hL0 hL2π`. -/
def uniformGreatArcIntrinsicMeasure (L : ℝ) (hL0 : 0 < L) (hL2π : L ≤ 2 * π) :
    Measure (GreatArcIntrinsic L hL0 hL2π) :=
  (uniformArcIccMeasure L).map (greatArcIntrinsicIsometryEquiv L hL0 hL2π)
theorem uniformGreatArcIntrinsicMeasure_def (L : ℝ) (hL0 : 0 < L) (hL2π : L ≤ 2 * π) :
    uniformGreatArcIntrinsicMeasure L hL0 hL2π =
      (uniformArcIccMeasure L).map (greatArcIntrinsicIsometryEquiv L hL0 hL2π) := (rfl)
scoped instance isProbabilityMeasure_uniformGreatArcIntrinsicMeasure (L : ℝ) (hL0 : 0 < L)
    (hL2π : L ≤ 2 * π) : IsProbabilityMeasure (uniformGreatArcIntrinsicMeasure L hL0 hL2π) := by
  let _ := isProbabilityMeasure_uniformArcIccMeasure hL0
  rw [uniformGreatArcIntrinsicMeasure_def]; infer_instance
/-- **Theorem 6.1.1 for all `0 < L ≤ 2 * π` (`thm:arc-continuous`)**. -/
theorem thm_greatArcIntrinsic_continuous {L : ℝ} (hL0 : 0 < L) (hL2π : L ≤ 2 * π)
    {n : ℕ} (hn : 1 ≤ n) :
    let P := uniformGreatArcIntrinsicMeasure L hL0 hL2π
    quantizationError n P = L ^ 2 / (12 * (n : ℝ) ^ 2) ∧
    (let _ := Classical.decEq (GreatArcIntrinsic L hL0 hL2π)
    let αOpt : Finset _ :=
      (uniformArcIccMidpoints hL0.le n).image (greatArcIntrinsicIsometryEquiv L hL0 hL2π)
    IsOptimalNMeans n P αOpt ∧ (∀ α, IsOptimalNMeans n P α → α = αOpt) ∧ (∀ k : Fin n,
      let m_k : Icc (0 : ℝ) L :=
        ⟨(2 * (k : ℝ) + 1) * L / (2 * (n : ℝ)), uniformArcMidpoint_mem_Icc hL0.le k⟩
      voronoiRegion αOpt (greatArcIntrinsicIsometryEquiv L hL0 hL2π m_k) =
        greatArcIntrinsicIsometryEquiv L hL0 hL2π ''
          {s : Icc (0 : ℝ) L | (s : ℝ) ∈ Icc ((k : ℝ) * L / n) (((k : ℝ) + 1) * L / n)})) ∧
    (HasQuantizationDimension P 1 ∧ HasQuantizationCoeff 2 1 P (L ^ 2 / 12)) :=
  thm_arc_curve_reduction hL0 (greatArcIntrinsicIsometryEquiv L hL0 hL2π) hn
/-- **Remark 6.1.2 (Arc to circle)**: `L ^ 2 / (12 * n ^ 2) → π ^ 2 / (3 * n ^ 2)` as `L → 2π`. -/
theorem remark_arc_to_circle {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun L : ℝ ↦ L ^ 2 / (12 * (n : ℝ) ^ 2)) (𝓝 (2 * π)) (𝓝 (π ^ 2 / (3 * (n : ℝ) ^ 2))) ∧
      quantizationError n (uniformEquatorMeasure one_pos) = π ^ 2 / (3 * (n : ℝ) ^ 2) := by
  have hlim := ((continuous_pow 2).div_const (12 * (n : ℝ) ^ 2)).continuousAt.tendsto (x := 2 * π)
  rw [show (2 * π) ^ 2 / (12 * (n : ℝ) ^ 2) = π ^ 2 / (3 * (n : ℝ) ^ 2) by ring] at hlim
  exact ⟨hlim, (thm_equator_Vn one_pos hn).2.1⟩
end GreatArc

/-! ### 5. Table 1 Summary and Section 9.2 Exchange Argument -/
section SummaryAndExchange
/-- **Table 1 summary**: lengths, quantization errors, dimension `1`, and `2`-dim coefficients. -/
theorem table1_summary {lam L : ℝ} (hlam : lam ∈ Ioo (-π / 2) (π / 2))
    (hL0 : 0 < L) (hL2π : L ≤ 2 * π) {n : ℕ} (hn : 1 ≤ n) :
    (curveArcLength (fun θ ↦ geographicalCoordVec 1 0 θ) 0 (2 * π) = 2 * π ∧
      quantizationError n (uniformEquatorMeasure one_pos) = π ^ 2 / (3 * (n : ℝ) ^ 2) ∧
      HasQuantizationDimension (uniformEquatorMeasure one_pos) 1 ∧
      HasQuantizationCoeff 2 1 (uniformEquatorMeasure one_pos) (π ^ 2 / 3)) ∧
    (curveArcLength (fun θ ↦ geographicalCoordVec 1 lam θ) 0 (2 * π) = 2 * π * Real.cos lam ∧
      quantizationError n (uniformSmallCircleMeasure one_pos hlam) =
        π ^ 2 * Real.cos lam ^ 2 / (3 * (n : ℝ) ^ 2) ∧
      HasQuantizationDimension (uniformSmallCircleMeasure one_pos hlam) 1 ∧
      HasQuantizationCoeff 2 1 (uniformSmallCircleMeasure one_pos hlam)
        (π ^ 2 * Real.cos lam ^ 2 / 3)) ∧
    (curveArcLength (fun θ ↦ geographicalCoordVec 1 0 θ) 0 L = L ∧
      quantizationError n (uniformGreatArcIntrinsicMeasure L hL0 hL2π) =
        L ^ 2 / (12 * (n : ℝ) ^ 2) ∧
      HasQuantizationDimension (uniformGreatArcIntrinsicMeasure L hL0 hL2π) 1 ∧
      HasQuantizationCoeff 2 1 (uniformGreatArcIntrinsicMeasure L hL0 hL2π) (L ^ 2 / 12)) := by
  have heq := thm_equator_Vn one_pos hn; have hsc := thm_small_circle one_pos hlam hn
  have harc := thm_greatArcIntrinsic_continuous hL0 hL2π hn
  have hlen_arc : curveArcLength (fun θ ↦ geographicalCoordVec 1 0 θ) 0 L = L := by
    have h0 : (0 : ℝ) ∈ Icc (-π / 2) (π / 2) := ⟨by linarith [Real.pi_pos], by positivity⟩
    rw [curveArcLength_of_norm_deriv_eq (fun t ↦ by
      simpa using norm_deriv_geographicalCoordVec_lon zero_le_one h0 t), sub_zero, mul_one]
  refine ⟨⟨curveArcLength_equator zero_le_one |>.trans (mul_one _), heq.2.1, heq.2.2.1,
      by simpa using heq.2.2.2⟩,
    ⟨curveArcLength_smallCircleLat zero_le_one ⟨hlam.1.le, hlam.2.le⟩ |>.trans (by ring),
      hsc.2.2.1.trans (by ring), hsc.2.2.2.1, by simpa using hsc.2.2.2.2⟩,
    ⟨hlen_arc, harc.1, harc.2.2.1, harc.2.2.2⟩⟩
/-- **Section 9.2 (Exchange argument)**: shifting `ε` decreases `h₁^3/12 + h₂^3/12`. -/
theorem exchange_strict_decrease {h₁ h₂ ε : ℝ} (hh₂ : 0 < h₂) (hh : h₂ < h₁) (hε0 : 0 < ε)
    (hε : ε ≤ (h₁ - h₂) / 2) :
    ((h₁ - ε) ^ 3 / 12 + (h₂ + ε) ^ 3 / 12) - (h₁ ^ 3 / 12 + h₂ ^ 3 / 12) =
        -ε * (h₁ ^ 2 - h₂ ^ 2) / 4 + ε ^ 2 * (h₁ + h₂) / 4 ∧
      ((h₁ - ε) ^ 3 / 12 + (h₂ + ε) ^ 3 / 12) - (h₁ ^ 3 / 12 + h₂ ^ 3 / 12) < 0 ∧
      HasDerivAt (fun t : ℝ ↦ (h₁ - t) ^ 3 / 12 + (h₂ + t) ^ 3 / 12)
        (-(h₁ ^ 2 - h₂ ^ 2) / 4) 0 := by
  have hpos1 : 0 < h₁ + h₂ := by linarith
  have hpos2 : 0 < (h₁ - h₂) - ε := sub_pos.2 (hε.trans_lt (half_lt_self (sub_pos.2 hh)))
  have hneg : 0 < ε * (h₁ + h₂) * ((h₁ - h₂) - ε) / 4 := by positivity
  exact ⟨by ring, by linarith [show ((h₁ - ε) ^ 3 / 12 + (h₂ + ε) ^ 3 / 12) -
      (h₁ ^ 3 / 12 + h₂ ^ 3 / 12) = -(ε * (h₁ + h₂) * ((h₁ - h₂) - ε) / 4) by ring],
    (((((hasDerivAt_const (0 : ℝ) h₁).sub (hasDerivAt_id 0)).pow 3).div_const 12).add
      ((((hasDerivAt_id (0 : ℝ)).const_add h₂).pow 3).div_const 12)).congr_deriv (by simp; ring)⟩
end SummaryAndExchange
end Papers.arxiv_2511_05099
end
